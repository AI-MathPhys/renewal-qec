import RenewalQEC
import Lean

/- Run through scripts/check_statements.py. These are structural checks
   on elaborated types. A finding requires mathematical review. -/
open Lean Meta
namespace StatementScan
set_option maxHeartbeats 0
set_option maxRecDepth 6000
set_option pp.proofs false

partial def headLet (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => headLet (b.instantiate1 v)
  | t => t

partial def parts (e : Expr) : Array Expr :=
  let t := headLet e
  match t.and? with
  | some (a,b) => parts a ++ parts b
  | none => #[t]

def same (x y : Expr) : MetaM Bool := do
  if x == y then return true
  withReducibleAndInstances (isDefEq x y)

-- Additionally unfold the outermost project definitions on either side.
-- Avoid normalizing large analytic expressions in the full Mathlib context.
def surface (x : Expr) : MetaM Expr := do
  let some n := x.getAppFn.constName? | return x
  unless `RenewalQEC |>.isPrefixOf (privateToUserName n) do return x
  let some y ← unfoldDefinition? x | return x
  return headLet y

def ordinary (x y : Expr) : MetaM Bool := do
  if x == y then return true
  let x' ← surface x
  let y' ← surface y
  if x == x' && y == y' then return false
  same x' y'

-- A small propositional abstraction. No false conclusion is drawn from
-- failure here. Terms whose logical structure is not recognized are atoms.
inductive Form where
  | lit (v : Bool)
  | atom (i : Nat)
  | neg (x : Form)
  | both (x y : Form)
  | either (x y : Form)
  | equiv (x y : Form)
  deriving Inhabited

partial def abstractProp (e : Expr) : StateM (Array Expr) Form := do
  let x := headLet e
  if x.isConstOf ``True then return .lit true
  if x.isConstOf ``False then return .lit false
  if let some a := x.not? then return .neg (← abstractProp a)
  if let some (a,b) := x.and? then return .both (← abstractProp a) (← abstractProp b)
  if let some (a,b) := x.app2? ``Or then return .either (← abstractProp a) (← abstractProp b)
  if let some (a,b) := x.iff? then return .equiv (← abstractProp a) (← abstractProp b)
  if let .forallE _ a b _ := x then
    if !b.hasLooseBVars then return .either (.neg (← abstractProp a)) (← abstractProp b)
  if let some (_,a,b) := x.eq? then
    if a == b then return .lit true
  if let some (_,a,b) := x.ne? then
    return .neg (← abstractProp (mkApp3 (mkConst ``Eq x.getAppFn.constLevels!)
      x.appFn!.appFn!.appArg! a b))
  let atoms ← get
  if let some i := atoms.idxOf? x then return .atom i
  set (atoms.push x)
  return .atom atoms.size

-- Three-valued evaluation lets a branch stop as soon as an input
-- proposition fails. ∀-binders with dependent bodies remain opaque atoms.
def Form.eval (bits : Array Bool) : Form → Option Bool
  | .lit b => some b
  | .atom i => bits[i]?
  | .neg a => (a.eval bits).map (!·)
  | .both a b =>
    match a.eval bits, b.eval bits with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .either a b =>
    match a.eval bits, b.eval bits with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .equiv a b => do return (← a.eval bits) == (← b.eval bits)

def feasible (items : Array Form) (bits : Array Bool) : Nat → Bool
  | 0 => items.all (fun item => item.eval bits == some true)
  | n+1 =>
    if items.any (fun item => item.eval bits == some false) then false
    else if items.all (fun item => item.eval bits == some true) then true
    else feasible items (bits.push true) n || feasible items (bits.push false) n

def propCheck (hs : Array Expr) (goal : Expr) : Array String := Id.run do
  let (form,atoms) := (abstractProp goal).run #[]
  let mut before := atoms
  let mut pre := #[]
  for h in hs do
    let (item,after) := (abstractProp h).run before
    before := after
    pre := pre.push item
  if feasible (pre.push (.neg form)) #[] before.size then return #[]
  return #[if feasible pre #[] before.size then "propositional consequence"
    else "propositionally inconsistent"]

-- Inspect each nested consequent, opening the witness of Exists as a
-- local variable. This tests its predicate only, not existence of a witness.
partial def nested (e : Expr) (hs : Array Expr) (depth : Nat) : MetaM (Array String) := do
  let goal := headLet e
  if goal.isForall then
    return ← forallTelescope goal fun xs body => do
      let mut hs' := hs
      for x in xs do
        let h ← inferType x
        if ← isProp h then hs' := hs' ++ parts h
      nested body hs' (depth+1)
  if let some (l,r) := goal.and? then
    return (← nested l hs (depth+1)) ++ (← nested r hs (depth+1))
  if let some (_,pred) := goal.app2? ``Exists then
    if pred.isLambda then
      return ← lambdaTelescope pred fun _ body => nested body hs (depth+1)
  if depth == 0 then return #[]
  let mut flags := #[]
  if goal.isConstOf ``True then flags := flags.push "nested True"
  if let some (l,r) := goal.eqOrIff? then
    if ← same l r then flags := flags.push "nested reflexive"
  for h in hs do
    if ← same goal h then
      flags := flags.push "nested repeat"
      break
  return flags

def deltaCheck (type : Expr) : MetaM (Array String) := do
  forallTelescope type fun xs target => do
    let t := headLet target
    let mut f := #[]
    if let some (l,r) := t.eqOrIff? then
      if ← ordinary l r then f := f.push "definitional equality"
    for x in xs do
      let d ← inferType x
      if ← isProp d then
        if ← ordinary (headLet d) t then f := f.push "definitionally same as premise"
    return f

def opposite (a b : Expr) : MetaM Bool := do
  if let some n := a.not? then
    if ← same n b then return true
  if let some (_, x, y) := a.ne? then
    if let some (_, u, v) := b.eq? then
      if (← same x u) && (← same y v) then return true
  if a.isAppOfArity ``LT.lt 4 && b.isAppOfArity ``LE.le 4 then
    if (← same a.appArg! b.appFn!.appArg!) && (← same a.appFn!.appArg! b.appArg!) then
      return true
  return false

def report (type : Expr) : MetaM (Array String) := do
  forallTelescope type fun xs target => do
    let t := headLet target
    let mut flags := #[]
    let mut hs : Array Expr := #[]
    for x in xs do
      let d ← inferType x
      if ← isProp d then
        for h in parts d do
          if h.isConstOf ``False then flags := flags.push "false premise"
          if let some (_,l,r) := h.ne? then
            if ← same l r then flags := flags.push "self disequality premise"
          if h.isAppOfArity ``LT.lt 4 then
            if ← same h.appFn!.appArg! h.appArg! then flags := flags.push "strict self premise"
          for old in hs do
            if (← opposite old h) || (← opposite h old) then
              flags := flags.push "opposite premises"
          hs := hs.push h
        if ← same (headLet d) t then flags := flags.push "whole conclusion as premise"
    let mut matched := 0
    let mut refl := 0
    let cs := parts t
    for c in cs do
      if c.isConstOf ``True then flags := flags.push "literal True"
      for h in hs do
        if ← same c h then
          matched := matched + 1
          break
      if let some (a,b) := c.eqOrIff? then
        if ← same a b then refl := refl + 1
      if c.isAppOfArity ``LE.le 4 then
        if ← same c.appFn!.appArg! c.appArg! then flags := flags.push "self le"
    if matched > 0 then flags := flags.push s!"premise components {matched}/{cs.size}"
    if refl > 0 then flags := flags.push s!"reflexive components {refl}/{cs.size}"
    return flags ++ (propCheck hs t) ++ (← nested t hs 0)

run_meta do
  let some path ← IO.getEnv "QEC_STATEMENTS" | throwError "Missing list of statements"
  let names ← IO.FS.readFile path
  let mut requested : Std.HashSet String := {}
  for line in names.splitOn "\n" do
    if !line.trimAscii.isEmpty then requested := requested.insert line.trimAscii.toString
  let env ← getEnv
  let mut seen : Std.HashSet String := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if `RenewalQEC |>.isPrefixOf mod.module then
      for c in data.constants do
        let name := c.name.toString
        unless requested.contains name do continue
        unless c.isTheorem do throwError m!"Expected theorem {name}"
        seen := seen.insert name
        let flags ← withNewMCtxDepth do
          let structural ← report c.type
          let unfolded ← deltaCheck c.type
          return structural ++ unfolded
        let axs ← collectAxioms c.name
        for ax in axs do
          if !#[``propext, ``Quot.sound, ``Classical.choice].contains ax then
            throwError m!"Unexpected axiom {ax} in {name}"
        let reviewed := #["RenewalQEC.theorem_S6_noisy_relative_minimax",
          "RenewalQEC.theorem_S7_terminal_readout_relative_minimax",
          "RenewalQEC.prop_S4_distance_preserving_pairs"]
        let expected := if reviewed.contains name then
            #["premise components 1/5", "nested repeat"] else #[]
        if !flags.isEmpty then logInfo m!"{name}: {flags}"
        if flags != expected then throwError m!"Review {name}: expected {expected}, found {flags}"
  logInfo m!"Inspected {seen.size} of {requested.size} public and private proofs."
  if seen.size != requested.size || seen.isEmpty then throwError "Incomplete statement scan"

-- Positive and negative controls on proposition types only.
def controls : List Prop := [∀ P : Prop, P → P, ∀ n : Nat, n = n,
    ∀ P : Prop, P → ¬ P → True, ∀ n : Nat, n < n → True,
    ∀ n : Nat, n < n+1, ∀ P Q : Prop, (P → Q) → P → Q,
    ∀ P Q : Prop, (P → Q) → Q → P]
run_meta do
  let some body := (← getConstInfo ``controls).value? | throwError "missing controls"
  let mut xs := body
  for expected in [true,true,true,true,false,true,false] do
    unless xs.isAppOfArity ``List.cons 3 do throwError "bad controls"
    let hits ← report xs.appFn!.appArg!
    if (!hits.isEmpty) != expected then throwError "control failed"
    logInfo m!"control {hits}"
    xs := xs.appArg!
end StatementScan
