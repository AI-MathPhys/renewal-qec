import RenewalQEC.MethodsBatch

/-! # C.4. A one-shot zero value can precede a positive two-shot value

A deployment decision must match a binary hidden law. The prior odds
are four to one. Each independent calibration shot has likelihood ratio
three in favor of its indicated law.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Acquisition

def odds (i : Bool) : ℝ := if i then 1/5 else 4/5
def signal (i z : Bool) : ℝ := if i = z then 3/4 else 1/4
def twice (i : Bool) (z : Bool × Bool) := signal i z.1 * signal i z.2
def guess (i : Bool) (_ : Unit) (j : Bool) : ℝ := if i = j then 1 else 0

theorem example_valid : (∀ i, 0 < odds i) ∧ ∑ i, odds i = 1 ∧
    (∀ i z, 0 < signal i z) ∧ (∀ i, ∑ z, signal i z = 1) ∧
    (∀ i, ∑ z, twice i z = 1) ∧ (∀ i, ∑ y, ∑ j, guess i y j = 1) := by
  norm_num [odds,signal,twice,guess,Fintype.sum_prod_type,Bool.forall_bool]

theorem two_shots :
    regret odds guess = 1/5 ∧ gain odds signal guess = 0 ∧ gain odds twice guess = 1/16 := by
  norm_num [gain,regret,row,posterior,evidence,meanMass,odds,signal,twice,guess,
    Fintype.sum_prod_type,maxClassMass_bool]

end Acquisition
end
end RenewalQEC.Methods
