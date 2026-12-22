$ErrorActionPreference = "Stop"
Push-Location $PSScriptRoot
try {
    $ln = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.30.0"
    foreach ($unit in @('limits')) {
        & "$ln\bin\clang.exe" --sysroot "$ln" -fuse-ld=lld -L "$ln\lib" -O3 -fno-math-errno -ffp-contract=off -shared "$unit.c" -o "$unit.dll" -lucrtbase
        if ($LASTEXITCODE -ne 0) { throw "Build failed for $unit" }
    }
} finally {
    Pop-Location
}
