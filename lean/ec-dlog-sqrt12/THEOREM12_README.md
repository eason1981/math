# Complete Unconditional Single-Tape TM0 Lean 4 Formalization of Theorem 1.2

This directory (`Sqrt12/`) provides a complete, unconditional Lean 4 (`v4.36.0`) formalization of **Theorem 1.2** from the December 16, 2026 preprint directly against the unmodified archived `ECSolve.Specification` single-tape Mathlib `TM0` definitions.

## Verified Top-Level Theorems (`Sqrt12/Theorem12.lean`)

All three theorems compile with **zero `sorry`**, **zero custom axioms**, and **zero `unsafe` / `native_decide` / `implemented_by`**, and depend strictly on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). Under `v4.36.0` the build is not warning-free (deprecation warnings; see the Verification Record):

```lean
Sqrt12.Theorem12.theorem_1_2_order_and_search :
  ECSolve.Specification.OrderAndSearchAt (Real.sqrt 12)

Sqrt12.Theorem12.theorem_1_2_search :
  ECSolve.Specification.SearchAt (Real.sqrt 12)

Sqrt12.Theorem12.theorem_1_2_all_fields.{u} :
  ECSolve.Specification.AllFieldsAt.{u} (Real.sqrt 12)
```

Unlike arithmetic-cost-model approaches, these proofs construct concrete single-tape Mathlib `TM0` machines (`Sqrt12.OuterMachine.outerSystemPair` and `Sqrt12.OuterMachine.outerSystemLog`) lowered via the two-zone tape architecture (`Sqrt12/TwoZoneTape.lean`, `LocalTape.lean`) and prove the full `exp((√12 + o(1)) * √(log q * log log q))` single-tape step bound directly against `ECSolve.Specification`.

## Architecture Overview (85 modules under `Sqrt12/`)

1. **Two-Zone Single-Tape TM0 Framework & StackVM Tooling**:
   `TwoZoneTape`, `TwoZoneDSL`, `StackLoop`, `PTKit`, `ParamsPT`, `ArrayScanVM`, `OuterArrayVM`, `OuterVMKit`
2. **Sphere Search, Damped Filter, & Quadratic Gauss Sums (Sections 4–8)**:
   `DampedFilter`, `DampedFilterPT`, `SphereSearch`, `SphereSearchEquiv`, `SphereSearchPT`, `EllipticNetSphere`, `CurveNetBridge`, `CurveNetBridgePT`, `ModularShell`, `ShellWeightPT`, `QuadraticGauss`, `QuadraticGaussFull`, `QuadGaussPT`, `VoronoiCVP`, `VoronoiCVPPT`, `ShortBoxMath`, `ShortBoxPTCore`, `ShortBoxPTAcc`, `ShortBoxPT`, `JointWindows`, `JointWindowPT`, `ThetaSeries`, `WeilModule`, `LinearPhasePT`, `GramEvalPT`, `ApproxPT`
3. **Inner Lattice / Gauss-Sum TM (`InnerMachine`)**:
   `NodeTypes`, `QuadFormBuild`, `GroupLayout`, `NodeInputBridge`, `NodeEval`, `InnerMath`, `InnerStepPT`, `InnerMachine`
4. **p-adic Lifting, Power-Series Reversion, & Explicit Denominator Memoization**:
   `PadicLift`, `SeriesOps`, `ChartSeedLinear`, `ChartLiftVM`, `ExplicitDenom`, `DenomMemoBase`, `DenomMemoK`, `DenomMemoDP1`, `DenomMemoDP`, `DenomMemoMem`, `DenomMemoPhaseB`, `DenomMemoVM`, `CurveSetupPT`, `BranchPrepPT`, `TateSphereBridge`, `SphereGroupExp`, `SphereRecovery`
5. **Outer Single-Tape Two-Zone Machine & Final Assembly**:
   `OuterParams`, `OuterBudgets`, `OuterPrepPT`, `OuterFieldBridge`, `OuterGroupPT`, `OuterNodeBuildPT`, `OuterBranchVM1`–`OuterBranchVM4`, `OuterBranchVMAgrees`, `OuterBranchVM`, `OuterNodeEvalVM`, `OuterQueryHelpers`, `OuterQueryGroupVM1`, `OuterQueryGroupVM_P1`–`P3`, `OuterQueryGroupVM`, `OuterQueryBuildPT`, `OuterQueryAlg`, `OuterQueryVM`, `OuterMachine`, `Theorem12`, `Audit`

## Reproduction

Requires Lean `v4.36.0`, the pinned Mathlib packages (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), and the compiled v1 objects from `lean/ec-dlog-lean`.

```sh
chmod +x build_sqrt12.sh
./build_sqrt12.sh /path/to/.lake/packages /path/to/v1-objects /path/to/sqrt12-objects 4
```

This builds `ECIdentity.Shell`, `LocalTape`, `RateSqrtTwelve`, `AgainstV1`, and all 85 `Sqrt12.*` modules in topological order with `-DwarningAsError=true`, checks `#print axioms` via `Sqrt12/Audit.lean`, and runs `leanchecker --verbose --fresh Sqrt12.Theorem12`. Under `v4.36.0` the sources emit deprecation warnings (see below), so with `-DwarningAsError=true` the script stops at the first such module; build without that flag.

## Verification Record

- **Compiler:** Lean `v4.36.0` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the 547-module import closure of `Sqrt12.Theorem12` (all 85 `Sqrt12.*` modules included): 0 errors. The build is **not** warning-free: 1,856 warnings in 209 of the 547 modules, of which 1,706 are deprecations (`if_pos` 565, `if_neg` 641, `dif_pos` 214, `dif_neg` 111, `if_true` 40, `if_false` 38), 94 "Try this" suggestions, 26 unused-tactic linter notes, and a handful of others. The port to `v4.36.0` changed proofs only where they no longer compiled and left these warnings in place. (The original `v4.30.0-rc2` build had 0 warnings under `-DwarningAsError=true`.)
- **Hygiene audit:** 0 occurrences of `sorry`, custom `axiom`, `unsafe`, `implemented_by`, or `native_decide`.
- **Axiom audit (`Sqrt12/Audit.lean`, rerun on `v4.36.0`):**
  - `Sqrt12.Theorem12.theorem_1_2_order_and_search`: `[propext, Classical.choice, Quot.sound]`
  - `Sqrt12.Theorem12.theorem_1_2_search`: `[propext, Classical.choice, Quot.sound]`
  - `Sqrt12.Theorem12.theorem_1_2_all_fields`: `[propext, Classical.choice, Quot.sound]`
  - A sweep of every declaration in the 547 modules (40,815 constants) found no axiom outside these three and no `sorryAx`.
- **Per-module kernel replay (`leanchecker --verbose Sqrt12.<Mod>`):** 85 / 85 modules passed (exit 0) on `v4.30.0-rc2`; not rerun on `v4.36.0`.
- **Full fresh kernel replay (`leanchecker --verbose --fresh Sqrt12.Theorem12`):** passed (`replaying Sqrt12.Theorem12 with --fresh`, exit 0, `34m53.8s`) on `v4.30.0-rc2`; not rerun on `v4.36.0`.
