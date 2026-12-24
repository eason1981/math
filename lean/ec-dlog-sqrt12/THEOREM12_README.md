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

## Proof-Term Rewrites for Segmented Kernel Checking

Checking `Sqrt12.Theorem12` with pico-lean (the nanoda kernel inside a zkVM) splits the private environment into segments; no single declaration may exceed about 1,745 segment chunks (about 640 MB of kernel allocation). Seven declarations exceeded that, so their proof terms were rewritten in place; five of them are now under the limit and two (`p4_Csum_le_COut4`, `budget_consts58`) are still above it, see the table. No statement, definition or axiom changes except for two added private helper definitions (`p4_COut_fn` in `OuterQueryGroupVM_P2`, `COut58_fn` in `OuterQueryGroupVM_P3`); the three top-level theorems still depend on exactly `propext`, `Classical.choice`, `Quot.sound`, and the build has 0 errors.

| Declaration | Module | nanoda allocation before → after | Segment chunks before → after | Lean kernel unfoldings before → after |
|---|---|---|---|---|
| `p4_Csum_le_COut4` | `OuterQueryGroupVM_P2` | 2,284 MB → 1,591 MB | 6,232 → 4,371 | 2,123,620 → 2,693 |
| `grpPhase4_runs` | `OuterQueryGroupVM_P2` | 1,597 MB → 14.0 MB | 4,402 → ≤ 1,110 | ≈2.02 M → 6,763 |
| `nodeBody_step2` | `OuterQueryGroupVM_P2` | 1,595 MB → 7.4 MB | 4,387 → ≤ 1,110 | ≈2.02 M → 5,232 |
| `postNodeLoop_spaceRuns` | `OuterQueryGroupVM_P3` | 1,594 MB → 9.3 MB | 4,385 → ≤ 1,110 | ≈2.02 M → 10,697 |
| `budget_consts58` | `OuterQueryGroupVM_P3` | 1,591 MB → 1,591 MB | 4,364 → 4,365 | ≈2.01 M → 3,223 |
| `denomPowMachine_spaceRuns` | `OuterBranchVM3` | 1,461 MB → 86 MB | 4,301 → ≤ 1,110 | 56,541 → 34,024 |
| `P.approxDoubleExt` | `JointWindowPT` | rewritten earlier, not re-measured here | — | — |

"Segment chunks" is pico-lean's planning estimate for the segment holding the declaration (`≤ 1,110` means the declaration now shares a segment; the largest segment of the whole proof other than the two remaining ones is the unchanged 1,110-chunk one). The whole-proof plan went from 164,905 to 164,289 chunks over 301 segments, maximum 4,371 chunks per segment (was 6,232). "nanoda allocation" is the per-unit figure printed by `pico-lean __precheck`. The Lean figures are `Kernel.getDiagnostics` unfolding counts for the declaration alone.

What changed:

- `OuterQueryGroupVM_P2` / `_P3`: the five proofs compared the budget constant `p4_COut` (resp. `COut58`) with its unfolding `1000 * p4_Csum * 4 ^ (p4_kMax + 4)`. `p4_Csum = … + 500` ends in a numeral while its other summands are `Classical.choose` constants, so evaluating `1000 * p4_Csum` proceeds by unary recursion over the numeral. The constant is now unfolded once, through the helper definition (`p4_COut = p4_COut_fn p4_Csum` holds by one unfolding on each side), and every closed `p4_*` / `*58` term is generalized to a variable before any arithmetic. The three consumer lemmas take their bounds from `p4_Csum_le_COut4` / `budget_consts58` and never unfold the constant, which is what brought them under the limit. The two lemmas that perform the unfolding are still charged about 1.59 GB by nanoda although Lean's kernel checks them in under 10 ms; the same 1.59 GB is charged to the one-line lemma `p4_COut = 1000 * p4_Csum * 4 ^ (p4_kMax + 4) := rfl` on its own, while `p4_COut = p4_COut_fn p4_Csum := rfl` on its own costs 3.6 KB, so the remaining cost is a nanoda evaluation of `1000 * p4_Csum` (about 500 unary steps) that some step of these two proofs still triggers.
- `denomPowMachine_spaceRuns`: the proof term held 480 `let` binders (`set` / `let` of the phase machines, budgets and stack states) around bodies of 400–700 K nodes; a checker that instantiates a `let` by substitution copies the body once per binder. Binders whose value the proof never inspects are now opaque variables with a defining equation (`obtain ⟨M, hM⟩ : ∃ M, M = … := ⟨_, rfl⟩`, `clear_value`), and `nlinarith` / `linarith` steps that only needed linear facts use `omega`. Term DAG 703,479 → 101,909 nodes.
- `P.approxDoubleExt`: the local lemmas `hfactP`, `hsignP`, `hscalePair`, `hrp_P`, `hsrp` are pinned to their folded statements with `id (α := _)` and one `generalize` precedes an `omega`, so a checker that substitutes `have`s by value does not evaluate the big sums at every use. This change predates the six above and is included here because it belongs to the same checker run.
