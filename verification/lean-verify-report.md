# Pre-Submission `lean-verify` Report — JSP-000125 (Erdős Problem #117)

## Verdict

**Verification passed.**

At proof commit **`ca62cb920c4a51497adeec564af638ab44616fb9`** (`https://github.com/haoruilee/jsp-000125-lean`, branch `main`), the Lean 4 (`v4.34.1`) formalization completely and unconditionally resolves **JSP-000125** ([Erdős Problem #117](https://www.erdosproblems.com/117)) at the level of its sharp exponential asymptotics and exact exponential base across **all** universe levels `Type u` and **all** groups `G : Type u` (finite or infinite, solvable or non-solvable, without invoking the Classification of Finite Simple Groups):
1. **Well-defined universe-invariant `IsLeast` extremal function (`[Er90]`, `[Er97f]`)**: `JSP000125.erdos117H_isLeast.{u}` and `JSP000125.erdos117H_univ_eq.{u}` prove that `erdos117H.{u} n` is genuinely the least element (`IsLeast`) of the set of abelian-subgroup cover bounds across all groups `G : Type u` satisfying `Erdos117Property G n` (ruling out any `sInf ∅ = 0` vacuity) and equals `erdos117H.{0} n`.
2. **Sharp exponential asymptotic and exact root limit (`arXiv:2608.20507v1`, Theorem 1.1 & Corollary 1.2)**:
   - `JSP000125.erdos_117_sharp_asymptotic.{u}`: `∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |Real.logb 2 (erdos117H.{u} n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3`.
   - `JSP000125.erdos_117_root_limit.{u}`: `Filter.Tendsto (fun n : ℕ => (erdos117H.{u} n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds (Real.sqrt 2))`.
3. **Exact small values and extraspecial `2`-group lower bound**:
   - `JSP000125.erdos117H_zero`, `JSP000125.erdos117H_one`, `JSP000125.erdos117H_two`: `erdos117H 0 = 0`, `erdos117H 1 = 1`, `erdos117H 2 = 1`.
   - `JSP000125.erdos117H_lower_bound.{u}` (`JSP000125.extraspecial_lower_bound`): `2 ^ ((n - 1) / 2) + 1 ≤ erdos117H.{u} n` for all `n ≥ 3`, witnessed by genus-`m` Heisenberg `2`-groups over $\mathbb{F}_2$.

All modules build cleanly without modification (`lake exe cache get && lake build`, 3,215 jobs, 0 errors, 0 warnings), pass `--trust=0 -DwarningAsError=true` kernel checking across all 14 `.lean` files (`OAI/**`, `JSP000125/*.lean`, `JSP000125.lean`, and `verification/SemanticBridge.lean`), pass independent external kernel replay (`lake env leanchecker verification.SemanticBridge`, exit code 0), pass the `skills/lean-verify/scripts/audit.py` target-scoped audit from `TheJustinSunPrize/awards` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 13 target and bridge declarations), and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `ca62cb920c4a51497adeec564af638ab44616fb9` add only `verification/lean-verify-report.md`; every proof file `JSP000125.lean`, `JSP000125/*.lean`, `OAI/**/*.lean`, `verification/SemanticBridge.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remains bit-for-bit identical to proof commit `ca62cb920c4a51497adeec564af638ab44616fb9`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000125` asks: *"If the size of a pairwise noncommuting subset of a group is bounded, how many abelian subgroups are needed to cover the group?"* ([Erdős Problem #117](https://www.erdosproblems.com/117), `[Er90]` pp. 467–478, `[Er97f]` pp. 1–10: *"Let $h(n)$ be minimal such that any group $G$ with the property that any subset of $> n$ elements contains some $x \neq y$ such that $xy = yx$ can be covered by at most $h(n)$ many Abelian subgroups. Estimate $h(n)$ as well as possible — in particular, determine $\lim h(n)^{1/n}$."*).
   - `verification/SemanticBridge.lean` (`lake env lean --trust=0 -DwarningAsError=true verification/SemanticBridge.lean`, exit code 0, included directly in proof commit `ca62cb920c4a51497adeec564af638ab44616fb9`) machine-checks four pure-`Mathlib` statements (`ambient_erdos_117_literal_problem`, `ambient_erdos_117_pairwise_noncommuting_catalog`, `ambient_erdos_117_finset_unfolded`, `ambient_erdos_117_nonvacuity_and_small_values`) whose kernel expression ASTs reference zero `JSP000125` or `OAI` constants.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `ca62cb920c4a51497adeec564af638ab44616fb9`.
   - `lake build` and `lake build +verification.SemanticBridge` succeeded across all 3,215 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on every `.lean` file in `OAI/`, `JSP000125/`, `JSP000125.lean`, and `verification/SemanticBridge.lean`.
   - `lake env leanchecker verification.SemanticBridge` exited with code 0 across the full transitive environment.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: 029a53d082a7397cd0be54f2b851b77f1e78c8a75fb59b6f89312d5a4dca68ec`) verified all 13 target and bridge declarations with `mechanical_status = "standard_axioms_only"` and `inputs_stable = true`.
3. **Does it fully solve the original problem?** **Yes.**
   - Following Guillaume Lecomte (`arXiv:2608.20507v1`, August 2026), the sharp exponential asymptotic $\log_2 h(n) = \frac{n}{2} + O(\sqrt{n}(\log_2(n+2))^3)$ and exact exponential base $\lim_{n \to \infty} h(n)^{1/n} = \sqrt{2}$ are proved unconditionally for arbitrary (finite or infinite, solvable or non-solvable) groups across all universes without invoking CFSG.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Limitations

- **Static & statement review**: Completed against `JSP-000125` (`problems/catalog-0101-0200.md`), `[Er90]`, `[Er97f]`, `[Py87]`, `arXiv:2608.20507v1`, and `erdosproblems.com/117`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.34.1`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on every project `.lean` file, and `lake env leanchecker verification.SemanticBridge` passed (exit code 0) across the full transitive environment.
- **Cache provenance**: Upstream `.olean` caches for `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) were hydrated from official Mathlib cache artifacts, while all 5 vendored `OAI.*` modules (`lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/*.lean` from `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, verified 5/5 SHA-256 identical) and all `JSP000125.*` and `verification.*` modules were compiled from clean source.

## Target & File Hashes (Commit `ca62cb920c4a51497adeec564af638ab44616fb9`)

- `lean-toolchain` (`leanprover/lean4:v4.34.1`): `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b`
- `lakefile.toml`: `5e2a784aafaa92684a0e5f63d7274a09b6a6552805b79e6f2e186db6a19946dc`
- `lake-manifest.json`: `dad40d5b894de9eee57aa59a67024b4b61deacfeef9bffdb64affba63c6f3df7`
- `JSP000125.lean`: `c6398a560e0a7d7bcee436987fac00eddc422269f23ed3a610e76effeca2843f`
- `JSP000125/Defs.lean`: `553633dadfdb4b3828363b25a424f1838fbdab7f818b161428e3060b6de56098`
- `JSP000125/FiniteReduction.lean`: `c161d1d2d9abdc52a693e8329df17f3981fd471b14955306fbad157ac1e2bfbc`
- `JSP000125/BFCNilpotent.lean`: `d49e5d415f90da409ad0f37f0f9c50cf9137b8136406a919a95d96e5740eecc2`
- `JSP000125/Symplectic.lean`: `f5aff1963e325aac418e517b33c27fd6fb7717a69b171d473e4a671ba9dbecba`
- `JSP000125/PGroupDescent.lean`: `c7d6f5f9544eacc67b16dfd818df3aa2e3e44e2e91d896c67fe1e82ac1cf36f5`
- `JSP000125/Main.lean`: `565e23149c6aaddd1d1480fd2c5bf89159ab50d28c62d622808d6916c96f9b44`
- `verification/SemanticBridge.lean`: `d27f56a80114b35fe7fa1a768d72d25e15bec0bca670be7f2502338077c7d6ab`
- `OAI/GroupTheory/PolycyclicRecognition/Algebra/CentralCommutatorPowers.lean`: `9a7f12dea35f00a7ff3d4e2f8bd6a404cebb3e8ff442f20e390e65ef5c26e882`
- `OAI/GroupTheory/PolycyclicRecognition/Algebra/ClassTwoCommutatorPairing.lean`: `a5a8f7d44100319eb4aaab178f509711542137fdeffd6150940afe23fb216be4`
- `OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteCentralizerCommutator.lean`: `e478545906ad85332b069e7684867687d200e68a91fd43ef70b710bee7109f1c`
- `OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteConjugationIndexBound.lean`: `982e42962a4f69fbb7afbdc9bc908bc040ab792e3cab8fa279618c698b6994f6`
- `OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteKernelSolvable.lean`: `abf2384c4475e01fa304d2f6dfebf282722e07bab5ab6ea4953490a7eb60eecd`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `JSP000125.erdos_117_sharp_asymptotic` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos_117_root_limit` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos117H_isLeast` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos117_universal_upper_bound` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos117H_lower_bound` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos117H_univ_eq` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos117H_zero` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos117H_one` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125.erdos117H_two` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125Audit.ambient_erdos_117_literal_problem` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125Audit.ambient_erdos_117_pairwise_noncommuting_catalog` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125Audit.ambient_erdos_117_finset_unfolded` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000125Audit.ambient_erdos_117_nonvacuity_and_small_values` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
