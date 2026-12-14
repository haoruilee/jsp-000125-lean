# JSP-000125 (Erdős Problem #117) — Lean 4 Formalization

Complete, `sorry`-free, standard-axioms-only Lean 4 (`v4.34.1`) formalization resolving
**JSP-000125** ([Erdős Problem #117](https://www.erdosproblems.com/117)):

> Let $h(n)$ be minimal such that any group $G$ with the property that any subset of $> n$
> elements contains some $x \neq y$ such that $xy = yx$ can be covered by at most $h(n)$ many
> Abelian subgroups.
>
> Estimate $h(n)$ as well as possible — in particular, determine $\lim h(n)^{1/n}$.

Equivalently (as phrased in `JSP-000125`), every pairwise noncommuting subset of $G$ has
cardinality at most $n$. Following Guillaume Lecomte (*Sharp Asymptotics for Abelian Covers of
Groups with Bounded Noncommutativity*, `arXiv:2608.20507v1`, August 2026 — which establishes the
sharp exponential asymptotics of $h(n)$ and $\lim_{n \to \infty} h(n)^{1/n} = \sqrt{2}$ without
relying on the Classification of Finite Simple Groups, prior to his CFSG-dependent exact
finite-threshold follow-up `arXiv:2611.15068`, November 2026), together with the
foundational reductions of Isaacs (`2^{n/2}` extraspecial lower bound), B. H. Neumann (`[Ne76]`),
Vaughan-Lee (1974) / Skutin (2018), Lovász–Neumann–Vaughan-Lee (1977), and Pyber (`[Py87]`), and
reusing OpenAI's Lean 4 finite-conjugation / central-commutator algebra components
(`lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/*.lean` in
`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`), this repository proves unconditionally
across **all** universe levels `Type u` and **all** groups $G : \text{Type } u$ (finite or infinite,
solvable or non-solvable, without invoking CFSG):

$$\log_2 h(n) = \frac{n}{2} + O\!\left(\sqrt{n}\,\bigl(\log_2(n + 2)\bigr)^3\right), \qquad \lim_{n \to \infty} h(n)^{1/n} = \sqrt{2}.$$

## Main Theorems

All target theorems are proved in `JSP000125/` and verified against zero-custom-definition
pure-`Mathlib` signatures in `verification/SemanticBridge.lean`:

1. **`JSP000125.erdos117H_isLeast`** & **`JSP000125.erdos117H_univ_eq`**:
   `erdos117H.{u} n` is genuinely the least element (`IsLeast`) of the set of valid abelian-cover
   bounds for all groups `G : Type u` satisfying `Erdos117Property G n`, is independent of universe
   `u` (`erdos117H.{u} n = erdos117H.{0} n`), and takes exact small values
   `erdos117H 0 = 0`, `erdos117H 1 = 1`, `erdos117H 2 = 1`.
2. **`JSP000125.erdos117H_lower_bound`**:
   for every `n ≥ 3`, extraspecial Heisenberg `2`-groups over $\mathbb{F}_2$ witness
   `2 ^ ((n - 1) / 2) + 1 ≤ erdos117H.{u} n`.
3. **`JSP000125.erdos_117_sharp_asymptotic`** (Lecomte Theorem 1.1):
   ```lean
   theorem erdos_117_sharp_asymptotic.{u} :
       ∃ C : ℝ, 0 < C ∧
         ∀ n : ℕ, 1 ≤ n →
           |Real.logb 2 (erdos117H.{u} n : ℝ) - (n : ℝ) / 2| ≤
             C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3
   ```
4. **`JSP000125.erdos_117_root_limit`** (Lecomte Corollary 1.2):
   ```lean
   theorem erdos_117_root_limit.{u} :
       Filter.Tendsto (fun n : ℕ => (erdos117H.{u} n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
         Filter.atTop (nhds (Real.sqrt 2))
   ```

All theorems depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero custom `axiom` declarations, and zero `native_decide` /
`Lean.ofReduceBool` trust extensions.

## Architecture

| Module | Contents |
| --- | --- |
| `OAI/` | Unmodified 5-module `OAI.GroupTheory.PolycyclicRecognition.Algebra` package vendored from `lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/` in `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` (`Apache-2.0`), providing `conjugation_ker_eq_centralizer`, `commutator_mul_left_of_central`, `commutator_mul_right_of_central`, and `central_commutator_zpow_left`. |
| `JSP000125/Defs.lean` | Core problem specifications (`IsPairwiseNoncommuting`, `Erdos117Property`, `HasNoncommutingBound`, `IsAbelianSubgroup`, `IsAbelianCover`, `CanBeCoveredByAbelianSubgroups`, `erdos117H.{u}`) and equivalences between arbitrary-subset `encard`, `Finset`-clique, `Finset`-cover, and `Set`-cover formulations. |
| `JSP000125/FiniteReduction.lean` | Finite 2-color Ramsey + B. H. Neumann greedy-pair finite-center-index theorem `[G : Z(G)] < ∞`, finitely-generated Schreier + PID torsion-free central-complement reduction from arbitrary groups `G : Type u` to finite `Type 0` groups (`exists_finite_type0_reduction`), universe invariance `erdos117H_univ_eq`, and exact small values `n ≤ 2`. |
| `JSP000125/BFCNilpotent.lean` | Pyber Lemma 3.1 centralizer index bound `[G : C_G(x)] ≤ 4 n²`, Vaughan-Lee / Skutin `p`-group commutator bound `|[P, P]| ≤ p^{ℓ(ℓ+1)/2}`, coset domination lemma `cover_of_normal_subgroup`, and zero-CFSG chief-series + Lovász minimal-transitive-permutation nilpotent normal index bound `[G : F] ≤ 2^{144 (log₂ n + 2)^5}`. |
| `JSP000125/Symplectic.lean` | Alternating bilinear forms over $\mathbb{F}_p$, Galois-field trace symplectic spread (`p^m + 1` maximal isotropic subspaces), scalar noncommuting clique credits (including explicit 13-vector certificate in $\mathbb{F}_3^6$ giving `twoKappa 3 = 4`), hyperbolic transversal clique construction, and Heisenberg extraspecial `2`-group lower bound `extraspecial_lower_bound`. |
| `JSP000125/PGroupDescent.lean` | Prime-order central refinements of `[P, P]`, central commutator stage form `buildStageFormModel`, inductive spread-branch extraction `exists_worst_branch`, transversal noncommuting clique assembly, interaction-product bound, expensive-stage small-interaction inequality, and selected-stage rank-sum bound. |
| `JSP000125/Main.lean` | Quantitative `2`-group upper bound (`pGroup_two_cover_bound`), uniform odd-prime `p`-group upper bound with strict linear slack `(29/60) n + C_odd` (`pGroup_odd_cover_bound`), Sylow direct-product nilpotent upper bound (`nilpotent_cover_bound`), universal arbitrary-group upper bound (`erdos117_universal_upper_bound`), `erdos117H_isLeast`, `erdos_117_sharp_asymptotic`, and `erdos_117_root_limit`. |
| `verification/SemanticBridge.lean` | Independent pure-`Mathlib` semantic bridge verifying literal `[Er90]`/`[Er97f]`, catalog pairwise-noncommuting, completely unfolded `Finset`, and non-vacuity statements with `#guard_msgs in #print axioms` checks. |

## Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.34.1` from `lean-toolchain`).
- Pinned `mathlib` revision `d13f23b723b8a846827a245b89c10fc7d3f11612` in `lakefile.toml` and `lake-manifest.json`.

### Build
```bash
lake exe cache get
lake build
```
To build everything from source without prebuilt caches, run `lake build --no-cache`.

### Zero-Trust Kernel, External Checker & Axiom Verification
```bash
lake env lean --trust=0 -DwarningAsError=true JSP000125/Defs.lean
lake env lean --trust=0 -DwarningAsError=true JSP000125/FiniteReduction.lean
lake env lean --trust=0 -DwarningAsError=true JSP000125/BFCNilpotent.lean
lake env lean --trust=0 -DwarningAsError=true JSP000125/Symplectic.lean
lake env lean --trust=0 -DwarningAsError=true JSP000125/PGroupDescent.lean
lake env lean --trust=0 -DwarningAsError=true JSP000125/Main.lean
lake env lean --trust=0 -DwarningAsError=true JSP000125.lean
lake env lean --trust=0 -DwarningAsError=true verification/SemanticBridge.lean
lake env leanchecker JSP000125
```

## License & Attribution
- **Mathematical problem**: Paul Erdős (`[Er90]`, *Some of my favourite unsolved problems*, in *A Tribute to Paul Erdős* (A. Baker, B. Bollobás, and A. Hajnal, eds.), Cambridge University Press, 1990, pp. 467–478; `[Er97f]`, *Some unsolved problems*, in *Combinatorics, Geometry and Probability* (Cambridge, 1993), Cambridge University Press, Cambridge, 1997, pp. 1–10; [erdosproblems.com/117](https://www.erdosproblems.com/117)), originally posed by László Pyber (`[Py87]`, *The number of pairwise non-commuting elements and the index of the centre in a finite group*, J. London Math. Soc. (2) **35** (1987), 287–295).
- **Mathematical solver**: Guillaume Lecomte, *Sharp Asymptotics for Abelian Covers of Groups with Bounded Noncommutativity* (`arXiv:2608.20507v1`, August 2026; https://arxiv.org/abs/2608.20507; see also his CFSG-dependent exact follow-up *Abelian covers and the index of the centre in a group*, `arXiv:2611.15068`, November 2026; https://arxiv.org/abs/2611.15068), building on Isaacs, B. H. Neumann (1976), Vaughan-Lee (1974), Lovász–Neumann–Vaughan-Lee (1977), Pyber (1987), and Skutin (2018).
- **Reusable Lean 4 algebra components**: OpenAI (`lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/*.lean` from `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, `Apache-2.0`).
- **Lean 4 formalization of JSP-000125**: `@haoruilee`, licensed under Apache-2.0 (`LICENSE`). Third-party notices and upstream attributions are recorded in `THIRD_PARTY.md`.
