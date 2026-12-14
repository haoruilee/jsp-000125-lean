# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000125**
([Erdős Problem #117](https://www.erdosproblems.com/117): sharp asymptotics for the minimum number
$h(n)$ of abelian subgroups needed to cover a group whose pairwise noncommuting subsets have size at
most $n$).

## Upstream Lean Libraries & Modules

1. **`openai/math` (`OAI`)** — vendored transitive dependency cone under
   `OAI/GroupTheory/PolycyclicRecognition/Algebra/` (5 modules, byte-identical to upstream paths
   `lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/*.lean`):
   - `OAI/GroupTheory/PolycyclicRecognition/Algebra/CentralCommutatorPowers.lean` (upstream: `lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/CentralCommutatorPowers.lean`)
   - `OAI/GroupTheory/PolycyclicRecognition/Algebra/ClassTwoCommutatorPairing.lean` (upstream: `lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/ClassTwoCommutatorPairing.lean`)
   - `OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteCentralizerCommutator.lean` (upstream: `lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteCentralizerCommutator.lean`)
   - `OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteConjugationIndexBound.lean` (upstream: `lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteConjugationIndexBound.lean`)
   - `OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteKernelSolvable.lean` (upstream: `lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/FiniteKernelSolvable.lean`)
   - URL: https://github.com/openai/math
   - Commit: `0a7d702ba75db81ba09de7600adeefcd637588c1`
   - License: Apache License 2.0 (Copyright OpenAI)
   - Used for central-commutator power collection, class-two bilinear alternating commutator
     pairings, finiteness of the commutator subgroup when the center has finite index, and
     uniform centralizer-index bounds for finite normal layers.

2. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`)
   - License: Apache License 2.0
   - Used for group actions, Schreier finite-index finite generation, structure of finitely
     generated abelian groups, nilpotent groups and finite Sylow direct-product decomposition,
     finite-field linear algebra, and real asymptotic limits.

## Mathematical Sources Credited

- **Paul Erdős** (recording a problem of **László Pyber**), *Some of my favourite unsolved problems*,
  in *A Tribute to Paul Erdős* (A. Baker, B. Bollobás, and A. Hajnal, eds.), Cambridge University
  Press, 1990, pp. 467–478 (`[Er90]`), and *Some unsolved problems*, in *Combinatorics, Geometry and
  Probability* (Cambridge, 1993), Cambridge University Press, Cambridge, 1997, pp. 1–10 (`[Er97f]`),
  recorded as Problem #117 at [erdosproblems.com/117](https://www.erdosproblems.com/117).
- **Guillaume Lecomte**, *Sharp Asymptotics for Abelian Covers of Groups with Bounded
  Noncommutativity*, arXiv preprint `arXiv:2608.20507v1` (August 2026;
  https://arxiv.org/abs/2608.20507), resolving Erdős Problem #117 without CFSG by proving
  $\log_2 h(n) = \frac{n}{2} + O(\sqrt{n}(\log(n+2))^3)$ and $\lim_{n\to\infty} h(n)^{1/n} = \sqrt{2}$
  (see also his subsequent CFSG-dependent exact refinement *Abelian covers and the index of the
  centre in a group*, arXiv preprint `arXiv:2611.15068`, November 2026;
  https://arxiv.org/abs/2611.15068).
- **László Pyber**, *The number of pairwise non-commuting elements and the index of the centre in a
  finite group*, Journal of the London Mathematical Society (2) 35 (1987), 287–295 (`[Py87]`).
- **Bernhard H. Neumann**, *A problem of Paul Erdős on groups*, Journal of the Australian
  Mathematical Society (Series A) 21 (1976), 467–472 (`[Ne76]`).
- **Michael R. Vaughan-Lee**, *Breadth and commutator subgroups of $p$-groups*, Journal of Algebra
  32 (1974), 278–285, and **Alexander Skutin**, *Short proof of Wiegold's theorem for $p$-groups*,
  arXiv preprint `arXiv:1804.01745` (2018), used for the elementary $p$-group derived-subgroup size
  bound $|P'| \le p^{b(b+1)/2}$.
- **Peter M. Neumann and Michael R. Vaughan-Lee**, *An essay on BFC groups*, Proceedings of the
  London Mathematical Society (3) 35 (1977), 213–237 (recording **László Lovász**'s $\lfloor\log_2 m\rfloor$
  generator bound for minimally transitive permutation groups).
