/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import JSP000125

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000125 (Erdős Problem #117)

Verifies without modifying any proof file that the main results of `JSP000125` imply textbook
**pure-`Mathlib` statements** whose theorem signatures refer to **zero** `JSP000125` or `OAI`
definitions:

1. **`ambient_erdos_117_literal_problem`**: literal Erdős `[Er90]` / `[Er97f]` formulation across
   all universes `Type u` (subsets `S : Set G` with `(n : ℕ∞) < S.encard` contain commuting
   `x ≠ y`, covered by `(⋃ H ∈ C, (H : Set G)) = Set.univ` of `C.ncard ≤ k` abelian subgroups),
   establishing `IsLeast` for `h(n)`, the sharp asymptotic
   `|log₂ h(n) - n / 2| ≤ C * √n * (log₂ (n + 2))³`, and the exact root limit
   `lim_{n → ∞} h(n)^{1/n} = √2`.
2. **`ambient_erdos_117_pairwise_noncommuting_catalog`**: literal `JSP-000125` catalog formulation
   (*"If the size of a pairwise noncommuting subset of a group is bounded, how many abelian
   subgroups are needed to cover the group?"*) using `(∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x) → S.encard ≤ n`.
3. **`ambient_erdos_117_finset_unfolded`**: completely unfolded `Finset`-clique and
   `Finset (Subgroup G)`-cover formulation (using zero `Set.encard`, zero `Set.ncard`, and zero
   `sInf`).
4. **`ambient_erdos_117_nonvacuity_and_small_values`**: non-vacuity and exact small-value check
   proving `h(1) = 1`, `h(2) = 1`, and for every `n ≥ 3` an explicit finite group witnessing that
   `2 ^ ((n - 1) / 2)` abelian subgroups do not suffice (`2 ^ ((n - 1) / 2) + 1 ≤ h(n)`).
-/

namespace JSP000125Audit

private lemma cover_iff_biUnion_univ {G : Type*} [Group G] (k : ℕ) :
    JSP000125.CanBeCoveredByAbelianSubgroups G k ↔
      ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧
        (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
        (⋃ H ∈ C, (H : Set G)) = Set.univ := by
  rw [JSP000125.canBeCoveredByAbelianSubgroups_iff_set]
  constructor
  · rintro ⟨C, hfin, hcard, hab, hcov⟩
    refine ⟨C, hfin, hcard, fun H hH x hx y hy => hab H hH hx hy, ?_⟩
    ext g
    simp only [Set.mem_iUnion₂, SetLike.mem_coe, Set.mem_univ, iff_true]
    rcases hcov g with ⟨H, hH, hg⟩
    exact ⟨H, hH, hg⟩
  · rintro ⟨C, hfin, hcard, hab, huniv⟩
    refine ⟨C, hfin, hcard, fun H hH x hx y hy => hab H hH x hx y hy, fun g => ?_⟩
    have hg : g ∈ ⋃ H ∈ C, (H : Set G) := by rw [huniv]; trivial
    rcases Set.mem_iUnion₂.mp hg with ⟨H, hH, hgH⟩
    exact ⟨H, hH, hgH⟩

/-- **Pure-Mathlib Literal Erdős Problem #117 (`[Er90]`, `[Er97f]`) Formulation**
(using zero `JSP000125` or `OAI` definitions in its signature). -/
theorem ambient_erdos_117_literal_problem.{u} :
    ∃ h : ℕ → ℕ,
      (∀ n : ℕ, IsLeast
        {k : ℕ | ∀ (G : Type u) [Group G],
          (∀ S : Set G, (n : ℕ∞) < S.encard → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x * y = y * x) →
          ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧
            (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
            (⋃ H ∈ C, (H : Set G)) = Set.univ}
        (h n)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        |Real.logb 2 (h n : ℝ) - (n : ℝ) / 2| ≤
          C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3) ∧
      Filter.Tendsto (fun n : ℕ => (h n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (Real.sqrt 2)) := by
  refine ⟨JSP000125.erdos117H.{u}, ?_,
    JSP000125.erdos_117_sharp_asymptotic.{u},
    JSP000125.erdos_117_root_limit.{u}⟩
  intro n
  have hleast := JSP000125.erdos117H_isLeast.{u} n
  have hset_eq :
      {k : ℕ | ∀ (G : Type u) [Group G],
        (∀ S : Set G, (n : ℕ∞) < S.encard → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x * y = y * x) →
        ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧
          (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
          (⋃ H ∈ C, (H : Set G)) = Set.univ} =
      {k : ℕ | ∀ (G : Type u) [Group G],
        JSP000125.Erdos117Property G n → JSP000125.CanBeCoveredByAbelianSubgroups G k} := by
    ext k
    change (∀ (G : Type u) [Group G],
        JSP000125.Erdos117Property G n →
        ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧
          (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
          (⋃ H ∈ C, (H : Set G)) = Set.univ) ↔
      (∀ (G : Type u) [Group G],
        JSP000125.Erdos117Property G n → JSP000125.CanBeCoveredByAbelianSubgroups G k)
    simp only [← cover_iff_biUnion_univ]
  rwa [hset_eq]

/-- **Pure-Mathlib Pairwise-Noncommuting Subset Formulation (`JSP-000125` Catalog Statement)**:
*"If the size of a pairwise noncommuting subset of a group is bounded, how many abelian subgroups
are needed to cover the group?"* -/
theorem ambient_erdos_117_pairwise_noncommuting_catalog.{u} :
    ∃ h : ℕ → ℕ,
      (∀ n : ℕ, IsLeast
        {k : ℕ | ∀ (G : Type u) [Group G],
          (∀ S : Set G, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x) → S.encard ≤ (n : ℕ∞)) →
          ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧
            (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
            (⋃ H ∈ C, (H : Set G)) = Set.univ}
        (h n)) ∧
      (∀ n : ℕ, 3 ≤ n → 2 ^ ((n - 1) / 2) + 1 ≤ h n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        |Real.logb 2 (h n : ℝ) - (n : ℝ) / 2| ≤
          C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3) ∧
      Filter.Tendsto (fun n : ℕ => (h n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (Real.sqrt 2)) := by
  refine ⟨JSP000125.erdos117H.{u}, ?_,
    JSP000125.erdos117H_lower_bound.{u},
    JSP000125.erdos_117_sharp_asymptotic.{u},
    JSP000125.erdos_117_root_limit.{u}⟩
  intro n
  have hleast := JSP000125.erdos117H_isLeast.{u} n
  have hset_eq :
      {k : ℕ | ∀ (G : Type u) [Group G],
        (∀ S : Set G, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x) → S.encard ≤ (n : ℕ∞)) →
        ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧
          (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
          (⋃ H ∈ C, (H : Set G)) = Set.univ} =
      {k : ℕ | ∀ (G : Type u) [Group G],
        JSP000125.Erdos117Property G n → JSP000125.CanBeCoveredByAbelianSubgroups G k} := by
    ext k
    change (∀ (G : Type u) [Group G],
        (∀ S : Set G, JSP000125.IsPairwiseNoncommuting S → S.encard ≤ (n : ℕ∞)) →
        ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧
          (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
          (⋃ H ∈ C, (H : Set G)) = Set.univ) ↔
      (∀ (G : Type u) [Group G],
        JSP000125.Erdos117Property G n → JSP000125.CanBeCoveredByAbelianSubgroups G k)
    simp only [← cover_iff_biUnion_univ,
      JSP000125.erdos117Property_iff_pairwiseNoncommuting_encard]
  rwa [hset_eq]

/-- **Completely Unfolded `Finset` Formulation** (zero `Set.encard`, zero `Set.ncard`, zero `sInf`). -/
theorem ambient_erdos_117_finset_unfolded.{u} :
    ∃ h : ℕ → ℕ,
      (∀ (n : ℕ) (G : Type u) [Group G],
        (∀ F : Finset G, (∀ x ∈ F, ∀ y ∈ F, x ≠ y → x * y ≠ y * x) → F.card ≤ n) →
        ∃ C : Finset (Subgroup G), C.card ≤ h n ∧
          (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
          ∀ g : G, ∃ H ∈ C, g ∈ H) ∧
      (∀ (n k : ℕ),
        (∀ (G : Type u) [Group G],
          (∀ F : Finset G, (∀ x ∈ F, ∀ y ∈ F, x ≠ y → x * y ≠ y * x) → F.card ≤ n) →
          ∃ C : Finset (Subgroup G), C.card ≤ k ∧
            (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
            ∀ g : G, ∃ H ∈ C, g ∈ H) →
        h n ≤ k) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        |Real.logb 2 (h n : ℝ) - (n : ℝ) / 2| ≤
          C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3) ∧
      Filter.Tendsto (fun n : ℕ => (h n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (Real.sqrt 2)) := by
  refine ⟨JSP000125.erdos117H.{u}, ?_, ?_,
    JSP000125.erdos_117_sharp_asymptotic.{u},
    JSP000125.erdos_117_root_limit.{u}⟩
  · intro n G _ hF
    have hErdos : JSP000125.Erdos117Property G n :=
      (JSP000125.erdos117Property_iff_hasNoncommutingBound n).mpr hF
    have hcov := (JSP000125.erdos117H_isLeast.{u} n).1 G hErdos
    rcases (JSP000125.canBeCoveredByAbelianSubgroups_iff_finset (JSP000125.erdos117H.{u} n)).mp hcov
      with ⟨C, hcard, hab, hg⟩
    exact ⟨C, hcard, fun H hH x hx y hy => hab H hH hx hy, hg⟩
  · intro n k hk
    refine (JSP000125.erdos117H_isLeast.{u} n).2 (fun G _ hErdos => ?_)
    have hF := (JSP000125.erdos117Property_iff_hasNoncommutingBound n).mp hErdos
    rcases hk G hF with ⟨C, hcard, hab, hg⟩
    exact (JSP000125.canBeCoveredByAbelianSubgroups_iff_finset k).mpr
      ⟨C, hcard, fun H hH x hx y hy => hab H hH x hx y hy, hg⟩

/-- **Non-vacuity & Exact Small-Value Witness**:
for `n = 1` and `n = 2`, one abelian subgroup suffices (every group with pairwise noncommuting
subsets of size `≤ 2` is abelian), whereas for every `n ≥ 3` there exists a finite group whose
pairwise noncommuting subsets all have size `≤ n` that cannot be covered by `2 ^ ((n - 1) / 2)`
abelian subgroups. -/
theorem ambient_erdos_117_nonvacuity_and_small_values :
    (∀ (G : Type) [Group G],
      (∀ F : Finset G, (∀ x ∈ F, ∀ y ∈ F, x ≠ y → x * y ≠ y * x) → F.card ≤ 2) →
      ∀ x y : G, x * y = y * x) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        (∀ F : Finset G, (∀ x ∈ F, ∀ y ∈ F, x ≠ y → x * y ≠ y * x) → F.card ≤ n) ∧
        ¬ ∃ C : Finset (Subgroup G), C.card ≤ 2 ^ ((n - 1) / 2) ∧
            (∀ H ∈ C, ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
            ∀ g : G, ∃ H ∈ C, g ∈ H) := by
  refine ⟨fun G _ hF => JSP000125.isAbelian_of_hasNoncommutingBound_le_two le_rfl hF, ?_⟩
  intro n hn
  obtain ⟨E, instGE, instFE, hbound, hnocov⟩ :=
    JSP000125.extraspecial_lower_bound ((n - 1) / 2) (by omega)
  let _ : Group E := instGE
  let _ : Fintype E := instFE
  refine ⟨E, instGE, instFE, fun F hF => (hbound F hF).trans (by omega), ?_⟩
  rintro ⟨C, hcard, hab, hg⟩
  exact hnocov ((JSP000125.canBeCoveredByAbelianSubgroups_iff_finset _).mpr
    ⟨C, hcard, fun H hH x hx y hy => hab H hH x hx y hy, hg⟩)

/-- info: 'JSP000125Audit.ambient_erdos_117_literal_problem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_117_literal_problem

/--
info: 'JSP000125Audit.ambient_erdos_117_pairwise_noncommuting_catalog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambient_erdos_117_pairwise_noncommuting_catalog

/-- info: 'JSP000125Audit.ambient_erdos_117_finset_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_117_finset_unfolded

/--
info: 'JSP000125Audit.ambient_erdos_117_nonvacuity_and_small_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ambient_erdos_117_nonvacuity_and_small_values

end JSP000125Audit
