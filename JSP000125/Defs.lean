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
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Lattice.Nat

/-!
# JSP-000125 (Erdős Problem #117): Core Definitions

Let `h(n)` be minimal such that every group `G` with the property that any subset of `> n`
elements contains some `x ≠ y` satisfying `x * y = y * x` (equivalently, every pairwise
noncommuting subset of `G` has size at most `n`) can be covered by at most `h(n)` abelian
subgroups.

This module states the problem definitions without finiteness assumptions on `G` or on subsets
`S ⊆ G`, and proves the equivalence between the subset-commuting formulation, the
`Set.encard` pairwise-noncommuting formulation, and the `Finset` clique-bound formulation,
as well as between indexed, `Set`-based, and `Finset`-based abelian subgroup covers.
-/

namespace JSP000125

/-- A subset `S` of a type with multiplication is pairwise noncommuting if distinct elements of
`S` never commute. -/
def IsPairwiseNoncommuting {G : Type*} [Mul G] (S : Set G) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → x * y ≠ y * x

/-- Literal formulation of Erdős Problem #117 (`[Er90]`, `[Er97f]`): every subset of `G` of
cardinality strictly greater than `n` contains distinct commuting elements `x ≠ y`. -/
def Erdos117Property (G : Type*) [Mul G] (n : ℕ) : Prop :=
  ∀ S : Set G, (n : ℕ∞) < S.encard → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x * y = y * x

/-- Finite-subset clique-bound formulation: every finite pairwise noncommuting subset of `G`
has cardinality at most `n`. -/
def HasNoncommutingBound (G : Type*) [Mul G] (n : ℕ) : Prop :=
  ∀ F : Finset G, (∀ x ∈ F, ∀ y ∈ F, x ≠ y → x * y ≠ y * x) → F.card ≤ n

theorem erdos117Property_iff_pairwiseNoncommuting_encard {G : Type*} [Mul G] (n : ℕ) :
    Erdos117Property G n ↔ ∀ S : Set G, IsPairwiseNoncommuting S → S.encard ≤ (n : ℕ∞) := by
  constructor
  · intro h S hS
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx, y, hy, hne, hcomm⟩ := h S hlt
    exact hS hx hy hne hcomm
  · intro h S hlt
    by_contra hno
    have hS : IsPairwiseNoncommuting S := fun x hx y hy hne hxy =>
      hno ⟨x, hx, y, hy, hne, hxy⟩
    exact not_le_of_gt hlt (h S hS)

theorem erdos117Property_iff_hasNoncommutingBound {G : Type*} [Mul G] (n : ℕ) :
    Erdos117Property G n ↔ HasNoncommutingBound G n := by
  rw [erdos117Property_iff_pairwiseNoncommuting_encard]
  constructor
  · intro h F hF
    have hS : IsPairwiseNoncommuting (F : Set G) := fun x hx y hy hne =>
      hF x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
    have henc : ((F : Set G).encard) ≤ (n : ℕ∞) := h (F : Set G) hS
    rw [Set.encard_coe_eq_coe_finsetCard] at henc
    exact Nat.cast_le.mp henc
  · intro h S hS
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨F, hFS, hcard⟩ := Set.exists_subset_encard_eq
      (show ((n + 1 : ℕ) : ℕ∞) ≤ S.encard from Order.add_one_le_of_lt hgt)
    have hFfin : F.Finite := by
      rw [← Set.encard_lt_top_iff, hcard]
      exact WithTop.coe_lt_top (n + 1)
    let F₀ : Finset G := hFfin.toFinset
    have hF₀card : F₀.card = n + 1 := by
      have hc : ((F₀.card : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by
        calc
          ((F₀.card : ℕ) : ℕ∞) = (F₀ : Set G).encard :=
            (Set.encard_coe_eq_coe_finsetCard F₀).symm
          _ = F.encard := by simp [F₀]
          _ = ((n + 1 : ℕ) : ℕ∞) := hcard
      exact Nat.cast_injective hc
    have hF₀nc : ∀ x ∈ F₀, ∀ y ∈ F₀, x ≠ y → x * y ≠ y * x := by
      intro x hx y hy hne
      exact hS (hFS ((hFfin.mem_toFinset).mp hx)) (hFS ((hFfin.mem_toFinset).mp hy)) hne
    have hle : F₀.card ≤ n := h F₀ hF₀nc
    omega

/-- A subgroup `H ≤ G` is abelian if all elements of `H` commute in `G`. -/
def IsAbelianSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ ⦃x⦄, x ∈ H → ∀ ⦃y⦄, y ∈ H → x * y = y * x

/-- A set `C` of subgroups of `G` is an abelian subgroup cover of `G` if every `H ∈ C` is abelian
and the union of `C` is all of `G`. -/
def IsAbelianCover {G : Type*} [Group G] (C : Set (Subgroup G)) : Prop :=
  (∀ H ∈ C, IsAbelianSubgroup H) ∧ ∀ g : G, ∃ H ∈ C, g ∈ H

/-- `G` can be covered by at most `k` abelian subgroups. -/
def CanBeCoveredByAbelianSubgroups (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ (m : ℕ) (H : Fin m → Subgroup G),
    m ≤ k ∧ (∀ i, IsAbelianSubgroup (H i)) ∧ ∀ g : G, ∃ i, g ∈ H i

theorem canBeCoveredByAbelianSubgroups_mono {G : Type*} [Group G] {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : CanBeCoveredByAbelianSubgroups G k₁) :
    CanBeCoveredByAbelianSubgroups G k₂ := by
  rcases h with ⟨m, H, hm, hab, hcov⟩
  exact ⟨m, H, hm.trans hle, hab, hcov⟩

theorem canBeCoveredByAbelianSubgroups_iff_finset {G : Type*} [Group G] (k : ℕ) :
    CanBeCoveredByAbelianSubgroups G k ↔
      ∃ C : Finset (Subgroup G), C.card ≤ k ∧
        (∀ H ∈ C, IsAbelianSubgroup H) ∧ ∀ g : G, ∃ H ∈ C, g ∈ H := by
  classical
  constructor
  · rintro ⟨m, H, hm, hab, hcov⟩
    refine ⟨Finset.univ.image H, ?_, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simpa using hm)
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨i, -, rfl⟩
      exact hab i
    · intro g
      rcases hcov g with ⟨i, hi⟩
      exact ⟨H i, Finset.mem_image_of_mem H (Finset.mem_univ i), hi⟩
  · rintro ⟨C, hcard, hab, hcov⟩
    let e := C.equivFin.symm
    refine ⟨C.card, fun i => (e i).1, hcard, ?_, ?_⟩
    · intro i
      exact hab (e i).1 (e i).2
    · intro g
      rcases hcov g with ⟨A, hA, hg⟩
      exact ⟨C.equivFin ⟨A, hA⟩, by simpa [e] using hg⟩

theorem canBeCoveredByAbelianSubgroups_iff_set {G : Type*} [Group G] (k : ℕ) :
    CanBeCoveredByAbelianSubgroups G k ↔
      ∃ C : Set (Subgroup G), C.Finite ∧ C.ncard ≤ k ∧ IsAbelianCover C := by
  classical
  rw [canBeCoveredByAbelianSubgroups_iff_finset]
  constructor
  · rintro ⟨C, hcard, hab, hcov⟩
    refine ⟨(C : Set (Subgroup G)), C.finite_toSet, ?_, ?_, ?_⟩
    · simpa [Set.ncard_coe_finset] using hcard
    · intro H hH
      exact hab H (Finset.mem_coe.mp hH)
    · intro g
      rcases hcov g with ⟨H, hH, hg⟩
      exact ⟨H, Finset.mem_coe.mpr hH, hg⟩
  · rintro ⟨C, hfin, hncard, hab, hcov⟩
    refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
    · have hc : hfin.toFinset.card = C.ncard := by
        simpa using (Set.ncard_eq_toFinset_card C hfin).symm
      exact hc.le.trans hncard
    · intro H hH
      exact hab H ((hfin.mem_toFinset).mp hH)
    · intro g
      rcases hcov g with ⟨H, hH, hg⟩
      exact ⟨H, (hfin.mem_toFinset).mpr hH, hg⟩

/-- The extremal function `h(n)` of Erdős Problem #117 (parameterized by universe `u`, and
subsequently proved independent of `u` via finite-quotient reduction): the minimum number of
abelian subgroups sufficient to cover every group `G : Type u` whose pairwise noncommuting
subsets have cardinality at most `n`. -/
noncomputable def erdos117H.{u} (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ (G : Type u) [Group G],
    Erdos117Property G n → CanBeCoveredByAbelianSubgroups G k}

end JSP000125
