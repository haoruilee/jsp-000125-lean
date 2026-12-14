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
import JSP000125.Defs
import OAI.GroupTheory.PolycyclicRecognition.Algebra.FiniteKernelSolvable
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms.Finite

/-!
# JSP-000125 (Erdős Problem #117): BFC Centralizer Bounds and Nilpotent Reduction

This module establishes:
1. `centralizer_index_le_four_sq` (Pyber 1987, Lemma 3.1): in a finite group with noncommuting
   clique bound `n ≥ 1`, every conjugacy class has size at most `4 * n ^ 2`.
2. `pGroup_commutator_card_le` (Vaughan-Lee 1974 / Skutin 2018): in a finite `p`-group of breadth
   at most `b`, the commutator subgroup has order at most `p ^ (b * (b + 1) / 2)`.
3. `cover_of_normal_subgroup`: elementary coset domination lifting an abelian cover of a normal
   subgroup `F ⊴ G` of size `k` to an abelian cover of `G` of size `F.index * n * k`.
4. `exists_nilpotent_normal_index_bound`: CFSG-free chief-series and Lovász-lemma reduction
   producing a normal nilpotent subgroup `F ⊴ G` of index at most `2 ^ (C * (Nat.log 2 n + 2) ^ 5)`.
-/

namespace JSP000125

open scoped commutatorElement

section CliqueAndCover

private theorem exists_maximal_noncommuting_subset {G : Type*} [Group G]
    {n : ℕ} (hG : HasNoncommutingBound G n) (X : Finset G) :
    ∃ S : Finset G, S ⊆ X ∧ S.card ≤ n ∧ ∀ x ∈ X, ∃ s ∈ S, x * s = s * x := by
  classical
  let P : Finset G → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a * b ≠ b * a
  let candidates : Finset (Finset G) := X.powerset.filter P
  have hempty : (∅ : Finset G) ∈ candidates := by
    simp [candidates, P]
  obtain ⟨S, hSmem, hSmax⟩ := candidates.exists_max_image Finset.card ⟨∅, hempty⟩
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hSmem).1
  have hSP : P S := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hSX, hG S hSP, ?_⟩
  intro x hxX
  by_cases hxS : x ∈ S
  · exact ⟨x, hxS, rfl⟩
  · by_contra hno
    push Not at hno
    have hinsX : insert x S ⊆ X := Finset.insert_subset_iff.mpr ⟨hxX, hSX⟩
    have hinsP : P (insert x S) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haS
      · rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact (hab rfl).elim
        · exact hno b hbS
      · rcases Finset.mem_insert.mp hb with rfl | hbS
        · intro heq
          exact hno a haS heq.symm
        · exact hSP a haS b hbS hab
    have hins_mem : insert x S ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hinsX, hinsP⟩
    have hle : (insert x S).card ≤ S.card := hSmax (insert x S) hins_mem
    rw [Finset.card_insert_of_notMem hxS] at hle
    omega

private theorem index_le_of_le_finite {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (h : A ≤ B) : B.index ≤ A.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero A.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le h)

private theorem eq_of_le_of_index_eq {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hle : A ≤ B) (hidx : A.index = B.index) : A = B := by
  have hmul : A.relIndex B * B.index = 1 * B.index := by
    rw [one_mul, Subgroup.relIndex_mul_index hle, hidx]
  have hB0 : 0 < B.index := Nat.pos_of_ne_zero B.index_ne_zero_of_finite
  exact le_antisymm hle (Subgroup.relIndex_eq_one.mp (Nat.mul_right_cancel hB0 hmul))

private theorem isAbelianSubgroup_closure {G : Type*} [Group G] (S : Set G)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    IsAbelianSubgroup (Subgroup.closure S) := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer S :=
    (Subgroup.centralizer S).closure_le.mpr fun a ha b hb => hS b hb a ha
  have h2 : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure S : Set G) :=
    (Subgroup.centralizer (Subgroup.closure S : Set G)).closure_le.mpr
      fun a ha b hb => (h1 hb a ha).symm
  intro u hu v hv
  exact h2 hv u hu

/-- Pyber (1987) Lemma 3.1: every element in a finite group with noncommuting clique bound `n ≥ 1`
has centralizer index (conjugacy class size) at most `4 * n ^ 2`. -/
theorem centralizer_index_le_four_sq {G : Type} [Group G] [Fintype G] {n : ℕ}
    (hn : 1 ≤ n) (hG : HasNoncommutingBound G n) (g : G) :
    (Subgroup.centralizer ({g} : Set G)).index ≤ 4 * n ^ 2 := by
  classical
  have _ := hn
  let idx : G → ℕ := fun x => (Subgroup.centralizer ({x} : Set G)).index
  let Y : Finset G := Finset.univ.filter (fun x => idx x ≤ 2 * n)
  have hYbig : Fintype.card G < 2 * Y.card := by
    by_contra hle
    rw [not_lt] at hle
    let Z : Finset G := Finset.univ \ Y
    have hYZ : Y.card + Z.card = Fintype.card G := by
      have hsub : Y ⊆ Finset.univ := Finset.subset_univ Y
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ] at this
      dsimp only [Z]
      omega
    have hGpos : 0 < Fintype.card G := Fintype.card_pos
    have hZbig : Fintype.card G ≤ 2 * Z.card := by omega
    have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨S, hSZ, hScard, hSdom⟩ := exists_maximal_noncommuting_subset hG Z
    have hSne : S.Nonempty := by
      rcases hZne with ⟨z₀, hz₀⟩
      rcases hSdom z₀ hz₀ with ⟨s, hs, -⟩
      exact ⟨s, hs⟩
    let Cfin : G → Finset G := fun s => Finset.univ.filter (fun z : G => z * s = s * z)
    have hCcard : ∀ s : G, (Cfin s).card = Nat.card (Subgroup.centralizer ({s} : Set G)) := by
      intro s
      rw [Nat.card_eq_fintype_card]
      change (Cfin s).card = Fintype.card {z : G // z ∈ Subgroup.centralizer ({s} : Set G)}
      rw [Fintype.card_subtype]
      congr 1
      ext z
      simp [Cfin, Subgroup.mem_centralizer_iff, eq_comm]
    have hZsub : Z ⊆ S.biUnion Cfin := by
      intro z hz
      rcases hSdom z hz with ⟨s, hs, hzs⟩
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzs⟩⟩
    have hZle : Z.card ≤ ∑ s ∈ S, (Cfin s).card :=
      (Finset.card_le_card hZsub).trans Finset.card_biUnion_le
    have hterm : ∀ s ∈ S, 2 * n * (Cfin s).card < Fintype.card G := by
      intro s hs
      have hsZ : s ∈ Z := hSZ hs
      have hsnotY : s ∉ Y := (Finset.mem_sdiff.mp hsZ).2
      have hidx_gt : 2 * n < idx s := by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hsnotY
        exact hsnotY
      have hcpos : 0 < Nat.card (Subgroup.centralizer ({s} : Set G)) := Nat.card_pos
      have hmul : idx s * Nat.card (Subgroup.centralizer ({s} : Set G)) = Fintype.card G := by
        simpa [idx, Nat.card_eq_fintype_card] using
          (Subgroup.centralizer ({s} : Set G)).index_mul_card
      rw [hCcard s, ← hmul]
      exact Nat.mul_lt_mul_of_pos_right hidx_gt hcpos
    have hsum_lt : ∑ s ∈ S, (2 * n * (Cfin s).card) < ∑ _s ∈ S, Fintype.card G :=
      Finset.sum_lt_sum_of_nonempty hSne hterm
    have hlhs : 2 * n * Z.card ≤ ∑ s ∈ S, (2 * n * (Cfin s).card) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left (2 * n) hZle
    have hrhs : (∑ _s ∈ S, Fintype.card G) ≤ n * Fintype.card G := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right (Fintype.card G) hScard
    have hlt_final : 2 * n * Z.card < n * Fintype.card G :=
      lt_of_le_of_lt hlhs (lt_of_lt_of_le hsum_lt hrhs)
    have hge_final : n * Fintype.card G ≤ 2 * n * Z.card := by
      calc
        n * Fintype.card G ≤ n * (2 * Z.card) := Nat.mul_le_mul_left n hZbig
        _ = 2 * n * Z.card := by ring
    omega
  let f : G → G := fun y => g * y⁻¹
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact inv_injective (mul_left_cancel hab)
  let Y' : Finset G := Y.image f
  have hY'card : Y'.card = Y.card := Finset.card_image_of_injective Y hf_inj
  have hnot_disj : ¬ Disjoint Y Y' := by
    intro hdisj
    have hunion : (Y ∪ Y').card = Y.card + Y'.card := Finset.card_union_of_disjoint hdisj
    have hle_univ : (Y ∪ Y').card ≤ Fintype.card G := by
      simpa using Finset.card_le_univ (Y ∪ Y')
    omega
  obtain ⟨y₁, hy₁Y, hy₁Y'⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨y₂, hy₂Y, hy₂eq⟩ := Finset.mem_image.mp hy₁Y'
  have hgy : g = y₁ * y₂ := by
    have : g * y₂⁻¹ = y₁ := hy₂eq
    rw [← this, inv_mul_cancel_right]
  have hy₁_le : idx y₁ ≤ 2 * n := (Finset.mem_filter.mp hy₁Y).2
  have hy₂_le : idx y₂ ≤ 2 * n := (Finset.mem_filter.mp hy₂Y).2
  have hcent_le :
      Subgroup.centralizer ({y₁} : Set G) ⊓ Subgroup.centralizer ({y₂} : Set G) ≤
        Subgroup.centralizer ({g} : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    rcases Set.mem_singleton_iff.mp hm with rfl
    have hx₁ : y₁ * x = x * y₁ :=
      (Subgroup.mem_centralizer_iff.mp hx.1) y₁ (Set.mem_singleton y₁)
    have hx₂ : y₂ * x = x * y₂ :=
      (Subgroup.mem_centralizer_iff.mp hx.2) y₂ (Set.mem_singleton y₂)
    rw [hgy, mul_assoc, hx₂, ← mul_assoc, hx₁, mul_assoc]
  calc
    (Subgroup.centralizer ({g} : Set G)).index
        ≤ (Subgroup.centralizer ({y₁} : Set G) ⊓ Subgroup.centralizer ({y₂} : Set G)).index :=
      index_le_of_le_finite hcent_le
    _ ≤ idx y₁ * idx y₂ := Subgroup.index_inf_le
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hy₁_le hy₂_le
    _ = 4 * n ^ 2 := by ring

/-- Elementary coset domination: for any normal subgroup `F ⊴ G` of a finite group `G` with
`HasNoncommutingBound G n` (`1 ≤ n`), if `F` is covered by at most `k` abelian subgroups,
then `G` is covered by at most `F.index * n * k` abelian subgroups. -/
theorem cover_of_normal_subgroup {G : Type} [Group G] [Fintype G]
    (F : Subgroup G) [F.Normal] {n k : ℕ}
    (hn : 1 ≤ n) (hG : HasNoncommutingBound G n)
    (hF : CanBeCoveredByAbelianSubgroups F k) :
    CanBeCoveredByAbelianSubgroups G (F.index * n * k) := by
  classical
  have _ := hn
  rcases hF with ⟨m, A, hm, hAab, hAcov⟩
  let π : G →* G ⧸ F := QuotientGroup.mk' F
  let X : G ⧸ F → Finset G := fun q => Finset.univ.filter (fun g => π g = q)
  have hD_ex : ∀ q : G ⧸ F,
      ∃ D : Finset G, D ⊆ X q ∧ D.card ≤ n ∧ ∀ y ∈ X q, ∃ x ∈ D, y * x = x * y :=
    fun q => exists_maximal_noncommuting_subset hG (X q)
  choose D hDX hDcard hDdom using hD_ex
  let M : G → Fin m → Subgroup G := fun x i =>
    (A i).map F.subtype ⊓ Subgroup.centralizer ({x} : Set G)
  let B : G → Fin m → Subgroup G := fun x i =>
    Subgroup.closure (({x} : Set G) ∪ (M x i : Set G))
  have hBab : ∀ (x : G) (i : Fin m), IsAbelianSubgroup (B x i) := by
    intro x i
    apply isAbelianSubgroup_closure
    intro a ha b hb
    rcases ha with ha | ha
    · rcases Set.mem_singleton_iff.mp ha with rfl
      rcases hb with hb | hb
      · rcases Set.mem_singleton_iff.mp hb with rfl
        rfl
      · exact (Subgroup.mem_centralizer_iff.mp hb.2) a (Set.mem_singleton a)
    · rcases hb with hb | hb
      · rcases Set.mem_singleton_iff.mp hb with rfl
        exact ((Subgroup.mem_centralizer_iff.mp ha.2) b (Set.mem_singleton b)).symm
      · rcases ha.1 with ⟨u, hu, rfl⟩
        rcases hb.1 with ⟨v, hv, rfl⟩
        exact congrArg Subtype.val (hAab i hu hv)
  let Quniv : Finset (G ⧸ F) := Finset.univ
  let Iuniv : Finset (Fin m) := Finset.univ
  let C : Finset (Subgroup G) :=
    Quniv.biUnion (fun q => (D q).biUnion (fun x => Iuniv.image (fun i => B x i)))
  rw [canBeCoveredByAbelianSubgroups_iff_finset]
  refine ⟨C, ?_, ?_, ?_⟩
  · have hQcard : Quniv.card = F.index := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Finset.card_univ
    calc
      C.card ≤ ∑ q ∈ Quniv, ((D q).biUnion (fun x => Iuniv.image (fun i => B x i))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Quniv, ∑ x ∈ D q, (Iuniv.image (fun i => B x i)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ q ∈ Quniv, ∑ _x ∈ D q, m := by
        refine Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => ?_))
        exact Finset.card_image_le.trans (by simp [Iuniv])
      _ = ∑ q ∈ Quniv, (D q).card * m := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _q ∈ Quniv, n * m :=
        Finset.sum_le_sum (fun q _ => Nat.mul_le_mul_right m (hDcard q))
      _ = Quniv.card * (n * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ = F.index * n * m := by rw [hQcard, mul_assoc]
      _ ≤ F.index * n * k := Nat.mul_le_mul_left (F.index * n) hm
  · intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨q, -, hH₁⟩
    rcases Finset.mem_biUnion.mp hH₁ with ⟨x, -, hH₂⟩
    rcases Finset.mem_image.mp hH₂ with ⟨i, -, rfl⟩
    exact hBab x i
  · intro y
    let q : G ⧸ F := π y
    have hyX : y ∈ X q := Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩
    obtain ⟨x, hxD, hyx⟩ := hDdom q y hyX
    have hxX : x ∈ X q := hDX q hxD
    have hπx : π x = q := (Finset.mem_filter.mp hxX).2
    have hxyF : x⁻¹ * y ∈ F := by
      rw [← QuotientGroup.ker_mk' F, MonoidHom.mem_ker]
      change π (x⁻¹ * y) = 1
      rw [map_mul, map_inv, hπx]
      exact inv_mul_cancel q
    obtain ⟨i, hiA⟩ := hAcov ⟨x⁻¹ * y, hxyF⟩
    have hxyM : x⁻¹ * y ∈ M x i := by
      refine ⟨⟨⟨x⁻¹ * y, hxyF⟩, hiA, rfl⟩, ?_⟩
      change x⁻¹ * y ∈ Subgroup.centralizer ({x} : Set G)
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      calc
        x * (x⁻¹ * y) = y := mul_inv_cancel_left x y
        _ = x⁻¹ * (x * y) := (inv_mul_cancel_left x y).symm
        _ = x⁻¹ * (y * x) := by rw [hyx]
        _ = (x⁻¹ * y) * x := (mul_assoc x⁻¹ y x).symm
    have hxB : x ∈ B x i := Subgroup.subset_closure (Or.inl (Set.mem_singleton x))
    have hxyB : x⁻¹ * y ∈ B x i := Subgroup.subset_closure (Or.inr hxyM)
    have hyB : y ∈ B x i := by
      have := (B x i).mul_mem hxB hxyB
      rwa [mul_inv_cancel_left] at this
    refine ⟨B x i, ?_, hyB⟩
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
      Finset.mem_biUnion.mpr ⟨x, hxD,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩

end CliqueAndCover

section PGroupCommutator

private theorem relIndex_le_index_finite {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) : H.relIndex K ≤ H.index := by
  have hne : H.relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact H.index_ne_zero_of_finite
  simpa only [Subgroup.relIndex_top_right] using
    Subgroup.relIndex_le_of_le_right (le_top : K ≤ ⊤) hne

private theorem tri_succ (d : ℕ) : (d + 1) * d / 2 + (d + 1) = (d + 2) * (d + 1) / 2 := by
  have hev : 2 ∣ (d + 1) * d := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k + 1) * k, by ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  obtain ⟨m, hm⟩ := hev
  have h1 : (d + 1) * d / 2 = m := by omega
  have h2 : (d + 2) * (d + 1) = 2 * (m + (d + 1)) := by
    calc
      (d + 2) * (d + 1) = (d + 1) * d + 2 * (d + 1) := by ring
      _ = 2 * m + 2 * (d + 1) := by rw [hm]
      _ = 2 * (m + (d + 1)) := by ring
  rw [h1, h2]
  omega

private noncomputable def breadth (G : Type*) [Group G] (p : ℕ) (x : G) : ℕ :=
  Nat.log p (Subgroup.centralizer ({x} : Set G)).index

private theorem centralizer_index_eq_pow_breadth {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P) (x : P) :
    (Subgroup.centralizer ({x} : Set P)).index = p ^ breadth P p x := by
  obtain ⟨m, hm⟩ := hP.index (Subgroup.centralizer ({x} : Set P))
  rw [breadth, hm, Nat.log_pow hp.out.one_lt]

private theorem breadth_le_iff {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P) (x : P) (k : ℕ) :
    breadth P p x ≤ k ↔ (Subgroup.centralizer ({x} : Set P)).index ≤ p ^ k := by
  rw [centralizer_index_eq_pow_breadth hP x, Nat.pow_le_pow_iff_right hp.out.one_lt]

private theorem breadth_eq_zero_iff_mem_center {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P) (x : P) :
    breadth P p x = 0 ↔ x ∈ Subgroup.center P := by
  have hpow := centralizer_index_eq_pow_breadth hP x
  constructor
  · intro h0
    rw [h0, pow_zero, Subgroup.index_eq_one] at hpow
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({x} : Set P) := by
      rw [hpow]
      exact Subgroup.mem_top g
    exact ((Subgroup.mem_centralizer_iff.mp hg) x (Set.mem_singleton x)).symm
  · intro hx
    have htop : Subgroup.centralizer ({x} : Set P) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro g
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact (Subgroup.mem_center_iff.mp hx g).symm
    have h1 : p ^ breadth P p x = p ^ 0 := by
      rw [← hpow, htop, Subgroup.index_top, pow_zero]
    exact Nat.pow_right_injective hp.out.two_le h1

private theorem two_subgroup_union_ne_univ {G : Type*} [Group G]
    {A B : Subgroup G} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ((A : Set G) ∪ (B : Set G)) ≠ Set.univ := by
  intro huniv
  have hmem : ∀ x : G, x ∈ A ∨ x ∈ B := by
    intro x
    have hx : x ∈ ((A : Set G) ∪ (B : Set G)) := by
      rw [huniv]
      exact Set.mem_univ x
    exact hx
  have hnotA : ∃ a : G, a ∉ A := by
    by_contra h
    push Not at h
    exact hA ((Subgroup.eq_top_iff' A).mpr h)
  have hnotB : ∃ b : G, b ∉ B := by
    by_contra h
    push Not at h
    exact hB ((Subgroup.eq_top_iff' B).mpr h)
  obtain ⟨b, hbA⟩ := hnotA
  obtain ⟨a, haB⟩ := hnotB
  have hbB : b ∈ B := (hmem b).resolve_left hbA
  have haA : a ∈ A := (hmem a).resolve_right haB
  rcases hmem (a * b) with habA | habB
  · have : b ∈ A := by
      have := A.mul_mem (A.inv_mem haA) habA
      rwa [inv_mul_cancel_left] at this
    exact hbA this
  · have : a ∈ B := by
      have := B.mul_mem habB (B.inv_mem hbB)
      rwa [mul_inv_cancel_right] at this
    exact haB this

private theorem closure_compl_eq_top {G : Type*} [Group G]
    {H : Subgroup G} (hH : H ≠ ⊤) :
    Subgroup.closure ((Set.univ : Set G) \ (H : Set G)) = ⊤ := by
  by_contra hne
  let L := Subgroup.closure ((Set.univ : Set G) \ (H : Set G))
  have huniv : ((H : Set G) ∪ (L : Set G)) = Set.univ := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
    by_cases hx : x ∈ H
    · exact Or.inl hx
    · exact Or.inr (Subgroup.subset_closure ⟨Set.mem_univ x, hx⟩)
  exact two_subgroup_union_ne_univ hH hne huniv

private theorem three_subgroup_union_ne_univ {C : Type*} [Group C] [Fintype C]
    {p : ℕ} [hp : Fact p.Prime] (hC : IsPGroup p C)
    (A B Y : Subgroup C) (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hY : 4 ≤ Y.index) :
    ((A : Set C) ∪ (B : Set C) ∪ (Y : Set C)) ≠ Set.univ := by
  classical
  intro hcov
  let fA : Finset C := Finset.univ.filter (· ∈ A)
  let fB : Finset C := Finset.univ.filter (· ∈ B)
  let fY : Finset C := Finset.univ.filter (· ∈ Y)
  have hcard_sub : ∀ H : Subgroup C, (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
    intro H
    rw [Nat.card_eq_fintype_card]
    change (Finset.univ.filter (· ∈ H)).card = Fintype.card {x : C // x ∈ H}
    rw [Fintype.card_subtype]
  have huniv_fin : fA ∪ fB ∪ fY = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      fA, fB, fY]
    have hx : x ∈ ((A : Set C) ∪ (B : Set C) ∪ (Y : Set C)) := by
      rw [hcov]
      exact Set.mem_univ x
    exact hx
  have hunion_all : (fA ∪ fB ∪ fY).card = Fintype.card C := by
    rw [huniv_fin, Finset.card_univ]
  have hone_AB : 1 ≤ (fA ∩ fB).card :=
    Finset.card_pos.mpr ⟨1, by simp [fA, fB, A.one_mem, B.one_mem]⟩
  have hone_Y : 1 ≤ ((fA ∪ fB) ∩ fY).card :=
    Finset.card_pos.mpr ⟨1, by simp [fA, fY, A.one_mem, Y.one_mem]⟩
  have hadd_Y := Finset.card_union_add_card_inter (fA ∪ fB) fY
  have hadd_AB := Finset.card_union_add_card_inter fA fB
  have hYc : 4 * fY.card ≤ Fintype.card C := by
    have hmul : Y.index * fY.card = Fintype.card C := by
      rw [hcard_sub Y, ← Nat.card_eq_fintype_card]
      exact Y.index_mul_card
    calc
      4 * fY.card ≤ Y.index * fY.card := Nat.mul_le_mul_right fY.card hY
      _ = Fintype.card C := hmul
  obtain ⟨rA, hrA⟩ := hC.index A
  obtain ⟨rB, hrB⟩ := hC.index B
  have hrA_pos : 1 ≤ rA := by
    by_contra h0
    have : rA = 0 := by omega
    rw [this, pow_zero, Subgroup.index_eq_one] at hrA
    exact hA hrA
  have hrB_pos : 1 ≤ rB := by
    by_contra h0
    have : rB = 0 := by omega
    rw [this, pow_zero, Subgroup.index_eq_one] at hrB
    exact hB hrB
  by_cases hp3 : 3 ≤ p
  · have hA3 : 3 ≤ A.index := by
      rw [hrA]
      exact hp3.trans (Nat.le_self_pow (by omega) p)
    have hB3 : 3 ≤ B.index := by
      rw [hrB]
      exact hp3.trans (Nat.le_self_pow (by omega) p)
    have hAc3 : 3 * fA.card ≤ Fintype.card C := by
      have hmul : A.index * fA.card = Fintype.card C := by
        rw [hcard_sub A, ← Nat.card_eq_fintype_card]
        exact A.index_mul_card
      calc
        3 * fA.card ≤ A.index * fA.card := Nat.mul_le_mul_right fA.card hA3
        _ = Fintype.card C := hmul
    have hBc3 : 3 * fB.card ≤ Fintype.card C := by
      have hmul : B.index * fB.card = Fintype.card C := by
        rw [hcard_sub B, ← Nat.card_eq_fintype_card]
        exact B.index_mul_card
      calc
        3 * fB.card ≤ B.index * fB.card := Nat.mul_le_mul_right fB.card hB3
        _ = Fintype.card C := hmul
    linarith
  · have hp2 : p = 2 := by
      have := hp.out.two_le
      omega
    subst hp2
    have hA2 : 2 * fA.card ≤ Fintype.card C := by
      have hmul : A.index * fA.card = Fintype.card C := by
        rw [hcard_sub A, ← Nat.card_eq_fintype_card]
        exact A.index_mul_card
      have hidx : 2 ≤ A.index := by
        rw [hrA]
        exact Nat.le_self_pow (by omega) 2
      calc
        2 * fA.card ≤ A.index * fA.card := Nat.mul_le_mul_right fA.card hidx
        _ = Fintype.card C := hmul
    have hB2 : 2 * fB.card ≤ Fintype.card C := by
      have hmul : B.index * fB.card = Fintype.card C := by
        rw [hcard_sub B, ← Nat.card_eq_fintype_card]
        exact B.index_mul_card
      have hidx : 2 ≤ B.index := by
        rw [hrB]
        exact Nat.le_self_pow (by omega) 2
      calc
        2 * fB.card ≤ B.index * fB.card := Nat.mul_le_mul_right fB.card hidx
        _ = Fintype.card C := hmul
    by_cases hrA2 : 2 ≤ rA
    · have hA4 : 4 * fA.card ≤ Fintype.card C := by
        have hmul : A.index * fA.card = Fintype.card C := by
          rw [hcard_sub A, ← Nat.card_eq_fintype_card]
          exact A.index_mul_card
        have hidx : 4 ≤ A.index := by
          rw [hrA]
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ rA := Nat.pow_le_pow_right (by norm_num) hrA2
        calc
          4 * fA.card ≤ A.index * fA.card := Nat.mul_le_mul_right fA.card hidx
          _ = Fintype.card C := hmul
      linarith
    · by_cases hrB2 : 2 ≤ rB
      · have hB4 : 4 * fB.card ≤ Fintype.card C := by
          have hmul : B.index * fB.card = Fintype.card C := by
            rw [hcard_sub B, ← Nat.card_eq_fintype_card]
            exact B.index_mul_card
          have hidx : 4 ≤ B.index := by
            rw [hrB]
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ rB := Nat.pow_le_pow_right (by norm_num) hrB2
          calc
            4 * fB.card ≤ B.index * fB.card := Nat.mul_le_mul_right fB.card hidx
            _ = Fintype.card C := hmul
        linarith
      · have hAeq2 : A.index = 2 := by
          have : rA = 1 := by omega
          rw [hrA, this, pow_one]
        have hBeq2 : B.index = 2 := by
          have : rB = 1 := by omega
          rw [hrB, this, pow_one]
        have hinf4 : (A ⊓ B).index ≤ 4 := by
          calc
            (A ⊓ B).index ≤ A.index * B.index := Subgroup.index_inf_le
            _ = 4 := by rw [hAeq2, hBeq2]
        have hinter_eq : (fA ∩ fB).card = Nat.card (A ⊓ B : Subgroup C) := by
          have h1 : fA ∩ fB = Finset.univ.filter (· ∈ (A ⊓ B : Subgroup C)) := by
            ext x
            simp [fA, fB]
          rw [h1, hcard_sub (A ⊓ B)]
        have hC_le_4inter : Fintype.card C ≤ 4 * (fA ∩ fB).card := by
          have hmul : (A ⊓ B).index * (fA ∩ fB).card = Fintype.card C := by
            rw [hinter_eq, ← Nat.card_eq_fintype_card]
            exact (A ⊓ B).index_mul_card
          rw [← hmul]
          exact Nat.mul_le_mul_right _ hinf4
        linarith

private theorem commutator_card_le_mul_quotient {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] :
    Nat.card (commutator G) ≤ Nat.card K * Nat.card (commutator (G ⧸ K)) := by
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  let f : commutator G →* G ⧸ K := π.comp (commutator G).subtype
  have hrange : f.range = commutator (G ⧸ K) := by
    have h1 : f.range = (commutator G).map π := by
      ext q
      simp [f]
    rw [h1, map_commutator_eq, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K),
      commutator_def]
  have hker_le : Nat.card f.ker ≤ Nat.card K := by
    let ι : f.ker → K := fun x =>
      ⟨((x : commutator G) : G), (QuotientGroup.eq_one_iff _).mp x.2⟩
    have hι : Function.Injective ι := by
      intro a b hab
      have hval : ((a : commutator G) : G) = ((b : commutator G) : G) :=
        congrArg (fun k : K => (k : G)) hab
      exact Subtype.ext (Subtype.ext hval)
    exact Nat.card_le_card_of_injective ι hι
  have hmul : f.ker.index * Nat.card f.ker = Nat.card (commutator G) :=
    f.ker.index_mul_card
  rw [Subgroup.index_ker, hrange] at hmul
  calc
    Nat.card (commutator G) = Nat.card f.ker * Nat.card (commutator (G ⧸ K)) := by
      rw [mul_comm, hmul]
    _ ≤ Nat.card K * Nat.card (commutator (G ⧸ K)) :=
      Nat.mul_le_mul_right _ hker_le

private theorem index_p_normal {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    (C : Subgroup P) (hC : C.index = p) : C.Normal := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hnc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent
  have hne : C ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hC
    exact hp.out.ne_one hC.symm
  have hlt : C < Subgroup.normalizer (C : Set P) := hnc C (lt_top_iff_ne_top.mpr hne)
  have hmul : C.relIndex (Subgroup.normalizer (C : Set P)) *
      (Subgroup.normalizer (C : Set P)).index = p := by
    rw [Subgroup.relIndex_mul_index hlt.le, hC]
  have hrel_ne_one : C.relIndex (Subgroup.normalizer (C : Set P)) ≠ 1 := by
    intro h1
    rw [Subgroup.relIndex_eq_one] at h1
    exact hlt.not_ge h1
  have hdvd : (Subgroup.normalizer (C : Set P)).index ∣ p :=
    ⟨C.relIndex (Subgroup.normalizer (C : Set P)), by rw [mul_comm, hmul]⟩
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · rw [Subgroup.index_eq_one] at h1
    exact Subgroup.normalizer_eq_top_iff.mp h1
  · rw [hp_eq] at hmul
    have : C.relIndex (Subgroup.normalizer (C : Set P)) = 1 := by
      have hp0 : 0 < p := hp.out.pos
      nlinarith
    exact (hrel_ne_one this).elim

/-- Skutin Lemma 2.1: if `C ≤ P` has index `p` in a finite `p`-group `P` and `g ∉ C`,
then `|P'| ≤ |C'| * [P : C_P(g)]`. -/
private theorem skutin_lemma_2_1 {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    (C : Subgroup P) (hCidx : C.index = p) (g : P) (hgC : g ∉ C) :
    Nat.card (commutator P) ≤
      Nat.card (commutator C) * (Subgroup.centralizer ({g} : Set P)).index := by
  have : C.Normal := index_p_normal hP C hCidx
  let K : Subgroup P := ⁅C, C⁆
  have hKcard : Nat.card K = Nat.card (commutator C) := by
    have heq : (commutator C).map C.subtype = K := Subgroup.map_subtype_commutator C
    rw [← heq]
    exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ C.subtype_injective).toEquiv.symm
  have hKC : K ≤ C := Subgroup.commutator_le_self C
  let Q := P ⧸ K
  let π : P →* Q := QuotientGroup.mk' K
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
  suffices hQ : Nat.card (commutator Q) ≤ (Subgroup.centralizer ({g} : Set P)).index by
    calc
      Nat.card (commutator P) ≤ Nat.card K * Nat.card (commutator Q) :=
        commutator_card_le_mul_quotient K
      _ = Nat.card (commutator C) * Nat.card (commutator Q) := by rw [hKcard]
      _ ≤ Nat.card (commutator C) * (Subgroup.centralizer ({g} : Set P)).index :=
        Nat.mul_le_mul_left _ hQ
  let Cbar : Subgroup Q := C.map π
  have : Cbar.Normal := Subgroup.Normal.map ‹C.Normal› π hπsurj
  have hCbar_comm : ∀ a ∈ Cbar, ∀ b ∈ Cbar, a * b = b * a := by
    have hcomm_bot : ⁅Cbar, Cbar⁆ = ⊥ := by
      rw [← Subgroup.map_commutator C C π]
      change K.map π = ⊥
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    intro a ha b hb
    have h1 : ⁅a, b⁆ ∈ (⊥ : Subgroup Q) := by
      rw [← hcomm_bot]
      exact Subgroup.commutator_mem_commutator ha hb
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
  have hCbar_idx : Cbar.index = p := by
    have hker : π.ker ≤ C := by
      rw [QuotientGroup.ker_mk']
      exact hKC
    rw [C.index_map_eq hπsurj hker, hCidx]
  let gbar : Q := π g
  have hgbar_not : gbar ∉ Cbar := by
    rintro ⟨c, hcC, hceq⟩
    have hmem : c⁻¹ * g ∈ K := by
      rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker]
      change π (c⁻¹ * g) = 1
      rw [map_mul, map_inv, hceq, inv_mul_cancel]
    have : g ∈ C := by
      have := C.mul_mem hcC (hKC hmem)
      rwa [mul_inv_cancel_left] at this
    exact hgC this
  have hsup_top : Cbar ⊔ Subgroup.zpowers gbar = ⊤ := by
    let S := Cbar ⊔ Subgroup.zpowers gbar
    have hCS : Cbar ≤ S := le_sup_left
    have hmul : Cbar.relIndex S * S.index = p := by
      rw [Subgroup.relIndex_mul_index hCS, hCbar_idx]
    have hrel_ne_one : Cbar.relIndex S ≠ 1 := by
      intro h1
      rw [Subgroup.relIndex_eq_one] at h1
      have hgle : Subgroup.zpowers gbar ≤ S := le_sup_right
      exact hgbar_not (h1 (hgle (Subgroup.mem_zpowers gbar)))
    have hdvd : S.index ∣ p := ⟨Cbar.relIndex S, by rw [mul_comm, hmul]⟩
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact Subgroup.index_eq_one.mp h1
    · rw [hp_eq] at hmul
      have : Cbar.relIndex S = 1 := by
        have hp0 : 0 < p := hp.out.pos
        nlinarith
      exact (hrel_ne_one this).elim
  have hcomm_mem : ∀ c ∈ Cbar, ⁅gbar, c⁆ ∈ Cbar := fun c hc =>
    Subgroup.commutator_le_right (⊤ : Subgroup Q) Cbar
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top gbar) hc)
  let φ : Cbar →* Cbar :=
    { toFun := fun u => ⟨⁅gbar, (u : Q)⁆, hcomm_mem u.1 u.2⟩
      map_one' := Subtype.ext (commutatorElement_one_right gbar)
      map_mul' := fun u v => by
        apply Subtype.ext
        change ⁅gbar, (u : Q) * (v : Q)⁆ = ⁅gbar, (u : Q)⁆ * ⁅gbar, (v : Q)⁆
        rw [commutatorElement_mul_right_eq_mul_conj]
        have huv : (u : Q) * ⁅gbar, (v : Q)⁆ = ⁅gbar, (v : Q)⁆ * (u : Q) :=
          hCbar_comm u.1 u.2 _ (hcomm_mem v.1 v.2)
        rw [mul_assoc ⁅gbar, (u : Q)⁆, huv, ← mul_assoc, mul_inv_cancel_right] }
  let Xbar : Subgroup Q := φ.range.map Cbar.subtype
  have hXbar_le : Xbar ≤ Cbar := Subgroup.map_subtype_le φ.range
  have hXbar_card : Nat.card Xbar ≤ (Subgroup.centralizer ({g} : Set P)).index := by
    have h1 : Nat.card Xbar = Nat.card φ.range :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ Cbar.subtype_injective).toEquiv.symm
    have h2 : Nat.card φ.range = φ.ker.index := (Subgroup.index_ker φ).symm
    have hker_eq : φ.ker = (Subgroup.centralizer ({gbar} : Set Q)).comap Cbar.subtype := by
      ext u
      simp only [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype,
        Subgroup.mem_centralizer_iff]
      constructor
      · intro hu m hm
        rw [Set.mem_singleton_iff.mp hm]
        have h0 : ⁅gbar, (u : Q)⁆ = 1 := congrArg Subtype.val hu
        exact commutatorElement_eq_one_iff_mul_comm.mp h0
      · intro hu
        apply Subtype.ext
        change ⁅gbar, (u : Q)⁆ = 1
        exact commutatorElement_eq_one_iff_mul_comm.mpr (hu gbar (Set.mem_singleton gbar))
    have h3 : φ.ker.index ≤ (Subgroup.centralizer ({gbar} : Set Q)).index := by
      rw [hker_eq, Subgroup.index_comap]
      exact relIndex_le_index_finite _ _
    have h4 : (Subgroup.centralizer ({gbar} : Set Q)).index ≤
        (Subgroup.centralizer ({g} : Set P)).index := by
      rw [← Subgroup.index_comap_of_surjective (Subgroup.centralizer ({gbar} : Set Q)) hπsurj]
      apply index_le_of_le_finite
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      have hxg : g * x = x * g :=
        (Subgroup.mem_centralizer_iff.mp hx) g (Set.mem_singleton g)
      calc
        gbar * π x = π (g * x) := (map_mul π g x).symm
        _ = π (x * g) := by rw [hxg]
        _ = π x * gbar := map_mul π x g
    omega
  have hXbar_norm : Xbar.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff, ← hsup_top, sup_le_iff]
    constructor
    · intro c hc
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        have hcx : c * x = x * c := hCbar_comm c hc x (hXbar_le hx)
        rwa [hcx, mul_inv_cancel_right]
      · intro hx
        have hcx : c⁻¹ * (c * x * c⁻¹) = (c * x * c⁻¹) * c⁻¹ :=
          hCbar_comm c⁻¹ (Cbar.inv_mem hc) _ (hXbar_le hx)
        have hsimp : c⁻¹ * (c * x * c⁻¹) * c = x := by group
        have hmem : c⁻¹ * (c * x * c⁻¹) * c ∈ Xbar := by
          rwa [hcx, inv_mul_cancel_right]
        rwa [hsimp] at hmem
    · rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
      have hconj : ∀ (u : Q), (u = gbar ∨ u = gbar⁻¹) → ∀ x ∈ Xbar, u * x * u⁻¹ ∈ Xbar := by
        rintro u (rfl | rfl) x ⟨_, ⟨c, rfl⟩, rfl⟩
        · refine ⟨φ ⟨gbar * (c : Q) * gbar⁻¹, ‹Cbar.Normal›.conj_mem c.1 c.2 gbar⟩,
            ⟨_, rfl⟩, ?_⟩
          simp [φ, conjugate_commutatorElement]
        · refine ⟨φ ⟨gbar⁻¹ * (c : Q) * (gbar⁻¹)⁻¹, ‹Cbar.Normal›.conj_mem c.1 c.2 gbar⁻¹⟩,
            ⟨_, rfl⟩, ?_⟩
          simp only [φ, Subgroup.coe_subtype, MonoidHom.coe_mk, OneHom.coe_mk,
            conjugate_commutatorElement, inv_mul_cancel, one_mul]
          group
      intro x
      constructor
      · exact hconj gbar (Or.inl rfl) x
      · intro hx
        have := hconj gbar⁻¹ (Or.inr rfl) (gbar * x * gbar⁻¹) hx
        have hsimp : gbar⁻¹ * (gbar * x * gbar⁻¹) * (gbar⁻¹)⁻¹ = x := by group
        rwa [hsimp] at this
  have : Xbar.Normal := hXbar_norm
  have hcomm_le : commutator Q ≤ Xbar := by
    rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    let q : Q →* Q ⧸ Xbar := QuotientGroup.mk' Xbar
    have hqsurj : Function.Surjective q := QuotientGroup.mk'_surjective Xbar
    have hgbar_cent : q gbar ∈ Subgroup.center (Q ⧸ Xbar) := by
      have htop_cent : Subgroup.centralizer ({q gbar} : Set (Q ⧸ Xbar)) = ⊤ := by
        rw [← top_le_iff, ← MonoidHom.range_eq_top.mpr hqsurj, ← Subgroup.map_top,
          ← hsup_top, Subgroup.map_sup, sup_le_iff]
        constructor
        · rintro _ ⟨c, hc, rfl⟩
          rw [Subgroup.mem_centralizer_iff]
          intro m hm
          rw [Set.mem_singleton_iff.mp hm]
          apply commutatorElement_eq_one_iff_mul_comm.mp
          rw [← map_commutatorElement]
          apply (QuotientGroup.eq_one_iff _).mpr
          exact ⟨φ ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, rfl⟩
        · rintro _ ⟨z, hz, rfl⟩
          rcases Subgroup.mem_zpowers_iff.mp hz with ⟨m, rfl⟩
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy, map_zpow]
          exact (Commute.refl (q gbar)).zpow_right m
      rw [Subgroup.mem_center_iff]
      intro y
      have hy : y ∈ Subgroup.centralizer ({q gbar} : Set (Q ⧸ Xbar)) := by
        rw [htop_cent]
        exact Subgroup.mem_top y
      exact ((Subgroup.mem_centralizer_iff.mp hy) (q gbar) (Set.mem_singleton _)).symm
    have hcenter_top : Subgroup.center (Q ⧸ Xbar) = ⊤ := by
      rw [← top_le_iff, ← MonoidHom.range_eq_top.mpr hqsurj, ← Subgroup.map_top,
        ← hsup_top, Subgroup.map_sup, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨c, hc, rfl⟩
        have htop_c : Subgroup.centralizer ({q c} : Set (Q ⧸ Xbar)) = ⊤ := by
          rw [← top_le_iff, ← MonoidHom.range_eq_top.mpr hqsurj, ← Subgroup.map_top,
            ← hsup_top, Subgroup.map_sup, sup_le_iff]
          constructor
          · rintro _ ⟨c', hc', rfl⟩
            rw [Subgroup.mem_centralizer_iff]
            intro m hm
            rw [Set.mem_singleton_iff.mp hm, ← map_mul, ← map_mul, hCbar_comm c hc c' hc']
          · rintro _ ⟨z, hz, rfl⟩
            rcases Subgroup.mem_zpowers_iff.mp hz with ⟨m, rfl⟩
            rw [Subgroup.mem_centralizer_iff]
            intro y hy
            rw [Set.mem_singleton_iff.mp hy, map_zpow]
            have hc1 : Commute (q c) (q gbar) := Subgroup.mem_center_iff.mp hgbar_cent (q c)
            exact hc1.zpow_right m
        rw [Subgroup.mem_center_iff]
        intro y
        have hy : y ∈ Subgroup.centralizer ({q c} : Set (Q ⧸ Xbar)) := by
          rw [htop_c]
          exact Subgroup.mem_top y
        exact ((Subgroup.mem_centralizer_iff.mp hy) (q c) (Set.mem_singleton _)).symm
      · rintro _ ⟨z, hz, rfl⟩
        rcases Subgroup.mem_zpowers_iff.mp hz with ⟨m, rfl⟩
        rw [map_zpow]
        exact (Subgroup.center (Q ⧸ Xbar)).zpow_mem hgbar_cent m
    exact (commutator_eq_bot_iff (Q ⧸ Xbar)).mp
      ((commutator_eq_bot_iff_center_eq_top (Q ⧸ Xbar)).mpr hcenter_top)
  exact (Nat.card_mono (Set.finite_univ.subset (fun _ _ => trivial)) hcomm_le).trans hXbar_card

private theorem isMulCommutative_of_center_index_lt_four {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G)
    (hZ : (Subgroup.center G).index < 4) : IsMulCommutative G := by
  obtain ⟨r, hr⟩ := hG.index (Subgroup.center G)
  have hr1 : r ≤ 1 := by
    by_contra h2
    have hge2 : 2 ≤ r := by omega
    have h4 : 4 ≤ p ^ r := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hge2
    omega
  have hdvd : Nat.card (G ⧸ Subgroup.center G) ∣ p := by
    rw [← Subgroup.index_eq_card, hr]
    rcases ( by omega : r = 0 ∨ r = 1 ) with rfl | rfl
    · simp
    · simp
  have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_card_dvd_prime hdvd
  exact isMulCommutative_of_isCyclic_quotient_center_self G

/-- Skutin Lemma 2.2: if `[G : Z(G)] ≤ p ^ 2` in a finite `p`-group `G`, then `|G'| ≤ p`. -/
private theorem pGroup_commutator_le_of_center_index_le_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G)
    (hZ : (Subgroup.center G).index ≤ p ^ 2) :
    Nat.card (commutator G) ≤ p := by
  obtain ⟨m, hm⟩ := hG.index (Subgroup.center G)
  have hm_le : m ≤ 2 := by
    rw [hm] at hZ
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hZ
  by_cases hcyc : IsCyclic (G ⧸ Subgroup.center G)
  · have : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
    rw [@commutator_eq_bot G _ this, Subgroup.card_bot]
    exact hp.out.pos
  · have hm2 : m = 2 := by
      by_contra hne2
      have hm1 : m ≤ 1 := by omega
      have hdvd : Nat.card (G ⧸ Subgroup.center G) ∣ p := by
        rw [← Subgroup.index_eq_card, hm]
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
      exact hcyc (isCyclic_of_card_dvd_prime hdvd)
    rw [hm2] at hm
    have hZne_top : Subgroup.center G ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.index_top] at hm
      have : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
      omega
    have hex_notZ : ∃ x : G, x ∉ Subgroup.center G := by
      by_contra hall
      push Not at hall
      exact hZne_top ((Subgroup.eq_top_iff' _).mpr hall)
    obtain ⟨x, hxZ⟩ := hex_notZ
    let πZ : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
    have hπZsurj : Function.Surjective πZ := QuotientGroup.mk'_surjective _
    let q : G ⧸ Subgroup.center G := πZ x
    have hq_ne_one : q ≠ 1 := by
      intro h1
      exact hxZ ((QuotientGroup.eq_one_iff _).mp h1)
    have hQcard : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
      rw [← Subgroup.index_eq_card, hm]
    have hord_dvd : orderOf q ∣ p ^ 2 := by
      rw [← hQcard]
      exact orderOf_dvd_natCard q
    obtain ⟨t, ht_le, hord_eq⟩ := (Nat.dvd_prime_pow hp.out).mp hord_dvd
    have ht_ne0 : t ≠ 0 := by
      intro h0
      rw [h0, pow_zero, orderOf_eq_one_iff] at hord_eq
      exact hq_ne_one hord_eq
    have ht_ne2 : t ≠ 2 := by
      intro h2
      rw [h2, ← hQcard] at hord_eq
      exact hcyc (isCyclic_of_orderOf_eq_card q hord_eq)
    have hord_p : orderOf q = p := by
      have ht1 : t = 1 := by omega
      rw [hord_eq, ht1, pow_one]
    let Q₁ : Subgroup (G ⧸ Subgroup.center G) := Subgroup.zpowers q
    let C : Subgroup G := Q₁.comap πZ
    have hCidx : C.index = p := by
      rw [Subgroup.index_comap_of_surjective Q₁ hπZsurj]
      have hmul : Q₁.index * Nat.card Q₁ = p ^ 2 := by
        rw [Q₁.index_mul_card, hQcard]
      have hQ₁card : Nat.card Q₁ = p := by
        rw [Nat.card_zpowers, hord_p]
      rw [hQ₁card, sq] at hmul
      have hp0 : 0 < p := hp.out.pos
      nlinarith
    have hCcomm : IsMulCommutative C := by
      let f : C →* Q₁ := (πZ.comp C.subtype).codRestrict Q₁ (fun u => u.2)
      have : IsCyclic Q₁ := ⟨⟨⟨q, Subgroup.mem_zpowers q⟩, fun y => by
        rcases Subgroup.mem_zpowers_iff.mp y.2 with ⟨k, hk⟩
        exact ⟨k, Subtype.ext (by simpa using hk)⟩⟩⟩
      refine f.isMulCommutative_of_isCyclic_of_ker_le_center ?_
      intro u hu
      have huZ : (u : G) ∈ Subgroup.center G := by
        apply (QuotientGroup.eq_one_iff _).mp
        exact congrArg Subtype.val hu
      rw [Subgroup.mem_center_iff]
      intro v
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp huZ (v : G)
    have hCcomm_card : Nat.card (commutator C) = 1 := by
      rw [@commutator_eq_bot C _ hCcomm, Subgroup.card_bot]
    have hCne_top : C ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.index_top] at hCidx
      exact hp.out.ne_one hCidx.symm
    have hex_notC : ∃ g : G, g ∉ C := by
      by_contra hall
      push Not at hall
      exact hCne_top ((Subgroup.eq_top_iff' _).mpr hall)
    obtain ⟨g, hgC⟩ := hex_notC
    have hgZ : g ∉ Subgroup.center G := by
      intro hg_in
      apply hgC
      change πZ g ∈ Q₁
      have : πZ g = 1 := (QuotientGroup.eq_one_iff _).mpr hg_in
      rw [this]
      exact Q₁.one_mem
    have hZ_le_Cg : Subgroup.center G ≤ Subgroup.centralizer ({g} : Set G) :=
      Subgroup.center_le_centralizer _
    have hrel_ne1 : (Subgroup.center G).relIndex (Subgroup.centralizer ({g} : Set G)) ≠ 1 := by
      intro h1
      rw [Subgroup.relIndex_eq_one] at h1
      have hgg : g ∈ Subgroup.centralizer ({g} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro m hm
        rw [Set.mem_singleton_iff.mp hm]
      exact hgZ (h1 hgg)
    have hCg_idx_le : (Subgroup.centralizer ({g} : Set G)).index ≤ p := by
      have hmul : (Subgroup.center G).relIndex (Subgroup.centralizer ({g} : Set G)) *
          (Subgroup.centralizer ({g} : Set G)).index = p ^ 2 := by
        rw [Subgroup.relIndex_mul_index hZ_le_Cg, hm]
      obtain ⟨r, hr⟩ := hG.index (Subgroup.centralizer ({g} : Set G))
      have hr_le : r ≤ 2 := by
        have hdvd : p ^ r ∣ p ^ 2 :=
          ⟨_, by rw [← hr, mul_comm, hmul]⟩
        exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
      have hr_ne2 : r ≠ 2 := by
        intro hr2
        rw [hr, hr2] at hmul
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.out.pos 2
        have : (Subgroup.center G).relIndex (Subgroup.centralizer ({g} : Set G)) = 1 := by
          nlinarith
        exact hrel_ne1 this
      have hr1 : r ≤ 1 := by omega
      rw [hr]
      calc
        p ^ r ≤ p ^ 1 := Nat.pow_le_pow_right hp.out.pos hr1
        _ = p := pow_one p
    calc
      Nat.card (commutator G)
          ≤ Nat.card (commutator C) * (Subgroup.centralizer ({g} : Set G)).index :=
        skutin_lemma_2_1 hG C hCidx g hgC
      _ = (Subgroup.centralizer ({g} : Set G)).index := by rw [hCcomm_card, one_mul]
      _ ≤ p := hCg_idx_le

private theorem coatom_index_eq_p {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    {M : Subgroup P} (hM : IsCoatom M) : M.index = p := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  let π : P →* P ⧸ M := QuotientGroup.mk' M
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hQM : IsPGroup p (P ⧸ M) := hP.to_quotient M
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hQM
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    rw [this, pow_zero, ← Subgroup.index_eq_card, Subgroup.index_eq_one] at hr
    exact hM.1 hr
  have hdvd : p ∣ Nat.card (P ⧸ M) := by
    rw [hr]
    exact dvd_pow_self p (by omega)
  obtain ⟨q, hqord⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p hdvd
  let Z : Subgroup (P ⧸ M) := Subgroup.zpowers q
  have hM_lt : M < Z.comap π := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      change π x ∈ Z
      have : π x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      rw [this]
      exact Z.one_mem
    · intro heq
      obtain ⟨x, rfl⟩ := hπsurj q
      have hx : x ∈ Z.comap π := Subgroup.mem_zpowers (π x)
      rw [← heq] at hx
      have h1 : π x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      rw [h1, orderOf_one] at hqord
      exact hp.out.ne_one hqord.symm
  have hcomap_top : Z.comap π = ⊤ := hM.2 (Z.comap π) hM_lt
  have hZ_top : Z = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hπsurj y
    have hx : x ∈ Z.comap π := by
      rw [hcomap_top]
      exact Subgroup.mem_top x
    exact hx
  rw [Subgroup.index_eq_card, ← Subgroup.card_top (G := P ⧸ M), ← hZ_top,
    Nat.card_zpowers, hqord]

private theorem exists_index_p_ge {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    {H : Subgroup P} (hH : H ≠ ⊤) :
    ∃ M : Subgroup P, H ≤ M ∧ M.index = p := by
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  exact ⟨M, hHM, coatom_index_eq_p hP hM⟩

private theorem exists_two_distinct_index_p {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    (hnotab : ¬ IsMulCommutative P) :
    ∃ M₁ M₂ : Subgroup P, M₁.index = p ∧ M₂.index = p ∧ M₁ ≠ M₂ := by
  have hnotcyc : ¬ IsCyclic P := by
    intro hcyc
    apply hnotab
    obtain ⟨x, hx⟩ := hcyc.exists_generator
    refine ⟨⟨fun a b => ?_⟩⟩
    rcases hx a with ⟨m, rfl⟩
    rcases hx b with ⟨n, rfl⟩
    exact ((Commute.refl x).zpow_left m).zpow_right n
  have hex : ∃ M₁ M₂ : Subgroup P, IsCoatom M₁ ∧ IsCoatom M₂ ∧ M₁ ≠ M₂ := by
    by_contra hall
    push Not at hall
    exact hnotcyc (isCyclic_of_isCoatom_subsingleton fun M₁ M₂ h₁ h₂ => hall M₁ M₂ h₁ h₂)
  obtain ⟨M₁, M₂, h₁, h₂, hne⟩ := hex
  exact ⟨M₁, M₂, coatom_index_eq_p hP h₁, coatom_index_eq_p hP h₂, hne⟩

private theorem exists_third_index_p {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    (H₁ H₂ : Subgroup P) (h₁ : H₁.index = p) (h₂ : H₂.index = p) (hne : H₁ ≠ H₂) :
    ∃ C : Subgroup P, C.index = p ∧ C ⊓ H₁ = H₁ ⊓ H₂ ∧ C ⊓ H₂ = H₁ ⊓ H₂ := by
  have : H₁.Normal := index_p_normal hP H₁ h₁
  have : H₂.Normal := index_p_normal hP H₂ h₂
  have hcard₁ : Nat.card (P ⧸ H₁) = p := by rw [← Subgroup.index_eq_card, h₁]
  have hcard₂ : Nat.card (P ⧸ H₂) = p := by rw [← Subgroup.index_eq_card, h₂]
  have hcyc₁ : IsCyclic (P ⧸ H₁) := isCyclic_of_prime_card hcard₁
  have hcyc₂ : IsCyclic (P ⧸ H₂) := isCyclic_of_prime_card hcard₂
  let e₁ : P ⧸ H₁ ≃* Multiplicative (ZMod p) :=
    (hcard₁ ▸ (zmodCyclicMulEquiv hcyc₁).symm)
  let e₂ : P ⧸ H₂ ≃* Multiplicative (ZMod p) :=
    (hcard₂ ▸ (zmodCyclicMulEquiv hcyc₂).symm)
  let φ₁ : P →* Multiplicative (ZMod p) := e₁.toMonoidHom.comp (QuotientGroup.mk' H₁)
  let φ₂ : P →* Multiplicative (ZMod p) := e₂.toMonoidHom.comp (QuotientGroup.mk' H₂)
  have hker₁ : φ₁.ker = H₁ := by
    ext x
    simp only [φ₁, MonoidHom.mem_ker, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulEquiv.map_eq_one_iff]
    exact QuotientGroup.eq_one_iff x
  have hker₂ : φ₂.ker = H₂ := by
    ext x
    simp only [φ₂, MonoidHom.mem_ker, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulEquiv.map_eq_one_iff]
    exact QuotientGroup.eq_one_iff x
  let ψ : P →* Multiplicative (ZMod p) :=
    { toFun := fun x => φ₁ x * φ₂ x
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul]
        exact (mul_mul_mul_comm (φ₁ x) (φ₂ x) (φ₁ y) (φ₂ y)).symm }
  let C : Subgroup P := ψ.ker
  have hnot_le : ¬ H₁ ≤ H₂ := fun hle =>
    hne (eq_of_le_of_index_eq hle (h₁.trans h₂.symm))
  have hex_u : ∃ u : P, u ∈ H₁ ∧ u ∉ H₂ := by
    by_contra hall
    push Not at hall
    exact hnot_le hall
  obtain ⟨u, hu₁, hu₂⟩ := hex_u
  have hφ₁u : φ₁ u = 1 := by rwa [← MonoidHom.mem_ker, hker₁]
  have hφ₂u : φ₂ u ≠ 1 := by rwa [ne_eq, ← MonoidHom.mem_ker, hker₂]
  have hZcard : Nat.card (Multiplicative (ZMod p)) = p := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hrange_ne_bot : ψ.range ≠ ⊥ := by
    intro hbot
    have hmem : ψ u ∈ (⊥ : Subgroup (Multiplicative (ZMod p))) := by
      rw [← hbot]
      exact ⟨u, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    change φ₁ u * φ₂ u = 1 at hmem
    rw [hφ₁u, one_mul] at hmem
    exact hφ₂u hmem
  have hrange_card : Nat.card ψ.range = p := by
    have hdvd : Nat.card ψ.range ∣ Nat.card (Multiplicative (ZMod p)) :=
      Subgroup.card_subgroup_dvd_card ψ.range
    rw [hZcard] at hdvd
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso
      exact hrange_ne_bot (Subgroup.card_eq_one.mp h1)
    · exact hp_eq
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [Subgroup.index_ker, hrange_card]
  · ext x
    simp only [C, Subgroup.mem_inf, MonoidHom.mem_ker, ψ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← hker₁, ← hker₂, MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · rintro ⟨hmul, h1⟩
      rw [h1, one_mul] at hmul
      exact ⟨h1, hmul⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2, one_mul], h1⟩
  · ext x
    simp only [C, Subgroup.mem_inf, MonoidHom.mem_ker, ψ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← hker₁, ← hker₂, MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · rintro ⟨hmul, h2⟩
      rw [h2, mul_one] at hmul
      exact ⟨hmul, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2, one_mul], h2⟩

private theorem breadth_subgroup_le {P : Type*} [Group P] [Finite P]
    (p : ℕ) (C : Subgroup P) (c : C) :
    breadth C p c ≤ breadth P p (c : P) := by
  apply Nat.log_mono_right
  have heq : Subgroup.centralizer ({c} : Set C) =
      (Subgroup.centralizer ({(c : P)} : Set P)).comap C.subtype := by
    ext x
    simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_comap, Subgroup.coe_subtype]
    constructor
    · intro h m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact congrArg Subtype.val (h c (Set.mem_singleton c))
    · intro h m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact Subtype.ext (h (c : P) (Set.mem_singleton (c : P)))
  rw [heq, Subgroup.index_comap]
  change (Subgroup.centralizer ({(c : P)} : Set P)).relIndex C.subtype.range ≤ _
  exact relIndex_le_index_finite _ _

private theorem breadth_subgroup_lt_of_not_central_mod_commutator
    {P : Type*} [Group P] [Fintype P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    (C : Subgroup P) [C.Normal] (c : C)
    (hc : QuotientGroup.mk' ⁅C, C⁆ (c : P) ∉ Subgroup.center (P ⧸ ⁅C, C⁆)) :
    breadth C p c < breadth P p (c : P) := by
  classical
  have hle := breadth_subgroup_le p C c
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hc
  let H : Subgroup P := Subgroup.centralizer ({(c : P)} : Set P)
  have hCH_eq : Subgroup.centralizer ({c} : Set C) = H.subgroupOf C := by
    ext x
    simp only [H, Subgroup.mem_centralizer_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact congrArg Subtype.val (h c (Set.mem_singleton c))
    · intro h m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact Subtype.ext (h (c : P) (Set.mem_singleton (c : P)))
  have hidx_eq : (H.subgroupOf C).index = H.index := by
    rw [← hCH_eq, centralizer_index_eq_pow_breadth (hP.to_subgroup C) c,
      centralizer_index_eq_pow_breadth hP (c : P), heq]
  let e : C ⧸ H.subgroupOf C → P ⧸ H :=
    Quotient.map' C.subtype fun a b hab => by
      rw [QuotientGroup.leftRel_eq] at hab ⊢
      exact hab
  have he_inj : Function.Injective e :=
    Quotient.ind₂' fun a b hab => by
      simp only [e, Quotient.map'_mk'', QuotientGroup.eq] at hab ⊢
      exact hab
  have hcard_q : Fintype.card (C ⧸ H.subgroupOf C) = Fintype.card (P ⧸ H) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, ← Subgroup.index_eq_card, hidx_eq]
  have he_surj : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, hcard_q⟩).2
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ⁅C, C⁆ q
  obtain ⟨qC, hqC⟩ := he_surj (QuotientGroup.mk g)
  obtain ⟨c', rfl⟩ := Quotient.exists_rep qC
  have hmk : (QuotientGroup.mk (c' : P) : P ⧸ H) = QuotientGroup.mk g := hqC
  have hzH : (c' : P)⁻¹ * g ∈ H := QuotientGroup.eq.mp hmk
  let z : P := (c' : P)⁻¹ * g
  have hgz : g = (c' : P) * z := by simp [z]
  have hcz : ⁅(c : P), z⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      ((Subgroup.mem_centralizer_iff.mp hzH) (c : P) (Set.mem_singleton (c : P)))
  have hcommK : ⁅(c : P), g⁆ ∈ (⁅C, C⁆ : Subgroup P) := by
    rw [hgz, commutatorElement_mul_right_eq_mul_conj, hcz, mul_one, mul_inv_cancel_right]
    exact Subgroup.commutator_mem_commutator c.2 c'.2
  have hcomm1 : ⁅QuotientGroup.mk' ⁅C, C⁆ (c : P), QuotientGroup.mk' ⁅C, C⁆ g⁆ = 1 := by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr hcommK
  exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm1).symm

/-- Skutin (`arXiv:1804.01745`) Theorem 2.1 by strong induction on `|P|`. -/
private theorem skutin_induction (m : ℕ) :
    ∀ (P : Type) [Group P] [Fintype P] {p : ℕ} [Fact p.Prime]
      (_hP : IsPGroup p P) (_hcard : Fintype.card P = m)
      (n k : ℕ) (_hnk : n ≤ k + 1)
      (_hcov : ∃ H₁ H₂ : Subgroup P, H₁ ≠ ⊤ ∧ H₂ ≠ ⊤ ∧
        ∀ g : P, n ≤ breadth P p g → g ∈ (H₁ : Set P) ∪ (H₂ : Set P))
      (_hgen : Subgroup.closure {g : P | breadth P p g ≤ k} = ⊤),
      Nat.card (commutator P) ≤ p ^ ((n - 1) * (n - 2) / 2 + k) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P _ _ p hp hP hcard n k hnk hcov hgen
    classical
    by_cases hab : IsMulCommutative P
    · rw [@commutator_eq_bot P _ hab, Subgroup.card_bot]
      exact Nat.one_le_pow _ _ hp.out.pos
    rcases hcov with ⟨H₁₀, H₂₀, hH₁₀, hH₂₀, hcov₀⟩
    by_cases hn1 : n ≤ 1
    · exfalso
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · apply two_subgroup_union_ne_univ hH₁₀ hH₂₀
        ext g
        simp only [Set.mem_univ, iff_true]
        exact hcov₀ g (Nat.zero_le _)
      · have hunivZ : ((H₁₀ : Set P) ∪ (H₂₀ : Set P) ∪ (Subgroup.center P : Set P)) =
            Set.univ := by
          ext g
          simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
          by_cases hb1 : 1 ≤ breadth P p g
          · exact Or.inl (hcov₀ g hb1)
          · have hb0 : breadth P p g = 0 := by omega
            exact Or.inr ((breadth_eq_zero_iff_mem_center hP g).mp hb0)
        have hZlt4 : (Subgroup.center P).index < 4 := by
          by_contra hge4
          rw [not_lt] at hge4
          exact three_subgroup_union_ne_univ hP H₁₀ H₂₀ (Subgroup.center P) hH₁₀ hH₂₀ hge4 hunivZ
        exact hab (isMulCommutative_of_center_index_lt_four hP hZlt4)
    have hn2 : 2 ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    obtain ⟨M₁, hH₁M₁, hM₁idx⟩ := exists_index_p_ge hP hH₁₀
    obtain ⟨M₂, hH₂M₂, hM₂idx⟩ := exists_index_p_ge hP hH₂₀
    have hex_pair : ∃ H₁ H₂ : Subgroup P, H₁.index = p ∧ H₂.index = p ∧ H₁ ≠ H₂ ∧
        ∀ g : P, n ≤ breadth P p g → g ∈ (H₁ : Set P) ∪ (H₂ : Set P) := by
      by_cases hMne : M₁ ≠ M₂
      · refine ⟨M₁, M₂, hM₁idx, hM₂idx, hMne, fun g hg => ?_⟩
        rcases hcov₀ g hg with h1 | h2
        · exact Or.inl (hH₁M₁ h1)
        · exact Or.inr (hH₂M₂ h2)
      · rw [not_ne_iff] at hMne
        obtain ⟨N₁, N₂, hN₁, hN₂, hNne⟩ := exists_two_distinct_index_p hP hab
        by_cases hMN₁ : M₁ ≠ N₁
        · refine ⟨M₁, N₁, hM₁idx, hN₁, hMN₁, fun g hg => ?_⟩
          rcases hcov₀ g hg with h1 | h2
          · exact Or.inl (hH₁M₁ h1)
          · exact Or.inl (hMne ▸ hH₂M₂ h2)
        · rw [not_ne_iff] at hMN₁
          refine ⟨M₁, N₂, hM₁idx, hN₂, hMN₁.symm ▸ hNne, fun g hg => ?_⟩
          rcases hcov₀ g hg with h1 | h2
          · exact Or.inl (hH₁M₁ h1)
          · exact Or.inl (hMne ▸ hH₂M₂ h2)
    obtain ⟨H₁, H₂, hH₁idx, hH₂idx, hHne, hcovH⟩ := hex_pair
    obtain ⟨C, hCidx, hCH₁, hCH₂⟩ := exists_third_index_p hP H₁ H₂ hH₁idx hH₂idx hHne
    have : C.Normal := index_p_normal hP C hCidx
    have hPC : IsPGroup p C := hP.to_subgroup C
    have hCcard_lt : Fintype.card C < m := by
      have hmul : p * Fintype.card C = m := by
        rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hCidx]
        exact C.index_mul_card
      have hCpos : 0 < Fintype.card C := Fintype.card_pos
      have hp2 : 2 ≤ p := hp.out.two_le
      nlinarith only [hmul, hCpos, hp2]
    let H₀ : Subgroup C := H₁.subgroupOf C
    have hH₀_iff : ∀ c : C, ((c : P) ∈ (H₁ : Set P) ∪ (H₂ : Set P)) ↔ c ∈ H₀ := by
      intro c
      constructor
      · rintro (h1 | h2)
        · exact h1
        · have hc_inf : (c : P) ∈ C ⊓ H₂ := ⟨c.2, h2⟩
          rw [hCH₂] at hc_inf
          exact hc_inf.1
      · intro hc
        exact Or.inl hc
    have hH₀_ne_top : H₀ ≠ ⊤ := by
      intro htop
      have hCH₁_le : C ≤ H₁ := by
        intro x hx
        have : (⟨x, hx⟩ : C) ∈ H₀ := by
          rw [htop]
          exact Subgroup.mem_top _
        exact this
      have hCeqH₁ : C = H₁ := eq_of_le_of_index_eq hCH₁_le (hCidx.trans hH₁idx.symm)
      have hH₁_le_H₂ : H₁ ≤ H₂ := by
        have : H₁ = H₁ ⊓ H₂ := by
          calc
            H₁ = C ⊓ H₁ := by rw [hCeqH₁, inf_idem]
            _ = H₁ ⊓ H₂ := hCH₁
        rw [this]
        exact inf_le_right
      exact hHne (eq_of_le_of_index_eq hH₁_le_H₂ (hH₁idx.trans hH₂idx.symm))
    let K : Subgroup P := ⁅C, C⁆
    have hKcard : Nat.card K = Nat.card (commutator C) := by
      have heq : (commutator C).map C.subtype = K := Subgroup.map_subtype_commutator C
      rw [← heq]
      exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ C.subtype_injective).toEquiv.symm
    have hKC : K ≤ C := Subgroup.commutator_le_self C
    let Q := P ⧸ K
    let π : P →* Q := QuotientGroup.mk' K
    have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
    let Y : Subgroup C := (Subgroup.center Q).comap (π.comp C.subtype)
    have hbreadth_drop : ∀ c : C, c ∉ Y → breadth C p c < breadth P p (c : P) :=
      fun c hc => breadth_subgroup_lt_of_not_central_mod_commutator hP C c hc
    obtain ⟨t, ht⟩ := hPC.index Y
    by_cases ht0 : t = 0
    · -- Case 1: Y = ⊤
      have hYtop : Y = ⊤ := by
        rw [ht0, pow_zero, Subgroup.index_eq_one] at ht
        exact ht
      have hCmap_le_Z : C.map π ≤ Subgroup.center Q := by
        rintro _ ⟨x, hxC, rfl⟩
        have hxY : (⟨x, hxC⟩ : C) ∈ Y := by
          rw [hYtop]
          exact Subgroup.mem_top _
        exact hxY
      have hCmap_idx : (C.map π).index = p := by
        have hker : π.ker ≤ C := by
          rw [QuotientGroup.ker_mk']
          exact hKC
        rw [C.index_map_eq hπsurj hker, hCidx]
      have hZ_dvd : Nat.card (Q ⧸ Subgroup.center Q) ∣ p := by
        rw [← Subgroup.index_eq_card, ← hCmap_idx]
        exact Subgroup.index_dvd_of_le hCmap_le_Z
      have : IsCyclic (Q ⧸ Subgroup.center Q) := isCyclic_of_card_dvd_prime hZ_dvd
      have hQcomm : IsMulCommutative Q := isMulCommutative_of_isCyclic_quotient_center_self Q
      have hQcard1 : Nat.card (commutator Q) = 1 := by
        rw [@commutator_eq_bot Q _ hQcomm, Subgroup.card_bot]
      have hP_le_C : Nat.card (commutator P) ≤ Nat.card (commutator C) := by
        calc
          Nat.card (commutator P) ≤ Nat.card K * Nat.card (commutator Q) :=
            commutator_card_le_mul_quotient K
          _ = Nat.card (commutator C) := by rw [hKcard, hQcard1, mul_one]
      have hcovC : ∃ A₁ A₂ : Subgroup C, A₁ ≠ ⊤ ∧ A₂ ≠ ⊤ ∧
          ∀ c : C, n ≤ breadth C p c → c ∈ (A₁ : Set C) ∪ (A₂ : Set C) := by
        refine ⟨H₀, H₀, hH₀_ne_top, hH₀_ne_top, fun c hc => ?_⟩
        have hcP : n ≤ breadth P p (c : P) := hc.trans (breadth_subgroup_le p C c)
        exact Or.inl ((hH₀_iff c).mp (hcovH (c : P) hcP))
      have hgenC : Subgroup.closure {c : C | breadth C p c ≤ k} = ⊤ := by
        rw [← top_le_iff, ← closure_compl_eq_top hH₀_ne_top]
        apply Subgroup.closure_mono
        rintro c ⟨-, hcnot⟩
        have hcnotP : (c : P) ∉ (H₁ : Set P) ∪ (H₂ : Set P) := fun h => hcnot ((hH₀_iff c).mp h)
        have hlt : breadth P p (c : P) < n := by
          by_contra hge
          rw [not_lt] at hge
          exact hcnotP (hcovH (c : P) hge)
        have hleC := breadth_subgroup_le p C c
        change breadth C p c ≤ k
        omega
      exact hP_le_C.trans (ih (Fintype.card C) hCcard_lt C hPC rfl n k hnk hcovC hgenC)
    · by_cases ht1 : t = 1
      · -- Case 2: Y.index = p
        have hYidx : Y.index = p := by rw [ht, ht1, pow_one]
        have hYne_top : Y ≠ ⊤ := by
          intro htop
          rw [htop, Subgroup.index_top] at hYidx
          exact hp.out.ne_one hYidx.symm
        have hZQ_idx : (Subgroup.center Q).index ≤ p ^ 2 := by
          rw [← Subgroup.index_comap_of_surjective (Subgroup.center Q) hπsurj]
          have hYmap_le : Y.map C.subtype ≤ (Subgroup.center Q).comap π := by
            rintro _ ⟨y, hy, rfl⟩
            exact hy
          have hYmap_idx : (Y.map C.subtype).index = p ^ 2 := by
            rw [Subgroup.index_map_subtype, hYidx, hCidx, sq]
          rw [← hYmap_idx]
          exact index_le_of_le_finite hYmap_le
        have hQcomm_le : Nat.card (commutator Q) ≤ p :=
          pGroup_commutator_le_of_center_index_le_sq (hP.to_quotient K) hZQ_idx
        have hP_le_pC : Nat.card (commutator P) ≤ Nat.card (commutator C) * p := by
          calc
            Nat.card (commutator P) ≤ Nat.card K * Nat.card (commutator Q) :=
              commutator_card_le_mul_quotient K
            _ = Nat.card (commutator C) * Nat.card (commutator Q) := by rw [hKcard]
            _ ≤ Nat.card (commutator C) * p := Nat.mul_le_mul_left _ hQcomm_le
        by_cases hk2 : 2 ≤ k
        · have hcovC : ∃ A₁ A₂ : Subgroup C, A₁ ≠ ⊤ ∧ A₂ ≠ ⊤ ∧
              ∀ c : C, n - 1 ≤ breadth C p c → c ∈ (A₁ : Set C) ∪ (A₂ : Set C) := by
            refine ⟨H₀, Y, hH₀_ne_top, hYne_top, fun c hc => ?_⟩
            by_contra hnot
            rw [Set.mem_union, not_or] at hnot
            have hcnotP : (c : P) ∉ (H₁ : Set P) ∪ (H₂ : Set P) :=
              fun h => hnot.1 ((hH₀_iff c).mp h)
            have hltP : breadth P p (c : P) < n := by
              by_contra hge
              rw [not_lt] at hge
              exact hcnotP (hcovH (c : P) hge)
            have hltC : breadth C p c < breadth P p (c : P) := hbreadth_drop c hnot.2
            omega
          have hgenC : Subgroup.closure {c : C | breadth C p c ≤ n - 1} = ⊤ := by
            rw [← top_le_iff, ← closure_compl_eq_top hH₀_ne_top]
            apply Subgroup.closure_mono
            rintro c ⟨-, hcnot⟩
            have hcnotP : (c : P) ∉ (H₁ : Set P) ∪ (H₂ : Set P) :=
              fun h => hcnot ((hH₀_iff c).mp h)
            have hltP : breadth P p (c : P) < n := by
              by_contra hge
              rw [not_lt] at hge
              exact hcnotP (hcovH (c : P) hge)
            have hleC := breadth_subgroup_le p C c
            change breadth C p c ≤ n - 1
            omega
          have hC_bound := ih (Fintype.card C) hCcard_lt C hPC rfl
            (n - 1) (n - 1) (by omega) hcovC hgenC
          have hexp : (n - 1 - 1) * (n - 1 - 2) / 2 + (n - 1) + 1 ≤
              (n - 1) * (n - 2) / 2 + k := by
            obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn2
            rcases u with _ | d
            · simp
              omega
            · have h1 : (2 + (d + 1) - 1 - 1) = d + 1 := by omega
              have h2 : (2 + (d + 1) - 1 - 2) = d := by omega
              have h3 : (2 + (d + 1) - 1) = d + 2 := by omega
              have h4 : (2 + (d + 1) - 2) = d + 1 := by omega
              rw [h1, h2, h3, h4]
              have htri := tri_succ d
              omega
          calc
            Nat.card (commutator P) ≤ Nat.card (commutator C) * p := hP_le_pC
            _ ≤ p ^ ((n - 1 - 1) * (n - 1 - 2) / 2 + (n - 1)) * p :=
              Nat.mul_le_mul_right p hC_bound
            _ = p ^ ((n - 1 - 1) * (n - 1 - 2) / 2 + (n - 1) + 1) := (pow_succ _ _).symm
            _ ≤ p ^ ((n - 1) * (n - 2) / 2 + k) := Nat.pow_le_pow_right hp.out.pos hexp
        · have hk_eq1 : k = 1 := by omega
          have hn_eq2 : n = 2 := by omega
          subst hk_eq1 hn_eq2
          have hunivC : ((H₀ : Set C) ∪ (Y : Set C) ∪ (Subgroup.center C : Set C)) =
              Set.univ := by
            ext c
            simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
            by_cases hcH : c ∈ H₀
            · exact Or.inl (Or.inl hcH)
            · by_cases hcY : c ∈ Y
              · exact Or.inl (Or.inr hcY)
              · have hcnotP : (c : P) ∉ (H₁ : Set P) ∪ (H₂ : Set P) :=
                  fun h => hcH ((hH₀_iff c).mp h)
                have hltP : breadth P p (c : P) < 2 := by
                  by_contra hge
                  rw [not_lt] at hge
                  exact hcnotP (hcovH (c : P) hge)
                have hltC : breadth C p c < breadth P p (c : P) := hbreadth_drop c hcY
                have hb0 : breadth C p c = 0 := by omega
                exact Or.inr ((breadth_eq_zero_iff_mem_center hPC c).mp hb0)
          have hZC_lt4 : (Subgroup.center C).index < 4 := by
            by_contra hge4
            rw [not_lt] at hge4
            exact three_subgroup_union_ne_univ hPC H₀ Y (Subgroup.center C)
              hH₀_ne_top hYne_top hge4 hunivC
          have hCcomm : IsMulCommutative C :=
            isMulCommutative_of_center_index_lt_four hPC hZC_lt4
          have hC1 : Nat.card (commutator C) = 1 := by
            rw [@commutator_eq_bot C _ hCcomm, Subgroup.card_bot]
          calc
            Nat.card (commutator P) ≤ Nat.card (commutator C) * p := hP_le_pC
            _ = p ^ ((2 - 1) * (2 - 2) / 2 + 1) := by
              rw [hC1]
              simp
      · -- Case 3: 2 ≤ t, so 4 ≤ Y.index
        have ht2 : 2 ≤ t := by omega
        have hY4 : 4 ≤ Y.index := by
          rw [ht]
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
            _ ≤ p ^ t := Nat.pow_le_pow_right hp.out.pos ht2
        have hYne_top : Y ≠ ⊤ := by
          intro htop
          rw [htop, Subgroup.index_top] at hY4
          omega
        let SC : Set C := {c : C | c ∉ H₀ ∧ c ∉ Y}
        have hSC_top : Subgroup.closure SC = ⊤ := by
          by_contra hne
          let M := Subgroup.closure SC
          have huniv : ((H₀ : Set C) ∪ (M : Set C) ∪ (Y : Set C)) = Set.univ := by
            ext c
            simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
            by_cases hcH : c ∈ H₀
            · exact Or.inl (Or.inl hcH)
            · by_cases hcY : c ∈ Y
              · exact Or.inr hcY
              · exact Or.inl (Or.inr (Subgroup.subset_closure ⟨hcH, hcY⟩))
          exact three_subgroup_union_ne_univ hPC H₀ M Y hH₀_ne_top hne hY4 huniv
        have hcovC : ∃ A₁ A₂ : Subgroup C, A₁ ≠ ⊤ ∧ A₂ ≠ ⊤ ∧
            ∀ c : C, n - 1 ≤ breadth C p c → c ∈ (A₁ : Set C) ∪ (A₂ : Set C) := by
          refine ⟨H₀, Y, hH₀_ne_top, hYne_top, fun c hc => ?_⟩
          by_contra hnot
          rw [Set.mem_union, not_or] at hnot
          have hcnotP : (c : P) ∉ (H₁ : Set P) ∪ (H₂ : Set P) :=
            fun h => hnot.1 ((hH₀_iff c).mp h)
          have hltP : breadth P p (c : P) < n := by
            by_contra hge
            rw [not_lt] at hge
            exact hcnotP (hcovH (c : P) hge)
          have hltC : breadth C p c < breadth P p (c : P) := hbreadth_drop c hnot.2
          omega
        have hgenC : Subgroup.closure {c : C | breadth C p c ≤ n - 2} = ⊤ := by
          rw [← top_le_iff, ← hSC_top]
          apply Subgroup.closure_mono
          rintro c ⟨hcH, hcY⟩
          have hcnotP : (c : P) ∉ (H₁ : Set P) ∪ (H₂ : Set P) :=
            fun h => hcH ((hH₀_iff c).mp h)
          have hltP : breadth P p (c : P) < n := by
            by_contra hge
            rw [not_lt] at hge
            exact hcnotP (hcovH (c : P) hge)
          have hltC : breadth C p c < breadth P p (c : P) := hbreadth_drop c hcY
          change breadth C p c ≤ n - 2
          omega
        have hC_bound := ih (Fintype.card C) hCcard_lt C hPC rfl
          (n - 1) (n - 2) (by omega) hcovC hgenC
        have hexp_C : (n - 1 - 1) * (n - 1 - 2) / 2 + (n - 2) = (n - 1) * (n - 2) / 2 := by
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn2
          rcases u with _ | d
          · simp
          · have h1 : (2 + (d + 1) - 1 - 1) = d + 1 := by omega
            have h2 : (2 + (d + 1) - 1 - 2) = d := by omega
            have h3 : (2 + (d + 1) - 1) = d + 2 := by omega
            have h4 : (2 + (d + 1) - 2) = d + 1 := by omega
            rw [h1, h2, h3, h4]
            exact tri_succ d
        rw [hexp_C] at hC_bound
        have hCne_top : C ≠ ⊤ := by
          intro htop
          rw [htop, Subgroup.index_top] at hCidx
          exact hp.out.ne_one hCidx.symm
        have hex_a : ∃ a : P, breadth P p a ≤ k ∧ a ∉ C := by
          by_contra hall
          push Not at hall
          have hle_C : Subgroup.closure {g : P | breadth P p g ≤ k} ≤ C :=
            C.closure_le.mpr fun g hg => hall g hg
          rw [hgen, top_le_iff] at hle_C
          exact hCne_top hle_C
        obtain ⟨a, ha_b, haC⟩ := hex_a
        have ha_idx : (Subgroup.centralizer ({a} : Set P)).index ≤ p ^ k :=
          (breadth_le_iff hP a k).mp ha_b
        calc
          Nat.card (commutator P)
              ≤ Nat.card (commutator C) * (Subgroup.centralizer ({a} : Set P)).index :=
            skutin_lemma_2_1 hP C hCidx a haC
          _ ≤ p ^ ((n - 1) * (n - 2) / 2) * p ^ k := Nat.mul_le_mul hC_bound ha_idx
          _ = p ^ ((n - 1) * (n - 2) / 2 + k) := (pow_add _ _ _).symm

/-- Vaughan-Lee (1974) / Skutin (2018): in a finite `p`-group `P` where every element has
centralizer index at most `p ^ b`, the commutator subgroup has cardinality at most
`p ^ (b * (b + 1) / 2)`. -/
theorem pGroup_commutator_card_le {P : Type} [Group P] [Fintype P] {p b : ℕ}
    [Fact p.Prime] (hP : IsPGroup p P)
    (hb : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ p ^ b) :
    Nat.card (commutator P) ≤ p ^ (b * (b + 1) / 2) := by
  have hp : p.Prime := Fact.out
  by_cases hab : IsMulCommutative P
  · rw [@commutator_eq_bot P _ hab, Subgroup.card_bot]
    exact Nat.one_le_pow _ _ hp.pos
  · have hbot_ne_top : (⊥ : Subgroup P) ≠ ⊤ := by
      intro hbt
      apply hab
      refine ⟨⟨fun x y => ?_⟩⟩
      have hx : x ∈ (⊥ : Subgroup P) := by
        rw [hbt]
        exact Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup P) := by
        rw [hbt]
        exact Subgroup.mem_top y
      rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]
    have hcov : ∃ H₁ H₂ : Subgroup P, H₁ ≠ ⊤ ∧ H₂ ≠ ⊤ ∧
        ∀ g : P, b + 1 ≤ breadth P p g → g ∈ (H₁ : Set P) ∪ (H₂ : Set P) := by
      refine ⟨⊥, ⊥, hbot_ne_top, hbot_ne_top, fun g hg => ?_⟩
      have hgb : breadth P p g ≤ b := (breadth_le_iff hP g b).mpr (hb g)
      omega
    have hgen : Subgroup.closure {g : P | breadth P p g ≤ b} = ⊤ := by
      have huniv : {g : P | breadth P p g ≤ b} = Set.univ := by
        ext g
        simp [(breadth_le_iff hP g b).mpr (hb g)]
      rw [huniv, Subgroup.closure_univ]
    have hbound := skutin_induction (Fintype.card P) P hP rfl (b + 1) b le_rfl hcov hgen
    have hexp : (b + 1 - 1) * (b + 1 - 2) / 2 + b = b * (b + 1) / 2 := by
      rcases b with _ | d
      · simp
      · calc
          (d + 1 + 1 - 1) * (d + 1 + 1 - 2) / 2 + (d + 1)
              = (d + 1) * d / 2 + (d + 1) := by simp
          _ = (d + 2) * (d + 1) / 2 := tri_succ d
          _ = (d + 1) * (d + 1 + 1) / 2 := by rw [mul_comm (d + 2) (d + 1)]
    rwa [hexp] at hbound

end PGroupCommutator

section NilpotentNormalReduction

private theorem quotient_centralizer_index_le {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (g : G) :
    (Subgroup.centralizer ({QuotientGroup.mk' K g} : Set (G ⧸ K))).index ≤
      (Subgroup.centralizer ({g} : Set G)).index := by
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  rw [← Subgroup.index_comap_of_surjective
    (Subgroup.centralizer ({π g} : Set (G ⧸ K))) (QuotientGroup.mk'_surjective K)]
  apply index_le_of_le_finite
  intro x hx
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  intro m hm
  rw [Set.mem_singleton_iff.mp hm]
  have hxg : g * x = x * g :=
    (Subgroup.mem_centralizer_iff.mp hx) g (Set.mem_singleton g)
  calc
    π g * π x = π (g * x) := (map_mul π g x).symm
    _ = π (x * g) := by rw [hxg]
    _ = π x * π g := map_mul π x g

private theorem exists_generating_finset_aux {M : Type*} [Group M] [Fintype M] (s : ℕ) :
    ∃ S : Finset M, S.card ≤ s ∧
      (Subgroup.closure (S : Set M) = ⊤ ∨ 2 ^ s ≤ Nat.card (Subgroup.closure (S : Set M))) := by
  classical
  induction s with
  | zero =>
    refine ⟨∅, le_rfl, Or.inr ?_⟩
    rw [pow_zero]
    exact Nat.card_pos
  | succ s ih =>
    obtain ⟨S, hScard, hS⟩ := ih
    rcases hS with htop | hpow
    · exact ⟨S, hScard.trans (Nat.le_succ s), Or.inl htop⟩
    · by_cases htop : Subgroup.closure (S : Set M) = ⊤
      · exact ⟨S, hScard.trans (Nat.le_succ s), Or.inl htop⟩
      · have hex_m : ∃ m : M, m ∉ Subgroup.closure (S : Set M) := by
          by_contra hall
          push Not at hall
          exact htop ((Subgroup.eq_top_iff' _).mpr hall)
        obtain ⟨m, hm⟩ := hex_m
        let S' : Finset M := insert m S
        have hS'card : S'.card ≤ s + 1 :=
          (Finset.card_insert_le m S).trans (Nat.add_le_add_right hScard 1)
        let H := Subgroup.closure (S : Set M)
        let H' := Subgroup.closure (S' : Set M)
        have hHH' : H ≤ H' := Subgroup.closure_mono (by
          rw [Finset.coe_insert]
          exact Set.subset_insert m (S : Set M))
        have hsub_ne_top : H.subgroupOf H' ≠ ⊤ := by
          rw [ne_eq, Subgroup.subgroupOf_eq_top]
          intro hle
          exact hm (hle (Subgroup.subset_closure (by simp [S'])))
        have hidx2 : 2 ≤ (H.subgroupOf H').index :=
          Subgroup.one_lt_index_of_ne_top hsub_ne_top
        have hsub_card : Nat.card (H.subgroupOf H') = Nat.card H := by
          refine Nat.card_congr
            { toFun := fun u => ⟨u.1.1, u.2⟩
              invFun := fun v => ⟨⟨v.1, hHH' v.2⟩, v.2⟩
              left_inv := fun _ => by ext; rfl
              right_inv := fun _ => by ext; rfl }
        have hH'_card : 2 ^ (s + 1) ≤ Nat.card H' := by
          have hmul : (H.subgroupOf H').index * Nat.card H = Nat.card H' := by
            rw [← hsub_card]
            exact (H.subgroupOf H').index_mul_card
          calc
            2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
            _ ≤ (H.subgroupOf H').index * Nat.card H := Nat.mul_le_mul hidx2 hpow
            _ = Nat.card H' := hmul
        exact ⟨S', hS'card, Or.inr hH'_card⟩

private theorem exists_generating_finset_card_le_log {M : Type*} [Group M] [Fintype M] :
    ∃ S : Finset M, S.card ≤ Nat.log 2 (Fintype.card M) ∧ Subgroup.closure (S : Set M) = ⊤ := by
  obtain ⟨S, hScard, hS⟩ := exists_generating_finset_aux (M := M) (Nat.log 2 (Fintype.card M))
  refine ⟨S, hScard, ?_⟩
  rcases hS with htop | hpow
  · exact htop
  · by_contra hne
    have hidx2 : 2 ≤ (Subgroup.closure (S : Set M)).index :=
      Subgroup.one_lt_index_of_ne_top hne
    have hmul : (Subgroup.closure (S : Set M)).index *
        Nat.card (Subgroup.closure (S : Set M)) = Fintype.card M := by
      rw [← Nat.card_eq_fintype_card]
      exact (Subgroup.closure (S : Set M)).index_mul_card
    have hpow_le : 2 ^ (Nat.log 2 (Fintype.card M) + 1) ≤ Fintype.card M := by
      calc
        2 ^ (Nat.log 2 (Fintype.card M) + 1)
            = 2 * 2 ^ Nat.log 2 (Fintype.card M) := pow_succ' 2 _
        _ ≤ (Subgroup.closure (S : Set M)).index *
              Nat.card (Subgroup.closure (S : Set M)) := Nat.mul_le_mul hidx2 hpow
        _ = Fintype.card M := hmul
    have hlt : Fintype.card M < 2 ^ (Nat.log 2 (Fintype.card M) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (Fintype.card M)
    omega

private theorem card_mulAut_le {M : Type*} [Group M] [Finite M] :
    Nat.card (MulAut M) ≤ (Nat.card M) ^ Nat.log 2 (Nat.card M) := by
  classical
  have := Fintype.ofFinite M
  obtain ⟨S, hScard, hSgen⟩ := exists_generating_finset_card_le_log (M := M)
  let Φ : MulAut M → (S → M) := fun α x => α x.1
  have hΦ_inj : Function.Injective Φ := by
    intro α β hαβ
    let E : Subgroup M :=
      { carrier := {g : M | α g = β g}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change α (a * b) = β (a * b)
          rw [map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha => by
          change α a⁻¹ = β a⁻¹
          rw [map_inv, map_inv, ha] }
    have hSE : (S : Set M) ≤ E := by
      intro x hx
      exact congrFun hαβ ⟨x, hx⟩
    have htopE : (⊤ : Subgroup M) ≤ E := by
      rw [← hSgen]
      exact E.closure_le.mpr hSE
    ext g
    exact htopE (Subgroup.mem_top g)
  have hle1 : Nat.card (MulAut M) ≤ Nat.card (S → M) :=
    Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := S), Fintype.card_coe] at hle1
  rw [← Nat.card_eq_fintype_card] at hScard
  exact hle1.trans (Nat.pow_le_pow_right Nat.card_pos hScard)

private noncomputable def lovaszOrb {T Ω : Type*} [Group T] [Fintype Ω] [MulAction T Ω]
    (X : Subgroup T) (ω : Ω) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun ω' => ∃ u : X, (u : T) • ω = ω')

private noncomputable def lovaszOrbits {T : Type*} (Ω : Type*) [Group T] [Fintype Ω] [MulAction T Ω]
    (X : Subgroup T) : Finset (Finset Ω) := by
  classical
  exact Finset.univ.image (lovaszOrb X)

private noncomputable def lovaszSmulSet {T Ω : Type*} [Group T] [MulAction T Ω]
    (t : T) (Δ : Finset Ω) : Finset Ω := by
  classical
  exact Δ.image (fun ω => t • ω)

/-- Lovász's Lemma for minimally transitive actions: a finite group acting minimally transitively
on a nonempty finite set `Ω` can be generated by at most `Nat.log 2 |Ω|` elements. -/
private theorem lovasz_minimally_transitive {T Ω : Type*} [Group T] [Fintype T]
    [Fintype Ω] [Nonempty Ω] [MulAction T Ω] [MulAction.IsPretransitive T Ω]
    (hmin : ∀ S : Subgroup T, MulAction.IsPretransitive S Ω → S = ⊤) :
    ∃ gen : Finset T, gen.card ≤ Nat.log 2 (Fintype.card Ω) ∧
      Subgroup.closure (gen : Set T) = ⊤ := by
  classical
  have horb_mem : ∀ (X : Subgroup T) (ω ω' : Ω),
      ω' ∈ lovaszOrb X ω ↔ ∃ u : X, (u : T) • ω = ω' := by
    intro X ω ω'
    unfold lovaszOrb
    convert Finset.mem_filter (s := Finset.univ) (a := ω') using 1
    simp
  have horbits_mem : ∀ (X : Subgroup T) (Δ : Finset Ω),
      Δ ∈ lovaszOrbits Ω X ↔ ∃ ω : Ω, lovaszOrb X ω = Δ := by
    intro X Δ
    unfold lovaszOrbits
    convert Finset.mem_image (s := Finset.univ) (b := Δ) using 1
    simp
  have hsmul_mem : ∀ (t : T) (Δ : Finset Ω) (z : Ω),
      z ∈ lovaszSmulSet t Δ ↔ ∃ ω ∈ Δ, t • ω = z := by
    intro t Δ z
    unfold lovaszSmulSet
    convert Finset.mem_image (s := Δ) (b := z) using 1
  have horb_self : ∀ (X : Subgroup T) (ω : Ω), ω ∈ lovaszOrb X ω := by
    intro X ω
    exact (horb_mem X ω ω).mpr ⟨1, one_smul T ω⟩
  have horb_in_orbits : ∀ (X : Subgroup T) (ω : Ω), lovaszOrb X ω ∈ lovaszOrbits Ω X :=
    fun X ω => (horbits_mem X _).mpr ⟨ω, rfl⟩
  have horb_eq : ∀ (X : Subgroup T) (ω ω' : Ω),
      ω' ∈ lovaszOrb X ω → lovaszOrb X ω' = lovaszOrb X ω := by
    intro X ω ω' hω'
    rcases (horb_mem X ω ω').mp hω' with ⟨u, rfl⟩
    ext z
    rw [horb_mem, horb_mem]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v * u, by simp [mul_smul]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w * u⁻¹, by simp [mul_smul]⟩
  have horb_disj : ∀ (X : Subgroup T),
      (lovaszOrbits Ω X : Set (Finset Ω)).PairwiseDisjoint id := by
    intro X Δ₁ hΔ₁ Δ₂ hΔ₂ hne
    change Disjoint Δ₁ Δ₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases (horbits_mem X Δ₁).mp (Finset.mem_coe.mp hΔ₁) with ⟨ω₁, rfl⟩
    rcases (horbits_mem X Δ₂).mp (Finset.mem_coe.mp hΔ₂) with ⟨ω₂, rfl⟩
    apply hne
    rw [← horb_eq X ω₁ z hz₁, ← horb_eq X ω₂ z hz₂]
  have horb_sum : ∀ (X : Subgroup T), ∑ Δ ∈ lovaszOrbits Ω X, Δ.card = Fintype.card Ω := by
    intro X
    have hbi : (lovaszOrbits Ω X).biUnion id = Finset.univ := by
      ext z
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨lovaszOrb X z, horb_in_orbits X z, horb_self X z⟩
    have hc := Finset.card_biUnion (horb_disj X)
    rw [hbi, Finset.card_univ] at hc
    exact hc.symm
  have horb_pos : ∀ (X : Subgroup T), ∀ Δ ∈ lovaszOrbits Ω X, 1 ≤ Δ.card := by
    intro X Δ hΔ
    rcases (horbits_mem X Δ).mp hΔ with ⟨ω, rfl⟩
    exact Finset.card_pos.mpr ⟨ω, horb_self X ω⟩
  have hsmul_one : ∀ Δ : Finset Ω, lovaszSmulSet (1 : T) Δ = Δ := by
    intro Δ
    ext z
    rw [hsmul_mem]
    simp
  have hsmul_mul : ∀ (t₁ t₂ : T) (Δ : Finset Ω),
      lovaszSmulSet (t₁ * t₂) Δ = lovaszSmulSet t₁ (lovaszSmulSet t₂ Δ) := by
    intro t₁ t₂ Δ
    ext z
    simp only [hsmul_mem]
    constructor
    · rintro ⟨ω, hω, rfl⟩
      exact ⟨t₂ • ω, ⟨ω, hω, rfl⟩, (mul_smul t₁ t₂ ω).symm⟩
    · rintro ⟨y, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨ω, hω, mul_smul t₁ t₂ ω⟩
  have hsmul_card : ∀ (t : T) (Δ : Finset Ω), (lovaszSmulSet t Δ).card = Δ.card := by
    intro t Δ
    unfold lovaszSmulSet
    exact @Finset.card_image_of_injective Ω Ω (fun ω : Ω => t • ω) (Classical.decEq Ω) Δ
      (fun a b hab => by
        have := congrArg (fun z : Ω => t⁻¹ • z) hab
        simpa [inv_smul_smul] using this)
  have hstep : ∀ (gen : Finset T),
      2 ≤ (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card →
      ∃ x : T,
        2 * (lovaszOrbits Ω (Subgroup.closure ((insert x gen : Finset T) : Set T))).card ≤
          (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card := by
    intro gen hge2
    let X := Subgroup.closure (gen : Set T)
    let Y : Finset Ω → Subgroup T := fun Δ =>
      { carrier := {t : T | lovaszSmulSet t Δ = Δ}
        one_mem' := hsmul_one Δ
        mul_mem' := fun {a b} ha hb => by
          change lovaszSmulSet (a * b) Δ = Δ
          rw [hsmul_mul, hb, ha]
        inv_mem' := fun {a} ha => by
          change lovaszSmulSet a⁻¹ Δ = Δ
          calc
            lovaszSmulSet a⁻¹ Δ = lovaszSmulSet a⁻¹ (lovaszSmulSet a Δ) := by rw [ha]
            _ = lovaszSmulSet (a⁻¹ * a) Δ := (hsmul_mul a⁻¹ a Δ).symm
            _ = Δ := by rw [inv_mul_cancel, hsmul_one] }
    have hY_bound : ∀ Δ ∈ lovaszOrbits Ω X,
        Fintype.card Ω * Nat.card (Y Δ) ≤ Fintype.card T * Δ.card := by
      intro Δ hΔ
      have hΔne : Δ.Nonempty := Finset.card_pos.mp (horb_pos X Δ hΔ)
      let f : T ⧸ Y Δ → Finset Ω :=
        Quotient.lift (fun t => lovaszSmulSet t Δ) fun a b hab => by
          have hmem : a⁻¹ * b ∈ Y Δ := QuotientGroup.leftRel_apply.mp hab
          have heq : lovaszSmulSet (a⁻¹ * b) Δ = Δ := hmem
          calc
            lovaszSmulSet a Δ = lovaszSmulSet a (lovaszSmulSet (a⁻¹ * b) Δ) := by rw [heq]
            _ = lovaszSmulSet (a * (a⁻¹ * b)) Δ := (hsmul_mul a (a⁻¹ * b) Δ).symm
            _ = lovaszSmulSet b Δ := by rw [mul_inv_cancel_left]
      have huniv_sub : (Finset.univ : Finset Ω) ⊆ (Finset.univ : Finset (T ⧸ Y Δ)).biUnion f := by
        intro y _
        rcases hΔne with ⟨ω₀, hω₀⟩
        obtain ⟨t, rfl⟩ := MulAction.exists_smul_eq T ω₀ y
        refine Finset.mem_biUnion.mpr ⟨QuotientGroup.mk t, Finset.mem_univ _, ?_⟩
        exact (hsmul_mem t Δ (t • ω₀)).mpr ⟨ω₀, hω₀, rfl⟩
      have hfcard : ∀ q : T ⧸ Y Δ, (f q).card = Δ.card := by
        intro q
        obtain ⟨t, rfl⟩ := Quotient.exists_rep q
        exact hsmul_card t Δ
      have hΩ_le : Fintype.card Ω ≤ (Y Δ).index * Δ.card := by
        calc
          Fintype.card Ω = (Finset.univ : Finset Ω).card := Finset.card_univ.symm
          _ ≤ ((Finset.univ : Finset (T ⧸ Y Δ)).biUnion f).card := Finset.card_le_card huniv_sub
          _ ≤ ∑ q : T ⧸ Y Δ, (f q).card := Finset.card_biUnion_le
          _ = ∑ _q : T ⧸ Y Δ, Δ.card := Finset.sum_congr rfl (fun q _ => hfcard q)
          _ = Fintype.card (T ⧸ Y Δ) * Δ.card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = (Y Δ).index * Δ.card := by
            rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      have hmul : (Y Δ).index * Nat.card (Y Δ) = Fintype.card T := by
        rw [← Nat.card_eq_fintype_card]
        exact (Y Δ).index_mul_card
      calc
        Fintype.card Ω * Nat.card (Y Δ)
            ≤ ((Y Δ).index * Δ.card) * Nat.card (Y Δ) := Nat.mul_le_mul_right _ hΩ_le
        _ = ((Y Δ).index * Nat.card (Y Δ)) * Δ.card := by ring
        _ = Fintype.card T * Δ.card := by rw [hmul]
    have hsum_Y : ∑ Δ ∈ lovaszOrbits Ω X, Nat.card (Y Δ) ≤ Fintype.card T := by
      have h1 : Fintype.card Ω * ∑ Δ ∈ lovaszOrbits Ω X, Nat.card (Y Δ) ≤
          Fintype.card T * Fintype.card Ω := by
        calc
          Fintype.card Ω * ∑ Δ ∈ lovaszOrbits Ω X, Nat.card (Y Δ)
              = ∑ Δ ∈ lovaszOrbits Ω X, Fintype.card Ω * Nat.card (Y Δ) := Finset.mul_sum _ _ _
          _ ≤ ∑ Δ ∈ lovaszOrbits Ω X, Fintype.card T * Δ.card := Finset.sum_le_sum hY_bound
          _ = Fintype.card T * ∑ Δ ∈ lovaszOrbits Ω X, Δ.card := (Finset.mul_sum _ _ _).symm
          _ = Fintype.card T * Fintype.card Ω := by rw [horb_sum X]
      have hΩpos : 0 < Fintype.card Ω := Fintype.card_pos
      nlinarith only [h1, hΩpos]
    let fixCount : T → ℕ := fun t =>
      ((lovaszOrbits Ω X).filter (fun Δ => lovaszSmulSet t Δ = Δ)).card
    have hYcard_eq : ∀ Δ : Finset Ω,
        Nat.card (Y Δ) = (Finset.univ.filter (fun t : T => lovaszSmulSet t Δ = Δ)).card := by
      intro Δ
      rw [Nat.card_eq_fintype_card]
      change Fintype.card {t : T // t ∈ Y Δ} = _
      rw [Fintype.card_subtype]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hsum_fix : ∑ t : T, fixCount t ≤ Fintype.card T := by
      have hswap : ∑ t : T, fixCount t = ∑ Δ ∈ lovaszOrbits Ω X, Nat.card (Y Δ) := by
        simp only [fixCount, hYcard_eq, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      exact hsum_Y
    have hfix1 : 2 ≤ fixCount 1 := by
      have heq : (lovaszOrbits Ω X).filter (fun Δ => lovaszSmulSet (1 : T) Δ = Δ) =
          lovaszOrbits Ω X := by
        rw [Finset.filter_eq_self]
        intro Δ _
        exact hsmul_one Δ
      dsimp only [fixCount]
      rw [heq]
      exact hge2
    have hex_x : ∃ x : T, fixCount x = 0 := by
      by_contra hall
      push Not at hall
      have hge1 : ∀ t : T, 1 ≤ fixCount t := fun t => Nat.pos_of_ne_zero (hall t)
      have hgt : Fintype.card T < ∑ t : T, fixCount t := by
        have hsum_one : Fintype.card T = ∑ _t : T, 1 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        rw [hsum_one]
        refine Finset.sum_lt_sum (fun t _ => hge1 t) ⟨1, Finset.mem_univ 1, by omega⟩
      omega
    obtain ⟨x, hx0⟩ := hex_x
    have hx_no_fix : ∀ Δ ∈ lovaszOrbits Ω X, lovaszSmulSet x Δ ≠ Δ := by
      intro Δ hΔ heq
      have hpos : 0 < fixCount x :=
        Finset.card_pos.mpr ⟨Δ, Finset.mem_filter.mpr ⟨hΔ, heq⟩⟩
      omega
    refine ⟨x, ?_⟩
    let X' := Subgroup.closure ((insert x gen : Finset T) : Set T)
    have hXX' : X ≤ X' := Subgroup.closure_mono (by
      rw [Finset.coe_insert]
      exact Set.subset_insert x (gen : Set T))
    have hxX' : x ∈ X' := Subgroup.subset_closure (by simp)
    have horb_sub : ∀ ω : Ω, lovaszOrb X ω ⊆ lovaszOrb X' ω := by
      intro ω z hz
      rcases (horb_mem X ω z).mp hz with ⟨u, rfl⟩
      exact (horb_mem X' ω _).mpr ⟨⟨u.1, hXX' u.2⟩, rfl⟩
    have hX'_inv : ∀ Γ ∈ lovaszOrbits Ω X', lovaszSmulSet x Γ = Γ := by
      intro Γ hΓ
      rcases (horbits_mem X' Γ).mp hΓ with ⟨ω, rfl⟩
      ext z
      rw [hsmul_mem]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases (horb_mem X' ω y).mp hy with ⟨u, rfl⟩
        exact (horb_mem X' ω _).mpr ⟨⟨x, hxX'⟩ * u, by simp [mul_smul]⟩
      · intro hz
        rcases (horb_mem X' ω z).mp hz with ⟨u, rfl⟩
        refine ⟨x⁻¹ • ((u : T) • ω), ?_, by simp [smul_inv_smul]⟩
        exact (horb_mem X' ω _).mpr ⟨⟨x⁻¹, X'.inv_mem hxX'⟩ * u, by simp [mul_smul]⟩
    let parts : Finset Ω → Finset (Finset Ω) := fun Γ => (lovaszOrbits Ω X).filter (· ⊆ Γ)
    have hparts_ge2 : ∀ Γ ∈ lovaszOrbits Ω X', 2 ≤ (parts Γ).card := by
      intro Γ hΓ
      rcases (horbits_mem X' Γ).mp hΓ with ⟨ω, rfl⟩
      let Δ₁ := lovaszOrb X ω
      have hΔ₁_in : Δ₁ ∈ parts (lovaszOrb X' ω) :=
        Finset.mem_filter.mpr ⟨horb_in_orbits X ω, horb_sub ω⟩
      have hΔ₁_ne : Δ₁ ≠ lovaszOrb X' ω := by
        intro heq
        apply hx_no_fix Δ₁ (horb_in_orbits X ω)
        rw [heq]
        exact hX'_inv (lovaszOrb X' ω) hΓ
      have hnot_sub : ¬ lovaszOrb X' ω ⊆ Δ₁ := fun hsub =>
        hΔ₁_ne (Finset.Subset.antisymm (horb_sub ω) hsub)
      obtain ⟨ω₂, hω₂X', hω₂not⟩ := Finset.not_subset.mp hnot_sub
      let Δ₂ := lovaszOrb X ω₂
      have hΔ₂_in : Δ₂ ∈ parts (lovaszOrb X' ω) := by
        refine Finset.mem_filter.mpr ⟨horb_in_orbits X ω₂, ?_⟩
        rw [← horb_eq X' ω ω₂ hω₂X']
        exact horb_sub ω₂
      have hΔ₁₂_ne : Δ₁ ≠ Δ₂ := by
        intro heq
        apply hω₂not
        rw [heq]
        exact horb_self X ω₂
      exact Finset.one_lt_card.mpr ⟨Δ₁, hΔ₁_in, Δ₂, hΔ₂_in, hΔ₁₂_ne⟩
    have hparts_disj : (lovaszOrbits Ω X' : Set (Finset Ω)).PairwiseDisjoint parts := by
      intro Γ₁ hΓ₁ Γ₂ hΓ₂ hne
      change Disjoint (parts Γ₁) (parts Γ₂)
      rw [Finset.disjoint_left]
      intro Δ h₁ h₂
      have hsub₁ : Δ ⊆ Γ₁ := (Finset.mem_filter.mp h₁).2
      have hsub₂ : Δ ⊆ Γ₂ := (Finset.mem_filter.mp h₂).2
      have hΔmem : Δ ∈ lovaszOrbits Ω X := (Finset.mem_filter.mp h₁).1
      rcases Finset.card_pos.mp (horb_pos X Δ hΔmem) with ⟨z, hz⟩
      exact Finset.disjoint_left.mp (horb_disj X' hΓ₁ hΓ₂ hne) (hsub₁ hz) (hsub₂ hz)
    have hparts_sub : (lovaszOrbits Ω X').biUnion parts ⊆ lovaszOrbits Ω X := by
      intro Δ hΔ
      rcases Finset.mem_biUnion.mp hΔ with ⟨Γ, -, hΔp⟩
      exact (Finset.mem_filter.mp hΔp).1
    calc
      2 * (lovaszOrbits Ω X').card = ∑ _Γ ∈ lovaszOrbits Ω X', 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Γ ∈ lovaszOrbits Ω X', (parts Γ).card := Finset.sum_le_sum hparts_ge2
      _ = ((lovaszOrbits Ω X').biUnion parts).card := (Finset.card_biUnion hparts_disj).symm
      _ ≤ (lovaszOrbits Ω X).card := Finset.card_le_card hparts_sub
  have hind : ∀ s : ℕ, ∃ gen : Finset T, gen.card ≤ s ∧
      ((lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card ≤ 1 ∨
        2 ^ s * (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card ≤ Fintype.card Ω) := by
    intro s
    induction s with
    | zero =>
      refine ⟨∅, le_rfl, Or.inr ?_⟩
      rw [pow_zero, one_mul, Finset.coe_empty]
      calc
        (lovaszOrbits Ω (Subgroup.closure (∅ : Set T))).card
            = ∑ _Δ ∈ lovaszOrbits Ω (Subgroup.closure (∅ : Set T)), 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ Δ ∈ lovaszOrbits Ω (Subgroup.closure (∅ : Set T)), Δ.card :=
          Finset.sum_le_sum (horb_pos _)
        _ = Fintype.card Ω := horb_sum _
    | succ s ih =>
      obtain ⟨gen, hgencard, hgen⟩ := ih
      rcases hgen with h1 | hpow
      · exact ⟨gen, hgencard.trans (Nat.le_succ s), Or.inl h1⟩
      · by_cases hle1 : (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card ≤ 1
        · exact ⟨gen, hgencard.trans (Nat.le_succ s), Or.inl hle1⟩
        · have hge2 : 2 ≤ (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card := by omega
          obtain ⟨x, hx_half⟩ := hstep gen hge2
          refine ⟨insert x gen,
            (Finset.card_insert_le x gen).trans (Nat.add_le_add_right hgencard 1), Or.inr ?_⟩
          calc
            2 ^ (s + 1) *
                (lovaszOrbits Ω (Subgroup.closure ((insert x gen : Finset T) : Set T))).card
                = 2 ^ s * (2 *
                  (lovaszOrbits Ω (Subgroup.closure ((insert x gen : Finset T) : Set T))).card) := by
              ring
            _ ≤ 2 ^ s * (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card :=
              Nat.mul_le_mul_left (2 ^ s) hx_half
            _ ≤ Fintype.card Ω := hpow
  obtain ⟨gen, hgencard, hgen⟩ := hind (Nat.log 2 (Fintype.card Ω))
  have horb1 : (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card ≤ 1 := by
    rcases hgen with h1 | hpow
    · exact h1
    · by_contra hgt1
      have hge2 : 2 ≤ (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card := by omega
      have hpow_le : 2 ^ (Nat.log 2 (Fintype.card Ω) + 1) ≤ Fintype.card Ω := by
        calc
          2 ^ (Nat.log 2 (Fintype.card Ω) + 1)
              = 2 ^ Nat.log 2 (Fintype.card Ω) * 2 := pow_succ 2 _
          _ ≤ 2 ^ Nat.log 2 (Fintype.card Ω) *
                (lovaszOrbits Ω (Subgroup.closure (gen : Set T))).card :=
            Nat.mul_le_mul_left _ hge2
          _ ≤ Fintype.card Ω := hpow
      have hlt : Fintype.card Ω < 2 ^ (Nat.log 2 (Fintype.card Ω) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (Fintype.card Ω)
      omega
  refine ⟨gen, hgencard, hmin (Subgroup.closure (gen : Set T)) ⟨?_⟩⟩
  intro a b
  have ha_mem : lovaszOrb (Subgroup.closure (gen : Set T)) a ∈
      lovaszOrbits Ω (Subgroup.closure (gen : Set T)) :=
    horb_in_orbits _ a
  have hb_mem : lovaszOrb (Subgroup.closure (gen : Set T)) b ∈
      lovaszOrbits Ω (Subgroup.closure (gen : Set T)) :=
    horb_in_orbits _ b
  have heq : lovaszOrb (Subgroup.closure (gen : Set T)) a =
      lovaszOrb (Subgroup.closure (gen : Set T)) b :=
    Finset.card_le_one.mp horb1 _ ha_mem _ hb_mem
  have hb_in_a : b ∈ lovaszOrb (Subgroup.closure (gen : Set T)) a := by
    rw [heq]
    exact horb_self _ b
  rcases (horb_mem _ a b).mp hb_in_a with ⟨u, hu⟩
  exact ⟨u, hu⟩

private theorem mem_normalizer_of_conj_mem_finite {G : Type*} [Group G] [Finite G]
    {U : Subgroup G} {g : G} (hfwd : ∀ v ∈ U, g * v * g⁻¹ ∈ U) :
    g ∈ Subgroup.normalizer (U : Set G) := by
  have hpow : ∀ (k : ℕ), ∀ v ∈ U, g ^ k * v * (g ^ k)⁻¹ ∈ U := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simpa using hv
    | succ k ih =>
      intro v hv
      have h1 : g ^ (k + 1) * v * (g ^ (k + 1))⁻¹ =
          g * (g ^ k * v * (g ^ k)⁻¹) * g⁻¹ := by
        rw [pow_succ']
        group
      rw [h1]
      exact hfwd _ (ih v hv)
  have hord_pos : 0 < orderOf g := Nat.pos_of_ne_zero (by
    intro h0
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    exact hfin.orderOf_pos.ne' h0)
  have hginv : g⁻¹ = g ^ (orderOf g - 1) := by
    apply mul_left_cancel (a := g)
    rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
  rw [Subgroup.mem_normalizer_iff]
  intro v
  constructor
  · exact hfwd v
  · intro hgv
    have hbwd := hpow (orderOf g - 1) (g * v * g⁻¹) hgv
    rw [← hginv] at hbwd
    have hsimp : g⁻¹ * (g * v * g⁻¹) * (g⁻¹)⁻¹ = v := by group
    rwa [hsimp] at hbwd

private theorem comm_card_sup_le {A : Type*} [Group A] [Finite A] [hcomm : IsMulCommutative A]
    (H₁ H₂ : Subgroup A) :
    Nat.card (H₁ ⊔ H₂ : Subgroup A) ≤ Nat.card H₁ * Nat.card H₂ := by
  let S : Subgroup A :=
    { carrier := {x : A | ∃ (a : H₁) (b : H₂), (a : A) * (b : A) = x}
      one_mem' := ⟨1, 1, mul_one 1⟩
      mul_mem' := fun {_ _} ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ => by
        subst h₁ h₂
        refine ⟨a₁ * a₂, b₁ * b₂, ?_⟩
        simp only [Subgroup.coe_mul]
        calc
          (a₁ : A) * (a₂ : A) * ((b₁ : A) * (b₂ : A))
              = (a₁ : A) * ((a₂ : A) * (b₁ : A)) * (b₂ : A) := by group
          _ = (a₁ : A) * ((b₁ : A) * (a₂ : A)) * (b₂ : A) := by
            rw [hcomm.is_comm.comm (a₂ : A) (b₁ : A)]
          _ = (a₁ : A) * (b₁ : A) * ((a₂ : A) * (b₂ : A)) := by group
      inv_mem' := fun {_} ⟨a, b, h⟩ => by
        subst h
        refine ⟨a⁻¹, b⁻¹, ?_⟩
        simp only [Subgroup.coe_inv]
        rw [mul_inv_rev, hcomm.is_comm.comm (a : A)⁻¹ (b : A)⁻¹] }
  have hsup_le : (H₁ ⊔ H₂ : Subgroup A) ≤ S := by
    rw [sup_le_iff]
    constructor
    · intro x hx
      exact ⟨⟨x, hx⟩, 1, mul_one x⟩
    · intro y hy
      exact ⟨1, ⟨y, hy⟩, one_mul y⟩
  let f : H₁ × H₂ → (H₁ ⊔ H₂ : Subgroup A) :=
    fun p => ⟨(p.1 : A) * (p.2 : A), Subgroup.mul_mem_sup p.1.2 p.2.2⟩
  have hf_surj : Function.Surjective f := by
    intro z
    obtain ⟨a, b, hab⟩ := hsup_le z.2
    exact ⟨(a, b), Subtype.ext hab⟩
  calc
    Nat.card (H₁ ⊔ H₂ : Subgroup A) ≤ Nat.card (H₁ × H₂) :=
      Nat.card_le_card_of_surjective f hf_surj
    _ = Nat.card H₁ * Nat.card H₂ := Nat.card_prod H₁ H₂

private theorem comm_card_finset_sup_le {A ι : Type*} [Group A] [Finite A] [IsMulCommutative A]
    (s : Finset ι) (F : ι → Subgroup A) (b : ℕ)
    (hb : ∀ i ∈ s, Nat.card (F i) ≤ b) :
    Nat.card (s.sup F : Subgroup A) ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, pow_succ']
    have hi_le : Nat.card (F i) ≤ b := hb i (Finset.mem_insert_self i s)
    have hs_le : Nat.card (s.sup F : Subgroup A) ≤ b ^ s.card :=
      ih fun j hj => hb j (Finset.mem_insert_of_mem hj)
    exact (comm_card_sup_le (F i) (s.sup F)).trans (Nat.mul_le_mul hi_le hs_le)

private noncomputable def conjClassFinset {Q : Type*} [Group Q] [Fintype Q] (x : Q) : Finset Q := by
  classical
  exact Finset.univ.image (fun q : Q => q * x * q⁻¹)

private theorem mem_conjClassFinset {Q : Type*} [Group Q] [Fintype Q] (x y : Q) :
    y ∈ conjClassFinset x ↔ ∃ q : Q, q * x * q⁻¹ = y := by
  classical
  unfold conjClassFinset
  convert Finset.mem_image (s := Finset.univ) (b := y) using 1
  simp

private noncomputable instance instMulActionConjClass {Q : Type*} [Group Q] [Fintype Q]
    (x : Q) (T : Subgroup Q) : MulAction T (conjClassFinset x) where
  smul t ω :=
    ⟨(t : Q) * (ω : Q) * (t : Q)⁻¹, by
      rcases (mem_conjClassFinset x ω.1).mp ω.2 with ⟨q, hq⟩
      refine (mem_conjClassFinset x _).mpr ⟨(t : Q) * q, ?_⟩
      rw [← hq]
      group⟩
  one_smul ω := by
    apply Subtype.ext
    change (1 : Q) * (ω : Q) * (1 : Q)⁻¹ = (ω : Q)
    group
  mul_smul t₁ t₂ ω := by
    apply Subtype.ext
    change ((t₁ : Q) * (t₂ : Q)) * (ω : Q) * ((t₁ : Q) * (t₂ : Q))⁻¹ =
      (t₁ : Q) * ((t₂ : Q) * (ω : Q) * (t₂ : Q)⁻¹) * (t₁ : Q)⁻¹
    group

private theorem conj_pow_eq {Q : Type*} [Group Q] (g u : Q) (k : ℕ) :
    (g * u * g⁻¹) ^ k = g * u ^ k * g⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    group

/-- Any non-central minimal normal subgroup `N ⊴ Q` in a finite group `Q` whose element
centralizer indices are at most `r` (`2 ≤ r`) has cardinality at most `r ^ (Nat.log 2 r + 1)`. -/
private theorem minimal_normal_card_le {Q : Type*} [Group Q] [Fintype Q]
    {r : ℕ} (hr2 : 2 ≤ r)
    (hr : ∀ q : Q, (Subgroup.centralizer ({q} : Set Q)).index ≤ r)
    (N : Subgroup Q) [hNnorm : N.Normal] (hNne : N ≠ ⊥)
    (hminN : ∀ M : Subgroup Q, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnc : ¬ N ≤ Subgroup.center Q) :
    Nat.card N ≤ r ^ (Nat.log 2 r + 1) := by
  classical
  have _ := hr2
  have hex_x : ∃ x : Q, x ∈ N ∧ x ∉ Subgroup.center Q := by
    by_contra hall
    push Not at hall
    exact hnc hall
  obtain ⟨x, hxN, hxZ⟩ := hex_x
  let Ωfin : Finset Q := conjClassFinset x
  have hxΩ : x ∈ Ωfin := (mem_conjClassFinset x x).mpr ⟨1, by group⟩
  have hΩ_le_N : (Ωfin : Set Q) ⊆ N := by
    intro y hy
    rcases (mem_conjClassFinset x y).mp (Finset.mem_coe.mp hy) with ⟨q, rfl⟩
    exact hNnorm.conj_mem x hxN q
  have hΩ_card : Ωfin.card ≤ r := by
    let Cx := Subgroup.centralizer ({x} : Set Q)
    let f : Q ⧸ Cx → Q :=
      Quotient.lift (fun q : Q => q * x * q⁻¹) fun a b hab => by
        have hmem : a⁻¹ * b ∈ Cx := QuotientGroup.leftRel_apply.mp hab
        have hcomm : x * (a⁻¹ * b) = (a⁻¹ * b) * x :=
          (Subgroup.mem_centralizer_iff.mp hmem) x (Set.mem_singleton x)
        calc
          a * x * a⁻¹ = a * (x * (a⁻¹ * b)) * b⁻¹ := by group
          _ = a * ((a⁻¹ * b) * x) * b⁻¹ := by rw [hcomm]
          _ = b * x * b⁻¹ := by group
    have hsub : Ωfin ⊆ (Finset.univ : Finset (Q ⧸ Cx)).image f := by
      intro y hy
      rcases (mem_conjClassFinset x y).mp hy with ⟨q, rfl⟩
      exact Finset.mem_image.mpr ⟨QuotientGroup.mk q, Finset.mem_univ _, rfl⟩
    calc
      Ωfin.card ≤ ((Finset.univ : Finset (Q ⧸ Cx)).image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Q ⧸ Cx)).card := Finset.card_image_le
      _ = Cx.index := by
        rw [Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      _ ≤ r := hr x
  have hclosure_Ω : Subgroup.closure (Ωfin : Set Q) = N := by
    let M := Subgroup.closure (Ωfin : Set Q)
    have hMN : M ≤ N := N.closure_le.mpr hΩ_le_N
    have hMnorm : M.Normal := by
      rw [← Subgroup.normalizer_eq_top_iff, Subgroup.eq_top_iff']
      intro g
      apply mem_normalizer_of_conj_mem_finite
      intro v hv
      have hconj_le : M ≤ M.comap (MulAut.conj g).toMonoidHom := by
        apply (M.comap (MulAut.conj g).toMonoidHom).closure_le.mpr
        intro y hy
        rcases (mem_conjClassFinset x y).mp (Finset.mem_coe.mp hy) with ⟨q, rfl⟩
        apply Subgroup.subset_closure
        rw [Finset.mem_coe, mem_conjClassFinset]
        exact ⟨g * q, by change (g * q) * x * (g * q)⁻¹ = g * (q * x * q⁻¹) * g⁻¹; group⟩
      exact hconj_le hv
    have hMne : M ≠ ⊥ := by
      intro hbot
      have hx1 : x ∈ (⊥ : Subgroup Q) := by
        rw [← hbot]
        exact Subgroup.subset_closure (Finset.mem_coe.mpr hxΩ)
      rw [Subgroup.mem_bot] at hx1
      subst hx1
      exact hxZ (Subgroup.center Q).one_mem
    exact (hminN M hMnorm hMN).resolve_left hMne
  let transPred : Subgroup Q → Prop :=
    fun T => ∀ y ∈ Ωfin, ∃ t ∈ T, t * x * t⁻¹ = y
  let cand : Finset (Subgroup Q) := Finset.univ.filter transPred
  have htop_cand : (⊤ : Subgroup Q) ∈ cand := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
    rcases (mem_conjClassFinset x y).mp hy with ⟨q, hq⟩
    exact ⟨q, Subgroup.mem_top q, hq⟩
  obtain ⟨T, hTmem, hTmin⟩ := cand.exists_min_image (fun S : Subgroup Q => Nat.card S) ⟨⊤, htop_cand⟩
  have hTtrans : transPred T := (Finset.mem_filter.mp hTmem).2
  have : Nonempty (conjClassFinset x) := ⟨⟨x, hxΩ⟩⟩
  have : MulAction.IsPretransitive T (conjClassFinset x) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨t₁, ht₁T, ht₁⟩ := hTtrans a.1 a.2
    obtain ⟨t₂, ht₂T, ht₂⟩ := hTtrans b.1 b.2
    refine ⟨⟨t₂, ht₂T⟩ * ⟨t₁, ht₁T⟩⁻¹, Subtype.ext ?_⟩
    change (t₂ * t₁⁻¹) * a.1 * (t₂ * t₁⁻¹)⁻¹ = b.1
    rw [← ht₁, ← ht₂]
    group
  have hT_min_act : ∀ S : Subgroup T, MulAction.IsPretransitive S (conjClassFinset x) → S = ⊤ := by
    intro S hSpre
    let T' : Subgroup Q := S.map T.subtype
    have hT'le : T' ≤ T := Subgroup.map_subtype_le S
    have hT'pred : transPred T' := by
      intro y hy
      obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S (⟨x, hxΩ⟩ : conjClassFinset x) ⟨y, hy⟩
      exact ⟨((s : T) : Q), ⟨s.1, s.2, rfl⟩, congrArg Subtype.val hs⟩
    have hT'cand : T' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'pred⟩
    have hcard_le : Nat.card T ≤ Nat.card T' := hTmin T' hT'cand
    have hsub_card : Nat.card (T'.subgroupOf T) = Nat.card T' := by
      refine Nat.card_congr
        { toFun := fun u => ⟨u.1.1, u.2⟩
          invFun := fun v => ⟨⟨v.1, hT'le v.2⟩, v.2⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl }
    have hmul : (T'.subgroupOf T).index * Nat.card T' = Nat.card T := by
      rw [← hsub_card]
      exact (T'.subgroupOf T).index_mul_card
    have hT'pos : 0 < Nat.card T' := Nat.card_pos
    have hidx_pos : 0 < (T'.subgroupOf T).index :=
      Nat.pos_of_ne_zero (T'.subgroupOf T).index_ne_zero_of_finite
    have hrel1 : T'.relIndex T = 1 := by
      change (T'.subgroupOf T).index = 1
      nlinarith only [hcard_le, hmul, hT'pos, hidx_pos]
    have hT'eq : T' = T := le_antisymm hT'le (Subgroup.relIndex_eq_one.mp hrel1)
    rw [Subgroup.eq_top_iff']
    intro t
    have htT' : (t : Q) ∈ T' := by
      rw [hT'eq]
      exact t.2
    rcases htT' with ⟨t₀, ht₀S, hval⟩
    have heq : t₀ = t := Subtype.ext hval
    rwa [← heq]
  obtain ⟨gen, hgen_card, hgen_top⟩ :=
    lovasz_minimally_transitive (T := T) (Ω := conjClassFinset x) hT_min_act
  have hgen_le_log : gen.card ≤ Nat.log 2 r := by
    have hc : Fintype.card (conjClassFinset x) = Ωfin.card := Fintype.card_coe Ωfin
    rw [hc] at hgen_card
    exact hgen_card.trans (Nat.log_mono_right hΩ_card)
  by_cases hNab : IsMulCommutative N
  · -- Abelian minimal normal subgroup case
    have hNcard_gt1 : 1 < Nat.card N := by
      by_contra hle1
      have hpos : 0 < Nat.card N := Nat.card_pos
      have h1 : Nat.card N = 1 := by omega
      exact hNne (Subgroup.card_eq_one.mp h1)
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card N ≠ 1)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hNcomm_elem : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb =>
      congrArg Subtype.val (hNab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    let Np : Subgroup Q :=
      { carrier := {u : Q | u ∈ N ∧ u ^ p = 1}
        one_mem' := ⟨N.one_mem, one_pow p⟩
        mul_mem' := fun {a b} ha hb => by
          refine ⟨N.mul_mem ha.1 hb.1, ?_⟩
          have hcomm : Commute a b := hNcomm_elem a ha.1 b hb.1
          rw [hcomm.mul_pow, ha.2, hb.2, mul_one]
        inv_mem' := fun {a} ha => by
          refine ⟨N.inv_mem ha.1, ?_⟩
          rw [inv_pow, ha.2, inv_one] }
    have hNp_le : Np ≤ N := fun _ hu => hu.1
    have hNp_norm : Np.Normal :=
      ⟨fun u hu g => ⟨hNnorm.conj_mem u hu.1 g, by rw [conj_pow_eq, hu.2, mul_one, mul_inv_cancel]⟩⟩
    have hNp_ne : Np ≠ ⊥ := by
      obtain ⟨u₀, hu₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := N) p hp_dvd
      intro hbot
      have hu₀_pow : (u₀ : Q) ^ p = 1 := by
        have h1 : u₀ ^ p = 1 := by
          rw [← hu₀_ord]
          exact pow_orderOf_eq_one u₀
        exact congrArg Subtype.val h1
      have hu₀_in : (u₀ : Q) ∈ (⊥ : Subgroup Q) := by
        rw [← hbot]
        exact ⟨u₀.2, hu₀_pow⟩
      rw [Subgroup.mem_bot] at hu₀_in
      have hu₀_eq1 : u₀ = 1 := Subtype.ext hu₀_in
      rw [hu₀_eq1, orderOf_one] at hu₀_ord
      exact hp_prime.ne_one hu₀_ord.symm
    have hNp_eq : Np = N := (hminN Np hNp_norm hNp_le).resolve_left hNp_ne
    have hexp_p : ∀ u ∈ N, u ^ p = 1 := by
      intro u hu
      have : u ∈ Np := by rwa [hNp_eq]
      exact this.2
    have hcomm_in_N : ∀ (q : Q), ∀ u ∈ N, ⁅q, u⁆ ∈ N := fun q u hu =>
      Subgroup.commutator_le_right (⊤ : Subgroup Q) N
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top q) hu)
    let ψ : Q → (N →* N) := fun q =>
      { toFun := fun u => ⟨⁅q, (u : Q)⁆, hcomm_in_N q u.1 u.2⟩
        map_one' := Subtype.ext (commutatorElement_one_right q)
        map_mul' := fun u v => by
          apply Subtype.ext
          change ⁅q, (u : Q) * (v : Q)⁆ = ⁅q, (u : Q)⁆ * ⁅q, (v : Q)⁆
          rw [commutatorElement_mul_right_eq_mul_conj]
          have huv : (u : Q) * ⁅q, (v : Q)⁆ = ⁅q, (v : Q)⁆ * (u : Q) :=
            hNcomm_elem u.1 u.2 _ (hcomm_in_N q v.1 v.2)
          rw [mul_assoc ⁅q, (u : Q)⁆, huv, ← mul_assoc, mul_inv_cancel_right] }
    have hψ_card : ∀ q : Q, Nat.card (ψ q).range ≤ r := by
      intro q
      rw [← Subgroup.index_ker (ψ q)]
      have hker_eq : (ψ q).ker = (Subgroup.centralizer ({q} : Set Q)).comap N.subtype := by
        ext u
        simp only [ψ, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.mem_comap,
          Subgroup.coe_subtype, Subgroup.mem_centralizer_iff]
        constructor
        · intro hu m hm
          rw [Set.mem_singleton_iff.mp hm]
          exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val hu)
        · intro hu
          exact Subtype.ext
            (commutatorElement_eq_one_iff_mul_comm.mpr (hu q (Set.mem_singleton q)))
      rw [hker_eq, Subgroup.index_comap]
      exact (relIndex_le_index_finite _ _).trans (hr q)
    have hp_le_r : p ≤ r := by
      have hex_q : ∃ q₀ : Q, q₀ * x ≠ x * q₀ := by
        by_contra hall
        push Not at hall
        exact hxZ (Subgroup.mem_center_iff.mpr hall)
      obtain ⟨q₀, hq₀⟩ := hex_q
      let w : N := ψ q₀ ⟨x, hxN⟩
      have hw_ne1 : w ≠ 1 := by
        intro h1
        have hcomm1 : ⁅q₀, x⁆ = 1 := congrArg Subtype.val h1
        exact hq₀ (commutatorElement_eq_one_iff_mul_comm.mp hcomm1)
      have hw_pow : w ^ p = 1 := Subtype.ext (hexp_p w.1 w.2)
      have hord_dvd : orderOf w ∣ p := orderOf_dvd_of_pow_eq_one hw_pow
      have hord_p : orderOf w = p := by
        rcases hp_prime.eq_one_or_self_of_dvd _ hord_dvd with h1 | hp_eq
        · exfalso
          exact hw_ne1 (orderOf_eq_one_iff.mp h1)
        · exact hp_eq
      let w_rng : (ψ q₀).range := ⟨w, ⟨⟨x, hxN⟩, rfl⟩⟩
      have hord_rng : orderOf w_rng = p := by
        have hinj : Function.Injective (ψ q₀).range.subtype := Subgroup.subtype_injective _
        rw [← orderOf_injective (ψ q₀).range.subtype hinj w_rng]
        exact hord_p
      have hdvd_rng : p ∣ Nat.card (ψ q₀).range := by
        rw [← hord_rng]
        exact orderOf_dvd_natCard w_rng
      exact (Nat.le_of_dvd Nat.card_pos hdvd_rng).trans (hψ_card q₀)
    let W : Subgroup N := gen.sup (fun t : T => (ψ (t : Q)).range)
    have hW_card : Nat.card W ≤ r ^ gen.card :=
      comm_card_finset_sup_le gen (fun t : T => (ψ (t : Q)).range) r
        (fun t _ => hψ_card (t : Q))
    let xN : N := ⟨x, hxN⟩
    have hxN_card : Nat.card (Subgroup.zpowers xN) ≤ r := by
      rw [Nat.card_zpowers]
      have hxN_pow : xN ^ p = 1 := Subtype.ext (hexp_p x hxN)
      have hdvd : orderOf xN ∣ p := orderOf_dvd_of_pow_eq_one hxN_pow
      exact (Nat.le_of_dvd hp_prime.pos hdvd).trans hp_le_r
    let W' : Subgroup N := Subgroup.zpowers xN ⊔ W
    have hW'_card : Nat.card W' ≤ r ^ (Nat.log 2 r + 1) := by
      calc
        Nat.card W' ≤ Nat.card (Subgroup.zpowers xN) * Nat.card W :=
          comm_card_sup_le _ _
        _ ≤ r * r ^ gen.card := Nat.mul_le_mul hxN_card hW_card
        _ = r ^ (gen.card + 1) := (pow_succ' r gen.card).symm
        _ ≤ r ^ (Nat.log 2 r + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hgen_le_log 1)
    let U : Subgroup Q := W'.map N.subtype
    have hUN : U ≤ N := Subgroup.map_subtype_le W'
    have hT_norm_U : T ≤ Subgroup.normalizer (U : Set Q) := by
      have hgen_norm : (gen : Set T) ⊆ (Subgroup.normalizer (U : Set Q)).comap T.subtype := by
        intro t ht
        rw [SetLike.mem_coe, Subgroup.mem_comap]
        apply mem_normalizer_of_conj_mem_finite
        intro v hv
        have hvN : v ∈ N := hUN hv
        have hψ_le_W : (ψ (t : Q)).range ≤ W :=
          Finset.le_sup (f := fun s : T => (ψ (s : Q)).range) (Finset.mem_coe.mp ht)
        have hcomm_W' : ⟨⁅(t : Q), v⁆, hcomm_in_N (t : Q) v hvN⟩ ∈ W' :=
          (le_sup_right : W ≤ W') (hψ_le_W ⟨⟨v, hvN⟩, rfl⟩)
        have hcomm_U : ⁅(t : Q), v⁆ ∈ U :=
          ⟨⟨⁅(t : Q), v⁆, hcomm_in_N (t : Q) v hvN⟩, hcomm_W', rfl⟩
        change (t : Q) * v * (t : Q)⁻¹ ∈ U
        have hconj_eq : (t : Q) * v * (t : Q)⁻¹ = ⁅(t : Q), v⁆ * v := by
          simp [commutatorElement_def, mul_assoc]
        rw [hconj_eq]
        exact U.mul_mem hcomm_U hv
      have htop_le : (⊤ : Subgroup T) ≤ (Subgroup.normalizer (U : Set Q)).comap T.subtype := by
        rw [← hgen_top]
        exact ((Subgroup.normalizer (U : Set Q)).comap T.subtype).closure_le.mpr hgen_norm
      intro q hq
      exact htop_le (Subgroup.mem_top ⟨q, hq⟩)
    have hxU : x ∈ U :=
      ⟨xN, (le_sup_left : Subgroup.zpowers xN ≤ W') (Subgroup.mem_zpowers xN), rfl⟩
    have hΩ_le_U : (Ωfin : Set Q) ⊆ U := by
      intro y hy
      obtain ⟨t, htT, rfl⟩ := hTtrans y (Finset.mem_coe.mp hy)
      exact (Subgroup.mem_normalizer_iff.mp (hT_norm_U htT) x).mp hxU
    have hNU : N ≤ U := by
      rw [← hclosure_Ω]
      exact U.closure_le.mpr hΩ_le_U
    have hUeqN : U = N := le_antisymm hUN hNU
    have hUcard : Nat.card U = Nat.card W' :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ N.subtype_injective).toEquiv.symm
    rw [← hUeqN, hUcard]
    exact hW'_card
  · -- Non-abelian minimal normal subgroup case
    let ZN : Subgroup Q := (Subgroup.center N).map N.subtype
    have hZN_le : ZN ≤ N := Subgroup.map_subtype_le _
    have hZN_norm : ZN.Normal := by
      refine ⟨fun z hz g => ?_⟩
      rcases hz with ⟨z₀, hz₀, rfl⟩
      have hconjN : g * (z₀ : Q) * g⁻¹ ∈ N := hNnorm.conj_mem z₀.1 z₀.2 g
      refine ⟨⟨g * (z₀ : Q) * g⁻¹, hconjN⟩, ?_, rfl⟩
      change ⟨g * (z₀ : Q) * g⁻¹, hconjN⟩ ∈ Subgroup.center N
      rw [Subgroup.mem_center_iff]
      intro n
      apply Subtype.ext
      change (n : Q) * (g * (z₀ : Q) * g⁻¹) = (g * (z₀ : Q) * g⁻¹) * (n : Q)
      have hn' : g⁻¹ * (n : Q) * g ∈ N := by
        have := hNnorm.conj_mem n.1 n.2 g⁻¹
        simpa using this
      have hcomm : (g⁻¹ * (n : Q) * g) * (z₀ : Q) = (z₀ : Q) * (g⁻¹ * (n : Q) * g) :=
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hz₀ ⟨_, hn'⟩)
      calc
        (n : Q) * (g * (z₀ : Q) * g⁻¹)
            = g * ((g⁻¹ * (n : Q) * g) * (z₀ : Q)) * g⁻¹ := by group
        _ = g * ((z₀ : Q) * (g⁻¹ * (n : Q) * g)) * g⁻¹ := by rw [hcomm]
        _ = (g * (z₀ : Q) * g⁻¹) * (n : Q) := by group
    have hZN_ne_N : ZN ≠ N := by
      intro heq
      apply hNab
      refine ⟨⟨fun a b => ?_⟩⟩
      have haZN : (a : Q) ∈ ZN := by
        rw [heq]
        exact a.2
      rcases haZN with ⟨z₀, hz₀, hval⟩
      have heq_a : z₀ = a := Subtype.ext hval
      rw [← heq_a]
      exact (Subgroup.mem_center_iff.mp hz₀ b).symm
    have hZN_bot : ZN = ⊥ := (hminN ZN hZN_norm hZN_le).resolve_right hZN_ne_N
    let Gset : Finset Q := insert x (gen.image (fun t : T => (t : Q)))
    have hGset_card : Gset.card ≤ Nat.log 2 r + 1 := by
      calc
        Gset.card ≤ (gen.image (fun t : T => (t : Q))).card + 1 := by
          have := Finset.card_insert_le x (gen.image (fun t : T => (t : Q)))
          omega
        _ ≤ gen.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ Nat.log 2 r + 1 := Nat.add_le_add_right hgen_le_log 1
    let Ksub : Subgroup Q := Subgroup.closure (Gset : Set Q)
    have hxK : x ∈ Ksub :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self x _))
    have hTK : T ≤ Ksub := by
      have hgenK : (gen : Set T) ⊆ Ksub.comap T.subtype := by
        intro t ht
        rw [SetLike.mem_coe, Subgroup.mem_comap]
        apply Subgroup.subset_closure
        rw [Finset.mem_coe]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ht))
      have htopK : (⊤ : Subgroup T) ≤ Ksub.comap T.subtype := by
        rw [← hgen_top]
        exact (Ksub.comap T.subtype).closure_le.mpr hgenK
      intro q hq
      exact htopK (Subgroup.mem_top ⟨q, hq⟩)
    have hNK : N ≤ Ksub := by
      rw [← hclosure_Ω]
      apply Ksub.closure_le.mpr
      intro y hy
      obtain ⟨t, htT, rfl⟩ := hTtrans y (Finset.mem_coe.mp hy)
      exact Ksub.mul_mem (Ksub.mul_mem (hTK htT) hxK) (Ksub.inv_mem (hTK htT))
    let Cset : Subgroup Q := ⨅ g : Gset, Subgroup.centralizer ({(g : Q)} : Set Q)
    have hCset_sub_bot : Cset.subgroupOf N = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have huC : (u : Q) ∈ Cset := hu
      have hGset_cent : (Gset : Set Q) ⊆ Subgroup.centralizer ({(u : Q)} : Set Q) := by
        intro g hg
        have hg_iInf := Subgroup.mem_iInf.mp huC ⟨g, Finset.mem_coe.mp hg⟩
        rw [Subgroup.mem_centralizer_iff] at hg_iInf
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro m hm
        rw [Set.mem_singleton_iff.mp hm]
        exact (hg_iInf g (Set.mem_singleton g)).symm
      have hK_cent : Ksub ≤ Subgroup.centralizer ({(u : Q)} : Set Q) :=
        (Subgroup.centralizer ({(u : Q)} : Set Q)).closure_le.mpr hGset_cent
      have hu_center : u ∈ Subgroup.center N := by
        rw [Subgroup.mem_center_iff]
        intro v
        apply Subtype.ext
        exact ((Subgroup.mem_centralizer_iff.mp (hK_cent (hNK v.2)))
          (u : Q) (Set.mem_singleton _)).symm
      have hu_ZN : (u : Q) ∈ (⊥ : Subgroup Q) := by
        rw [← hZN_bot]
        exact ⟨u, hu_center, rfl⟩
      rw [Subgroup.mem_bot]
      exact Subtype.ext (Subgroup.mem_bot.mp hu_ZN)
    have hN_le_Cset_idx : Nat.card N ≤ Cset.index := by
      have h1 : Nat.card N = (Cset.subgroupOf N).index := by
        rw [hCset_sub_bot, Subgroup.index_bot]
      rw [h1]
      exact relIndex_le_index_finite Cset N
    have hCset_idx : Cset.index ≤ r ^ (Nat.log 2 r + 1) := by
      calc
        Cset.index ≤ ∏ g : Gset, (Subgroup.centralizer ({(g : Q)} : Set Q)).index :=
          Subgroup.index_iInf_le _
        _ ≤ ∏ _g : Gset, r := Finset.prod_le_prod (fun g _ => hr g.1)
        _ = r ^ Gset.card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        _ ≤ r ^ (Nat.log 2 r + 1) := Nat.pow_le_pow_right (by omega) hGset_card
    exact hN_le_Cset_idx.trans hCset_idx

private theorem exists_normal_chain_from {G : Type*} [Group G] [Fintype G] (d : ℕ) :
    ∀ (A : Subgroup G), A.Normal → A ≤ commutator G →
      Nat.card (commutator G) - Nat.card A = d →
      ∃ (L : ℕ) (K : ℕ → Subgroup G),
        K 0 = A ∧ K L = commutator G ∧
        (∀ i, (K i).Normal) ∧ (∀ i, K i ≤ K (i + 1)) ∧
        (∀ i < L, K i < K (i + 1) ∧
          ∀ M : Subgroup G, M.Normal → K i ≤ M → M ≤ K (i + 1) →
            M = K i ∨ M = K (i + 1)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro A hAnorm hAle hd
    classical
    by_cases hAeq : A = commutator G
    · refine ⟨0, fun _ => commutator G, hAeq.symm, rfl, fun _ => inferInstance,
        fun _ => le_rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · have hAlt : A < commutator G := lt_of_le_of_ne hAle hAeq
      let pred : Subgroup G → Prop := fun M => M.Normal ∧ A < M ∧ M ≤ commutator G
      let cand : Finset (Subgroup G) := Finset.univ.filter pred
      have hcomm_cand : commutator G ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, hAlt, le_rfl⟩
      obtain ⟨M₁, hM₁mem, hM₁min⟩ :=
        cand.exists_min_image (fun M : Subgroup G => Nat.card M) ⟨commutator G, hcomm_cand⟩
      obtain ⟨hM₁norm, hAM₁, hM₁le⟩ := (Finset.mem_filter.mp hM₁mem).2
      have hM₁_step : ∀ M : Subgroup G, M.Normal → A ≤ M → M ≤ M₁ → M = A ∨ M = M₁ := by
        intro M hMnorm hAM hMM₁
        by_cases hMA : M = A
        · exact Or.inl hMA
        · right
          have hAM_lt : A < M := lt_of_le_of_ne hAM (Ne.symm hMA)
          have hMcand : M ∈ cand :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMnorm, hAM_lt, hMM₁.trans hM₁le⟩
          have hcard_le : Nat.card M₁ ≤ Nat.card M := hM₁min M hMcand
          have hsub_card : Nat.card (M.subgroupOf M₁) = Nat.card M := by
            refine Nat.card_congr
              { toFun := fun u => ⟨u.1.1, u.2⟩
                invFun := fun v => ⟨⟨v.1, hMM₁ v.2⟩, v.2⟩
                left_inv := fun _ => by ext; rfl
                right_inv := fun _ => by ext; rfl }
          have hmul : (M.subgroupOf M₁).index * Nat.card M = Nat.card M₁ := by
            rw [← hsub_card]
            exact (M.subgroupOf M₁).index_mul_card
          have hMpos : 0 < Nat.card M := Nat.card_pos
          have hidx_pos : 0 < (M.subgroupOf M₁).index :=
            Nat.pos_of_ne_zero (M.subgroupOf M₁).index_ne_zero_of_finite
          have hrel1 : M.relIndex M₁ = 1 := by
            change (M.subgroupOf M₁).index = 1
            nlinarith only [hcard_le, hmul, hMpos, hidx_pos]
          exact le_antisymm hMM₁ (Subgroup.relIndex_eq_one.mp hrel1)
      have hcard_AM₁ : Nat.card A < Nat.card M₁ := by
        have hsub_ne_top : A.subgroupOf M₁ ≠ ⊤ := by
          rw [ne_eq, Subgroup.subgroupOf_eq_top]
          exact hAM₁.not_ge
        have hidx2 : 2 ≤ (A.subgroupOf M₁).index :=
          Subgroup.one_lt_index_of_ne_top hsub_ne_top
        have hsub_card : Nat.card (A.subgroupOf M₁) = Nat.card A := by
          refine Nat.card_congr
            { toFun := fun u => ⟨u.1.1, u.2⟩
              invFun := fun v => ⟨⟨v.1, hAM₁.le v.2⟩, v.2⟩
              left_inv := fun _ => by ext; rfl
              right_inv := fun _ => by ext; rfl }
        have hmul : (A.subgroupOf M₁).index * Nat.card A = Nat.card M₁ := by
          rw [← hsub_card]
          exact (A.subgroupOf M₁).index_mul_card
        have hApos : 0 < Nat.card A := Nat.card_pos
        nlinarith only [hidx2, hmul, hApos]
      have hcard_M₁comm : Nat.card M₁ ≤ Nat.card (commutator G) :=
        Nat.card_mono (Set.finite_univ.subset (fun _ _ => trivial)) hM₁le
      have hd'_lt : Nat.card (commutator G) - Nat.card M₁ < d := by omega
      obtain ⟨L', K', hK'0, hK'L, hK'norm, hK'mono, hK'step⟩ :=
        ih (Nat.card (commutator G) - Nat.card M₁) hd'_lt M₁ hM₁norm hM₁le rfl
      let K : ℕ → Subgroup G := fun i =>
        match i with
        | 0 => A
        | j + 1 => K' j
      refine ⟨L' + 1, K, rfl, hK'L, ?_, ?_, ?_⟩
      · intro i
        rcases i with _ | j
        · exact hAnorm
        · exact hK'norm j
      · intro i
        rcases i with _ | j
        · change A ≤ K' 0
          rw [hK'0]
          exact hAM₁.le
        · exact hK'mono j
      · intro i hi
        rcases i with _ | j
        · change A < K' 0 ∧
            ∀ M : Subgroup G, M.Normal → A ≤ M → M ≤ K' 0 → M = A ∨ M = K' 0
          rw [hK'0]
          exact ⟨hAM₁, hM₁_step⟩
        · exact hK'step j (Nat.lt_of_succ_lt_succ hi)

private theorem card_quotient_step {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) [A.Normal] (hAB : A ≤ B) :
    Nat.card A * Nat.card (B.map (QuotientGroup.mk' A)) = Nat.card B := by
  let π : G →* G ⧸ A := QuotientGroup.mk' A
  let N : Subgroup (G ⧸ A) := B.map π
  let f : B →* N := (π.comp B.subtype).codRestrict N (fun b => ⟨b.1, b.2, rfl⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, b, hbB, rfl⟩
    exact ⟨⟨b, hbB⟩, rfl⟩
  have hrange_card : Nat.card f.range = Nat.card N := by
    rw [MonoidHom.range_eq_top.mpr hf_surj, Subgroup.card_top]
  have hker_card : Nat.card f.ker = Nat.card A := by
    refine Nat.card_congr
      { toFun := fun u => ⟨u.1.1, (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val u.2)⟩
        invFun := fun a =>
          ⟨⟨a.1, hAB a.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff _).mpr a.2)⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
  have hmul : f.ker.index * Nat.card f.ker = Nat.card B := f.ker.index_mul_card
  rw [Subgroup.index_ker, hrange_card, hker_card, mul_comm] at hmul
  exact hmul

private theorem telescoping_step_card {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) [A.Normal] (hAB : A ≤ B) (g : G) :
    Nat.card (B ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) *
      (Subgroup.centralizer ({QuotientGroup.mk' A g} : Set (G ⧸ A))).relIndex
        (B.map (QuotientGroup.mk' A)) ≤
    Nat.card (A ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) *
      Nat.card (B.map (QuotientGroup.mk' A)) := by
  let Cg : Subgroup G := Subgroup.centralizer ({g} : Set G)
  let π : G →* G ⧸ A := QuotientGroup.mk' A
  let N : Subgroup (G ⧸ A) := B.map π
  let Cq : Subgroup (G ⧸ A) := Subgroup.centralizer ({π g} : Set (G ⧸ A))
  let f : (B ⊓ Cg : Subgroup G) →* Cq.subgroupOf N :=
    { toFun := fun x =>
        ⟨⟨π x.1, ⟨x.1, x.2.1, rfl⟩⟩, by
          change π x.1 ∈ Cq
          rw [Subgroup.mem_centralizer_iff]
          intro m hm
          rw [Set.mem_singleton_iff.mp hm]
          have hxg : g * x.1 = x.1 * g :=
            (Subgroup.mem_centralizer_iff.mp x.2.2) g (Set.mem_singleton g)
          calc
            π g * π x.1 = π (g * x.1) := (map_mul π g x.1).symm
            _ = π (x.1 * g) := by rw [hxg]
            _ = π x.1 * π g := map_mul π x.1 g⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp }
  have hrange_le : Nat.card f.range ≤ Nat.card (Cq.subgroupOf N) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hker_card : Nat.card f.ker = Nat.card (A ⊓ Cg : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun u =>
          ⟨u.1.1,
            ⟨(QuotientGroup.eq_one_iff _).mp (congrArg (fun z : Cq.subgroupOf N => z.1.1) u.2),
              u.1.2.2⟩⟩
        invFun := fun v =>
          ⟨⟨v.1, ⟨hAB v.2.1, v.2.2⟩⟩, by
            ext
            exact (QuotientGroup.eq_one_iff _).mpr v.2.1⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
  have hBC_card : Nat.card (B ⊓ Cg : Subgroup G) ≤
      Nat.card (Cq.subgroupOf N) * Nat.card (A ⊓ Cg : Subgroup G) := by
    have hmul : f.ker.index * Nat.card f.ker = Nat.card (B ⊓ Cg : Subgroup G) :=
      f.ker.index_mul_card
    rw [Subgroup.index_ker, hker_card] at hmul
    rw [← hmul]
    exact Nat.mul_le_mul_right _ hrange_le
  have hN_mul : (Cq.subgroupOf N).index * Nat.card (Cq.subgroupOf N) = Nat.card N :=
    (Cq.subgroupOf N).index_mul_card
  change Nat.card (B ⊓ Cg : Subgroup G) * (Cq.subgroupOf N).index ≤
    Nat.card (A ⊓ Cg : Subgroup G) * Nat.card N
  calc
    Nat.card (B ⊓ Cg : Subgroup G) * (Cq.subgroupOf N).index
        ≤ (Nat.card (Cq.subgroupOf N) * Nat.card (A ⊓ Cg : Subgroup G)) *
            (Cq.subgroupOf N).index :=
      Nat.mul_le_mul_right _ hBC_card
    _ = Nat.card (A ⊓ Cg : Subgroup G) *
          ((Cq.subgroupOf N).index * Nat.card (Cq.subgroupOf N)) := by ring
    _ = Nat.card (A ⊓ Cg : Subgroup G) * Nat.card N := by rw [hN_mul]

private theorem finset_inf_normal {G ι : Type*} [Group G]
    (s : Finset ι) (C : ι → Subgroup G) (hC : ∀ i ∈ s, (C i).Normal) :
    (s.inf C).Normal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    infer_instance
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    have : (C i).Normal := hC i (Finset.mem_insert_self i s)
    have : (s.inf C).Normal := ih (fun j hj => hC j (Finset.mem_insert_of_mem hj))
    infer_instance

private theorem finset_inf_index_le {G ι : Type*} [Group G]
    (s : Finset ι) (C : ι → Subgroup G) (b : ℕ)
    (hC : ∀ i ∈ s, (C i).index ≤ b) :
    (s.inf C).index ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hi, pow_succ']
    have hi_le : (C i).index ≤ b := hC i (Finset.mem_insert_self i s)
    have hs_le : (s.inf C).index ≤ b ^ s.card :=
      ih (fun j hj => hC j (Finset.mem_insert_of_mem hj))
    exact Subgroup.index_inf_le.trans (Nat.mul_le_mul hi_le hs_le)

/-- Chief-series nilpotent normal reduction (zero CFSG): every finite group `G` with
`HasNoncommutingBound G n` (`1 ≤ n`) admits a normal nilpotent subgroup `F ⊴ G` whose index
satisfies `F.index ≤ 2 ^ (C * (Nat.log 2 n + 2) ^ 5)` for a universal constant `C` (specifically,
we export the clean uniform existence theorem below). -/
theorem exists_nilpotent_normal_index_bound :
    ∃ C : ℕ, ∀ (G : Type) [Group G] [Fintype G] (n : ℕ),
      1 ≤ n → HasNoncommutingBound G n →
      ∃ (F : Subgroup G), F.Normal ∧ Group.IsNilpotent F ∧
        F.index ≤ 2 ^ (C * (Nat.log 2 n + 2) ^ 5) := by
  refine ⟨144, ?_⟩
  intro G _ _ n hn hG
  classical
  let r : ℕ := 4 * n ^ 2
  have hr4 : 4 ≤ r := by
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    dsimp only [r]
    omega
  have hr_bound : ∀ g : G, (Subgroup.centralizer ({g} : Set G)).index ≤ r :=
    fun g => centralizer_index_le_four_sq hn hG g
  obtain ⟨L, K, hK0, hKL, hKnorm, hKmono, hKstep⟩ :=
    exists_normal_chain_from (G := G) (Nat.card (commutator G) - Nat.card (⊥ : Subgroup G))
      ⊥ inferInstance bot_le rfl
  have : ∀ i : ℕ, (K i).Normal := hKnorm
  let π : (i : ℕ) → G →* G ⧸ K i := fun i => QuotientGroup.mk' (K i)
  let N : (i : ℕ) → Subgroup (G ⧸ K i) := fun i => (K (i + 1)).map (π i)
  have hNnorm : ∀ i : ℕ, (N i).Normal := fun i =>
    Subgroup.Normal.map (hKnorm (i + 1)) (π i) (QuotientGroup.mk'_surjective (K i))
  have : ∀ i : ℕ, (N i).Normal := hNnorm
  let idxStep : ℕ → G → ℕ := fun i g =>
    (Subgroup.centralizer ({π i g} : Set (G ⧸ K i))).relIndex (N i)
  have htele : ∀ (g : G) (j : ℕ),
      Nat.card (K j ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) *
        (∏ i ∈ Finset.range j, idxStep i g) ≤ Nat.card (K j) := by
    intro g j
    induction j with
    | zero =>
      rw [Finset.range_zero, Finset.prod_empty, mul_one, hK0, bot_inf_eq]
    | succ j ih =>
      rw [Finset.range_add_one, Finset.prod_insert Finset.notMem_range_self]
      have hstep_j := telescoping_step_card (K j) (K (j + 1)) (hKmono j) g
      have hcard_j := card_quotient_step (K j) (K (j + 1)) (hKmono j)
      calc
        Nat.card (K (j + 1) ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) *
            (idxStep j g * ∏ i ∈ Finset.range j, idxStep i g)
            = (Nat.card (K (j + 1) ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) *
                idxStep j g) * (∏ i ∈ Finset.range j, idxStep i g) := by ring
        _ ≤ (Nat.card (K j ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) *
              Nat.card (N j)) * (∏ i ∈ Finset.range j, idxStep i g) :=
          Nat.mul_le_mul_right _ hstep_j
        _ = (Nat.card (K j ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) *
              (∏ i ∈ Finset.range j, idxStep i g)) * Nat.card (N j) := by ring
        _ ≤ Nat.card (K j) * Nat.card (N j) := Nat.mul_le_mul_right _ ih
        _ = Nat.card (K (j + 1)) := hcard_j
  have hprod_le_r : ∀ g : G, ∏ i ∈ Finset.range L, idxStep i g ≤ r := by
    intro g
    let Cg := Subgroup.centralizer ({g} : Set G)
    have hL := htele g L
    have hKL_mul : Cg.relIndex (K L) * Nat.card (K L ⊓ Cg : Subgroup G) = Nat.card (K L) := by
      have hsub_eq : Nat.card (Cg.subgroupOf (K L)) = Nat.card (K L ⊓ Cg : Subgroup G) := by
        refine Nat.card_congr
          { toFun := fun u => ⟨u.1.1, ⟨u.1.2, u.2⟩⟩
            invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
            left_inv := fun _ => by ext; rfl
            right_inv := fun _ => by ext; rfl }
      rw [← hsub_eq]
      exact (Cg.subgroupOf (K L)).index_mul_card
    have hpos : 0 < Nat.card (K L ⊓ Cg : Subgroup G) := Nat.card_pos
    have hprod_le_rel : ∏ i ∈ Finset.range L, idxStep i g ≤ Cg.relIndex (K L) := by
      nlinarith only [hL, hKL_mul, hpos]
    exact hprod_le_rel.trans ((relIndex_le_index_finite Cg (K L)).trans (hr_bound g))
  let Csub : ℕ → Subgroup G := fun i =>
    (Subgroup.centralizer (N i : Set (G ⧸ K i))).comap (π i)
  have hCsub_iff_idx1 : ∀ (i : ℕ) (g : G), g ∈ Csub i ↔ idxStep i g = 1 := by
    intro i g
    change π i g ∈ Subgroup.centralizer (N i : Set (G ⧸ K i)) ↔
      (Subgroup.centralizer ({π i g} : Set (G ⧸ K i))).relIndex (N i) = 1
    rw [Subgroup.relIndex_eq_one, Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact (h y hy).symm
    · intro h y hy
      exact ((Subgroup.mem_centralizer_iff.mp (h hy)) (π i g) (Set.mem_singleton _)).symm
  have hidxStep_pos : ∀ (i : ℕ) (g : G), 1 ≤ idxStep i g := by
    intro i g
    change 1 ≤ ((Subgroup.centralizer ({π i g} : Set (G ⧸ K i))).subgroupOf (N i)).index
    exact Nat.pos_of_ne_zero
      ((Subgroup.centralizer ({π i g} : Set (G ⧸ K i))).subgroupOf (N i)).index_ne_zero_of_finite
  let NC : Finset ℕ := (Finset.range L).filter (fun i =>
    ¬ (N i ≤ Subgroup.center (G ⧸ K i)))
  have hCsub_ne_top_of_NC : ∀ i ∈ NC, Csub i ≠ ⊤ := by
    intro i hi htop
    have hnotZ : ¬ (N i ≤ Subgroup.center (G ⧸ K i)) := (Finset.mem_filter.mp hi).2
    apply hnotZ
    intro y hy
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (K i) q
    have hgC : g ∈ Csub i := by
      rw [htop]
      exact Subgroup.mem_top g
    exact ((Subgroup.mem_centralizer_iff.mp hgC) y hy).symm
  have hNC_card : NC.card ≤ 2 * Nat.log 2 r := by
    have hrow : ∀ i ∈ NC,
        Fintype.card G ≤ 2 * (Finset.univ.filter (fun g : G => g ∉ Csub i)).card := by
      intro i hi
      have hidx2 : 2 ≤ (Csub i).index :=
        Subgroup.one_lt_index_of_ne_top (hCsub_ne_top_of_NC i hi)
      let fIn : Finset G := Finset.univ.filter (fun g : G => g ∈ Csub i)
      let fOut : Finset G := Finset.univ.filter (fun g : G => g ∉ Csub i)
      have hfIn_card : fIn.card = Nat.card (Csub i) := by
        rw [Nat.card_eq_fintype_card]
        change fIn.card = Fintype.card {g : G // g ∈ Csub i}
        rw [Fintype.card_subtype]
      have h2fIn : 2 * fIn.card ≤ Fintype.card G := by
        have hmul : (Csub i).index * fIn.card = Fintype.card G := by
          rw [hfIn_card, ← Nat.card_eq_fintype_card]
          exact (Csub i).index_mul_card
        calc
          2 * fIn.card ≤ (Csub i).index * fIn.card := Nat.mul_le_mul_right _ hidx2
          _ = Fintype.card G := hmul
      have hfOut_eq : fOut = Finset.univ \ fIn := by
        ext g
        simp [fIn, fOut]
      have hpart : fIn.card + fOut.card = Fintype.card G := by
        have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ fIn)
        rw [Finset.card_univ, ← hfOut_eq] at hsub
        omega
      dsimp only [fOut] at hpart
      omega
    have hcol : ∀ g : G, (NC.filter (fun i => g ∉ Csub i)).card ≤ Nat.log 2 r := by
      intro g
      let Sg : Finset ℕ := NC.filter (fun i => g ∉ Csub i)
      have hSg_sub : Sg ⊆ Finset.range L :=
        (Finset.filter_subset _ NC).trans (Finset.filter_subset _ (Finset.range L))
      have h2_le_step : ∀ i ∈ Sg, 2 ≤ idxStep i g := by
        intro i hi
        have hnot : g ∉ Csub i := (Finset.mem_filter.mp hi).2
        have hne1 : idxStep i g ≠ 1 := fun h1 => hnot ((hCsub_iff_idx1 i g).mpr h1)
        have hge1 : 1 ≤ idxStep i g := hidxStep_pos i g
        omega
      have hpow_le : 2 ^ Sg.card ≤ r := by
        calc
          2 ^ Sg.card = ∏ _i ∈ Sg, 2 := (Finset.prod_const 2).symm
          _ ≤ ∏ i ∈ Sg, idxStep i g := Finset.prod_le_prod h2_le_step
          _ ≤ ∏ i ∈ Finset.range L, idxStep i g :=
            Finset.prod_le_prod_of_subset_of_one_le hSg_sub (fun i _ _ => hidxStep_pos i g)
          _ ≤ r := hprod_le_r g
      exact Nat.le_log_of_pow_le (by norm_num) hpow_le
    have hdouble :
        ∑ i ∈ NC, (Finset.univ.filter (fun g : G => g ∉ Csub i)).card =
          ∑ g : G, (NC.filter (fun i => g ∉ Csub i)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h1 : NC.card * Fintype.card G ≤ (2 * Nat.log 2 r) * Fintype.card G := by
      calc
        NC.card * Fintype.card G
            = ∑ _i ∈ NC, Fintype.card G := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ NC, 2 * (Finset.univ.filter (fun g : G => g ∉ Csub i)).card :=
          Finset.sum_le_sum hrow
        _ = 2 * ∑ i ∈ NC, (Finset.univ.filter (fun g : G => g ∉ Csub i)).card :=
          (Finset.mul_sum _ _ _).symm
        _ = 2 * ∑ g : G, (NC.filter (fun i => g ∉ Csub i)).card := by rw [hdouble]
        _ ≤ 2 * ∑ _g : G, Nat.log 2 r :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun g _ => hcol g))
        _ = (2 * Nat.log 2 r) * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
    have hGpos : 0 < Fintype.card G := Fintype.card_pos
    nlinarith only [h1, hGpos]
  have hCsub_ker : ∀ i : ℕ,
      ∃ (M : Type) (_ : Group M) (_ : Finite M) (α : G →* MulAut M),
        Nat.card M = Nat.card (N i) ∧ Csub i = α.ker := by
    intro i
    let α : G →* MulAut (N i) := (MulAut.conjNormal : G ⧸ K i →* MulAut (N i)).comp (π i)
    refine ⟨N i, inferInstance, inferInstance, α, rfl, ?_⟩
    have hker_conj := OAI.PolycyclicRecognition.conjugation_ker_eq_centralizer (N i)
    ext g
    change g ∈ (Subgroup.centralizer (N i : Set (G ⧸ K i))).comap (π i) ↔ g ∈ α.ker
    rw [← hker_conj]
    rfl
  have hCsub_norm : ∀ i : ℕ, (Csub i).Normal := by
    intro i
    obtain ⟨M, _, _, α, -, hker⟩ := hCsub_ker i
    rw [hker]
    exact α.normal_ker
  have hCsub_idx_aut : ∀ i : ℕ,
      (Csub i).index ≤ (Nat.card (N i)) ^ Nat.log 2 (Nat.card (N i)) := by
    intro i
    obtain ⟨M, _, _, α, hMcard, hker⟩ := hCsub_ker i
    rw [hker, Subgroup.index_ker, ← hMcard]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans card_mulAut_le
  let t : ℕ := Nat.log 2 n + 2
  have ht2 : 2 ≤ t := by
    dsimp only [t]
    omega
  have hr_le_pow : r ≤ 2 ^ (2 * t) := by
    have hn_le : n ≤ 2 ^ (Nat.log 2 n + 1) :=
      Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
    calc
      r = 2 ^ 2 * n ^ 2 := by dsimp only [r]; ring
      _ ≤ 2 ^ 2 * (2 ^ (Nat.log 2 n + 1)) ^ 2 :=
        Nat.mul_le_mul_left (2 ^ 2) (Nat.pow_le_pow_left hn_le 2)
      _ = 2 ^ (2 * t) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        dsimp only [t]
        ring
  have hlog_r : Nat.log 2 r ≤ 2 * t := by
    calc
      Nat.log 2 r ≤ Nat.log 2 (2 ^ (2 * t)) := Nat.log_mono_right hr_le_pow
      _ = 2 * t := Nat.log_pow (by norm_num) (2 * t)
  have hNC_le_4t : NC.card ≤ 4 * t := by omega
  have hCsub_bound_NC : ∀ i ∈ NC, (Csub i).index ≤ 2 ^ (36 * t ^ 4) := by
    intro i hi
    have hi_lt : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    let : Fintype (G ⧸ K i) := Fintype.ofFinite (G ⧸ K i)
    have hnotZ : ¬ (N i ≤ Subgroup.center (G ⧸ K i)) := (Finset.mem_filter.mp hi).2
    have hQi_r : ∀ q : G ⧸ K i, (Subgroup.centralizer ({q} : Set (G ⧸ K i))).index ≤ r := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (K i) q
      exact (quotient_centralizer_index_le (K i) g).trans (hr_bound g)
    have hNi_ne : N i ≠ ⊥ := by
      obtain ⟨hKlt, -⟩ := hKstep i hi_lt
      obtain ⟨x, hx1, hx0⟩ := SetLike.exists_of_lt hKlt
      intro hbot
      have hxN : π i x ∈ (⊥ : Subgroup (G ⧸ K i)) := by
        rw [← hbot]
        exact ⟨x, hx1, rfl⟩
      rw [Subgroup.mem_bot] at hxN
      exact hx0 ((QuotientGroup.eq_one_iff _).mp hxN)
    have hNi_min : ∀ M : Subgroup (G ⧸ K i), M.Normal → M ≤ N i → M = ⊥ ∨ M = N i := by
      intro M hMnorm hMle
      obtain ⟨-, hminK⟩ := hKstep i hi_lt
      let M₀ : Subgroup G := M.comap (π i)
      have hM₀_norm : M₀.Normal :=
        ⟨fun x hx g => by
          change π i (g * x * g⁻¹) ∈ M
          rw [map_mul, map_mul, map_inv]
          exact hMnorm.conj_mem (π i x) hx (π i g)⟩
      have hKi_le_M₀ : K i ≤ M₀ := by
        intro x hx
        change π i x ∈ M
        have h1 : π i x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
        rw [h1]
        exact M.one_mem
      have hM₀_le_Ki1 : M₀ ≤ K (i + 1) := by
        intro x hx
        have hπx : π i x ∈ N i := hMle hx
        rcases hπx with ⟨y, hyK, hyx⟩
        have hker : y⁻¹ * x ∈ K i := by
          apply (QuotientGroup.eq_one_iff _).mp
          change π i (y⁻¹ * x) = 1
          rw [map_mul, map_inv, hyx, inv_mul_cancel]
        have hy_in : y * (y⁻¹ * x) ∈ K (i + 1) :=
          (K (i + 1)).mul_mem hyK ((hKmono i) hker)
        rwa [mul_inv_cancel_left] at hy_in
      have hmap_M₀ : M₀.map (π i) = M :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (K i)) M
      rcases hminK M₀ hM₀_norm hKi_le_M₀ hM₀_le_Ki1 with h1 | h2
      · left
        rw [← hmap_M₀, h1, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      · right
        rw [← hmap_M₀, h2]
    have hNi_card1 : Nat.card (N i) ≤ r ^ (Nat.log 2 r + 1) :=
      minimal_normal_card_le (by omega) hQi_r (N i) hNi_ne hNi_min hnotZ
    have hlog_r1 : Nat.log 2 r + 1 ≤ 3 * t := by omega
    have hNi_card : Nat.card (N i) ≤ 2 ^ (6 * t ^ 2) := by
      calc
        Nat.card (N i) ≤ r ^ (Nat.log 2 r + 1) := hNi_card1
        _ ≤ (2 ^ (2 * t)) ^ (Nat.log 2 r + 1) := Nat.pow_le_pow_left hr_le_pow _
        _ ≤ (2 ^ (2 * t)) ^ (3 * t) := Nat.pow_le_pow_right (by positivity) hlog_r1
        _ = 2 ^ (6 * t ^ 2) := by
          rw [← pow_mul]
          congr 1
          ring
    have hlog_Ni : Nat.log 2 (Nat.card (N i)) ≤ 6 * t ^ 2 := by
      calc
        Nat.log 2 (Nat.card (N i)) ≤ Nat.log 2 (2 ^ (6 * t ^ 2)) :=
          Nat.log_mono_right hNi_card
        _ = 6 * t ^ 2 := Nat.log_pow (by norm_num) _
    calc
      (Csub i).index ≤ (Nat.card (N i)) ^ Nat.log 2 (Nat.card (N i)) := hCsub_idx_aut i
      _ ≤ (2 ^ (6 * t ^ 2)) ^ Nat.log 2 (Nat.card (N i)) :=
        Nat.pow_le_pow_left hNi_card _
      _ ≤ (2 ^ (6 * t ^ 2)) ^ (6 * t ^ 2) :=
        Nat.pow_le_pow_right (by positivity) hlog_Ni
      _ = 2 ^ (36 * t ^ 4) := by
        rw [← pow_mul]
        congr 1
        ring
  let F : Subgroup G := NC.inf Csub
  have hF_norm : F.Normal := finset_inf_normal NC Csub (fun i _ => hCsub_norm i)
  have hF_idx : F.index ≤ 2 ^ (144 * t ^ 5) := by
    calc
      F.index ≤ (2 ^ (36 * t ^ 4)) ^ NC.card :=
        finset_inf_index_le NC Csub (2 ^ (36 * t ^ 4)) hCsub_bound_NC
      _ ≤ (2 ^ (36 * t ^ 4)) ^ (4 * t) :=
        Nat.pow_le_pow_right (by positivity) hNC_le_4t
      _ = 2 ^ (144 * t ^ 5) := by
        rw [← pow_mul]
        congr 1
        ring
  have hF_comm_step : ∀ i < L, ⁅K (i + 1), F⁆ ≤ K i := by
    intro i hi
    rw [Subgroup.commutator_le]
    intro x hx f hf
    apply (QuotientGroup.eq_one_iff _).mp
    change π i ⁅x, f⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have hπx : π i x ∈ N i := ⟨x, hx, rfl⟩
    by_cases hiNC : i ∈ NC
    · have hfC : f ∈ Csub i := (Finset.inf_le hiNC : F ≤ Csub i) hf
      exact (Subgroup.mem_centralizer_iff.mp hfC) (π i x) hπx
    · have hZ : N i ≤ Subgroup.center (G ⧸ K i) := by
        by_contra hnotZ
        exact hiNC (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnotZ⟩)
      exact ((Subgroup.mem_center_iff.mp (hZ hπx)) (π i f)).symm
  have hF_lcs : ∀ j ≤ L, F.lowerCentralSeries (j + 1) ≤ K (L - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, hKL,
        commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    | succ j ih =>
      intro hj1
      have hj_le : j ≤ L := Nat.le_of_succ_le hj1
      have hsub_lt : L - (j + 1) < L := by omega
      have hsub_eq : (L - (j + 1)) + 1 = L - j := by omega
      rw [Subgroup.lowerCentralSeries_succ]
      calc
        ⁅F.lowerCentralSeries (j + 1), F⁆ ≤ ⁅K (L - j), F⁆ :=
          Subgroup.commutator_mono_left (ih hj_le)
        _ = ⁅K ((L - (j + 1)) + 1), F⁆ := by rw [hsub_eq]
        _ ≤ K (L - (j + 1)) := hF_comm_step (L - (j + 1)) hsub_lt
  have hF_nilp : Group.IsNilpotent F := by
    rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
    refine ⟨L + 1, le_bot_iff.mp ?_⟩
    have hL := hF_lcs L le_rfl
    rwa [Nat.sub_self, hK0] at hL
  exact ⟨F, hF_norm, hF_nilp, hF_idx⟩

end NilpotentNormalReduction

end JSP000125
