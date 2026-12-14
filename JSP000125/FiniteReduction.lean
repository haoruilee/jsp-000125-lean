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
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# JSP-000125 (Erdős Problem #117): B. H. Neumann Center Reduction and Finite `Type 0` Reduction

This module establishes:
1. Small-`n` cases (`n = 0, 1, 2`) for `HasNoncommutingBound` and `erdos117H`.
2. B. H. Neumann's theorem (1976): every group `G` satisfying `HasNoncommutingBound G n` has
   finite-index center (`center_finiteIndex_of_hasNoncommutingBound`), proved via a self-contained
   finite 2-color Ramsey argument for finite-index centralizers followed by greedy pair extraction.
3. Reduction from an arbitrary group `G : Type u` with `HasNoncommutingBound G n` to a finite group
   `H : Type 0` preserving `HasNoncommutingBound` and lifting abelian subgroup covers
   (`exists_finite_type0_reduction`).
4. Universe independence `erdos117H.{u} n = erdos117H.{0} n` (`erdos117H_univ_eq`).
-/

namespace JSP000125

open scoped commutatorElement

/-! ### Small values of `n` -/

theorem not_hasNoncommutingBound_zero {G : Type*} [Group G] :
    ¬ HasNoncommutingBound G 0 := by
  intro hG
  have h := hG {(1 : G)} (by
    intro x hx y hy hne
    simp only [Finset.mem_singleton] at hx hy
    exact (hne (hx.trans hy.symm)).elim)
  simp at h

theorem isAbelian_of_hasNoncommutingBound_le_two {G : Type*} [Group G] {n : ℕ}
    (hn : n ≤ 2) (hG : HasNoncommutingBound G n) :
    ∀ x y : G, x * y = y * x := by
  classical
  intro x y
  by_contra hxy
  have hx_ne_y : x ≠ y := fun h => hxy (by rw [h])
  have hx_ne_xy : x ≠ x * y := by
    intro h
    have hy1 : y = 1 := mul_left_cancel (a := x) (by simpa using h.symm)
    exact hxy (by simp [hy1])
  have hy_ne_xy : y ≠ x * y := by
    intro h
    have hx1 : x = 1 := mul_right_cancel (b := y) (by simpa using h.symm)
    exact hxy (by simp [hx1])
  have hx_nc_xy : x * (x * y) ≠ (x * y) * x := by
    intro h
    apply hxy
    exact mul_left_cancel (by simpa only [mul_assoc] using h)
  have hy_nc_xy : y * (x * y) ≠ (x * y) * y := by
    intro h
    apply hxy
    exact mul_right_cancel (by simpa only [mul_assoc] using h.symm)
  let F : Finset G := {x, y, x * y}
  have hx_mem : x ∉ ({y, x * y} : Finset G) := by
    simp [hx_ne_y, hx_ne_xy]
  have hy_mem : y ∉ ({x * y} : Finset G) := by
    simp [hy_ne_xy]
  have hcard : F.card = 3 := by
    simp only [F, Finset.card_insert_of_notMem hx_mem, Finset.card_insert_of_notMem hy_mem,
      Finset.card_singleton]
  have hF_nc : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a * b ≠ b * a := by
    intro a ha b hb hab
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hxy
    · exact hx_nc_xy
    · exact Ne.symm hxy
    · exact (hab rfl).elim
    · exact hy_nc_xy
    · exact Ne.symm hx_nc_xy
    · exact Ne.symm hy_nc_xy
    · exact (hab rfl).elim
  have hle : F.card ≤ n := hG F hF_nc
  omega

/-! ### Finite 2-color Ramsey lemma and finite-index centralizers -/

private def ramseyNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | p + 1, q + 1 => ramseyNum p (q + 1) + ramseyNum (p + 1) q

private lemma ramseyNum_pos (p q : ℕ) : 1 ≤ ramseyNum p q := by
  match p, q with
  | 0, _ => simp [ramseyNum]
  | _ + 1, 0 => simp [ramseyNum]
  | p + 1, q + 1 =>
    have h1 := ramseyNum_pos p (q + 1)
    have h2 := ramseyNum_pos (p + 1) q
    simp only [ramseyNum]
    omega

private lemma finset_ramsey {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (hR : ∀ x y, R x y → R y x) :
    ∀ (p q : ℕ) (S : Finset α), ramseyNum p q ≤ S.card →
      (∃ A ⊆ S, A.card = p + 1 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y) ∨
      (∃ B ⊆ S, B.card = q + 1 ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y)
  | 0, _, S, hS => by
    simp only [ramseyNum] at hS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hS)
    refine Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
    intro x hx y hy hne
    simp only [Finset.mem_singleton] at hx hy
    exact (hne (hx.trans hy.symm)).elim
  | _ + 1, 0, S, hS => by
    simp only [ramseyNum] at hS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hS)
    refine Or.inr ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
    intro x hx y hy hne
    simp only [Finset.mem_singleton] at hx hy
    exact (hne (hx.trans hy.symm)).elim
  | p + 1, q + 1, S, hS => by
    classical
    simp only [ramseyNum] at hS
    have hp1 : 1 ≤ ramseyNum p (q + 1) := ramseyNum_pos p (q + 1)
    have hq1 : 1 ≤ ramseyNum (p + 1) q := ramseyNum_pos (p + 1) q
    have hS_pos : 0 < S.card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hS_pos
    let S' := S.erase v
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
    let S₁ := S'.filter (fun x => R v x)
    let S₂ := S'.filter (fun x => ¬ R v x)
    have hsum : S₁.card + S₂.card = S'.card :=
      S'.card_filter_add_card_filter_not (fun x => R v x)
    have hsplit : ramseyNum p (q + 1) ≤ S₁.card ∨ ramseyNum (p + 1) q ≤ S₂.card := by
      omega
    rcases hsplit with h1 | h2
    · rcases finset_ramsey hR p (q + 1) S₁ h1 with ⟨A, hAS₁, hAcard, hAR⟩ | ⟨B, hBS₁, hBcard, hBR⟩
      · have hvA : v ∉ A := fun hva =>
          Finset.notMem_erase v S (Finset.filter_subset _ _ (hAS₁ hva))
        refine Or.inl ⟨insert v A, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hv
            (hAS₁.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)))
        · rw [Finset.card_insert_of_notMem hvA, hAcard]
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with rfl | hxA <;>
            rcases Finset.mem_insert.mp hy with rfl | hyA
          · exact (hne rfl).elim
          · exact (Finset.mem_filter.mp (hAS₁ hyA)).2
          · exact hR _ _ (Finset.mem_filter.mp (hAS₁ hxA)).2
          · exact hAR x hxA y hyA hne
      · exact Or.inr ⟨B,
          hBS₁.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hBcard, hBR⟩
    · rcases finset_ramsey hR (p + 1) q S₂ h2 with ⟨A, hAS₂, hAcard, hAR⟩ | ⟨B, hBS₂, hBcard, hBR⟩
      · exact Or.inl ⟨A,
          hAS₂.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hAcard, hAR⟩
      · have hvB : v ∉ B := fun hvb =>
          Finset.notMem_erase v S (Finset.filter_subset _ _ (hBS₂ hvb))
        refine Or.inr ⟨insert v B, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hv
            (hBS₂.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)))
        · rw [Finset.card_insert_of_notMem hvB, hBcard]
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with rfl | hxB <;>
            rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact (hne rfl).elim
          · exact (Finset.mem_filter.mp (hBS₂ hyB)).2
          · intro hRxy
            exact (Finset.mem_filter.mp (hBS₂ hxB)).2 (hR _ _ hRxy)
          · exact hBR x hxB y hyB hne

private lemma centralizer_singleton_finiteIndex {G : Type*} [Group G] {n : ℕ}
    (hG : HasNoncommutingBound G n) (g : G) :
    (Subgroup.centralizer ({g} : Set G)).FiniteIndex := by
  classical
  let C := Subgroup.centralizer ({g} : Set G)
  suffices hfin : Finite (G ⧸ C) by
    exact @Subgroup.finiteIndex_of_finite_quotient G _ C hfin
  by_contra hinf
  have : Infinite (G ⧸ C) := not_finite_iff_infinite.mp hinf
  obtain ⟨Q, hQcard⟩ := Infinite.exists_subset_card_eq (G ⧸ C) (ramseyNum n n)
  let S : Finset G := Q.image Quotient.out
  have hScard : S.card = ramseyNum n n := by
    rw [Finset.card_image_of_injective Q Quotient.out_injective, hQcard]
  have hsymm : ∀ x y : G, x * y ≠ y * x → y * x ≠ x * y := fun _ _ h => Ne.symm h
  rcases finset_ramsey hsymm n n S hScard.symm.le with
    ⟨A, _, hAcard, hAnc⟩ | ⟨B, hBS, hBcard, hBcomm⟩
  · have hle : A.card ≤ n := hG A hAnc
    omega
  · let B' : Finset G := B.image (fun t => g * t)
    have hB'card : B'.card = n + 1 := by
      rw [Finset.card_image_of_injective B (mul_right_injective g), hBcard]
    have hB'nc : ∀ u ∈ B', ∀ v ∈ B', u ≠ v → u * v ≠ v * u := by
      intro u hu v hv huv hcomm_uv
      rcases Finset.mem_image.mp hu with ⟨t₁, ht₁B, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨t₂, ht₂B, rfl⟩
      have ht_ne : t₁ ≠ t₂ := fun h => huv (by rw [h])
      have ht_comm : t₁ * t₂ = t₂ * t₁ := by_contra (hBcomm t₁ ht₁B t₂ ht₂B ht_ne)
      have hinv_comm : t₂ * t₁⁻¹ = t₁⁻¹ * t₂ := by
        apply mul_left_cancel (a := t₁)
        calc
          t₁ * (t₂ * t₁⁻¹) = (t₁ * t₂) * t₁⁻¹ := (mul_assoc _ _ _).symm
          _ = (t₂ * t₁) * t₁⁻¹ := by rw [ht_comm]
          _ = t₂ := by simp
          _ = t₁ * (t₁⁻¹ * t₂) := by simp [← mul_assoc]
      have h1 : t₁ * (g * t₂) = t₂ * (g * t₁) :=
        mul_left_cancel (a := g) (by simpa only [mul_assoc] using hcomm_uv)
      have hmemC : t₁⁻¹ * t₂ ∈ C := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        apply mul_left_cancel (a := t₁)
        calc
          t₁ * ((t₁⁻¹ * t₂) * g) = t₂ * g := by simp [← mul_assoc]
          _ = (t₂ * (g * t₁)) * t₁⁻¹ := by simp [mul_assoc]
          _ = (t₁ * (g * t₂)) * t₁⁻¹ := by rw [h1]
          _ = t₁ * (g * (t₂ * t₁⁻¹)) := by simp [mul_assoc]
          _ = t₁ * (g * (t₁⁻¹ * t₂)) := by rw [hinv_comm]
      rcases Finset.mem_image.mp (hBS ht₁B) with ⟨q₁, _, hq₁⟩
      rcases Finset.mem_image.mp (hBS ht₂B) with ⟨q₂, _, hq₂⟩
      have hq_eq : (t₁ : G ⧸ C) = (t₂ : G ⧸ C) := QuotientGroup.eq.mpr hmemC
      have hout₁ : (q₁.out : G ⧸ C) = q₁ := Quotient.out_eq q₁
      have hout₂ : (q₂.out : G ⧸ C) = q₂ := Quotient.out_eq q₂
      have hq12 : q₁ = q₂ := by
        rw [← hout₁, ← hout₂, hq₁, hq₂]
        exact hq_eq
      exact ht_ne (by rw [← hq₁, ← hq₂, hq12])
    have hle : B'.card ≤ n := hG B' hB'nc
    omega

/-! ### B. H. Neumann's greedy pair argument -/

private lemma commute_list_map_prod {G α : Type*} [Group G] (f : α → G) (x : G) :
    ∀ (L : List α), (∀ u ∈ L, x * f u = f u * x) → x * (L.map f).prod = (L.map f).prod * x
  | [], _ => by simp
  | u :: L, h => by
    simp only [List.map_cons, List.prod_cons]
    have hu : x * f u = f u * x := h u (List.mem_cons.mpr (Or.inl rfl))
    have hL : x * (L.map f).prod = (L.map f).prod * x :=
      commute_list_map_prod f x L (fun v hv => h v (List.mem_cons.mpr (Or.inr hv)))
    calc
      x * (f u * (L.map f).prod) = (x * f u) * (L.map f).prod := (mul_assoc _ _ _).symm
      _ = (f u * x) * (L.map f).prod := by rw [hu]
      _ = f u * (x * (L.map f).prod) := mul_assoc _ _ _
      _ = f u * ((L.map f).prod * x) := by rw [hL]
      _ = (f u * (L.map f).prod) * x := (mul_assoc _ _ _).symm

private lemma extract_factor_commute {G : Type*} [Group G] {k : ℕ}
    (a b : Fin k → G)
    (h3 : ∀ i j : Fin k, i ≠ j → a i * b j = b j * a i)
    (h4 : ∀ i j : Fin k, b i * b j = b j * b i)
    (i : Fin k) :
    ∀ (L : List (Fin k)), L.Nodup → i ∈ L →
      ∃ P : G, (L.map b).prod = b i * P ∧ a i * P = P * a i
  | [], _, hi => by simp at hi
  | u :: L, hnodup, hi => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨huL, hL_nodup⟩
    rw [List.mem_cons] at hi
    by_cases hui : i = u
    · subst hui
      refine ⟨(L.map b).prod, rfl, ?_⟩
      apply commute_list_map_prod b (a i) L
      intro v hv
      exact h3 i v (fun hiv => huL (hiv ▸ hv))
    · have hiL : i ∈ L := hi.resolve_left hui
      obtain ⟨P₀, hP₀_eq, hP₀_comm⟩ := extract_factor_commute a b h3 h4 i L hL_nodup hiL
      refine ⟨b u * P₀, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, hP₀_eq]
        calc
          b u * (b i * P₀) = (b u * b i) * P₀ := (mul_assoc _ _ _).symm
          _ = (b i * b u) * P₀ := by rw [h4 u i]
          _ = b i * (b u * P₀) := mul_assoc _ _ _
      · calc
          a i * (b u * P₀) = (a i * b u) * P₀ := (mul_assoc _ _ _).symm
          _ = (b u * a i) * P₀ := by rw [h3 i u hui]
          _ = b u * (a i * P₀) := mul_assoc _ _ _
          _ = b u * (P₀ * a i) := by rw [hP₀_comm]
          _ = (b u * P₀) * a i := (mul_assoc _ _ _).symm

private lemma card_bound_of_pairwise_noncommuting_fin {G : Type*} [Group G] {n k : ℕ}
    (hG : HasNoncommutingBound G n) (a : Fin k → G)
    (h1 : ∀ i j : Fin k, i ≠ j → a i * a j ≠ a j * a i) :
    k ≤ n := by
  classical
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact h1 i j hne (by rw [hij])
  let F : Finset G := Finset.univ.image a
  have hcard : F.card = k := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  have hnc : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x * y ≠ y * x := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact h1 i j (fun hij => hxy (congrArg a hij))
  rw [← hcard]
  exact hG F hnc

private lemma neumann_step {G : Type*} [Group G] {n k : ℕ}
    (hG : HasNoncommutingBound G n)
    (a b : Fin k → G)
    (h1 : ∀ i j : Fin k, i ≠ j → a i * a j ≠ a j * a i)
    (h2 : ∀ i : Fin k, a i * b i ≠ b i * a i)
    (h3 : ∀ i j : Fin k, i ≠ j → a i * b j = b j * a i)
    (h4 : ∀ i j : Fin k, b i * b j = b j * b i) :
    (∃ C : Subgroup G, C.FiniteIndex ∧ IsAbelianSubgroup C) ∨
    (∃ (a' b' : Fin (k + 1) → G),
      (∀ i j, i ≠ j → a' i * a' j ≠ a' j * a' i) ∧
      (∀ i, a' i * b' i ≠ b' i * a' i) ∧
      (∀ i j, i ≠ j → a' i * b' j = b' j * a' i) ∧
      (∀ i j, b' i * b' j = b' j * b' i)) := by
  let Ca : Subgroup G := ⨅ i : Fin k, Subgroup.centralizer ({a i} : Set G)
  let Cb : Subgroup G := ⨅ i : Fin k, Subgroup.centralizer ({b i} : Set G)
  have : Ca.FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun i => centralizer_singleton_finiteIndex hG (a i))
  have : Cb.FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun i => centralizer_singleton_finiteIndex hG (b i))
  let C : Subgroup G := Ca ⊓ Cb
  by_cases hCab : IsAbelianSubgroup C
  · exact Or.inl ⟨C, inferInstance, hCab⟩
  · have hex : ∃ x ∈ C, ∃ y ∈ C, x * y ≠ y * x := by
      by_contra hno
      apply hCab
      intro x hx y hy
      by_contra hxy
      exact hno ⟨x, hx, y, hy, hxy⟩
    obtain ⟨x, hxC, y, hyC, hxy⟩ := hex
    have hx_a : ∀ i : Fin k, x * a i = a i * x := fun i =>
      Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_iInf.mp hxC.1 i)
    have hx_b : ∀ i : Fin k, x * b i = b i * x := fun i =>
      Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_iInf.mp hxC.2 i)
    have hy_a : ∀ i : Fin k, y * a i = a i * y := fun i =>
      Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_iInf.mp hyC.1 i)
    have hy_b : ∀ i : Fin k, y * b i = b i * y := fun i =>
      Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_iInf.mp hyC.2 i)
    let B_prod : G := ((List.finRange k).map b).prod
    let a_new : G := x * B_prod
    let b_new : G := y
    let a' : Fin (k + 1) → G := Fin.cases a_new a
    let b' : Fin (k + 1) → G := Fin.cases b_new b
    have ha_nc_new : ∀ i : Fin k, a i * a_new ≠ a_new * a i := by
      intro i hcomm
      obtain ⟨P, hP_eq, haP⟩ := extract_factor_commute a b h3 h4 i (List.finRange k)
        (List.nodup_finRange k) (List.mem_finRange i)
      have hB_eq : B_prod = b i * P := hP_eq
      dsimp only [a_new] at hcomm
      rw [hB_eq] at hcomm
      have hL : a i * (x * (b i * P)) = x * ((a i * b i) * P) := by
        calc
          a i * (x * (b i * P)) = (a i * x) * (b i * P) := (mul_assoc _ _ _).symm
          _ = (x * a i) * (b i * P) := by rw [← hx_a i]
          _ = x * ((a i * b i) * P) := by simp only [mul_assoc]
      have hR : (x * (b i * P)) * a i = x * ((b i * a i) * P) := by
        calc
          (x * (b i * P)) * a i = x * (b i * (P * a i)) := by simp only [mul_assoc]
          _ = x * (b i * (a i * P)) := by rw [← haP]
          _ = x * ((b i * a i) * P) := by simp only [mul_assoc]
      rw [hL, hR] at hcomm
      exact h2 i (mul_right_cancel (mul_left_cancel hcomm))
    refine Or.inr ⟨a', b', ?_, ?_, ?_, ?_⟩
    · intro i' j' hne
      induction i' using Fin.cases with
      | zero =>
        induction j' using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ j =>
          simpa only [a', Fin.cases_zero, Fin.cases_succ] using Ne.symm (ha_nc_new j)
      | succ i =>
        induction j' using Fin.cases with
        | zero =>
          simpa only [a', Fin.cases_zero, Fin.cases_succ] using ha_nc_new i
        | succ j =>
          have hij : i ≠ j := fun h => hne (congrArg Fin.succ h)
          simpa only [a', Fin.cases_succ] using h1 i j hij
    · intro i'
      induction i' using Fin.cases with
      | zero =>
        simp only [a', b', Fin.cases_zero, a_new, b_new]
        intro hcomm
        have hyB : y * B_prod = B_prod * y :=
          commute_list_map_prod b y (List.finRange k) (fun u _ => hy_b u)
        have hxyB : (x * y) * B_prod = (y * x) * B_prod := by
          calc
            (x * y) * B_prod = x * (y * B_prod) := mul_assoc _ _ _
            _ = x * (B_prod * y) := by rw [hyB]
            _ = (x * B_prod) * y := (mul_assoc _ _ _).symm
            _ = y * (x * B_prod) := hcomm
            _ = (y * x) * B_prod := (mul_assoc _ _ _).symm
        exact hxy (mul_right_cancel hxyB)
      | succ i =>
        simpa only [a', b', Fin.cases_succ] using h2 i
    · intro i' j' hne
      induction i' using Fin.cases with
      | zero =>
        induction j' using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ j =>
          simp only [a', b', Fin.cases_zero, Fin.cases_succ, a_new]
          have hbjB : b j * B_prod = B_prod * b j :=
            commute_list_map_prod b (b j) (List.finRange k) (fun u _ => h4 j u)
          calc
            (x * B_prod) * b j = x * (B_prod * b j) := mul_assoc _ _ _
            _ = x * (b j * B_prod) := by rw [← hbjB]
            _ = (x * b j) * B_prod := (mul_assoc _ _ _).symm
            _ = (b j * x) * B_prod := by rw [hx_b j]
            _ = b j * (x * B_prod) := mul_assoc _ _ _
      | succ i =>
        induction j' using Fin.cases with
        | zero =>
          simp only [a', b', Fin.cases_zero, Fin.cases_succ, b_new]
          exact (hy_a i).symm
        | succ j =>
          have hij : i ≠ j := fun h => hne (congrArg Fin.succ h)
          simpa only [a', b', Fin.cases_succ] using h3 i j hij
    · intro i' j'
      induction i' using Fin.cases with
      | zero =>
        induction j' using Fin.cases with
        | zero => simp only [b', Fin.cases_zero]
        | succ j => simpa only [b', Fin.cases_zero, Fin.cases_succ, b_new] using hy_b j
      | succ i =>
        induction j' using Fin.cases with
        | zero => simpa only [b', Fin.cases_zero, Fin.cases_succ, b_new] using (hy_b i).symm
        | succ j => simpa only [b', Fin.cases_succ] using h4 i j

private lemma exists_abelian_finiteIndex_aux {G : Type*} [Group G] {n : ℕ}
    (hG : HasNoncommutingBound G n) :
    ∀ (fuel k : ℕ), n - k ≤ fuel →
      ∀ (a b : Fin k → G),
        (∀ i j, i ≠ j → a i * a j ≠ a j * a i) →
        (∀ i, a i * b i ≠ b i * a i) →
        (∀ i j, i ≠ j → a i * b j = b j * a i) →
        (∀ i j, b i * b j = b j * b i) →
        ∃ C : Subgroup G, C.FiniteIndex ∧ IsAbelianSubgroup C
  | 0, k, hfuel, a, b, h1, h2, h3, h4 => by
    rcases neumann_step hG a b h1 h2 h3 h4 with hdone | ⟨a', _, h1', _, _, _⟩
    · exact hdone
    · have hk1 : k + 1 ≤ n := card_bound_of_pairwise_noncommuting_fin hG a' h1'
      omega
  | fuel + 1, k, hfuel, a, b, h1, h2, h3, h4 => by
    rcases neumann_step hG a b h1 h2 h3 h4 with hdone | ⟨a', b', h1', h2', h3', h4'⟩
    · exact hdone
    · have hk1 : k + 1 ≤ n := card_bound_of_pairwise_noncommuting_fin hG a' h1'
      exact exists_abelian_finiteIndex_aux hG fuel (k + 1) (by omega) a' b' h1' h2' h3' h4'

theorem center_finiteIndex_of_hasNoncommutingBound {G : Type*} [Group G] {n : ℕ}
    (hG : HasNoncommutingBound G n) :
    (Subgroup.center G).FiniteIndex := by
  obtain ⟨C, hC_fi, hC_ab⟩ := exists_abelian_finiteIndex_aux hG n 0 (Nat.sub_le n 0)
    Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  let : C.FiniteIndex := hC_fi
  let r : G ⧸ C → G := Quotient.out
  let Cr : Subgroup G := ⨅ q : G ⧸ C, Subgroup.centralizer ({r q} : Set G)
  have : Cr.FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun q => centralizer_singleton_finiteIndex hG (r q))
  let Z₀ : Subgroup G := C ⊓ Cr
  have hZ₀_le : Z₀ ≤ Subgroup.center G := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    let q : G ⧸ C := (g : G ⧸ C)
    have hq_eq : (r q : G ⧸ C) = (g : G ⧸ C) := Quotient.out_eq q
    have hc_mem : (r q)⁻¹ * g ∈ C := QuotientGroup.eq.mp hq_eq
    let c : G := (r q)⁻¹ * g
    have hg_eq : g = r q * c := by simp [c]
    have hzc : c * z = z * c := hC_ab hc_mem hz.1
    have hzr : r q * z = z * r q :=
      (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_iInf.mp hz.2 q)).symm
    calc
      g * z = (r q * c) * z := by rw [hg_eq]
      _ = r q * (c * z) := mul_assoc _ _ _
      _ = r q * (z * c) := by rw [hzc]
      _ = (r q * z) * c := (mul_assoc _ _ _).symm
      _ = (z * r q) * c := by rw [hzr]
      _ = z * (r q * c) := mul_assoc _ _ _
      _ = z * g := by rw [← hg_eq]
  exact Subgroup.finiteIndex_of_le (H := Z₀) hZ₀_le

/-! ### Universe-polymorphic commutator finiteness for central-by-finite groups -/

private lemma commutatorElement_center_mul_left_univ {G : Type*} [Group G]
    (z a b : G) (hz : z ∈ Subgroup.center G) :
    ⁅z * a, b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul]
  have hzb : ⁅z, b⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    ((Subgroup.mem_center_iff.mp hz b).symm)
  rw [hzb, mul_one, ← Subgroup.mem_center_iff.mp hz ⁅a, b⁆, mul_inv_cancel_right]

private lemma commutatorElement_center_mul_right_univ {G : Type*} [Group G]
    (z a b : G) (hz : z ∈ Subgroup.center G) :
    ⁅a, z * b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  have haz : ⁅a, z⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hz a)
  rw [haz, one_mul, ← Subgroup.mem_center_iff.mp hz ⁅a, b⁆, mul_inv_cancel_right]

private lemma commutator_finite_of_center_finiteIndex_univ {G : Type*} [Group G]
    [(Subgroup.center G).FiniteIndex] :
    Finite (_root_.commutator G) := by
  classical
  let q := QuotientGroup.mk' (Subgroup.center G)
  let rep : G ⧸ Subgroup.center G → G := Quotient.out
  have hrep (g : G) : g * (rep (q g))⁻¹ ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (g * (rep (q g))⁻¹) = 1
    rw [map_mul, map_inv]
    have hr : q (rep (q g)) = q g := Quotient.out_eq' (q g)
    rw [hr, mul_inv_cancel]
  have he (g h : G) : ⁅g, h⁆ = ⁅rep (q g), rep (q h)⁆ := by
    calc
      ⁅g, h⁆ = ⁅(g * (rep (q g))⁻¹) * rep (q g), h⁆ := by simp
      _ = ⁅rep (q g), h⁆ := commutatorElement_center_mul_left_univ _ _ _ (hrep g)
      _ = ⁅rep (q g), (h * (rep (q h))⁻¹) * rep (q h)⁆ := by simp
      _ = ⁅rep (q g), rep (q h)⁆ := commutatorElement_center_mul_right_univ _ _ _ (hrep h)
  let f : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → G :=
    fun p => ⁅rep p.1, rep p.2⁆
  have hs : (commutatorSet G).Finite := (Set.finite_range f).subset (by
    rintro x ⟨g, h, rfl⟩
    exact ⟨(q g, q h), (he g h).symm⟩)
  let : Finite (commutatorSet G) := Set.finite_coe_iff.mpr hs
  infer_instance

/-! ### Isomorphism transfer and finite `Type 0` reduction -/

private lemma hasNoncommutingBound_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {n : ℕ} (h : HasNoncommutingBound G₁ n) :
    HasNoncommutingBound G₂ n := by
  intro F hF
  let F₁ : Finset G₁ := F.map e.symm.toEmbedding
  have hcard : F₁.card = F.card := Finset.card_map _
  have hF₁ : ∀ x ∈ F₁, ∀ y ∈ F₁, x ≠ y → x * y ≠ y * x := by
    intro x hx y hy hxy hcomm
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h_eq => hxy (by simp [h_eq])
    change e.symm a * e.symm b = e.symm b * e.symm a at hcomm
    have hab_comm : a * b = b * a := by
      calc
        a * b = e (e.symm a) * e (e.symm b) := by simp
        _ = e (e.symm a * e.symm b) := (map_mul e _ _).symm
        _ = e (e.symm b * e.symm a) := by rw [hcomm]
        _ = e (e.symm b) * e (e.symm a) := map_mul e _ _
        _ = b * a := by simp
    exact hF a ha b hb hab hab_comm
  rw [← hcard]
  exact h F₁ hF₁

private lemma canBeCoveredByAbelianSubgroups_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {k : ℕ} (h : CanBeCoveredByAbelianSubgroups G₁ k) :
    CanBeCoveredByAbelianSubgroups G₂ k := by
  rcases h with ⟨m, H, hm, hab, hcov⟩
  refine ⟨m, fun i => (H i).comap e.symm.toMonoidHom, hm, ?_, ?_⟩
  · intro i x hx y hy
    apply e.symm.injective
    simp only [map_mul]
    exact hab i hx hy
  · intro g₂
    rcases hcov (e.symm g₂) with ⟨i, hi⟩
    exact ⟨i, hi⟩

private def extendSubgroupByCenter {G : Type*} [Group G] (G₀ : Subgroup G) (A : Subgroup G₀) :
    Subgroup G where
  carrier := {g : G | ∃ a ∈ A, ∃ z ∈ Subgroup.center G, g = (a : G) * z}
  one_mem' := ⟨1, A.one_mem, 1, (Subgroup.center G).one_mem, (mul_one 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, z₁, hz₁, rfl⟩ ⟨a₂, ha₂, z₂, hz₂, rfl⟩
    refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, z₁ * z₂, (Subgroup.center G).mul_mem hz₁ hz₂, ?_⟩
    have hz₁_comm : (a₂ : G) * z₁ = z₁ * (a₂ : G) := Subgroup.mem_center_iff.mp hz₁ (a₂ : G)
    calc
      ((a₁ : G) * z₁) * ((a₂ : G) * z₂)
        = (a₁ : G) * ((z₁ * (a₂ : G)) * z₂) := by simp only [mul_assoc]
      _ = (a₁ : G) * (((a₂ : G) * z₁) * z₂) := by rw [← hz₁_comm]
      _ = ((a₁ : G) * (a₂ : G)) * (z₁ * z₂) := by simp only [mul_assoc]
      _ = ((a₁ * a₂ : G₀) : G) * (z₁ * z₂) := rfl
  inv_mem' := by
    rintro _ ⟨a, ha, z, hz, rfl⟩
    have hz_inv : z⁻¹ ∈ Subgroup.center G := (Subgroup.center G).inv_mem hz
    refine ⟨a⁻¹, A.inv_mem ha, z⁻¹, hz_inv, ?_⟩
    have hz_comm : (a⁻¹ : G) * z⁻¹ = z⁻¹ * (a⁻¹ : G) :=
      Subgroup.mem_center_iff.mp hz_inv (a⁻¹ : G)
    calc
      ((a : G) * z)⁻¹ = z⁻¹ * (a : G)⁻¹ := mul_inv_rev (a : G) z
      _ = z⁻¹ * (a⁻¹ : G) := rfl
      _ = ((a⁻¹ : G₀) : G) * z⁻¹ := hz_comm.symm

private lemma isAbelianSubgroup_extendSubgroupByCenter {G : Type*} [Group G]
    (G₀ : Subgroup G) {A : Subgroup G₀} (hA : IsAbelianSubgroup A) :
    IsAbelianSubgroup (extendSubgroupByCenter G₀ A) := by
  rintro _ ⟨a₁, ha₁, z₁, hz₁, rfl⟩ _ ⟨a₂, ha₂, z₂, hz₂, rfl⟩
  have ha_comm : (a₁ : G) * (a₂ : G) = (a₂ : G) * (a₁ : G) :=
    congrArg Subtype.val (hA ha₁ ha₂)
  have hz₁_a₂ : z₁ * (a₂ : G) = (a₂ : G) * z₁ := (Subgroup.mem_center_iff.mp hz₁ (a₂ : G)).symm
  have hz₂_a₁ : (a₁ : G) * z₂ = z₂ * (a₁ : G) := Subgroup.mem_center_iff.mp hz₂ (a₁ : G)
  have hz₁_z₂ : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ z₂).symm
  calc
    ((a₁ : G) * z₁) * ((a₂ : G) * z₂)
      = (a₁ : G) * ((z₁ * (a₂ : G)) * z₂) := by simp only [mul_assoc]
    _ = (a₁ : G) * (((a₂ : G) * z₁) * z₂) := by rw [hz₁_a₂]
    _ = ((a₁ : G) * (a₂ : G)) * (z₁ * z₂) := by simp only [mul_assoc]
    _ = ((a₂ : G) * (a₁ : G)) * (z₂ * z₁) := by rw [ha_comm, hz₁_z₂]
    _ = (a₂ : G) * (((a₁ : G) * z₂) * z₁) := by simp only [mul_assoc]
    _ = (a₂ : G) * ((z₂ * (a₁ : G)) * z₁) := by rw [hz₂_a₁]
    _ = ((a₂ : G) * z₂) * ((a₁ : G) * z₁) := by simp only [mul_assoc]

private lemma exists_finite_quotient_of_fg.{u} {G₀ : Type u} [Group G₀] [Group.FG G₀] {n : ℕ}
    (hG₀ : HasNoncommutingBound G₀ n) :
    ∃ (K : Subgroup G₀) (_ : K.Normal),
      Finite (G₀ ⧸ K) ∧
      HasNoncommutingBound (G₀ ⧸ K) n ∧
      ∀ k : ℕ, CanBeCoveredByAbelianSubgroups (G₀ ⧸ K) k →
        CanBeCoveredByAbelianSubgroups G₀ k := by
  have : (Subgroup.center G₀).FiniteIndex := center_finiteIndex_of_hasNoncommutingBound hG₀
  have : Finite (_root_.commutator G₀) := commutator_finite_of_center_finiteIndex_univ
  let Z := Subgroup.center G₀
  have : Group.FG Z := inferInstance
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 (a : G₀)) }
  obtain ⟨ι, j, hι, hj, p, hp, exp, ⟨e⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod Z
  let : Fintype ι := hι
  let : Fintype j := hj
  let T := (i : ι) → Multiplicative (ZMod (p i ^ exp i))
  have : ∀ i : ι, Finite (Multiplicative (ZMod (p i ^ exp i))) := fun i => by
    have : NeZero (p i ^ exp i) := ⟨pow_ne_zero (exp i) (hp i).ne_zero⟩
    exact Finite.of_equiv (ZMod (p i ^ exp i)) Multiplicative.ofAdd
  have : Finite T := Pi.finite
  let π₂ : Z →* T := (MonoidHom.snd (j → Multiplicative ℤ) T).comp e.toMonoidHom
  let K_Z : Subgroup Z := π₂.ker
  have : Finite (Z ⧸ K_Z) :=
    Finite.of_equiv π₂.range (QuotientGroup.quotientKerEquivRange π₂).symm.toEquiv
  have : K_Z.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let K : Subgroup G₀ := K_Z.map Z.subtype
  have hKZ_le : K ≤ Subgroup.center G₀ := by
    intro g hg
    rcases Subgroup.mem_map.mp hg with ⟨z, _, rfl⟩
    exact z.2
  have hK_norm : K.Normal := ⟨fun x hx g => by
    have hxc : x ∈ Subgroup.center G₀ := hKZ_le hx
    rw [Subgroup.mem_center_iff.mp hxc g, mul_inv_cancel_right]
    exact hx⟩
  let : K.Normal := hK_norm
  have hK_sub : K.subgroupOf Z = K_Z := by
    ext z
    simp [K, Subgroup.mem_subgroupOf]
  have hK_relZ : K.IsFiniteRelIndex Z := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, hK_sub]
    infer_instance
  have hZ_relTop : Z.IsFiniteRelIndex ⊤ :=
    Subgroup.isFiniteRelIndex_top_iff.mpr inferInstance
  have : K.FiniteIndex :=
    Subgroup.isFiniteRelIndex_top_iff.mp (hK_relZ.trans hZ_relTop)
  have hK_fin : Finite (G₀ ⧸ K) := inferInstance
  have hK_disj : ∀ g : G₀, g ∈ K → g ∈ _root_.commutator G₀ → g = 1 := by
    intro g hgK hgC
    rcases Subgroup.mem_map.mp hgK with ⟨z, hzK, rfl⟩
    let m : ℕ := Nat.card (_root_.commutator G₀)
    have hm_pos : 0 < m := Nat.card_pos
    let c : _root_.commutator G₀ := ⟨(z : G₀), hgC⟩
    have hc_pow : c ^ m = 1 := pow_card_eq_one'
    have hval_pow : ((z : G₀)) ^ m = 1 := congrArg Subtype.val hc_pow
    have hz_pow : z ^ m = 1 := Subtype.ext hval_pow
    have he_pow : (e z) ^ m = 1 := by
      rw [← map_pow, hz_pow, map_one]
    have h1_eq : (e z).1 = 1 := by
      funext a
      have ha_pow : ((e z).1 a) ^ m = 1 := congrFun (congrArg Prod.fst he_pow) a
      have hadd : (((e z).1 a) ^ m).toAdd = (1 : Multiplicative ℤ).toAdd :=
        congrArg Multiplicative.toAdd ha_pow
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at hadd
      have hm_ne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have ha_zero : ((e z).1 a).toAdd = 0 := (mul_eq_zero.mp hadd).resolve_left hm_ne
      exact Multiplicative.toAdd.injective ha_zero
    have h2_eq : (e z).2 = 1 := hzK
    have hez : e z = e 1 := by
      rw [map_one]
      exact Prod.ext h1_eq h2_eq
    have hz1 : z = 1 := e.injective hez
    simp [hz1]
  let π : G₀ →* G₀ ⧸ K := QuotientGroup.mk' K
  have hcomm_iff (x y : G₀) : π x * π y = π y * π x ↔ x * y = y * x := by
    rw [← commutatorElement_eq_one_iff_mul_comm (g₁ := π x) (g₂ := π y),
      ← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      ← commutatorElement_eq_one_iff_mul_comm]
    constructor
    · intro hK
      have hC : ⁅x, y⁆ ∈ _root_.commutator G₀ := by
        rw [commutator_eq_closure]
        exact Subgroup.subset_closure (commutator_mem_commutatorSet x y)
      exact hK_disj ⁅x, y⁆ hK hC
    · intro h1
      rw [h1]
      exact K.one_mem
  refine ⟨K, hK_norm, hK_fin, ?_, ?_⟩
  · intro F hF
    let outEmb : (G₀ ⧸ K) ↪ G₀ := ⟨Quotient.out, Quotient.out_injective⟩
    let F' : Finset G₀ := F.map outEmb
    have hcard : F'.card = F.card := Finset.card_map _
    have hF' : ∀ x ∈ F', ∀ y ∈ F', x ≠ y → x * y ≠ y * x := by
      intro x hx y hy hxy hcomm
      rcases Finset.mem_map.mp hx with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨q₂, hq₂, rfl⟩
      have hq_ne : q₁ ≠ q₂ := fun h => hxy (by simp [h])
      have hπ_comm : π (outEmb q₁) * π (outEmb q₂) = π (outEmb q₂) * π (outEmb q₁) :=
        (hcomm_iff _ _).mpr hcomm
      have hr₁ : π (outEmb q₁) = q₁ := Quotient.out_eq' q₁
      have hr₂ : π (outEmb q₂) = q₂ := Quotient.out_eq' q₂
      rw [hr₁, hr₂] at hπ_comm
      exact hF q₁ hq₁ q₂ hq₂ hq_ne hπ_comm
    rw [← hcard]
    exact hG₀ F' hF'
  · intro k hcovQ
    rcases hcovQ with ⟨m, H, hm, hab, hcov⟩
    refine ⟨m, fun i => (H i).comap π, hm, ?_, ?_⟩
    · intro i x hx y hy
      exact (hcomm_iff x y).mp (hab i hx hy)
    · intro g
      rcases hcov (π g) with ⟨i, hi⟩
      exact ⟨i, hi⟩

theorem exists_finite_type0_reduction.{u} {G : Type u} [Group G] {n : ℕ}
    (hG : HasNoncommutingBound G n) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H),
      HasNoncommutingBound H n ∧
      ∀ k : ℕ, CanBeCoveredByAbelianSubgroups H k → CanBeCoveredByAbelianSubgroups G k := by
  classical
  have : (Subgroup.center G).FiniteIndex := center_finiteIndex_of_hasNoncommutingBound hG
  let : Fintype (G ⧸ Subgroup.center G) := Subgroup.fintypeQuotientOfFiniteIndex
  let reps : Finset G := Finset.univ.image (Quotient.out : G ⧸ Subgroup.center G → G)
  let G₀ : Subgroup G := Subgroup.closure (reps : Set G)
  have : Group.FG G₀ := inferInstance
  have hG₀_bound : HasNoncommutingBound G₀ n := by
    intro F hF
    let subEmb : G₀ ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
    let F' : Finset G := F.map subEmb
    have hcard : F'.card = F.card := Finset.card_map _
    have hF' : ∀ x ∈ F', ∀ y ∈ F', x ≠ y → x * y ≠ y * x := by
      intro x hx y hy hxy hcomm
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (by simp [h])
      exact hF a ha b hb hab (Subtype.ext hcomm)
    rw [← hcard]
    exact hG F' hF'
  have hG₀_lift : ∀ k : ℕ, CanBeCoveredByAbelianSubgroups G₀ k →
      CanBeCoveredByAbelianSubgroups G k := by
    intro k hcov₀
    rcases hcov₀ with ⟨m, A, hm, hab, hcov⟩
    refine ⟨m, fun i => extendSubgroupByCenter G₀ (A i), hm, ?_, ?_⟩
    · intro i
      exact isAbelianSubgroup_extendSubgroupByCenter G₀ (hab i)
    · intro g
      let q : G ⧸ Subgroup.center G := (g : G ⧸ Subgroup.center G)
      let g₀_val : G := Quotient.out q
      have hg₀_mem : g₀_val ∈ G₀ :=
        Subgroup.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
      let g₀ : G₀ := ⟨g₀_val, hg₀_mem⟩
      have hq_eq : (g₀_val : G ⧸ Subgroup.center G) = (g : G ⧸ Subgroup.center G) :=
        Quotient.out_eq q
      have hz_mem : g₀_val⁻¹ * g ∈ Subgroup.center G := QuotientGroup.eq.mp hq_eq
      rcases hcov g₀ with ⟨i, hi⟩
      refine ⟨i, g₀, hi, g₀_val⁻¹ * g, hz_mem, ?_⟩
      simp [g₀]
  obtain ⟨K, hK_norm, hK_fin, hQ_bound, hQ_lift⟩ := exists_finite_quotient_of_fg hG₀_bound
  let : K.Normal := hK_norm
  let : Finite (G₀ ⧸ K) := hK_fin
  obtain ⟨H, hGroupH, hFintypeH, ⟨eH⟩⟩ :=
    Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} (G₀ ⧸ K)
  let : Group H := hGroupH
  refine ⟨H, hGroupH, hFintypeH, hasNoncommutingBound_of_mulEquiv eH hQ_bound, ?_⟩
  intro k hcovH
  exact hG₀_lift k (hQ_lift k (canBeCoveredByAbelianSubgroups_of_mulEquiv eH.symm hcovH))

/-! ### Universe independence and small values of `erdos117H` -/

theorem erdos117H_univ_eq.{u} (n : ℕ) : erdos117H.{u} n = erdos117H.{0} n := by
  unfold erdos117H
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hu G₀ hGrp₀ hE₀
    let : Group G₀ := hGrp₀
    have hB₀ : HasNoncommutingBound G₀ n :=
      (erdos117Property_iff_hasNoncommutingBound n).mp hE₀
    have hBu : HasNoncommutingBound (ULift.{u, 0} G₀) n :=
      hasNoncommutingBound_of_mulEquiv (MulEquiv.ulift (α := G₀)).symm hB₀
    have hEu : Erdos117Property (ULift.{u, 0} G₀) n :=
      (erdos117Property_iff_hasNoncommutingBound n).mpr hBu
    have hCovU : CanBeCoveredByAbelianSubgroups (ULift.{u, 0} G₀) k :=
      hu (ULift.{u, 0} G₀) hEu
    exact canBeCoveredByAbelianSubgroups_of_mulEquiv (MulEquiv.ulift (α := G₀)) hCovU
  · intro h0 G hGrp hE
    let : Group G := hGrp
    have hB : HasNoncommutingBound G n :=
      (erdos117Property_iff_hasNoncommutingBound n).mp hE
    obtain ⟨H, hGrpH, _, hBH, hlift⟩ := exists_finite_type0_reduction.{u} hB
    let : Group H := hGrpH
    have hEH : Erdos117Property H n :=
      (erdos117Property_iff_hasNoncommutingBound n).mpr hBH
    exact hlift k (h0 H hEH)

theorem erdos117H_zero : erdos117H.{0} 0 = 0 := by
  unfold erdos117H
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro G hGrp hE
  let : Group G := hGrp
  have hB : HasNoncommutingBound G 0 :=
    (erdos117Property_iff_hasNoncommutingBound 0).mp hE
  exact (not_hasNoncommutingBound_zero hB).elim

private lemma erdos117H_eq_one_of_pos_le_two {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    erdos117H.{0} n = 1 := by
  let S : Set ℕ := {k : ℕ | ∀ (G : Type) [Group G],
    Erdos117Property G n → CanBeCoveredByAbelianSubgroups G k}
  have h1_mem : 1 ∈ S := by
    intro G hGrp hE
    let : Group G := hGrp
    have hB : HasNoncommutingBound G n :=
      (erdos117Property_iff_hasNoncommutingBound n).mp hE
    have hab : ∀ x y : G, x * y = y * x :=
      isAbelian_of_hasNoncommutingBound_le_two h2 hB
    exact ⟨1, fun _ => ⊤, le_rfl, fun _ x _ y _ => hab x y, fun g => ⟨0, Subgroup.mem_top g⟩⟩
  have hle : sInf S ≤ 1 := Nat.sInf_le h1_mem
  have hk_mem : sInf S ∈ S := Nat.sInf_mem ⟨1, h1_mem⟩
  let T : Type := Fin 0 → Multiplicative ℤ
  have hTB : HasNoncommutingBound T n := by
    intro F _
    have hF1 : F.card ≤ 1 := Finset.card_le_one.mpr
      (fun a _ b _ => funext fun i => Fin.elim0 i)
    exact hF1.trans h1
  have hTE : Erdos117Property T n :=
    (erdos117Property_iff_hasNoncommutingBound n).mpr hTB
  rcases hk_mem T hTE with ⟨m, _, hm, _, hcov⟩
  rcases hcov 1 with ⟨i, _⟩
  have hm_pos : 0 < m := i.pos
  change sInf S = 1
  omega

theorem erdos117H_one : erdos117H.{0} 1 = 1 :=
  erdos117H_eq_one_of_pos_le_two le_rfl (by decide)

theorem erdos117H_two : erdos117H.{0} 2 = 1 :=
  erdos117H_eq_one_of_pos_le_two (by decide) le_rfl

end JSP000125
