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
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# JSP-000125 (Erdős Problem #117): Symplectic Linear Algebra & Extraspecial Lower Bound

This module develops the alternating bilinear form toolkit over `ZMod p` for Lecomte's proof,
including standard symplectic isometries, isotropic spread covers (Lemma 4.1), codimension rank
stability, scalar clique credit (Lemmas 4.3–4.4), hyperbolic transversal cliques (Lemma 5.4),
and the extraspecial `2`-group lower bound (Lemma 4.6).
-/

namespace JSP000125

/-- An alternating bilinear form on a `K`-module `V`: `ϕ v v = 0` for all `v`. -/
def IsAlternatingForm {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) : Prop :=
  ∀ v : V, ϕ v v = 0

/-- Restriction of a bilinear form `ϕ` on `V` to a submodule `W ≤ V`. -/
def restrictBilin {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) (W : Submodule K V) : W →ₗ[K] W →ₗ[K] K :=
  (LinearMap.compl₂ ϕ W.subtype).comp W.subtype

/-- The symplectic rank `dim(V / ker ϕ)` of a bilinear form `ϕ` over `ZMod p`. -/
noncomputable def altRank {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    (ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) : ℕ :=
  Module.finrank (ZMod p) (V ⧸ LinearMap.ker ϕ)

/-- `2 * κ_p` from Lecomte Definition 4.2 (`2` for `p = 2`, `4` for `p = 3`, `p` for `p ≥ 5`). -/
def twoKappa (p : ℕ) : ℕ :=
  if p = 2 then 2 else if p = 3 then 4 else p

/-- `c_p` from Lecomte Definition 4.2 (`2` for `p = 3`, `0` otherwise). -/
def creditLoss (p : ℕ) : ℕ :=
  if p = 3 then 2 else 0

@[simp]
private theorem restrictBilin_apply {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) (W : Submodule K V) (u v : W) :
    restrictBilin ϕ W u v = ϕ u.1 v.1 :=
  rfl

private theorem IsAlternatingForm.add_swap {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ϕ : V →ₗ[K] V →ₗ[K] K} (hϕ : IsAlternatingForm ϕ) (u v : V) :
    ϕ u v + ϕ v u = 0 := by
  have h := hϕ (u + v)
  simp only [map_add, LinearMap.add_apply, hϕ u, hϕ v, zero_add, add_zero] at h
  rwa [add_comm] at h

private theorem IsAlternatingForm.skew {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ϕ : V →ₗ[K] V →ₗ[K] K} (hϕ : IsAlternatingForm ϕ) (u v : V) :
    ϕ u v = -ϕ v u :=
  eq_neg_of_add_eq_zero_left (hϕ.add_swap u v)

private theorem IsAlternatingForm.eq_zero_comm {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {ϕ : V →ₗ[K] V →ₗ[K] K} (hϕ : IsAlternatingForm ϕ) (u v : V) :
    ϕ u v = 0 ↔ ϕ v u = 0 := by
  constructor <;> intro h <;> rw [hϕ.skew, h, neg_zero]

private theorem IsAlternatingForm.restrict {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ϕ : V →ₗ[K] V →ₗ[K] K} (hϕ : IsAlternatingForm ϕ) (W : Submodule K V) :
    IsAlternatingForm (restrictBilin ϕ W) :=
  fun w => hϕ w.1

/-- Descent of an alternating bilinear form `ϕ` to the quotient `V ⧸ LinearMap.ker ϕ`. -/
private def quotBilin {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) (hϕ : IsAlternatingForm ϕ) :
    (V ⧸ LinearMap.ker ϕ) →ₗ[K] (V ⧸ LinearMap.ker ϕ) →ₗ[K] K :=
  (LinearMap.ker ϕ).liftQ
    { toFun := fun u => (LinearMap.ker ϕ).liftQ (ϕ u) fun v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hϕ.skew, hv, LinearMap.zero_apply, neg_zero]
      map_add' := fun u₁ u₂ => by
        ext v
        simp
      map_smul' := fun c u => by
        ext v
        simp }
    fun u hu => by
      rw [LinearMap.mem_ker] at hu ⊢
      ext v
      simp [hu]

@[simp]
private theorem quotBilin_mk {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) (hϕ : IsAlternatingForm ϕ) (u v : V) :
    quotBilin ϕ hϕ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = ϕ u v :=
  rfl

@[simp]
private theorem quotBilin_mkQ {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) (hϕ : IsAlternatingForm ϕ) (u v : V) :
    quotBilin ϕ hϕ ((LinearMap.ker ϕ).mkQ u) ((LinearMap.ker ϕ).mkQ v) = ϕ u v :=
  rfl

private theorem quotBilin_alternating {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) (hϕ : IsAlternatingForm ϕ) :
    IsAlternatingForm (quotBilin ϕ hϕ) := by
  intro q
  refine Submodule.Quotient.induction_on _ q fun v => ?_
  exact hϕ v

private theorem ker_quotBilin {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (ϕ : V →ₗ[K] V →ₗ[K] K) (hϕ : IsAlternatingForm ϕ) :
    LinearMap.ker (quotBilin ϕ hϕ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  refine Submodule.Quotient.induction_on _ q (fun u hu => ?_) hq
  rw [LinearMap.mem_ker] at hu
  have hu_ker : u ∈ LinearMap.ker ϕ := by
    rw [LinearMap.mem_ker]
    ext v
    have hv := LinearMap.congr_fun hu ((LinearMap.ker ϕ).mkQ v)
    simpa using hv
  exact (Submodule.Quotient.mk_eq_zero _).mpr hu_ker

/-- Standard symplectic form on `(Fin m → F) × (Fin m → F)`. -/
private def stdSymp (F : Type*) [CommRing F] (m : ℕ) :
    ((Fin m → F) × (Fin m → F)) →ₗ[F] ((Fin m → F) × (Fin m → F)) →ₗ[F] F where
  toFun u :=
    { toFun := fun v => ∑ i : Fin m, (u.1 i * v.2 i - v.1 i * u.2 i)
      map_add' := fun v₁ v₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    change ∑ i : Fin m, ((u₁.1 i + u₂.1 i) * v.2 i - v.1 i * (u₁.2 i + u₂.2 i)) =
      (∑ i : Fin m, (u₁.1 i * v.2 i - v.1 i * u₁.2 i)) +
        ∑ i : Fin m, (u₂.1 i * v.2 i - v.1 i * u₂.2 i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    change ∑ i : Fin m, (c * u.1 i * v.2 i - v.1 i * (c * u.2 i)) =
      c * ∑ i : Fin m, (u.1 i * v.2 i - v.1 i * u.2 i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

@[simp]
private theorem stdSymp_apply (F : Type*) [CommRing F] (m : ℕ)
    (u v : (Fin m → F) × (Fin m → F)) :
    stdSymp F m u v = ∑ i : Fin m, (u.1 i * v.2 i - v.1 i * u.2 i) :=
  rfl

private theorem stdSymp_alternating (F : Type*) [CommRing F] (m : ℕ) :
    IsAlternatingForm (stdSymp F m) := by
  intro u
  simp [sub_self]

private theorem ker_stdSymp (F : Type*) [CommRing F] (m : ℕ) :
    LinearMap.ker (stdSymp F m) = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  ext i
  · have h1 := LinearMap.congr_fun hu (0, Pi.single i 1)
    simpa [Pi.single_apply] using h1
  · have h2 := LinearMap.congr_fun hu (Pi.single i 1, 0)
    simp only [stdSymp_apply, Pi.zero_apply, mul_zero, zero_sub,
      LinearMap.zero_apply, Finset.sum_neg_distrib, neg_eq_zero] at h2
    simpa [Pi.single_apply] using h2

/-- Coordinate linear equivalence `(F × F) × ((Fin m → F) × (Fin m → F)) ≃ₗ[F] (Fin (m + 1) → F)²`. -/
private def sympConsEquiv (F : Type*) [CommRing F] (m : ℕ) :
    ((F × F) × ((Fin m → F) × (Fin m → F))) ≃ₗ[F] ((Fin (m + 1) → F) × (Fin (m + 1) → F)) where
  toFun p := (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)
  map_add' p q := by
    ext i <;> refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i <;> refine Fin.cases ?_ ?_ i <;> simp
  invFun z := ((z.1 0, z.2 0), (Fin.tail z.1, Fin.tail z.2))
  left_inv p := by
    ext <;> simp [Fin.tail]
  right_inv z := by
    ext i <;> refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

/-- Every finite-dimensional vector space over a field `F` equipped with a nondegenerate
alternating form is isometric to `(Fin m → F) × (Fin m → F)` with `stdSymp F m`. -/
private theorem exists_stdSymp_isometry_aux {F : Type*} [Field F] :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      (ψ : W →ₗ[F] W →ₗ[F] F),
      IsAlternatingForm ψ → LinearMap.ker ψ = ⊥ → Module.finrank F W = n →
      ∃ (m : ℕ) (e : W ≃ₗ[F] (Fin m → F) × (Fin m → F)),
        n = 2 * m ∧ ∀ u v : W, ψ u v = stdSymp F m (e u) (e v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ ψ hψ hnd hn
    by_cases hzero : n = 0
    · subst hzero
      have : Subsingleton W := Module.finrank_zero_iff.mp hn
      refine ⟨0,
        { toFun := fun _ => 0
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp
          invFun := fun _ => 0
          left_inv := fun w => Subsingleton.elim _ _
          right_inv := fun z => Subsingleton.elim _ _ },
        by simp, fun u v => ?_⟩
      rw [Subsingleton.elim u 0]
      simp
    · have hpos : 0 < Module.finrank F W := by omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨e₀, he₀⟩ := exists_ne (0 : W)
      have hψe₀ : ψ e₀ ≠ 0 := by
        intro h0
        apply he₀
        have : e₀ ∈ LinearMap.ker ψ := h0
        rwa [hnd, Submodule.mem_bot] at this
      have hf₀_ex : ∃ f₀' : W, ψ e₀ f₀' ≠ 0 := by
        by_contra! hall
        apply hψe₀
        ext w
        exact hall w
      obtain ⟨f₀', hf₀'⟩ := hf₀_ex
      let f₀ : W := (ψ e₀ f₀')⁻¹ • f₀'
      have hef : ψ e₀ f₀ = 1 := by
        simp [f₀, inv_mul_cancel₀ hf₀']
      have hfe : ψ f₀ e₀ = -1 := by
        rw [hψ.skew, hef]
      have hee : ψ e₀ e₀ = 0 := hψ e₀
      have hff : ψ f₀ f₀ = 0 := hψ f₀
      let P_perp : Submodule F W := LinearMap.ker (ψ e₀) ⊓ LinearMap.ker (ψ f₀)
      have hmem_perp : ∀ w : W, w - ψ w f₀ • e₀ - ψ e₀ w • f₀ ∈ P_perp := by
        intro w
        refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
        · rw [LinearMap.mem_ker]
          simp [hee, hef]
        · rw [LinearMap.mem_ker]
          simp only [map_sub, map_smul, smul_eq_mul, hfe, hff, mul_zero, sub_zero, mul_neg, mul_one]
          rw [hψ.skew f₀ w]
          ring
      let decomp : W ≃ₗ[F] (F × F) × P_perp :=
        { toFun := fun w => ((ψ w f₀, ψ e₀ w), ⟨w - ψ w f₀ • e₀ - ψ e₀ w • f₀, hmem_perp w⟩)
          map_add' := fun w₁ w₂ => by
            ext
            · simp
            · simp
            · simp only [Prod.snd_add, AddMemClass.mk_add_mk, map_add, LinearMap.add_apply,
                add_smul]
              abel
          map_smul' := fun c w => by
            ext
            · simp
            · simp
            · simp only [Prod.smul_snd, SetLike.val_smul, map_smul, LinearMap.smul_apply,
                RingHom.id_apply, smul_eq_mul, mul_smul, smul_sub]
          invFun := fun p => p.1.1 • e₀ + p.1.2 • f₀ + p.2.1
          left_inv := fun w => by
            dsimp only
            abel
          right_inv := fun p => by
            rcases p with ⟨⟨a, b⟩, ⟨u, hu⟩⟩
            rcases Submodule.mem_inf.mp hu with ⟨hu₁, hu₂⟩
            rw [LinearMap.mem_ker] at hu₁ hu₂
            have hu_f : ψ u f₀ = 0 := by rw [hψ.skew, hu₂, neg_zero]
            have ha : ψ (a • e₀ + b • f₀ + u) f₀ = a := by
              simp [hef, hff, hu_f]
            have hb : ψ e₀ (a • e₀ + b • f₀ + u) = b := by
              simp [hee, hef, hu₁]
            ext
            · exact ha
            · exact hb
            · dsimp only
              rw [ha, hb]
              abel }
      have hdim_decomp : Module.finrank F W = 2 + Module.finrank F P_perp := by
        rw [decomp.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
      have hdim_lt : Module.finrank F P_perp < n := by omega
      have hperp_nd : LinearMap.ker (restrictBilin ψ P_perp) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro ⟨u, hu_mem⟩ hu
        rcases Submodule.mem_inf.mp hu_mem with ⟨hu₁, hu₂⟩
        rw [LinearMap.mem_ker] at hu₁ hu₂ hu
        ext
        have hu_ker : u ∈ LinearMap.ker ψ := by
          rw [LinearMap.mem_ker]
          ext w
          let r : W := w - ψ w f₀ • e₀ - ψ e₀ w • f₀
          have hw : w = ψ w f₀ • e₀ + ψ e₀ w • f₀ + r := by dsimp [r]; abel
          have h_ue : ψ u e₀ = 0 := by rw [hψ.skew, hu₁, neg_zero]
          have h_uf : ψ u f₀ = 0 := by rw [hψ.skew, hu₂, neg_zero]
          have h_ur : ψ u r = 0 := LinearMap.congr_fun hu ⟨r, hmem_perp w⟩
          calc
            ψ u w = ψ u (ψ w f₀ • e₀ + ψ e₀ w • f₀ + r) := congr_arg (ψ u) hw
            _ = 0 := by
              rw [map_add, map_add, LinearMap.map_smul (ψ u), LinearMap.map_smul (ψ u),
                h_ue, h_uf, h_ur]
              simp
        rwa [hnd, Submodule.mem_bot] at hu_ker
      obtain ⟨m', e', hm', he'⟩ :=
        ih (Module.finrank F P_perp) hdim_lt (restrictBilin ψ P_perp) (hψ.restrict P_perp)
          hperp_nd rfl
      let eTotal : W ≃ₗ[F] (Fin (m' + 1) → F) × (Fin (m' + 1) → F) :=
        (decomp.trans (LinearEquiv.prodCongr (LinearEquiv.refl F (F × F)) e')).trans
          (sympConsEquiv F m')
      refine ⟨m' + 1, eTotal, by omega, fun u v => ?_⟩
      let du := decomp u
      let dv := decomp v
      have hu_eq : u = du.1.1 • e₀ + du.1.2 • f₀ + du.2.1 := (decomp.symm_apply_apply u).symm
      have hv_eq : v = dv.1.1 • e₀ + dv.1.2 • f₀ + dv.2.1 := (decomp.symm_apply_apply v).symm
      have hdu₁ : ψ e₀ du.2.1 = 0 := du.2.2.1
      have hdu₂ : ψ f₀ du.2.1 = 0 := du.2.2.2
      have hdu₁' : ψ du.2.1 e₀ = 0 := by rw [hψ.skew, hdu₁, neg_zero]
      have hdu₂' : ψ du.2.1 f₀ = 0 := by rw [hψ.skew, hdu₂, neg_zero]
      have hdv₁ : ψ e₀ dv.2.1 = 0 := dv.2.2.1
      have hdv₂ : ψ f₀ dv.2.1 = 0 := dv.2.2.2
      have h_expand : ψ u v = (du.1.1 * dv.1.2 - dv.1.1 * du.1.2) +
          restrictBilin ψ P_perp du.2 dv.2 := by
        conv_lhs => rw [hu_eq, hv_eq]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hee, hef, hfe, hff, hdu₁', hdu₂', hdv₁, hdv₂, restrictBilin_apply]
        ring
      rw [h_expand, he' du.2 dv.2]
      simp only [eTotal, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply, sympConsEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        stdSymp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rfl

private theorem exists_stdSymp_isometry {F W : Type*} [Field F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ψ : W →ₗ[F] W →ₗ[F] F) (hψ : IsAlternatingForm ψ) (hnd : LinearMap.ker ψ = ⊥) :
    ∃ (m : ℕ) (e : W ≃ₗ[F] (Fin m → F) × (Fin m → F)),
      Module.finrank F W = 2 * m ∧ ∀ u v : W, ψ u v = stdSymp F m (e u) (e v) :=
  exists_stdSymp_isometry_aux (Module.finrank F W) ψ hψ hnd rfl

/-- Every alternating form over `ZMod p` on a finite-dimensional space has even rank. -/
theorem altRank_even {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hϕ : IsAlternatingForm ϕ) :
    Even (altRank ϕ) := by
  obtain ⟨m, _, hdim, _⟩ :=
    exists_stdSymp_isometry (quotBilin ϕ hϕ) (quotBilin_alternating ϕ hϕ) (ker_quotBilin ϕ hϕ)
  have hdim : altRank ϕ = 2 * m := hdim
  exact ⟨m, by rw [hdim, two_mul]⟩

/-- Lemma 4.1 (Spread cover): `(V, ϕ)` is covered by at most `p ^ (altRank ϕ / 2) + 1`
`ϕ`-isotropic subspaces. -/
theorem spread_cover {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hϕ : IsAlternatingForm ϕ) :
    ∃ (s : ℕ) (U : Fin s → Submodule (ZMod p) V),
      s ≤ p ^ (altRank ϕ / 2) + 1 ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ϕ x y = 0) ∧
      ∀ v : V, ∃ i, v ∈ U i := by
  obtain ⟨m, eV, hdimV, heV⟩ :=
    exists_stdSymp_isometry (quotBilin ϕ hϕ) (quotBilin_alternating ϕ hϕ) (ker_quotBilin ϕ hϕ)
  have hm_div : altRank ϕ / 2 = m := by
    change Module.finrank (ZMod p) (V ⧸ LinearMap.ker ϕ) / 2 = m
    rw [hdimV]
    omega
  by_cases hm : m = 0
  · subst hm
    have hdim0 : Module.finrank (ZMod p) (V ⧸ LinearMap.ker ϕ) = 0 := by simpa using hdimV
    have : Subsingleton (V ⧸ LinearMap.ker ϕ) := Module.finrank_zero_iff.mp hdim0
    refine ⟨1, fun _ => ⊤, by simp [hm_div], ?_, fun v => ⟨0, trivial⟩⟩
    intro _ x _ y _
    rw [← quotBilin_mkQ ϕ hϕ x y,
      Subsingleton.elim ((LinearMap.ker ϕ).mkQ x) 0]
    simp
  · let E := GaloisField p m
    have hfinE : Module.finrank (ZMod p) E = m := GaloisField.finrank p hm
    have hcardE : Nat.card E = p ^ m := GaloisField.card p m hm
    let : Fintype E := Fintype.ofFinite E
    have hFintypeE : Fintype.card E = p ^ m := by
      rw [← Nat.card_eq_fintype_card, hcardE]
    let tr : E →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) E
    let traceSymp : (E × E) →ₗ[ZMod p] (E × E) →ₗ[ZMod p] ZMod p :=
      { toFun := fun u =>
          { toFun := fun v => tr (u.1 * v.2 - v.1 * u.2)
            map_add' := fun v₁ v₂ => by
              change tr (u.1 * (v₁.2 + v₂.2) - (v₁.1 + v₂.1) * u.2) =
                tr (u.1 * v₁.2 - v₁.1 * u.2) + tr (u.1 * v₂.2 - v₂.1 * u.2)
              rw [← map_add]
              congr 1
              ring
            map_smul' := fun c v => by
              change tr (u.1 * (c • v.2) - (c • v.1) * u.2) = c • tr (u.1 * v.2 - v.1 * u.2)
              rw [← map_smul]
              congr 1
              rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
        map_add' := fun u₁ u₂ => by
          apply LinearMap.ext
          intro v
          change tr ((u₁.1 + u₂.1) * v.2 - v.1 * (u₁.2 + u₂.2)) =
            tr (u₁.1 * v.2 - v.1 * u₁.2) + tr (u₂.1 * v.2 - v.1 * u₂.2)
          rw [← map_add]
          congr 1
          ring
        map_smul' := fun c u => by
          apply LinearMap.ext
          intro v
          change tr ((c • u.1) * v.2 - v.1 * (c • u.2)) = c • tr (u.1 * v.2 - v.1 * u.2)
          rw [← map_smul]
          congr 1
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub] }
    have htr_alt : IsAlternatingForm traceSymp := by
      intro u
      change tr (u.1 * u.2 - u.1 * u.2) = 0
      rw [sub_self, map_zero]
    have htr_nd : LinearMap.ker traceSymp = ⊥ := by
      obtain ⟨z, hz⟩ := Algebra.trace_surjective (ZMod p) E (1 : ZMod p)
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker] at hu
      have hx : u.1 = 0 := by
        by_contra hne
        have h1 := LinearMap.congr_fun hu (0, u.1⁻¹ * z)
        change tr (u.1 * (u.1⁻¹ * z) - 0 * u.2) = 0 at h1
        rw [zero_mul, sub_zero, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h1
        exact one_ne_zero (hz.symm.trans h1)
      have hy : u.2 = 0 := by
        by_contra hne
        have h2 := LinearMap.congr_fun hu (-(z * u.2⁻¹), 0)
        change tr (u.1 * 0 - -(z * u.2⁻¹) * u.2) = 0 at h2
        rw [mul_zero, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hne, mul_one] at h2
        exact one_ne_zero (hz.symm.trans h2)
      exact Prod.ext hx hy
    obtain ⟨m₂, eE, hdimE, heE⟩ := exists_stdSymp_isometry traceSymp htr_alt htr_nd
    have hm_eq : m = m₂ := by
      rw [Module.finrank_prod, hfinE] at hdimE
      omega
    subst hm_eq
    let Φ : V →ₗ[ZMod p] E × E := (eV.trans eE.symm).toLinearMap.comp (LinearMap.ker ϕ).mkQ
    have hΦ_bilin : ∀ x y : V, ϕ x y = traceSymp (Φ x) (Φ y) := by
      intro x y
      rw [← quotBilin_mkQ ϕ hϕ x y, heV, heE]
      simp [Φ]
    let lineMap (t : E) : E →ₗ[ZMod p] E × E :=
      { toFun := fun x => (x, t * x)
        map_add' := fun x₁ x₂ => by simp [mul_add]
        map_smul' := fun c x => by simp [Algebra.mul_smul_comm] }
    let lineSubmodule : Option E → Submodule (ZMod p) (E × E)
      | none => LinearMap.range (LinearMap.inr (ZMod p) E E)
      | some t => LinearMap.range (lineMap t)
    have hline_iso : ∀ o : Option E, ∀ a ∈ lineSubmodule o, ∀ b ∈ lineSubmodule o,
        traceSymp a b = 0 := by
      intro o a ha b hb
      cases o with
      | none =>
        rcases ha with ⟨y₁, rfl⟩
        rcases hb with ⟨y₂, rfl⟩
        change tr (0 * y₂ - 0 * y₁) = 0
        simp
      | some t =>
        rcases ha with ⟨x₁, rfl⟩
        rcases hb with ⟨x₂, rfl⟩
        change tr (x₁ * (t * x₂) - x₂ * (t * x₁)) = 0
        have h0 : x₁ * (t * x₂) - x₂ * (t * x₁) = 0 := by ring
        rw [h0, map_zero]
    have hline_cov : ∀ u : E × E, ∃ o : Option E, u ∈ lineSubmodule o := by
      rintro ⟨a, b⟩
      by_cases ha : a = 0
      · subst ha
        exact ⟨none, b, rfl⟩
      · refine ⟨some (b * a⁻¹), a, ?_⟩
        change (a, b * a⁻¹ * a) = (a, b)
        rw [inv_mul_cancel_right₀ ha b]
    have hcard_opt : Fintype.card (Option E) = p ^ m + 1 := by
      rw [Fintype.card_option, hFintypeE]
    let eIdx : Fin (p ^ m + 1) ≃ Option E := (Fintype.equivFinOfCardEq hcard_opt).symm
    refine ⟨p ^ m + 1, fun i => (lineSubmodule (eIdx i)).comap Φ, by rw [hm_div], ?_, ?_⟩
    · intro i x hx y hy
      rw [hΦ_bilin]
      exact hline_iso (eIdx i) (Φ x) hx (Φ y) hy
    · intro v
      obtain ⟨o, ho⟩ := hline_cov (Φ v)
      refine ⟨eIdx.symm o, ?_⟩
      simpa [Submodule.mem_comap] using ho

/-- Restricting an alternating form to a submodule `W ≤ V` of codimension `q = finrank (V ⧸ W)`
drops the rank by at most `2 * q`. -/
theorem altRank_restrict_ge {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hϕ : IsAlternatingForm ϕ)
    (W : Submodule (ZMod p) V) :
    altRank ϕ ≤ altRank (restrictBilin ϕ W) + 2 * Module.finrank (ZMod p) (V ⧸ W) := by
  let N := LinearMap.ker ϕ
  let Vbar := V ⧸ N
  let ϕbar := quotBilin ϕ hϕ
  let Wbar : Submodule (ZMod p) Vbar := W.map N.mkQ
  -- Step 1: `altRank (restrictBilin ϕ W) = altRank (restrictBilin ϕbar Wbar)`
  let fW : W →ₗ[ZMod p] Wbar := N.mkQ.restrict fun w hw => Submodule.mem_map_of_mem hw
  have hfW_surj : Function.Surjective fW := by
    rintro ⟨q, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  have hfW_bilin : ∀ u v : W, restrictBilin ϕ W u v = restrictBilin ϕbar Wbar (fW u) (fW v) := by
    intro u v
    rfl
  let KW := LinearMap.ker (restrictBilin ϕ W)
  let KWbar := LinearMap.ker (restrictBilin ϕbar Wbar)
  have hker_comap : KW = KWbar.comap fW := by
    ext u
    simp only [KW, KWbar, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.ext_iff,
      LinearMap.zero_apply]
    constructor
    · intro hu y
      obtain ⟨v, rfl⟩ := hfW_surj y
      rw [← hfW_bilin u v, hu v]
    · intro hu v
      rw [hfW_bilin u v, hu (fW v)]
  let gQuot : (W ⧸ KW) →ₗ[ZMod p] (Wbar ⧸ KWbar) :=
    KW.liftQ (KWbar.mkQ.comp fW) fun u hu => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rw [hker_comap] at hu
      exact hu
  have hgQuot_bij : Function.Bijective gQuot := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun u hu => ?_) hq
      rw [LinearMap.mem_ker] at hu
      have hu' : fW u ∈ KWbar := by
        simpa [gQuot, LinearMap.mem_ker] using (Submodule.Quotient.mk_eq_zero KWbar).mp hu
      have hu'' : u ∈ KW := by rw [hker_comap]; exact hu'
      exact (Submodule.Quotient.mk_eq_zero KW).mpr hu''
    · intro q
      refine Submodule.Quotient.induction_on _ q fun y => ?_
      obtain ⟨u, rfl⟩ := hfW_surj y
      exact ⟨KW.mkQ u, rfl⟩
  have h_rank_eq : altRank (restrictBilin ϕ W) = altRank (restrictBilin ϕbar Wbar) :=
    (LinearEquiv.ofBijective gQuot hgQuot_bij).finrank_eq
  -- Step 2: `finrank (Vbar ⧸ Wbar) ≤ finrank (V ⧸ W)` via surjection `V ⧸ W →ₗ Vbar ⧸ Wbar`
  let hCodimMap : (V ⧸ W) →ₗ[ZMod p] (Vbar ⧸ Wbar) :=
    W.liftQ (Wbar.mkQ.comp N.mkQ) fun w hw => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hw
  have hCodim_surj : Function.Surjective hCodimMap := by
    intro q
    refine Submodule.Quotient.induction_on _ q fun q' => ?_
    refine Submodule.Quotient.induction_on _ q' fun v => ?_
    exact ⟨W.mkQ v, rfl⟩
  have hCodim_le : Module.finrank (ZMod p) (Vbar ⧸ Wbar) ≤ Module.finrank (ZMod p) (V ⧸ W) :=
    LinearMap.finrank_le_finrank_of_surjective hCodim_surj
  -- Step 3: Nondegenerate restriction bound on `(Vbar, ϕbar)`
  have hϕbar_surj : Function.Surjective ϕbar :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      (LinearMap.ker_eq_bot.mp (ker_quotBilin ϕ hϕ))
  let ψ : Vbar →ₗ[ZMod p] Module.Dual (ZMod p) Wbar := Wbar.dualRestrict.comp ϕbar
  have hψ_surj : Function.Surjective ψ := Subspace.dualRestrict_surjective.comp hϕbar_surj
  have hψ_rn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq] at hψ_rn
  have hWbar_quot := Submodule.finrank_quotient_add_finrank Wbar
  have hKWbar_le_kerψ : KWbar.map Wbar.subtype ≤ LinearMap.ker ψ := by
    rintro _ ⟨w, hw, rfl⟩
    change w ∈ KWbar at hw
    rw [LinearMap.mem_ker] at hw ⊢
    ext u
    exact LinearMap.congr_fun hw u
  have hKWbar_dim : Module.finrank (ZMod p) KWbar ≤ Module.finrank (ZMod p) (LinearMap.ker ψ) := by
    calc
      Module.finrank (ZMod p) KWbar
        = Module.finrank (ZMod p) (KWbar.map Wbar.subtype) :=
          (KWbar.equivMapOfInjective Wbar.subtype Wbar.injective_subtype).finrank_eq
      _ ≤ Module.finrank (ZMod p) (LinearMap.ker ψ) := Submodule.finrank_mono hKWbar_le_kerψ
  have hKWbar_quot := Submodule.finrank_quotient_add_finrank KWbar
  have hker_eq : Module.finrank (ZMod p) (LinearMap.ker ψ) =
      Module.finrank (ZMod p) (Vbar ⧸ Wbar) := by
    have h1 := hψ_rn.trans hWbar_quot.symm
    rw [add_comm (Module.finrank (ZMod p) (Vbar ⧸ Wbar))] at h1
    exact Nat.add_left_cancel h1
  have hKW_le : Module.finrank (ZMod p) KWbar ≤ Module.finrank (ZMod p) (V ⧸ W) :=
    hKWbar_dim.trans (hker_eq.le.trans hCodim_le)
  calc
    altRank ϕ = Module.finrank (ZMod p) (Vbar ⧸ Wbar) + Module.finrank (ZMod p) Wbar :=
      hWbar_quot.symm
    _ = Module.finrank (ZMod p) (Vbar ⧸ Wbar) +
          (Module.finrank (ZMod p) (Wbar ⧸ KWbar) + Module.finrank (ZMod p) KWbar) := by
      rw [← hKWbar_quot]
    _ ≤ Module.finrank (ZMod p) (V ⧸ W) +
          (altRank (restrictBilin ϕ W) + Module.finrank (ZMod p) (V ⧸ W)) := by
      rw [h_rank_eq]
      exact Nat.add_le_add hCodim_le (Nat.add_le_add_left hKW_le _)
    _ = altRank (restrictBilin ϕ W) + 2 * Module.finrank (ZMod p) (V ⧸ W) := by ring

private def sympInl {F : Type*} [CommRing F] (m₁ m₂ : ℕ)
    (u : (Fin m₁ → F) × (Fin m₁ → F)) : (Fin (m₁ + m₂) → F) × (Fin (m₁ + m₂) → F) :=
  (Fin.addCases u.1 (fun _ => 0), Fin.addCases u.2 (fun _ => 0))

private def sympInr {F : Type*} [CommRing F] (m₁ m₂ : ℕ)
    (v : (Fin m₂ → F) × (Fin m₂ → F)) : (Fin (m₁ + m₂) → F) × (Fin (m₁ + m₂) → F) :=
  (Fin.addCases (fun _ => 0) v.1, Fin.addCases (fun _ => 0) v.2)

private theorem stdSymp_inl_inl {F : Type*} [CommRing F] (m₁ m₂ : ℕ)
    (u₁ u₂ : (Fin m₁ → F) × (Fin m₁ → F)) :
    stdSymp F (m₁ + m₂) (sympInl m₁ m₂ u₁) (sympInl m₁ m₂ u₂) = stdSymp F m₁ u₁ u₂ := by
  simp [stdSymp_apply, sympInl, Fin.sum_univ_add]

private theorem stdSymp_inr_inr {F : Type*} [CommRing F] (m₁ m₂ : ℕ)
    (v₁ v₂ : (Fin m₂ → F) × (Fin m₂ → F)) :
    stdSymp F (m₁ + m₂) (sympInr m₁ m₂ v₁) (sympInr m₁ m₂ v₂) = stdSymp F m₂ v₁ v₂ := by
  simp [stdSymp_apply, sympInr, Fin.sum_univ_add]

private theorem stdSymp_inl_inr {F : Type*} [CommRing F] (m₁ m₂ : ℕ)
    (u : (Fin m₁ → F) × (Fin m₁ → F)) (v : (Fin m₂ → F) × (Fin m₂ → F)) :
    stdSymp F (m₁ + m₂) (sympInl m₁ m₂ u) (sympInr m₁ m₂ v) = 0 := by
  simp [stdSymp_apply, sympInl, sympInr, Fin.sum_univ_add]

private theorem stdSymp_inr_inl {F : Type*} [CommRing F] (m₁ m₂ : ℕ)
    (v : (Fin m₂ → F) × (Fin m₂ → F)) (u : (Fin m₁ → F) × (Fin m₁ → F)) :
    stdSymp F (m₁ + m₂) (sympInr m₁ m₂ v) (sympInl m₁ m₂ u) = 0 := by
  simp [stdSymp_apply, sympInl, sympInr, Fin.sum_univ_add]

/-- Lemma 4.3 (Orthogonal anchor composition) indexed directly by `Fin`. -/
private def anchorComp {F : Type*} [CommRing F] {m₁ m₂ k₁ k₂ : ℕ}
    (f₁ : Fin (k₁ + 1) → (Fin m₁ → F) × (Fin m₁ → F))
    (f₂ : Fin (k₂ + 1) → (Fin m₂ → F) × (Fin m₂ → F)) :
    Fin (k₁ + (k₂ + 1)) → (Fin (m₁ + m₂) → F) × (Fin (m₁ + m₂) → F) :=
  Fin.addCases
    (fun i => sympInl m₁ m₂ (f₁ i.succ))
    (fun j => sympInl m₁ m₂ (f₁ 0) + sympInr m₁ m₂ (f₂ j))

private theorem anchorComp_nonorth {F : Type*} [CommRing F] {m₁ m₂ k₁ k₂ : ℕ}
    {f₁ : Fin (k₁ + 1) → (Fin m₁ → F) × (Fin m₁ → F)}
    {f₂ : Fin (k₂ + 1) → (Fin m₂ → F) × (Fin m₂ → F)}
    (hf₁ : ∀ i j, i ≠ j → stdSymp F m₁ (f₁ i) (f₁ j) ≠ 0)
    (hf₂ : ∀ i j, i ≠ j → stdSymp F m₂ (f₂ i) (f₂ j) ≠ 0) :
    ∀ a b, a ≠ b → stdSymp F (m₁ + m₂) (anchorComp f₁ f₂ a) (anchorComp f₁ f₂ b) ≠ 0 := by
  intro a b
  refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) a
  · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b
    · intro hab h0
      have hi : i₁ ≠ i₂ := fun h => hab (by rw [h])
      simp only [anchorComp, Fin.addCases_left, stdSymp_inl_inl] at h0
      exact hf₁ i₁.succ i₂.succ (Fin.succ_inj.not.mpr hi) h0
    · intro _ h0
      simp only [anchorComp, Fin.addCases_left, Fin.addCases_right, map_add,
        stdSymp_inl_inl, stdSymp_inl_inr, add_zero] at h0
      exact hf₁ i₁.succ 0 (Fin.succ_ne_zero i₁) h0
  · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b
    · intro _ h0
      simp only [anchorComp, Fin.addCases_left, Fin.addCases_right, map_add, LinearMap.add_apply,
        stdSymp_inl_inl, stdSymp_inr_inl, add_zero] at h0
      exact hf₁ 0 i₂.succ (Fin.succ_ne_zero i₂).symm h0
    · intro hab h0
      have hj : j₁ ≠ j₂ := fun h => hab (by rw [h])
      simp only [anchorComp, Fin.addCases_right, map_add, LinearMap.add_apply,
        stdSymp_inl_inl, stdSymp_inl_inr, stdSymp_inr_inl, stdSymp_inr_inr,
        stdSymp_alternating F m₁ (f₁ 0), add_zero, zero_add] at h0
      exact hf₂ j₁ j₂ hj h0

/-- Pairwise nonorthogonal clique of size `p + 1` in a single hyperbolic plane over `ZMod p`. -/
private def planeClique (p : ℕ) [Fact p.Prime] :
    Fin (p + 1) → (Fin 1 → ZMod p) × (Fin 1 → ZMod p) :=
  Fin.lastCases
    (fun _ => 0, fun _ => 1)
    (fun i => (fun _ => 1, fun _ => (i.val : ZMod p)))

private theorem planeClique_nonorth (p : ℕ) [Fact p.Prime] :
    ∀ a b, a ≠ b → stdSymp (ZMod p) 1 (planeClique p a) (planeClique p b) ≠ 0 := by
  intro a b
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · intro hab
      exact absurd rfl hab
    · intro _
      simp [planeClique, stdSymp_apply]
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · intro _
      simp [planeClique, stdSymp_apply]
    · intro hab
      have hij : i ≠ j := fun h => hab (by rw [h])
      simp only [planeClique, Fin.lastCases_castSucc, stdSymp_apply, Fin.sum_univ_one, one_mul]
      rw [sub_ne_zero]
      intro heq
      apply hij
      apply Fin.ext
      have hval := congr_arg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt i.isLt, eq_comm] at hval

private def castCliqueIdx {F : Type*} {m₁ m₂ k₁ k₂ : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    (f : Fin k₁ → (Fin m₁ → F) × (Fin m₁ → F)) :
    Fin k₂ → (Fin m₂ → F) × (Fin m₂ → F) :=
  fun i => (fun j => (f (i.cast hk.symm)).1 (j.cast hm.symm),
            fun j => (f (i.cast hk.symm)).2 (j.cast hm.symm))

private theorem castCliqueIdx_nonorth {F : Type*} [CommRing F] {m₁ m₂ k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (hm : m₁ = m₂)
    {f : Fin k₁ → (Fin m₁ → F) × (Fin m₁ → F)}
    (hf : ∀ i j, i ≠ j → stdSymp F m₁ (f i) (f j) ≠ 0) :
    ∀ a b, a ≠ b → stdSymp F m₂ (castCliqueIdx hk hm f a) (castCliqueIdx hk hm f b) ≠ 0 := by
  subst hk; subst hm
  exact hf

/-- Iterated orthogonal anchor composition of `m` single-plane cliques of size `p + 1`. -/
private def iterPlaneClique (p : ℕ) [Fact p.Prime] :
    (m : ℕ) → Fin (p * m + 1) → (Fin m → ZMod p) × (Fin m → ZMod p)
  | 0 => fun _ => 0
  | m + 1 =>
    castCliqueIdx (by ring) rfl (anchorComp (iterPlaneClique p m) (planeClique p))

private theorem iterPlaneClique_nonorth (p : ℕ) [Fact p.Prime] :
    ∀ (m : ℕ) (a b : Fin (p * m + 1)), a ≠ b →
      stdSymp (ZMod p) m (iterPlaneClique p m a) (iterPlaneClique p m b) ≠ 0
  | 0, a, b, hab => absurd (Fin.ext (by omega)) hab
  | m + 1, a, b, hab =>
    castCliqueIdx_nonorth _ _
      (anchorComp_nonorth (iterPlaneClique_nonorth p m) (planeClique_nonorth p)) a b hab

/-- Lecomte's explicit 13-vector pairwise nonorthogonal family in `(Fin 3 → ZMod 3)²`. -/
private def block3 : Fin (12 + 1) → (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3)
  | 0 => (![1, 0, 1], ![2, 2, 1])
  | 1 => (![0, 1, 0], ![1, 0, 2])
  | 2 => (![0, 0, 0], ![1, 1, 0])
  | 3 => (![0, 1, 2], ![1, 2, 1])
  | 4 => (![1, 1, 2], ![2, 0, 0])
  | 5 => (![1, 0, 2], ![1, 1, 2])
  | 6 => (![1, 0, 2], ![0, 1, 0])
  | 7 => (![1, 1, 2], ![0, 1, 1])
  | 8 => (![1, 1, 0], ![1, 0, 1])
  | 9 => (![1, 0, 2], ![2, 0, 1])
  | 10 => (![1, 0, 1], ![0, 1, 1])
  | 11 => (![1, 1, 1], ![0, 1, 1])
  | 12 => (![1, 0, 1], ![2, 1, 0])

private theorem block3_nonorth :
    ∀ a b : Fin (12 + 1), a ≠ b → stdSymp (ZMod 3) 3 (block3 a) (block3 b) ≠ 0 := by
  decide

private def iterBlock3 : (q : ℕ) → Fin (12 * q + 1) → (Fin (3 * q) → ZMod 3) × (Fin (3 * q) → ZMod 3)
  | 0 => fun _ => 0
  | q + 1 => castCliqueIdx (by ring) (by ring) (anchorComp (iterBlock3 q) block3)

private theorem iterBlock3_nonorth :
    ∀ (q : ℕ) (a b : Fin (12 * q + 1)), a ≠ b →
      stdSymp (ZMod 3) (3 * q) (iterBlock3 q a) (iterBlock3 q b) ≠ 0
  | 0, a, b, hab => absurd (Fin.ext (by omega)) hab
  | q + 1, a, b, hab =>
    castCliqueIdx_nonorth _ _
      (anchorComp_nonorth (iterBlock3_nonorth q) block3_nonorth) a b hab

private theorem exists_stdSymp_clique (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ (k : ℕ) (f : Fin (k + 1) → (Fin m → ZMod p) × (Fin m → ZMod p)),
      (∀ a b, a ≠ b → stdSymp (ZMod p) m (f a) (f b) ≠ 0) ∧
      twoKappa p * m + 1 ≤ (k + 1) + creditLoss p := by
  by_cases hp3 : p = 3
  · subst hp3
    let q := m / 3
    let r := m % 3
    have hm_eq : 3 * q + r = m := Nat.div_add_mod m 3
    let f := castCliqueIdx (show 12 * q + (3 * r + 1) = (12 * q + 3 * r) + 1 by ring) hm_eq
      (anchorComp (iterBlock3 q) (iterPlaneClique 3 r))
    have hf : ∀ a b, a ≠ b → stdSymp (ZMod 3) m (f a) (f b) ≠ 0 :=
      castCliqueIdx_nonorth _ _
        (anchorComp_nonorth (iterBlock3_nonorth q) (iterPlaneClique_nonorth 3 r))
    refine ⟨12 * q + 3 * r, f, hf, ?_⟩
    simp only [twoKappa, creditLoss, ↓reduceIte, Nat.reduceEqDiff]
    omega
  · refine ⟨p * m, iterPlaneClique p m, iterPlaneClique_nonorth p m, ?_⟩
    unfold twoKappa creditLoss
    by_cases hp2 : p = 2
    · subst hp2
      simp
    · simp [hp2, hp3]

/-- Lemma 4.4 (Scalar clique credit): `(V, ϕ)` contains a nonempty pairwise nonorthogonal
`Finset V` of cardinality satisfying `twoKappa p * (altRank ϕ / 2) + 1 ≤ C.card + creditLoss p`
(and `twoKappa p * (altRank ϕ / 2) + 1 ≤ C.card` whenever `p ≠ 3` or `altRank ϕ = 0`). -/
theorem scalar_clique_credit {p : ℕ} [Fact p.Prime] {V : Type*} [DecidableEq V]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hϕ : IsAlternatingForm ϕ) :
    ∃ C : Finset V, C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ϕ x y ≠ 0) ∧
      twoKappa p * (altRank ϕ / 2) + 1 ≤ C.card + creditLoss p := by
  obtain ⟨m, eV, hdimV, heV⟩ :=
    exists_stdSymp_isometry (quotBilin ϕ hϕ) (quotBilin_alternating ϕ hϕ) (ker_quotBilin ϕ hϕ)
  have hm_div : altRank ϕ / 2 = m := by
    change Module.finrank (ZMod p) (V ⧸ LinearMap.ker ϕ) / 2 = m
    rw [hdimV]
    omega
  obtain ⟨k, f, hf_nonorth, hk_bound⟩ := exists_stdSymp_clique p m
  let liftVec : Fin (k + 1) → V := fun i =>
    Classical.choose ((LinearMap.ker ϕ).mkQ_surjective (eV.symm (f i)))
  have hlift_mkQ : ∀ i, (LinearMap.ker ϕ).mkQ (liftVec i) = eV.symm (f i) := fun i =>
    Classical.choose_spec ((LinearMap.ker ϕ).mkQ_surjective (eV.symm (f i)))
  have hlift_bilin : ∀ i j, ϕ (liftVec i) (liftVec j) = stdSymp (ZMod p) m (f i) (f j) := by
    intro i j
    rw [← quotBilin_mkQ ϕ hϕ, hlift_mkQ, hlift_mkQ, heV, eV.apply_symm_apply, eV.apply_symm_apply]
  have hlift_inj : Function.Injective liftVec := by
    intro i j hij
    by_contra hne
    have h0 : ϕ (liftVec i) (liftVec j) = 0 := by
      rw [hij]
      exact hϕ (liftVec j)
    rw [hlift_bilin] at h0
    exact hf_nonorth i j hne h0
  refine ⟨Finset.univ.image liftVec, ?_, ?_, ?_⟩
  · exact ⟨liftVec 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun h => hxy (by rw [h])
    rw [hlift_bilin]
    exact hf_nonorth i j hij
  · rw [hm_div, Finset.card_image_of_injective _ hlift_inj, Finset.card_fin]
    exact hk_bound

/-- Linear-algebra core of Lemma 5.4 (Hyperbolic transversal clique): if `ϕ` is nondegenerate
(`LinearMap.ker ϕ = ⊥`) and alternating, and `U ≤ V` is isotropic, then for every
`1 ≤ d` with `d ≤ Module.finrank (ZMod p) U`, there exist `d + 1` pairwise nonorthogonal
vectors `v : Fin (d + 1) → V` lying in pairwise distinct `U`-cosets (`v i - v j ∉ U`). -/
theorem hyperbolic_transversal_clique {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (hϕ : IsAlternatingForm ϕ)
    (hnd : LinearMap.ker ϕ = ⊥)
    (U : Submodule (ZMod p) V) (hU : ∀ x ∈ U, ∀ y ∈ U, ϕ x y = 0)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ Module.finrank (ZMod p) U) :
    ∃ v : Fin (d + 1) → V,
      (∀ i j, i ≠ j → ϕ (v i) (v j) ≠ 0) ∧
      (∀ i j, i ≠ j → v i - v j ∉ U) := by
  have _ := hd1
  let b := Module.finBasis (ZMod p) U
  let yU : Fin d → U := fun i => b (Fin.castLE hd i)
  let y : Fin d → V := fun i => (yU i : V)
  have hy_mem : ∀ i : Fin d, y i ∈ U := fun i => (yU i).2
  have hy_iso : ∀ i j : Fin d, ϕ (y i) (y j) = 0 :=
    fun i j => hU (y i) (hy_mem i) (y j) (hy_mem j)
  have hϕ_surj : Function.Surjective ϕ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      (LinearMap.ker_eq_bot.mp hnd)
  let ψ : V →ₗ[ZMod p] Module.Dual (ZMod p) U := U.dualRestrict.comp ϕ
  have hψ_surj : Function.Surjective ψ := Subspace.dualRestrict_surjective.comp hϕ_surj
  let x' : Fin d → V := fun i =>
    Classical.choose (hψ_surj (b.coord (Fin.castLE hd i)))
  have hx'_spec : ∀ i : Fin d, ψ (x' i) = b.coord (Fin.castLE hd i) := fun i =>
    Classical.choose_spec (hψ_surj (b.coord (Fin.castLE hd i)))
  have hx'_y : ∀ i h : Fin d, ϕ (x' i) (y h) = if i = h then 1 else 0 := by
    intro i h
    have h1 := LinearMap.congr_fun (hx'_spec i) (yU h)
    change ϕ (x' i) (y h) = b.coord (Fin.castLE hd i) (b (Fin.castLE hd h)) at h1
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have heq_iff : (Fin.castLE hd h = Fin.castLE hd i) ↔ i = h := by
      constructor
      · intro he
        exact Fin.ext (Fin.ext_iff.mp he).symm
      · rintro rfl
        rfl
    simp [heq_iff]
  have hy_x' : ∀ h i : Fin d, ϕ (y h) (x' i) = if i = h then -1 else 0 := by
    intro h i
    rw [hϕ.skew, hx'_y]
    split_ifs <;> simp
  let x : Fin d → V := fun r =>
    x' r - ∑ h : Fin d, (if h.val < r.val then ϕ (x' h) (x' r) else 0) • y h
  have hx_y : ∀ i k : Fin d, ϕ (x i) (y k) = if i = k then 1 else 0 := by
    intro i k
    dsimp only [x]
    rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
    have hsum0 : (∑ h : Fin d,
        ϕ ((if h.val < i.val then ϕ (x' h) (x' i) else 0) • y h) (y k)) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [map_smul, LinearMap.smul_apply, hy_iso, smul_zero]
    rw [hsum0, sub_zero, hx'_y]
  have hy_x : ∀ k i : Fin d, ϕ (y k) (x i) = if i = k then -1 else 0 := by
    intro k i
    rw [hϕ.skew, hx_y]
    split_ifs <;> simp
  have hx_x_lt : ∀ i r : Fin d, i.val < r.val → ϕ (x i) (x r) = 0 := by
    intro i r hir
    have hr_expand : ϕ (x i) (x r) = ϕ (x i) (x' r) -
        ∑ a : Fin d, (if a.val < r.val then ϕ (x' a) (x' r) else 0) * ϕ (x i) (y a) := by
      change ϕ (x i) (x' r - ∑ a : Fin d, (if a.val < r.val then ϕ (x' a) (x' r) else 0) • y a) = _
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul]
    have hsum_a : (∑ a : Fin d, (if a.val < r.val then ϕ (x' a) (x' r) else 0) * ϕ (x i) (y a)) =
        ϕ (x' i) (x' r) := by
      have hir' : i < r := Fin.lt_def.mpr hir
      simp_rw [hx_y]
      simp [hir']
    have hi_expand : ϕ (x i) (x' r) = ϕ (x' i) (x' r) := by
      change ϕ (x' i - ∑ b : Fin d, (if b.val < i.val then ϕ (x' b) (x' i) else 0) • y b) (x' r) = _
      rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
      have hsum_b : (∑ b : Fin d,
          ϕ ((if b.val < i.val then ϕ (x' b) (x' i) else 0) • y b) (x' r)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hy_x']
        by_cases hbr : r = b
        · subst hbr
          have hnot : ¬ r.val < i.val := by omega
          simp [hnot]
        · simp [hbr]
      rw [hsum_b, sub_zero]
    rw [hr_expand, hsum_a, hi_expand, sub_self]
  have hx_x : ∀ i r : Fin d, ϕ (x i) (x r) = 0 := by
    intro i r
    rcases lt_trichotomy i.val r.val with hlt | heq | hgt
    · exact hx_x_lt i r hlt
    · rw [Fin.ext heq]
      exact hϕ (x r)
    · rw [hϕ.skew, hx_x_lt r i hgt, neg_zero]
  let s : Fin d → V := fun i => ∑ h : Fin d, if h.val < i.val then y h else 0
  have hs_mem : ∀ i : Fin d, s i ∈ U := by
    intro i
    refine Submodule.sum_mem U fun h _ => ?_
    split_ifs
    · exact hy_mem h
    · exact U.zero_mem
  let v0 : V := ∑ h : Fin d, y h
  have hv0_mem : v0 ∈ U := Submodule.sum_mem U fun h _ => hy_mem h
  let v : Fin (d + 1) → V := Fin.cases v0 fun i => x i + s i
  have hv0_succ : ∀ j : Fin d, ϕ v0 (x j + s j) = -1 := by
    intro j
    rw [map_add, hU v0 hv0_mem (s j) (hs_mem j), add_zero]
    dsimp only [v0]
    rw [map_sum, LinearMap.sum_apply]
    simp_rw [hy_x]
    simp
  refine ⟨v, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · intro hab
        exact absurd rfl hab
      · intro _
        simp only [v, Fin.cases_zero, Fin.cases_succ, hv0_succ]
        exact neg_ne_zero.mpr one_ne_zero
    · refine Fin.cases ?_ (fun j => ?_) b
      · intro _
        simp only [v, Fin.cases_zero, Fin.cases_succ]
        rw [hϕ.skew, hv0_succ, neg_neg]
        exact one_ne_zero
      · intro hab
        have hij : i ≠ j := fun h => hab (by rw [h])
        simp only [v, Fin.cases_succ]
        have hexp : ϕ (x i + s i) (x j + s j) =
            ϕ (x i) (s j) + ϕ (s i) (x j) := by
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx_x i j,
            hU (s i) (hs_mem i) (s j) (hs_mem j), zero_add, add_zero, add_comm]
        have h1 : ϕ (x i) (s j) = if i.val < j.val then 1 else 0 := by
          dsimp only [s]
          rw [map_sum]
          have hterm : ∀ h : Fin d, ϕ (x i) (if h.val < j.val then y h else 0) =
              if i = h then (if h.val < j.val then 1 else 0) else 0 := by
            intro h
            by_cases hlt : h.val < j.val
            · simp [hlt, hx_y]
            · simp [hlt]
          simp_rw [hterm]
          simp
        have h2 : ϕ (s i) (x j) = if j.val < i.val then -1 else 0 := by
          dsimp only [s]
          rw [map_sum, LinearMap.sum_apply]
          have hterm : ∀ h : Fin d, ϕ (if h.val < i.val then y h else 0) (x j) =
              if j = h then (if h.val < i.val then -1 else 0) else 0 := by
            intro h
            by_cases hlt : h.val < i.val
            · simp [hlt, hy_x]
            · simp [hlt]
          simp_rw [hterm]
          simp
        rw [hexp, h1, h2]
        by_cases hlt : i.val < j.val
        · have hnot : ¬ j.val < i.val := by omega
          simp [hlt, hnot]
        · have hgt : j.val < i.val := by
            have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
            omega
          simp [hlt, hgt]
  · intro a b
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · intro hab
        exact absurd rfl hab
      · intro _ hmem
        simp only [v, Fin.cases_zero, Fin.cases_succ] at hmem
        have hxj : x j ∈ U := by
          have h1 : v0 - s j - (v0 - (x j + s j)) ∈ U :=
            U.sub_mem (U.sub_mem hv0_mem (hs_mem j)) hmem
          have heq : v0 - s j - (v0 - (x j + s j)) = x j := by abel
          rwa [heq] at h1
        have h0 := hU (x j) hxj (y j) (hy_mem j)
        simp only [hx_y, ↓reduceIte] at h0
        exact one_ne_zero h0
    · refine Fin.cases ?_ (fun j => ?_) b
      · intro _ hmem
        simp only [v, Fin.cases_zero, Fin.cases_succ] at hmem
        have hxi : x i ∈ U := by
          have h1 : (x i + s i - v0) - s i + v0 ∈ U :=
            U.add_mem (U.sub_mem hmem (hs_mem i)) hv0_mem
          have heq : (x i + s i - v0) - s i + v0 = x i := by abel
          rwa [heq] at h1
        have h0 := hU (x i) hxi (y i) (hy_mem i)
        simp only [hx_y, ↓reduceIte] at h0
        exact one_ne_zero h0
      · intro hab hmem
        have hij : i ≠ j := fun h => hab (by rw [h])
        simp only [v, Fin.cases_succ] at hmem
        have hxij : x i - x j ∈ U := by
          have h1 : ((x i + s i) - (x j + s j)) - s i + s j ∈ U :=
            U.add_mem (U.sub_mem hmem (hs_mem i)) (hs_mem j)
          have heq : ((x i + s i) - (x j + s j)) - s i + s j = x i - x j := by abel
          rwa [heq] at h1
        have h0 := hU (x i - x j) hxij (y i) (hy_mem i)
        simp only [map_sub, LinearMap.sub_apply, hx_y, ↓reduceIte, hij.symm, sub_zero] at h0
        exact one_ne_zero h0

/-- Extraspecial `2`-group (discrete Heisenberg group over `ZMod 2` of genus `m`). -/
@[ext]
private structure Heis (m : ℕ) : Type where
  x : Fin m → ZMod 2
  y : Fin m → ZMod 2
  z : ZMod 2
  deriving DecidableEq

private def heisEquiv (m : ℕ) :
    Heis m ≃ ((Fin m → ZMod 2) × (Fin m → ZMod 2)) × ZMod 2 where
  toFun a := ((a.x, a.y), a.z)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

private instance instFintypeHeis (m : ℕ) : Fintype (Heis m) :=
  Fintype.ofEquiv _ (heisEquiv m).symm

private instance instGroupHeis (m : ℕ) : Group (Heis m) where
  one := ⟨0, 0, 0⟩
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + ∑ i : Fin m, a.x i * b.y i⟩
  inv a := ⟨-a.x, -a.y, -a.z + ∑ i : Fin m, a.x i * a.y i⟩
  mul_assoc a b c := by
    ext i
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change (a.z + b.z + ∑ j : Fin m, a.x j * b.y j) + c.z +
          ∑ j : Fin m, (a.x j + b.x j) * c.y j =
        a.z + (b.z + c.z + ∑ j : Fin m, b.x j * c.y j) +
          ∑ j : Fin m, a.x j * (b.y j + c.y j)
      have h1 : (∑ j : Fin m, (a.x j + b.x j) * c.y j) =
          (∑ j : Fin m, a.x j * c.y j) + ∑ j : Fin m, b.x j * c.y j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
      have h2 : (∑ j : Fin m, a.x j * (b.y j + c.y j)) =
          (∑ j : Fin m, a.x j * b.y j) + ∑ j : Fin m, a.x j * c.y j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
      rw [h1, h2]
      ring
  one_mul a := by
    ext i
    · exact zero_add _
    · exact zero_add _
    · change 0 + a.z + ∑ j : Fin m, 0 * a.y j = a.z
      simp
  mul_one a := by
    ext i
    · exact add_zero _
    · exact add_zero _
    · change a.z + 0 + ∑ j : Fin m, a.x j * 0 = a.z
      simp
  inv_mul_cancel a := by
    ext i
    · exact neg_add_cancel (a.x i)
    · exact neg_add_cancel (a.y i)
    · change (-a.z + ∑ j : Fin m, a.x j * a.y j) + a.z +
          ∑ j : Fin m, (-a.x j) * a.y j = 0
      have h1 : (∑ j : Fin m, (-a.x j) * a.y j) = -∑ j : Fin m, a.x j * a.y j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => neg_mul _ _
      rw [h1]
      ring

private theorem heis_comm_iff {m : ℕ} (a b : Heis m) :
    a * b = b * a ↔ stdSymp (ZMod 2) m (a.x, a.y) (b.x, b.y) = 0 := by
  constructor
  · intro h
    have hz : (a * b).z = (b * a).z := congr_arg Heis.z h
    change a.z + b.z + ∑ i : Fin m, a.x i * b.y i =
      b.z + a.z + ∑ i : Fin m, b.x i * a.y i at hz
    rw [stdSymp_apply, Finset.sum_sub_distrib]
    linear_combination hz
  · intro h
    rw [stdSymp_apply, Finset.sum_sub_distrib] at h
    ext i
    · exact add_comm _ _
    · exact add_comm _ _
    · change a.z + b.z + ∑ j : Fin m, a.x j * b.y j =
        b.z + a.z + ∑ j : Fin m, b.x j * a.y j
      linear_combination h

private theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  have hlt : c.val < 2 := ZMod.val_lt c
  have hne : c.val ≠ 0 := fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
  have h1 : c.val = (1 : ZMod 2).val := by
    change c.val = 1
    omega
  exact ZMod.val_injective 2 h1

private theorem heis_hasNoncommutingBound (m : ℕ) :
    HasNoncommutingBound (Heis m) (2 * m + 1) := by
  intro F hF
  by_contra hgt
  rw [not_le] at hgt
  have hle : 2 * m + 2 ≤ F.card := by omega
  let eF := F.equivFin.symm
  let elem : Fin (2 * m + 2) → Heis m := fun i => (eF (Fin.castLE hle i)).1
  have helem_mem : ∀ i, elem i ∈ F := fun i => (eF (Fin.castLE hle i)).2
  have helem_inj : Function.Injective elem := by
    intro i j hij
    have hsub : eF (Fin.castLE hle i) = eF (Fin.castLE hle j) := Subtype.ext hij
    have hcast := eF.injective hsub
    exact Fin.ext (congr_arg (fun x : Fin F.card => x.val) hcast)
  let v : Fin (2 * m + 2) → (Fin m → ZMod 2) × (Fin m → ZMod 2) :=
    fun i => ((elem i).x, (elem i).y)
  have hv_pair : ∀ i j, i ≠ j → stdSymp (ZMod 2) m (v i) (v j) = 1 := by
    intro i j hij
    have hnc := hF (elem i) (helem_mem i) (elem j) (helem_mem j) (helem_inj.ne hij)
    have hne0 : stdSymp (ZMod 2) m (v i) (v j) ≠ 0 :=
      fun h0 => hnc ((heis_comm_iff (elem i) (elem j)).mpr h0)
    exact zmod2_eq_one_of_ne_zero hne0
  let w : Fin (2 * m + 1) → (Fin m → ZMod 2) × (Fin m → ZMod 2) :=
    fun i => v i.succ - v 0
  have hnot_li : ¬ LinearIndependent (ZMod 2) w := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_fin_fun] at hcard
    omega
  obtain ⟨g, hsum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  let I : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun i => g i ≠ 0
  have hj₀_mem : j₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  have hsumI : ∑ i ∈ I, w i = 0 := by
    have hrew : (∑ i : Fin (2 * m + 1), g i • w i) = ∑ i ∈ I, w i := by
      calc
        (∑ i : Fin (2 * m + 1), g i • w i)
          = ∑ i : Fin (2 * m + 1), if g i ≠ 0 then g i • w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hgi : g i = 0
            · simp [hgi]
            · simp [hgi]
        _ = ∑ i ∈ I, g i • w i := (Finset.sum_filter _ _).symm
        _ = ∑ i ∈ I, w i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2, one_smul]
    rwa [hrew] at hsum
  by_cases hcardI : ((I.card : ℕ) : ZMod 2) = 0
  · have hpair : stdSymp (ZMod 2) m (∑ i ∈ I, w i) (w j₀) = 0 := by
      rw [hsumI, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply, ← Finset.add_sum_erase I _ hj₀_mem,
      stdSymp_alternating (ZMod 2) m (w j₀), zero_add] at hpair
    have herase : (∑ i ∈ I.erase j₀, stdSymp (ZMod 2) m (w i) (w j₀)) =
        (((I.erase j₀).card : ℕ) : ZMod 2) := by
      have hterm : ∀ i ∈ I.erase j₀, stdSymp (ZMod 2) m (w i) (w j₀) = 1 := by
        intro i hi
        have hij₀ : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        dsimp only [w]
        rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
          hv_pair i.succ j₀.succ (Fin.succ_inj.not.mpr hij₀),
          hv_pair i.succ 0 (Fin.succ_ne_zero i),
          hv_pair 0 j₀.succ (Fin.succ_ne_zero j₀).symm,
          stdSymp_alternating (ZMod 2) m (v 0)]
        decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [herase] at hpair
    have hcard_eq : (I.erase j₀).card + 1 = I.card := Finset.card_erase_add_one hj₀_mem
    have hcast_eq := congr_arg (Nat.cast (R := ZMod 2)) hcard_eq
    push_cast at hcast_eq
    rw [hpair, hcardI, zero_add] at hcast_eq
    exact one_ne_zero hcast_eq
  · have hpair : stdSymp (ZMod 2) m (∑ i ∈ I, w i) (v 0) = 0 := by
      rw [hsumI, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply] at hpair
    have hval : (∑ i ∈ I, stdSymp (ZMod 2) m (w i) (v 0)) = ((I.card : ℕ) : ZMod 2) := by
      have hterm : ∀ i ∈ I, stdSymp (ZMod 2) m (w i) (v 0) = 1 := by
        intro i _
        dsimp only [w]
        rw [map_sub, LinearMap.sub_apply,
          hv_pair i.succ 0 (Fin.succ_ne_zero i),
          stdSymp_alternating (ZMod 2) m (v 0), sub_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hval] at hpair
    exact hcardI hpair

private theorem heis_not_covered (m : ℕ) (hm : 1 ≤ m) :
    ¬ CanBeCoveredByAbelianSubgroups (Heis m) (2 ^ m) := by
  classical
  rintro ⟨s, H, hs, hab, hcov⟩
  let S := (Fin m → ZMod 2) × (Fin m → ZMod 2)
  have hdimS : Module.finrank (ZMod 2) S = 2 * m := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  have hcardS : Fintype.card S = 2 ^ (2 * m) := by
    rw [← FiniteField.pow_finrank_eq_card 2 S, hdimS]
  let U : Fin s → Submodule (ZMod 2) S := fun i =>
    { carrier := {u : S | ∃ a ∈ H i, (a.x, a.y) = u}
      zero_mem' := ⟨1, (H i).one_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, (H i).mul_mem ha hb, rfl⟩
      smul_mem' := by
        intro c u hu
        by_cases hc : c = 0
        · subst hc
          rw [zero_smul]
          exact ⟨1, (H i).one_mem, rfl⟩
        · rw [zmod2_eq_one_of_ne_zero hc, one_smul]
          exact hu }
  have hU_iso : ∀ (i : Fin s), ∀ u ∈ U i, ∀ v ∈ U i, stdSymp (ZMod 2) m u v = 0 := by
    rintro i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (heis_comm_iff a b).mp (hab i ha hb)
  have hsymp_surj : Function.Surjective (stdSymp (ZMod 2) m) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      (LinearMap.ker_eq_bot.mp (ker_stdSymp (ZMod 2) m))
  have hU_card : ∀ i : Fin s, ((U i : Set S).toFinset.erase 0).card ≤ 2 ^ m - 1 := by
    intro i
    let ψ : S →ₗ[ZMod 2] Module.Dual (ZMod 2) (U i) := (U i).dualRestrict.comp (stdSymp (ZMod 2) m)
    have hψ_surj : Function.Surjective ψ := Subspace.dualRestrict_surjective.comp hsymp_surj
    have hψ_rn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq, hdimS] at hψ_rn
    have hU_le_ker : U i ≤ LinearMap.ker ψ := by
      intro u hu
      rw [LinearMap.mem_ker]
      ext ⟨v, hv⟩
      exact hU_iso i u hu v hv
    have hle_ker : Module.finrank (ZMod 2) (U i) ≤ Module.finrank (ZMod 2) (LinearMap.ker ψ) :=
      Submodule.finrank_mono hU_le_ker
    have hdimU : Module.finrank (ZMod 2) (U i) ≤ m := by omega
    have hcardUi : Fintype.card (U i) ≤ 2 ^ m := by
      rw [← FiniteField.pow_finrank_eq_card 2 (U i)]
      exact Nat.pow_le_pow_right (by norm_num) hdimU
    have htoFinset_card : (U i : Set S).toFinset.card = Fintype.card (U i) :=
      Set.toFinset_card (U i : Set S)
    have h0_mem : (0 : S) ∈ (U i : Set S).toFinset := Set.mem_toFinset.mpr (U i).zero_mem
    rw [Finset.card_erase_of_mem h0_mem, htoFinset_card]
    exact Nat.sub_le_sub_right hcardUi 1
  have hsub : ((Finset.univ : Finset S).erase 0) ⊆
      Finset.univ.biUnion fun i : Fin s => (U i : Set S).toFinset.erase 0 := by
    intro u hu
    have hne : u ≠ 0 := (Finset.mem_erase.mp hu).1
    obtain ⟨i, hi⟩ := hcov ⟨u.1, u.2, 0⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_erase.mpr ⟨hne, ?_⟩⟩
    exact Set.mem_toFinset.mpr ⟨⟨u.1, u.2, 0⟩, hi, rfl⟩
  have hcount : 2 ^ (2 * m) - 1 ≤ 2 ^ m * (2 ^ m - 1) := by
    calc
      2 ^ (2 * m) - 1 = ((Finset.univ : Finset S).erase 0).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : S)), Finset.card_univ, hcardS]
      _ ≤ (Finset.univ.biUnion fun i : Fin s => (U i : Set S).toFinset.erase 0).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ i : Fin s, ((U i : Set S).toFinset.erase 0).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin s, (2 ^ m - 1) := Finset.sum_le_sum fun i _ => hU_card i
      _ = s * (2 ^ m - 1) := by simp
      _ ≤ 2 ^ m * (2 ^ m - 1) := Nat.mul_le_mul_right _ hs
  have hpow_mul : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by
    rw [two_mul, pow_add]
  have h2m : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [hpow_mul, Nat.mul_sub_left_distrib, mul_one] at hcount
  have hpos_sq : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Lemma 4.6 (Extraspecial 2-group lower bound): for every `m ≥ 1`, there is a finite group `E`
in `Type 0` with `HasNoncommutingBound E (2 * m + 1)` that cannot be covered by `2 ^ m`
abelian subgroups. -/
theorem extraspecial_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ (E : Type) (_ : Group E) (_ : Fintype E),
      HasNoncommutingBound E (2 * m + 1) ∧
      ¬ CanBeCoveredByAbelianSubgroups E (2 ^ m) :=
  ⟨Heis m, inferInstance, inferInstance, heis_hasNoncommutingBound m, heis_not_covered m hm⟩

end JSP000125
