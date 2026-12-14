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
import JSP000125.Symplectic
import OAI.GroupTheory.PolycyclicRecognition.Algebra.CentralCommutatorPowers
import OAI.GroupTheory.PolycyclicRecognition.Algebra.ClassTwoCommutatorPairing
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# JSP-000125 (Erdős Problem #117): Central-Factor Descent in Finite `p`-Groups

Formalizes Section 5 of Lecomte (`arXiv:2608.20507v1`):
1. `nonempty_centralFactorSeries`: refines `commutator P` into central prime steps
   `⊥ = K 0 ≤ K 1 ≤ ⋯ ≤ K L = commutator P` with `|K (i + 1)| = p * |K i|` and
   `[K (i + 1), P] ≤ K i`, so `p ^ L = Nat.card (commutator P)`.
2. `buildStageFormModel`: uses `OAI.PolycyclicRecognition` class-two commutator bilinearity and
   power collection to construct the nondegenerate alternating `ZMod p`-form `ϕ` on `A / R`.
3. `exists_worst_branch`: extracts a root-to-leaf branch `P = A 0 ≥ A 1 ≥ ⋯ ≥ A L` bounding the
   abelian covering number of `P` by `∏ j : Fin L, (p ^ (B.rho j / 2) + 1)`.
4. `DescentBranch.transversal_clique`, `DescentBranch.interaction_product_bound`,
   `DescentBranch.expensive_small_interaction`, and `DescentBranch.selected_stage_bound`:
   controls cross-stage interaction ranks via transversal product cliques and nested stage anchors.
-/

namespace JSP000125

open scoped commutatorElement

/-! ### 1. Central-factor series of `commutator P` -/

private lemma exists_central_prime_step {P : Type} [Group P] [Fintype P] {p : ℕ}
    [hp : Fact p.Prime] (hP : IsPGroup p P) (M : Subgroup P) [M.Normal]
    (hM_le : M ≤ commutator P) (hM_lt : M < commutator P) :
    ∃ (M' : Subgroup P), M'.Normal ∧ M ≤ M' ∧ M' ≤ commutator P ∧
      Nat.card M' = p * Nat.card M ∧
      (∀ x ∈ M', ∀ g : P, ⁅x, g⁆ ∈ M) := by
  classical
  let π := QuotientGroup.mk' M
  let Q := P ⧸ M
  have hQ : IsPGroup p Q := hP.to_quotient M
  have : Group.IsNilpotent Q := hQ.isNilpotent
  let N : Subgroup Q := (commutator P).map π
  have : N.Normal := Subgroup.Normal.map inferInstance π QuotientGroup.mk_surjective
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    apply ne_of_lt hM_lt
    apply le_antisymm hM_le
    intro x hx
    have hmk : π x ∈ N := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmk
    exact (QuotientGroup.eq_one_iff x).mp hmk
  have hZ_ne : N ⊓ Subgroup.center Q ≠ ⊥ :=
    Group.IsNilpotent.inf_center_ne_bot_of_normal hN_ne
  let ZN : Subgroup Q := N ⊓ Subgroup.center Q
  have hZN_nontriv : ∃ q : ZN, q ≠ 1 := by
    by_contra hno
    push Not at hno
    apply hZ_ne
    ext q
    simp only [Subgroup.mem_bot]
    constructor
    · intro hq
      exact congrArg Subtype.val (hno ⟨q, hq⟩)
    · rintro rfl
      exact ZN.one_mem
  have hZN_p : IsPGroup p ZN := hQ.to_subgroup ZN
  obtain ⟨k, hk⟩ := hZN_p.exists_card_eq
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, pow_zero] at hk
    obtain ⟨q, hq⟩ := hZN_nontriv
    have hcard_ge : 2 ≤ Fintype.card ZN := Fintype.one_lt_card_iff.mpr ⟨q, 1, hq⟩
    rw [Nat.card_eq_fintype_card] at hk
    omega
  have hdvd : p ∣ Fintype.card ZN := by
    rw [← Nat.card_eq_fintype_card, hk]
    exact dvd_pow_self p (by omega)
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  let Z₁ : Subgroup Q := Subgroup.zpowers (z : Q)
  have hZ₁_le_center : Z₁ ≤ Subgroup.center Q := Subgroup.zpowers_le.mpr z.2.2
  have hZ₁_le_N : Z₁ ≤ N := Subgroup.zpowers_le.mpr z.2.1
  have : Z₁.Normal := Subgroup.normal_of_le_center hZ₁_le_center
  have hZ₁_card : Nat.card Z₁ = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe z]
    exact hz_ord
  let M' : Subgroup P := Z₁.comap π
  have hM'_norm : M'.Normal := inferInstance
  have hM_le_M' : M ≤ M' := by
    intro x hx
    change π x ∈ Z₁
    have hπ : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hπ]
    exact Z₁.one_mem
  have hM'_le_comm : M' ≤ commutator P := by
    intro x hx
    rcases hZ₁_le_N hx with ⟨y, hy, hyx⟩
    have hdiff : y⁻¹ * x ∈ M := QuotientGroup.eq.mp hyx
    have hyx_eq : x = y * (y⁻¹ * x) := by group
    rw [hyx_eq]
    exact (commutator P).mul_mem hy (hM_le hdiff)
  have hmap_eq : M'.map π = Z₁ :=
    Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective Z₁
  let f : M' →* Q := π.comp M'.subtype
  have hker_card : Nat.card f.ker = Nat.card M := by
    refine Nat.card_congr ⟨fun x => ⟨(x : P), (QuotientGroup.eq_one_iff (x : P)).mp x.2⟩,
      fun m => ⟨⟨(m : P), hM_le_M' m.2⟩, (QuotientGroup.eq_one_iff (m : P)).mpr m.2⟩,
      fun _ => by ext; rfl, fun _ => by ext; rfl⟩
  have hrange_eq : f.range = Z₁ := by
    rw [← hmap_eq]
    ext q
    simp [f, MonoidHom.mem_range, Subgroup.mem_map]
  have hcard_M' : Nat.card M' = p * Nat.card M := by
    have hmul := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_ker, hrange_eq, hZ₁_card, hker_card, mul_comm] at hmul
    exact hmul.symm
  have hcentral : ∀ x ∈ M', ∀ g : P, ⁅x, g⁆ ∈ M := by
    intro x hx g
    rw [← QuotientGroup.eq_one_iff]
    change π ⁅x, g⁆ = 1
    rw [map_commutatorElement]
    have hzc : π x ∈ Subgroup.center Q := hZ₁_le_center hx
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp hzc (π g)).symm)
  exact ⟨M', hM'_norm, hM_le_M', hM'_le_comm, hcard_M', hcentral⟩

structure CentralFactorSeries (P : Type) [Group P] (p : ℕ) where
  L : ℕ
  K : ℕ → Subgroup P
  normal : ∀ i, (K i).Normal
  bot_eq : K 0 = ⊥
  last_eq : K L = commutator P
  mono_step : ∀ i, i < L → K i ≤ K (i + 1)
  card_step : ∀ i, i < L → Nat.card (K (i + 1)) = p * Nat.card (K i)
  central_step : ∀ i, i < L → ∀ x ∈ K (i + 1), ∀ g : P, ⁅x, g⁆ ∈ K i

lemma CentralFactorSeries.mono {P : Type} [Group P] {p : ℕ}
    (S : CentralFactorSeries P p) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.L) :
    S.K a ≤ S.K b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
      have h1 : S.K a ≤ S.K (a + t) := ih (Nat.le_add_right a t) (by omega)
      exact h1.trans (S.mono_step (a + t) (by omega))

private def consSubgroup {P : Type} [Group P] (M : Subgroup P) (f : ℕ → Subgroup P) :
    ℕ → Subgroup P
  | 0 => M
  | m + 1 => f m

private lemma exists_central_factor_series_from {P : Type} [Group P] [Fintype P] {p : ℕ}
    [hp : Fact p.Prime] (hP : IsPGroup p P) :
    ∀ (fuel : ℕ) (M : Subgroup P), M.Normal → M ≤ commutator P →
      Nat.card (commutator P) - Nat.card M ≤ fuel →
      ∃ (L : ℕ) (K : ℕ → Subgroup P),
        (∀ i, (K i).Normal) ∧ K 0 = M ∧ K L = commutator P ∧
        (∀ i, i < L → K i ≤ K (i + 1)) ∧
        (∀ i, i < L → Nat.card (K (i + 1)) = p * Nat.card (K i)) ∧
        (∀ i, i < L → ∀ x ∈ K (i + 1), ∀ g : P, ⁅x, g⁆ ∈ K i)
  | 0, M, hMn, hMle, hfuel => by
      have hcard_le : Nat.card M ≤ Nat.card (commutator P) := Subgroup.card_le_of_le hMle
      have heq : M = commutator P := Subgroup.eq_of_le_of_card_ge hMle (by omega)
      refine ⟨0, fun _ => M, fun _ => hMn, rfl, heq, ?_, ?_, ?_⟩ <;>
        (intro i hi; exact absurd hi (Nat.not_lt_zero i))
  | fuel + 1, M, hMn, hMle, hfuel => by
      by_cases hEq : M = commutator P
      · refine ⟨0, fun _ => M, fun _ => hMn, rfl, hEq, ?_, ?_, ?_⟩ <;>
          (intro i hi; exact absurd hi (Nat.not_lt_zero i))
      · have : M.Normal := hMn
        have hlt : M < commutator P := lt_of_le_of_ne hMle hEq
        obtain ⟨M', hM'n, hMM', hM'le, hcard, hcent⟩ :=
          exists_central_prime_step hP M hMle hlt
        have hpos_M : 1 ≤ Nat.card M := Nat.card_pos
        have hp2 : 2 ≤ p := hp.out.two_le
        have hlt_card : Nat.card M < Nat.card M' := by nlinarith
        obtain ⟨L', K', hK'n, hK'0, hK'last, hK'mono, hK'card, hK'cent⟩ :=
          exists_central_factor_series_from hP fuel M' hM'n hM'le (by omega)
        refine ⟨L' + 1, consSubgroup M K', ?_, rfl, hK'last, ?_, ?_, ?_⟩
        · intro i
          cases i with
          | zero => exact hMn
          | succ m => exact hK'n m
        · intro i hi
          cases i with
          | zero =>
              change M ≤ K' 0
              rwa [hK'0]
          | succ m => exact hK'mono m (Nat.lt_of_succ_lt_succ hi)
        · intro i hi
          cases i with
          | zero =>
              change Nat.card (K' 0) = p * Nat.card M
              rwa [hK'0]
          | succ m => exact hK'card m (Nat.lt_of_succ_lt_succ hi)
        · intro i hi
          cases i with
          | zero =>
              change ∀ x ∈ K' 0, ∀ g : P, ⁅x, g⁆ ∈ M
              rwa [hK'0]
          | succ m => exact hK'cent m (Nat.lt_of_succ_lt_succ hi)

theorem nonempty_centralFactorSeries {P : Type} [Group P] [Fintype P] {p : ℕ}
    [Fact p.Prime] (hP : IsPGroup p P) :
    Nonempty (CentralFactorSeries P p) := by
  obtain ⟨L, K, hn, h0, hlast, hmono, hcard, hcent⟩ :=
    exists_central_factor_series_from hP (Nat.card (commutator P)) ⊥
      inferInstance bot_le (Nat.sub_le _ _)
  exact ⟨⟨L, K, hn, h0, hlast, hmono, hcard, hcent⟩⟩

theorem CentralFactorSeries.pow_eq_card {P : Type} [Group P] [Fintype P] {p : ℕ}
    (S : CentralFactorSeries P p) :
    p ^ S.L = Nat.card (commutator P) := by
  have hstep : ∀ j, j ≤ S.L → Nat.card (S.K j) = p ^ j := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [S.bot_eq, pow_zero]
        exact Subgroup.card_bot
    | succ j ih =>
        intro hj
        rw [S.card_step j (Nat.lt_of_succ_le hj), ih (Nat.le_of_succ_le hj), pow_succ, mul_comm]
  rw [← S.last_eq, hstep S.L le_rfl]

/-! ### 2. Class-two central-factor alternating `ZMod p`-form (reusing `OAI`) -/

@[instance_reducible]
private def zmodModuleOfPrimeExp {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V]
    (hexp : ∀ v : V, p • v = 0) : Module (ZMod p) V where
  smul c v := c.val • v
  one_smul v := by
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    change (1 : ZMod p).val • v = v
    rw [ZMod.val_one p, one_nsmul]
  mul_smul a b v := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    change (a * b).val • v = a.val • (b.val • v)
    rw [ZMod.val_mul, ← mul_nsmul']
    have hmod : a.val * b.val = p * (a.val * b.val / p) + (a.val * b.val) % p :=
      (Nat.div_add_mod (a.val * b.val) p).symm
    conv_rhs => rw [hmod, add_nsmul, mul_nsmul', hexp _, zero_add]
  smul_zero c := nsmul_zero c.val
  smul_add c u v := nsmul_add u v c.val
  add_smul a b v := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    change (a + b).val • v = a.val • v + b.val • v
    rw [ZMod.val_add, ← add_nsmul]
    have hmod : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
      (Nat.div_add_mod (a.val + b.val) p).symm
    conv_rhs => rw [hmod, add_nsmul, mul_nsmul', hexp _, zero_add]
  zero_smul v := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    change (0 : ZMod p).val • v = 0
    rw [ZMod.val_zero, zero_nsmul]

private lemma exists_prime_group_log {Z : Type*} [Group Z] [Finite Z] {p : ℕ} [hp : Fact p.Prime]
    (hcard : Nat.card Z = p) :
    ∃ (f : Z → ZMod p),
      f 1 = 0 ∧
      (∀ u v : Z, f (u * v) = f u + f v) ∧
      (∀ u : Z, f u = 0 ↔ u = 1) := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hfcard : Fintype.card Z = p := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card p (by rw [hfcard])
  have hgp : g ^ p = 1 := by rw [← hg_ord, pow_orderOf_eq_one]
  let expMap : ZMod p → Z := fun c => g ^ c.val
  have hexp_inj : Function.Injective expMap := by
    intro a b hab
    dsimp [expMap] at hab
    have ha : a.val < p := ZMod.val_lt a
    have hb : b.val < p := ZMod.val_lt b
    have heq : a.val = b.val := by
      have hmod := (pow_eq_pow_iff_modEq (x := g)).mp hab
      rw [hg_ord, Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact hmod
    exact ZMod.val_injective p heq
  have hexp_bij : Function.Bijective expMap :=
    (Fintype.bijective_iff_injective_and_card expMap).mpr ⟨hexp_inj, by rw [ZMod.card, hfcard]⟩
  let e : ZMod p ≃ Z := Equiv.ofBijective expMap hexp_bij
  have he_apply : ∀ c : ZMod p, e c = g ^ c.val := fun _ => rfl
  have he_zero : e 0 = 1 := by simp [he_apply]
  have he_add : ∀ a b : ZMod p, e (a + b) = e a * e b := by
    intro a b
    simp only [he_apply]
    rw [ZMod.val_add]
    have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
      (Nat.div_add_mod (a.val + b.val) p).symm
    calc
      g ^ ((a.val + b.val) % p)
          = (g ^ p) ^ ((a.val + b.val) / p) * g ^ ((a.val + b.val) % p) := by
            rw [hgp, one_pow, one_mul]
      _ = g ^ (p * ((a.val + b.val) / p) + (a.val + b.val) % p) := by
            rw [← pow_mul, ← pow_add]
      _ = g ^ (a.val + b.val) := by rw [← hdiv]
      _ = g ^ a.val * g ^ b.val := pow_add g a.val b.val
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · exact (Equiv.symm_apply_eq e).mpr he_zero.symm
  · intro u v
    apply e.injective
    rw [e.apply_symm_apply, he_add, e.apply_symm_apply, e.apply_symm_apply]
  · intro u
    constructor
    · intro hu
      have := congrArg e hu
      simpa [he_zero] using this
    · rintro rfl
      exact (Equiv.symm_apply_eq e).mpr he_zero.symm

def addSubgroupToZModSubmodule {p : ℕ} [hp : Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    (H : AddSubgroup V) : Submodule (ZMod p) V where
  carrier := H.carrier
  add_mem' := H.add_mem'
  zero_mem' := H.zero_mem'
  smul_mem' c v hv := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have h1 : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
    rw [h1, Nat.cast_smul_eq_nsmul]
    exact H.nsmul_mem hv c.val

/-- Non-dependent stage form bundle (`K_low` and `A` stored as fields so arrays `Fin d → StageFormModel P p`
compose via `Fin.cons` without dependent-index motives). -/
structure StageFormModel (P : Type) [Group P] (p : ℕ) [Fact p.Prime] where
  K_low : Subgroup P
  A : Subgroup P
  V : Type
  [instAddComm : AddCommGroup V]
  [instFintype : Fintype V]
  [instModule : Module (ZMod p) V]
  [instFinDim : FiniteDimensional (ZMod p) V]
  proj : A → V
  proj_one : proj 1 = 0
  proj_mul : ∀ x y : A, proj (x * y) = proj x + proj y
  proj_inv : ∀ x : A, proj x⁻¹ = - proj x
  proj_surj : Function.Surjective proj
  proj_eq_zero : ∀ x : A, proj x = 0 ↔ ∀ y ∈ A, ⁅(x : P), y⁆ ∈ K_low
  ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p
  alt : IsAlternatingForm ϕ
  ker_bot : LinearMap.ker ϕ = ⊥
  pair_zero_iff : ∀ x y : A, ϕ (proj x) (proj y) = 0 ↔ ⁅(x : P), (y : P)⁆ ∈ K_low

attribute [instance] StageFormModel.instAddComm StageFormModel.instFintype
  StageFormModel.instModule StageFormModel.instFinDim

theorem buildStageFormModel {P : Type} [Group P] [Fintype P] {p : ℕ} [hp : Fact p.Prime]
    (K_low K_high : Subgroup P) [K_low.Normal]
    (hle : K_low ≤ K_high)
    (hcard : Nat.card K_high = p * Nat.card K_low)
    (hcent : ∀ x ∈ K_high, ∀ g : P, ⁅x, g⁆ ∈ K_low)
    (A : Subgroup P)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ ∈ K_high) :
    ∃ M : StageFormModel P p, M.K_low = K_low ∧ M.A = A := by
  classical
  let π := QuotientGroup.mk' K_low
  let Q := P ⧸ K_low
  let Z : Subgroup Q := K_high.map π
  have hZ_card : Nat.card Z = p := by
    let f : K_high →* Q := π.comp K_high.subtype
    have hker : Nat.card f.ker = Nat.card K_low := by
      refine Nat.card_congr ⟨fun x => ⟨(x : P), (QuotientGroup.eq_one_iff (x : P)).mp x.2⟩,
        fun m => ⟨⟨(m : P), hle m.2⟩, (QuotientGroup.eq_one_iff (m : P)).mpr m.2⟩,
        fun _ => by ext; rfl, fun _ => by ext; rfl⟩
    have hrange : f.range = Z := by
      ext q
      simp [f, Z, MonoidHom.mem_range, Subgroup.mem_map]
    have hmul := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_ker, hrange, hker, hcard, mul_comm p] at hmul
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
  have hZ_cent : Z ≤ Subgroup.center Q := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      have h1 : π ⁅x, g⁆ = 1 := (QuotientGroup.eq_one_iff ⁅x, g⁆).mpr (hcent x hx g)
      rw [map_commutatorElement] at h1
      exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
  obtain ⟨logZ, hlog1, hlog_mul, hlog_zero⟩ := exists_prime_group_log hZ_card
  have hmemZ : ∀ x y : A, π ⁅(x : P), (y : P)⁆ ∈ Z := fun x y =>
    ⟨⁅(x : P), (y : P)⁆, hA x.1 x.2 y.1 y.2, rfl⟩
  let cPair : A → A → ZMod p := fun x y => logZ ⟨π ⁅(x : P), (y : P)⁆, hmemZ x y⟩
  have hc_mul_left : ∀ x₁ x₂ y : A, cPair (x₁ * x₂) y = cPair x₁ y + cPair x₂ y := by
    intro x₁ x₂ y
    have hcent₂ : ⁅π (x₂ : P), π (y : P)⁆ ∈ Subgroup.center Q := by
      rw [← map_commutatorElement]
      exact hZ_cent (hmemZ x₂ y)
    have hoai := OAI.PolycyclicRecognition.commutator_mul_left_of_central
      (π (x₁ : P)) (π (x₂ : P)) (π (y : P)) hcent₂
    have hval : (⟨π ⁅((x₁ * x₂ : A) : P), (y : P)⁆, hmemZ (x₁ * x₂) y⟩ : Z) =
        ⟨π ⁅(x₁ : P), (y : P)⁆, hmemZ x₁ y⟩ * ⟨π ⁅(x₂ : P), (y : P)⁆, hmemZ x₂ y⟩ := by
      ext
      change π ⁅(x₁ : P) * (x₂ : P), (y : P)⁆ =
        π ⁅(x₁ : P), (y : P)⁆ * π ⁅(x₂ : P), (y : P)⁆
      rw [map_commutatorElement, map_mul, hoai, ← map_commutatorElement, ← map_commutatorElement]
    change logZ _ = _
    rw [hval, hlog_mul]
  have hc_mul_right : ∀ x y₁ y₂ : A, cPair x (y₁ * y₂) = cPair x y₁ + cPair x y₂ := by
    intro x y₁ y₂
    have hcent₂ : ⁅π (x : P), π (y₂ : P)⁆ ∈ Subgroup.center Q := by
      rw [← map_commutatorElement]
      exact hZ_cent (hmemZ x y₂)
    have hoai := OAI.PolycyclicRecognition.commutator_mul_right_of_central
      (π (x : P)) (π (y₁ : P)) (π (y₂ : P)) hcent₂
    have hval : (⟨π ⁅(x : P), ((y₁ * y₂ : A) : P)⁆, hmemZ x (y₁ * y₂)⟩ : Z) =
        ⟨π ⁅(x : P), (y₁ : P)⁆, hmemZ x y₁⟩ * ⟨π ⁅(x : P), (y₂ : P)⁆, hmemZ x y₂⟩ := by
      ext
      change π ⁅(x : P), (y₁ : P) * (y₂ : P)⁆ =
        π ⁅(x : P), (y₁ : P)⁆ * π ⁅(x : P), (y₂ : P)⁆
      rw [map_commutatorElement, map_mul, hoai, ← map_commutatorElement, ← map_commutatorElement]
    change logZ _ = _
    rw [hval, hlog_mul]
  have hc_one_left : ∀ y : A, cPair 1 y = 0 := by
    intro y
    have hval : (⟨π ⁅((1 : A) : P), (y : P)⁆, hmemZ 1 y⟩ : Z) = 1 := by ext; simp
    change logZ _ = 0
    rw [hval, hlog1]
  have hc_self : ∀ x : A, cPair x x = 0 := by
    intro x
    have hval : (⟨π ⁅(x : P), (x : P)⁆, hmemZ x x⟩ : Z) = 1 := by ext; simp
    change logZ _ = 0
    rw [hval, hlog1]
  have hc_zero_iff : ∀ x y : A, cPair x y = 0 ↔ ⁅(x : P), (y : P)⁆ ∈ K_low := by
    intro x y
    change logZ _ = 0 ↔ _
    rw [hlog_zero, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff _
  have hc_pow_p : ∀ x y : A, cPair (x ^ p) y = 0 := by
    intro x y
    rw [hc_zero_iff, ← QuotientGroup.eq_one_iff]
    change π ⁅((x ^ p : A) : P), (y : P)⁆ = 1
    have hcoe : ((x ^ p : A) : P) = (x : P) ^ p := rfl
    rw [hcoe, map_commutatorElement, map_pow]
    have hcent_xy : ⁅π (x : P), π (y : P)⁆ ∈ Subgroup.center Q := by
      rw [← map_commutatorElement]
      exact hZ_cent (hmemZ x y)
    have hoai := OAI.PolycyclicRecognition.central_commutator_zpow_left hcent_xy (p : ℤ)
    rw [zpow_natCast, zpow_natCast] at hoai
    rw [hoai]
    let z_el : Z := ⟨π ⁅(x : P), (y : P)⁆, hmemZ x y⟩
    have hzpow : z_el ^ p = 1 := by
      let _ : Fintype Z := Fintype.ofFinite Z
      have hfZ : Fintype.card Z = p := by rwa [← Nat.card_eq_fintype_card]
      rw [← hfZ]
      exact pow_card_eq_one
    simpa [z_el, map_commutatorElement] using congrArg Subtype.val hzpow
  let R : Subgroup A :=
    { carrier := {x : A | ∀ y : A, cPair x y = 0}
      one_mem' := fun y => hc_one_left y
      mul_mem' := fun {x₁ x₂} hx₁ hx₂ y => by rw [hc_mul_left, hx₁ y, hx₂ y, add_zero]
      inv_mem' := fun {x} hx y => by
        have h0 := hc_mul_left x⁻¹ x y
        rw [inv_mul_cancel, hc_one_left, hx y, add_zero] at h0
        exact h0.symm }
  have hcomm_le_R : commutator A ≤ R := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩ w
    rw [hc_zero_iff]
    exact hcent _ (hA x.1 x.2 y.1 y.2) (w : P)
  have : R.Normal :=
    ⟨fun r hr g => by
      have hcomm : ⁅g, r⁆ ∈ R :=
        hcomm_le_R (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top r))
      have heq : g * r * g⁻¹ = ⁅g, r⁆ * r := by group
      rw [heq]
      exact R.mul_mem hcomm hr⟩
  let _ : CommGroup (A ⧸ R) :=
    { (inferInstance : Group (A ⧸ R)) with
      mul_comm := fun q₁ q₂ => by
        induction q₁ using QuotientGroup.induction_on with
        | H x =>
          induction q₂ using QuotientGroup.induction_on with
          | H y =>
            rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
            have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by group
            rw [heq]
            exact hcomm_le_R (Subgroup.commutator_mem_commutator
              (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹)) }
  let V := Additive (A ⧸ R)
  have hexp_V : ∀ v : V, p • v = 0 := by
    intro v
    change Additive.ofMul ((Additive.toMul v) ^ p) = 0
    induction (Additive.toMul v) using QuotientGroup.induction_on with
    | H x =>
      change Additive.ofMul (QuotientGroup.mk (s := R) (x ^ p)) = 0
      have hmem : x ^ p ∈ R := fun y => hc_pow_p x y
      rw [(QuotientGroup.eq_one_iff _).mpr hmem]
      rfl
  let _ : Module (ZMod p) V := zmodModuleOfPrimeExp hexp_V
  have : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  let proj : A → V := fun x => Additive.ofMul (QuotientGroup.mk (s := R) x)
  have hproj_surj : Function.Surjective proj := fun v =>
    let ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    ⟨x, congrArg Additive.ofMul hx⟩
  have hproj_zero : ∀ x : A, proj x = 0 ↔ ∀ y ∈ A, ⁅(x : P), y⁆ ∈ K_low := by
    intro x
    change QuotientGroup.mk (s := R) x = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun hx y hy => (hc_zero_iff x ⟨y, hy⟩).mp (hx ⟨y, hy⟩),
      fun hx y => (hc_zero_iff x y).mpr (hx y.1 y.2)⟩
  have hc_right_R : ∀ (x : A) (r : A), r ∈ R → cPair x r = 0 := by
    intro x r hr
    rw [hc_zero_iff, ← commutatorElement_inv]
    exact K_low.inv_mem ((hc_zero_iff r x).mp (hr x))
  have hwd : ∀ x₁ x₂ y₁ y₂ : A,
      QuotientGroup.mk (s := R) x₁ = QuotientGroup.mk (s := R) x₂ →
      QuotientGroup.mk (s := R) y₁ = QuotientGroup.mk (s := R) y₂ →
      cPair x₁ y₁ = cPair x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    have hrx : x₁⁻¹ * x₂ ∈ R := QuotientGroup.eq.mp hx
    have hry : y₁⁻¹ * y₂ ∈ R := QuotientGroup.eq.mp hy
    have hx_eq : x₂ = x₁ * (x₁⁻¹ * x₂) := by group
    have hy_eq : y₂ = y₁ * (y₁⁻¹ * y₂) := by group
    calc
      cPair x₁ y₁ = cPair x₁ y₁ + cPair (x₁⁻¹ * x₂) y₁ := by rw [hrx y₁, add_zero]
      _ = cPair x₂ y₁ := by rw [← hc_mul_left, ← hx_eq]
      _ = cPair x₂ y₁ + cPair x₂ (y₁⁻¹ * y₂) := by rw [hc_right_R x₂ _ hry, add_zero]
      _ = cPair x₂ y₂ := by rw [← hc_mul_right, ← hy_eq]
  let rawPair : V → V → ZMod p := fun u v =>
    Quotient.liftOn₂' (Additive.toMul u) (Additive.toMul v) cPair
      (fun a₁ a₂ b₁ b₂ h₁ h₂ => hwd a₁ b₁ a₂ b₂ (Quotient.sound' h₁) (Quotient.sound' h₂))
  have hraw_proj : ∀ x y : A, rawPair (proj x) (proj y) = cPair x y := fun _ _ => rfl
  have hraw_add_left : ∀ u₁ u₂ v : V, rawPair (u₁ + u₂) v = rawPair u₁ v + rawPair u₂ v := by
    intro u₁ u₂ v
    obtain ⟨x₁, rfl⟩ := hproj_surj u₁
    obtain ⟨x₂, rfl⟩ := hproj_surj u₂
    obtain ⟨y, rfl⟩ := hproj_surj v
    exact hc_mul_left x₁ x₂ y
  have hraw_add_right : ∀ u v₁ v₂ : V, rawPair u (v₁ + v₂) = rawPair u v₁ + rawPair u v₂ := by
    intro u v₁ v₂
    obtain ⟨x, rfl⟩ := hproj_surj u
    obtain ⟨y₁, rfl⟩ := hproj_surj v₁
    obtain ⟨y₂, rfl⟩ := hproj_surj v₂
    exact hc_mul_right x y₁ y₂
  let ϕ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
    { toFun := fun u =>
        { toFun := fun v => rawPair u v
          map_add' := fun v₁ v₂ => hraw_add_right u v₁ v₂
          map_smul' := fun c v => by
            have : NeZero p := ⟨hp.out.ne_zero⟩
            let f_add : V →+ ZMod p :=
              { toFun := fun w => rawPair u w
                map_zero' := by
                  obtain ⟨x, rfl⟩ := hproj_surj u
                  change cPair x 1 = 0
                  simpa using hc_mul_right x 1 1
                map_add' := fun w₁ w₂ => hraw_add_right u w₁ w₂ }
            change f_add (c.val • v) = c * f_add v
            rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
      map_add' := fun u₁ u₂ => by ext v; exact hraw_add_left u₁ u₂ v
      map_smul' := fun c u => by
        ext v
        have : NeZero p := ⟨hp.out.ne_zero⟩
        let g_add : V →+ ZMod p :=
          { toFun := fun w => rawPair w v
            map_zero' := by
              obtain ⟨y, rfl⟩ := hproj_surj v
              exact hc_one_left y
            map_add' := fun w₁ w₂ => hraw_add_left w₁ w₂ v }
        change g_add (c.val • u) = c * g_add u
        rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
  have halt : IsAlternatingForm ϕ := by
    intro v
    obtain ⟨x, rfl⟩ := hproj_surj v
    exact hc_self x
  have hker_bot : LinearMap.ker ϕ = ⊥ := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨fun hv => ?_, fun h => h ▸ map_zero ϕ⟩
    obtain ⟨x, rfl⟩ := hproj_surj v
    rw [hproj_zero]
    intro y hy
    have h0 : ϕ (proj x) (proj ⟨y, hy⟩) = 0 := by rw [hv]; rfl
    exact (hc_zero_iff x ⟨y, hy⟩).mp h0
  exact ⟨{
    K_low := K_low
    A := A
    V := V
    instAddComm := inferInstance
    instFintype := inferInstance
    instModule := inferInstance
    instFinDim := inferInstance
    proj := proj
    proj_one := rfl
    proj_mul := fun _ _ => rfl
    proj_inv := fun _ => rfl
    proj_surj := hproj_surj
    proj_eq_zero := hproj_zero
    ϕ := ϕ
    alt := halt
    ker_bot := hker_bot
    pair_zero_iff := hc_zero_iff
  }, rfl, rfl⟩

section StageModelAPI

variable {P : Type} [Group P] {p : ℕ} [Fact p.Prime]

def StageFormModel.pullback (M : StageFormModel P p)
    (U : Submodule (ZMod p) M.V) : Subgroup P where
  carrier := {g : P | ∃ h : g ∈ M.A, M.proj ⟨g, h⟩ ∈ U}
  one_mem' := ⟨M.A.one_mem, by rw [show (⟨1, M.A.one_mem⟩ : M.A) = 1 from rfl, M.proj_one]; exact U.zero_mem⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨h₁, hu₁⟩ ⟨h₂, hu₂⟩
    refine ⟨M.A.mul_mem h₁ h₂, ?_⟩
    have hm : (⟨g₁ * g₂, M.A.mul_mem h₁ h₂⟩ : M.A) = ⟨g₁, h₁⟩ * ⟨g₂, h₂⟩ := rfl
    rw [hm, M.proj_mul]
    exact U.add_mem hu₁ hu₂
  inv_mem' := by
    rintro g ⟨h, hu⟩
    refine ⟨M.A.inv_mem h, ?_⟩
    have hi : (⟨g⁻¹, M.A.inv_mem h⟩ : M.A) = (⟨g, h⟩ : M.A)⁻¹ := rfl
    rw [hi, M.proj_inv]
    exact U.neg_mem hu

lemma StageFormModel.pullback_le (M : StageFormModel P p)
    (U : Submodule (ZMod p) M.V) : M.pullback U ≤ M.A :=
  fun _ ⟨h, _⟩ => h

lemma StageFormModel.pullback_comm_mem (M : StageFormModel P p)
    (U : Submodule (ZMod p) M.V)
    (hiso : ∀ u₁ ∈ U, ∀ u₂ ∈ U, M.ϕ u₁ u₂ = 0) :
    ∀ x ∈ M.pullback U, ∀ y ∈ M.pullback U, ⁅x, y⁆ ∈ M.K_low := by
  rintro x ⟨hx, hux⟩ y ⟨hy, huy⟩
  exact (M.pair_zero_iff ⟨x, hx⟩ ⟨y, hy⟩).mp (hiso _ hux _ huy)

def StageFormModel.pushSubgroup (M : StageFormModel P p)
    (B : Subgroup P) (hBA : B ≤ M.A) : Submodule (ZMod p) M.V :=
  addSubgroupToZModSubmodule
    { carrier := {v : M.V | ∃ b : B, M.proj ⟨(b : P), hBA b.2⟩ = v}
      zero_mem' := ⟨1, M.proj_one⟩
      add_mem' := by
        rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
        exact ⟨b₁ * b₂, M.proj_mul ⟨(b₁ : P), hBA b₁.2⟩ ⟨(b₂ : P), hBA b₂.2⟩⟩
      neg_mem' := by
        rintro _ ⟨b, rfl⟩
        exact ⟨b⁻¹, M.proj_inv ⟨(b : P), hBA b.2⟩⟩ }

lemma StageFormModel.pow_codim_le_index [Fintype P] (M : StageFormModel P p)
    (B : Subgroup P) (hBA : B ≤ M.A) :
    p ^ Module.finrank (ZMod p) (M.V ⧸ M.pushSubgroup B hBA) ≤ (B.subgroupOf M.A).index := by
  rw [FiniteField.pow_finrank_eq_natCard p (M.V ⧸ M.pushSubgroup B hBA)]
  let U := M.pushSubgroup B hBA
  let BA := B.subgroupOf M.A
  let f : M.A → (M.V ⧸ U) := fun a => Submodule.Quotient.mk (M.proj a)
  have hf_surj : Function.Surjective f := (Submodule.Quotient.mk_surjective U).comp M.proj_surj
  have hf_wd : ∀ a₁ a₂ : M.A, QuotientGroup.leftRel BA a₁ a₂ → f a₁ = f a₂ := by
    intro a₁ a₂ hrel
    have hmem : (a₁⁻¹ * a₂ : M.A) ∈ BA := QuotientGroup.leftRel_apply.mp hrel
    rw [Submodule.Quotient.eq]
    have hdiff : M.proj a₁ - M.proj a₂ = -(M.proj (a₁⁻¹ * a₂)) := by
      rw [M.proj_mul, M.proj_inv]; abel
    rw [hdiff]
    exact U.neg_mem ⟨⟨((a₁⁻¹ * a₂ : M.A) : P), hmem⟩, rfl⟩
  let fQ : (M.A ⧸ BA) → (M.V ⧸ U) := fun q => Quotient.liftOn' q f hf_wd
  have hfQ_surj : Function.Surjective fQ := fun y =>
    let ⟨a, ha⟩ := hf_surj y; ⟨QuotientGroup.mk a, ha⟩
  exact Nat.card_le_card_of_surjective fQ hfQ_surj

def StageFormModel.interKer (M : StageFormModel P p)
    (B : Subgroup P) (hBA : B ≤ M.A) : Subgroup B where
  carrier := {b : B | M.proj ⟨(b : P), hBA b.2⟩ = 0}
  one_mem' := M.proj_one
  mul_mem' := fun {b₁ b₂} hb₁ hb₂ => by
    change M.proj (⟨(b₁ : P), hBA b₁.2⟩ * ⟨(b₂ : P), hBA b₂.2⟩) = 0
    rw [M.proj_mul, hb₁, hb₂, add_zero]
  inv_mem' := fun {b} hb => by
    change M.proj (⟨(b : P), hBA b.2⟩)⁻¹ = 0
    rw [M.proj_inv, hb, neg_zero]

lemma StageFormModel.interKer_index_eq (M : StageFormModel P p)
    (B : Subgroup P) (hBA : B ≤ M.A) :
    (M.interKer B hBA).index = p ^ Module.finrank (ZMod p) (M.pushSubgroup B hBA) := by
  rw [FiniteField.pow_finrank_eq_natCard p (M.pushSubgroup B hBA)]
  let U := M.pushSubgroup B hBA
  let φ : B →* Multiplicative U :=
    { toFun := fun b => Multiplicative.ofAdd ⟨M.proj ⟨(b : P), hBA b.2⟩, ⟨b, rfl⟩⟩
      map_one' := by
        change Multiplicative.ofAdd (⟨M.proj 1, _⟩ : U) = 1
        ext; exact M.proj_one
      map_mul' := fun b₁ b₂ => by
        ext; exact M.proj_mul ⟨(b₁ : P), hBA b₁.2⟩ ⟨(b₂ : P), hBA b₂.2⟩ }
  have hker : φ.ker = M.interKer B hBA := by
    ext b
    change Multiplicative.ofAdd (⟨M.proj ⟨(b : P), hBA b.2⟩, _⟩ : U) = 1 ↔
      M.proj ⟨(b : P), hBA b.2⟩ = 0
    exact ⟨fun h => congrArg Subtype.val (Multiplicative.toAdd.injective h),
      fun h => Multiplicative.ofAdd.injective (Subtype.ext h)⟩
  have hsurj : Function.Surjective φ := fun u =>
    let ⟨b, hb⟩ := (Multiplicative.toAdd u).2
    ⟨b, Multiplicative.ofAdd.injective (Subtype.ext hb)⟩
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr Subgroup.topEquiv.toEquiv]
  exact Nat.card_congr Multiplicative.toAdd

lemma StageFormModel.interKer_comm_mem (M : StageFormModel P p)
    (B : Subgroup P) (hBA : B ≤ M.A) {b : B} (hb : b ∈ M.interKer B hBA)
    {x : P} (hx : x ∈ M.A) : ⁅x, (b : P)⁆ ∈ M.K_low := by
  have h0 : M.proj ⟨(b : P), hBA b.2⟩ = 0 := hb
  have hbx : ⁅(b : P), x⁆ ∈ M.K_low := (M.proj_eq_zero ⟨(b : P), hBA b.2⟩).mp h0 x hx
  rw [← commutatorElement_inv]
  exact M.K_low.inv_mem hbx

end StageModelAPI

/-! ### 3. Worst-Branch Extraction & Interaction Lemmas (5.3, 5.4, 5.6, 5.7, 5.8) -/

structure DescentBranch {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    (S : CentralFactorSeries P p) (d : ℕ) (A_root : Subgroup P) where
  A : Fin (d + 1) → Subgroup P
  root_eq : A 0 = A_root
  antitone_step : ∀ j : Fin d, A j.succ ≤ A j.castSucc
  comm_le : ∀ j : Fin (d + 1), ∀ x ∈ A j, ∀ y ∈ A j, ⁅x, y⁆ ∈ S.K (d - j.val)
  model : Fin d → StageFormModel P p
  model_K_eq : ∀ j : Fin d, (model j).K_low = S.K (d - (j.val + 1))
  model_A_eq : ∀ j : Fin d, (model j).A = A j.castSucc
  next_iso : ∀ j : Fin d,
    ∀ u₁ ∈ (model j).pushSubgroup (A j.succ) ((antitone_step j).trans (model_A_eq j).ge),
    ∀ u₂ ∈ (model j).pushSubgroup (A j.succ) ((antitone_step j).trans (model_A_eq j).ge),
      (model j).ϕ u₁ u₂ = 0

lemma DescentBranch.antitone {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {d : ℕ} {A_root : Subgroup P}
    (B : DescentBranch S d A_root) {a b : Fin (d + 1)} (hab : a ≤ b) :
    B.A b ≤ B.A a := by
  have haux : ∀ (t : ℕ) (i : ℕ) (hi : i + t < d + 1),
      B.A ⟨i + t, hi⟩ ≤ B.A ⟨i, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _ _; exact le_rfl
    | succ t ih =>
        intro i hi
        let idx : Fin d := ⟨i + t, by omega⟩
        exact (B.antitone_step idx).trans (ih i (by omega))
  have hd_eq : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hle := haux (b.val - a.val) a.val (by omega)
  have hfin_a : (⟨a.val, by omega⟩ : Fin (d + 1)) = a := Fin.ext rfl
  have hfin_b : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (d + 1)) = b := Fin.ext hd_eq
  rwa [hfin_a, hfin_b] at hle

noncomputable def DescentBranch.rho {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {d : ℕ} {A_root : Subgroup P}
    (B : DescentBranch S d A_root) (j : Fin d) : ℕ :=
  altRank (B.model j).ϕ

noncomputable def DescentBranch.interRank {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {d : ℕ} {A_root : Subgroup P}
    (B : DescentBranch S d A_root) (j k : Fin d) (hjk : j < k) : ℕ :=
  Module.finrank (ZMod p)
    ((B.model j).pushSubgroup (B.A k.castSucc)
      ((B.antitone (Fin.castSucc_le_castSucc_iff.mpr hjk.le)).trans (B.model_A_eq j).ge))

private lemma cover_union_subgroups {G : Type} [Group G] (A_root : Subgroup G)
    {s : ℕ} (B : Fin s → Subgroup G) (hle : ∀ i, B i ≤ A_root)
    (hcov_B : ∀ x ∈ A_root, ∃ i, x ∈ B i)
    (cost : Fin s → ℕ) (hB : ∀ i, CanBeCoveredByAbelianSubgroups (B i) (cost i)) :
    CanBeCoveredByAbelianSubgroups A_root (∑ i : Fin s, cost i) := by
  classical
  have hB' : ∀ i, ∃ (m : ℕ) (H : Fin m → Subgroup (B i)),
      m ≤ cost i ∧ (∀ j, IsAbelianSubgroup (H j)) ∧ ∀ g : B i, ∃ j, g ∈ H j := hB
  choose m H hm hab hcov using hB'
  let ι := Σ i : Fin s, Fin (m i)
  let e := Fintype.equivFin ι
  let mapSub : ∀ i : Fin s, Subgroup (B i) → Subgroup A_root :=
    fun i S => S.map (Subgroup.inclusion (hle i))
  let fam : Fin (Fintype.card ι) → Subgroup A_root :=
    fun idx => mapSub (e.symm idx).1 (H (e.symm idx).1 (e.symm idx).2)
  refine ⟨Fintype.card ι, fam, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_le_sum (fun i _ => hm i)
  · intro idx
    let p_idx := e.symm idx
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy := hab p_idx.1 p_idx.2 hx hy
    ext
    exact congrArg (fun z : B p_idx.1 => (z : G)) hxy
  · intro a
    obtain ⟨i, hi⟩ := hcov_B (a : G) a.2
    obtain ⟨j, hj⟩ := hcov i ⟨(a : G), hi⟩
    refine ⟨e ⟨i, j⟩, ?_⟩
    have hfam : fam (e ⟨i, j⟩) = mapSub i (H i j) := by
      dsimp [fam]; rw [Equiv.symm_apply_apply]
    rw [hfam]
    exact ⟨⟨(a : G), hi⟩, hj, by ext; rfl⟩

lemma subgroupOf_index_le_index {G : Type} [Group G] [Fintype G] (H K : Subgroup G) :
    (H.subgroupOf K).index ≤ H.index := by
  classical
  let f : (K ⧸ H.subgroupOf K) → (G ⧸ H) :=
    fun q => QuotientGroup.mk ((Quotient.out q : K) : G)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hfq
    have hmem : ((Quotient.out q₁ : K) : G)⁻¹ * ((Quotient.out q₂ : K) : G) ∈ H :=
      QuotientGroup.eq.mp hfq
    have hmemK : (Quotient.out q₁ : K)⁻¹ * (Quotient.out q₂ : K) ∈ H.subgroupOf K := hmem
    have heq : QuotientGroup.mk (s := H.subgroupOf K) (Quotient.out q₁) =
        QuotientGroup.mk (s := H.subgroupOf K) (Quotient.out q₂) :=
      QuotientGroup.eq.mpr hmemK
    simpa using heq
  exact Nat.card_le_card_of_injective f hf_inj

lemma index_inf_le_mul {B : Type} [Group B] [Fintype B] (H K : Subgroup B) :
    (H ⊓ K).index ≤ H.index * K.index := by
  have h1 : (H ⊓ K).relIndex K * K.index = (H ⊓ K).index :=
    Subgroup.relIndex_mul_index inf_le_right
  have h2 : (H ⊓ K).relIndex K = (H.subgroupOf K).index := Subgroup.inf_relIndex_right H K
  rw [← h1, h2]
  exact Nat.mul_le_mul_right K.index (subgroupOf_index_le_index H K)

lemma index_iInf_le_prod {B : Type} [Group B] [Fintype B] :
    ∀ {m : ℕ} (N : Fin m → Subgroup B),
      (⨅ r : Fin m, N r).index ≤ ∏ r : Fin m, (N r).index
  | 0, N => by
      have htop : (⨅ r : Fin 0, N r) = ⊤ := eq_top_iff.mpr (le_iInf fun r => Fin.elim0 r)
      rw [htop, Subgroup.index_top]; simp
  | m + 1, N => by
      have hsplit : (⨅ r : Fin (m + 1), N r) = N 0 ⊓ (⨅ r : Fin m, N r.succ) :=
        le_antisymm
          (le_inf (iInf_le N 0) (le_iInf fun r => iInf_le N r.succ))
          (le_iInf fun i => Fin.cases inf_le_left (fun r => inf_le_right.trans (iInf_le _ r)) i)
      rw [hsplit, Fin.prod_univ_succ]
      exact (index_inf_le_mul _ _).trans
        (Nat.mul_le_mul_left (N 0).index (index_iInf_le_prod (fun r => N r.succ)))

/-- Lemmas 5.2 + 5.3: extracts a single worst-case descending branch `B` whose rank profile
bounds the abelian covering number of `A_root`. -/
theorem exists_worst_branch
    {P : Type} [Group P] [Fintype P] {p : ℕ} [Fact p.Prime]
    (S : CentralFactorSeries P p) :
    ∀ (d : ℕ) (_hd : d ≤ S.L) (A_root : Subgroup P),
      (∀ x ∈ A_root, ∀ y ∈ A_root, ⁅x, y⁆ ∈ S.K d) →
      ∃ B : DescentBranch S d A_root,
        CanBeCoveredByAbelianSubgroups A_root (∏ j : Fin d, (p ^ (B.rho j / 2) + 1))
  | 0, _, A_root, hcomm => by
      refine ⟨{
        A := fun _ => A_root
        root_eq := rfl
        antitone_step := fun j => Fin.elim0 j
        comm_le := fun j x hx y hy => by simpa using hcomm x hx y hy
        model := fun j => Fin.elim0 j
        model_K_eq := fun j => Fin.elim0 j
        model_A_eq := fun j => Fin.elim0 j
        next_iso := fun j => Fin.elim0 j
      }, ?_⟩
      refine ⟨1, fun _ => ⊤, by simp, ?_, fun a => ⟨0, Subgroup.mem_top a⟩⟩
      intro _ x _ y _
      ext
      have h1 : ⁅(x : P), (y : P)⁆ ∈ S.K 0 := hcomm x.1 x.2 y.1 y.2
      rw [S.bot_eq, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
  | d + 1, hd, A_root, hcomm => by
      classical
      have : (S.K d).Normal := S.normal d
      obtain ⟨M₀, hM₀_K, hM₀_A⟩ := buildStageFormModel (S.K d) (S.K (d + 1))
        (S.mono_step d hd) (S.card_step d hd) (S.central_step d hd) A_root hcomm
      obtain ⟨s, U, hs_le, hU_iso, hU_cov⟩ := spread_cover M₀.ϕ M₀.alt
      obtain ⟨i₀, _⟩ := hU_cov 0
      let A₁ : Fin s → Subgroup P := fun i => M₀.pullback (U i)
      have hA₁_le : ∀ i, A₁ i ≤ A_root := fun i => (M₀.pullback_le (U i)).trans hM₀_A.le
      have hA₁_comm : ∀ i, ∀ x ∈ A₁ i, ∀ y ∈ A₁ i, ⁅x, y⁆ ∈ S.K d := by
        intro i x hx y hy
        rw [← hM₀_K]
        exact M₀.pullback_comm_mem (U i) (hU_iso i) x hx y hy
      have hA₁_cov : ∀ x ∈ A_root, ∃ i, x ∈ A₁ i := by
        intro x hx
        have hxM : x ∈ M₀.A := hM₀_A.symm ▸ hx
        obtain ⟨i, hi⟩ := hU_cov (M₀.proj ⟨x, hxM⟩)
        exact ⟨i, hxM, hi⟩
      choose B_ch hB_ch using fun i =>
        exists_worst_branch S d (Nat.le_of_succ_le hd) (A₁ i) (hA₁_comm i)
      let cost : Fin s → ℕ := fun i => ∏ j : Fin d, (p ^ ((B_ch i).rho j / 2) + 1)
      have hunion : CanBeCoveredByAbelianSubgroups A_root (∑ i : Fin s, cost i) :=
        cover_union_subgroups A_root A₁ hA₁_le hA₁_cov cost hB_ch
      obtain ⟨i_max, _, hmax⟩ :=
        Finset.exists_max_image Finset.univ cost ⟨i₀, Finset.mem_univ i₀⟩
      have hsum_le : (∑ i : Fin s, cost i) ≤ (p ^ (altRank M₀.ϕ / 2) + 1) * cost i_max := by
        calc
          (∑ i : Fin s, cost i) ≤ ∑ _i : Fin s, cost i_max :=
            Finset.sum_le_sum (fun i hi => hmax i hi)
          _ = s * cost i_max := by simp
          _ ≤ (p ^ (altRank M₀.ϕ / 2) + 1) * cost i_max :=
            Nat.mul_le_mul_right (cost i_max) hs_le
      let B_best := B_ch i_max
      let A_cons : Fin (d + 1 + 1) → Subgroup P := @Fin.cons (d + 1) (fun _ => Subgroup P) A_root B_best.A
      let M_cons : Fin (d + 1) → StageFormModel P p := @Fin.cons d (fun _ => StageFormModel P p) M₀ B_best.model
      have h_anti : ∀ j : Fin (d + 1), A_cons j.succ ≤ A_cons j.castSucc := by
        intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · change B_best.A 0 ≤ A_root
          rw [B_best.root_eq]
          exact hA₁_le i_max
        · change B_best.A j'.succ ≤ A_cons j'.succ.castSucc
          rw [Fin.castSucc_succ]
          exact B_best.antitone_step j'
      have h_mod_A : ∀ j : Fin (d + 1), (M_cons j).A = A_cons j.castSucc := by
        intro j
        refine Fin.cases hM₀_A (fun j' => ?_) j
        change (B_best.model j').A = A_cons j'.succ.castSucc
        rw [Fin.castSucc_succ]
        exact B_best.model_A_eq j'
      let B_full : DescentBranch S (d + 1) A_root :=
        { A := A_cons
          root_eq := rfl
          antitone_step := h_anti
          comm_le := fun j => by
            refine Fin.cases hcomm (fun j' => ?_) j
            intro x hx y hy
            have hsub : d + 1 - (Fin.succ j').val = d - j'.val := by simp
            rw [hsub]
            exact B_best.comm_le j' x hx y hy
          model := M_cons
          model_K_eq := fun j => by
            refine Fin.cases ?_ (fun j' => ?_) j
            · simpa [M_cons] using hM₀_K
            · have hsub : d + 1 - ((Fin.succ j').val + 1) = d - (j'.val + 1) := by simp
              change (B_best.model j').K_low = S.K (d + 1 - ((Fin.succ j').val + 1))
              rw [hsub]
              exact B_best.model_K_eq j'
          model_A_eq := h_mod_A
          next_iso := fun j => by
            refine Fin.cases ?_ (fun j' => ?_) j
            · intro u₁ hu₁ u₂ hu₂
              have hpush_le : ∀ u ∈ M₀.pushSubgroup (B_best.A 0)
                  ((h_anti 0).trans (h_mod_A 0).ge), u ∈ U i_max := by
                rintro _ ⟨b, rfl⟩
                let bval : P := (b : P)
                have hb2 : bval ∈ B_best.A 0 := b.2
                rw [B_best.root_eq] at hb2
                rcases hb2 with ⟨_, hbu⟩
                exact hbu
              exact hU_iso i_max u₁ (hpush_le u₁ hu₁) u₂ (hpush_le u₂ hu₂)
            · intro u₁ hu₁ u₂ hu₂
              -- At j = j'.succ, model j = B_best.model j' and A j.succ = B_best.A j'.succ
              rcases hu₁ with ⟨b₁, rfl⟩
              rcases hu₂ with ⟨b₂, rfl⟩
              have hb₁ : (b₁ : P) ∈ B_best.A j'.succ := b₁.2
              have hb₂ : (b₂ : P) ∈ B_best.A j'.succ := b₂.2
              let hle' := (B_best.antitone_step j').trans (B_best.model_A_eq j').ge
              have hu₁' : (B_best.model j').proj ⟨(b₁ : P), hle' hb₁⟩ ∈
                  (B_best.model j').pushSubgroup (B_best.A j'.succ) hle' :=
                ⟨⟨(b₁ : P), hb₁⟩, rfl⟩
              have hu₂' : (B_best.model j').proj ⟨(b₂ : P), hle' hb₂⟩ ∈
                  (B_best.model j').pushSubgroup (B_best.A j'.succ) hle' :=
                ⟨⟨(b₂ : P), hb₂⟩, rfl⟩
              exact B_best.next_iso j' _ hu₁' _ hu₂' }
      refine ⟨B_full, canBeCoveredByAbelianSubgroups_mono ?_ hunion⟩
      have hprod : (∏ j : Fin (d + 1), (p ^ (B_full.rho j / 2) + 1)) =
          (p ^ (altRank M₀.ϕ / 2) + 1) * cost i_max := by
        rw [Fin.prod_univ_succ]
        rfl
      exact hsum_le.trans hprod.ge

/-- Lemma 5.4 (Transversal interaction clique). -/
theorem DescentBranch.transversal_clique
    {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {d : ℕ} {A_root : Subgroup P}
    (B : DescentBranch S d A_root)
    {j k : Fin d} (hjk : j < k) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ B.interRank j k hjk) :
    ∃ a : Fin (t + 1) → P,
      (∀ r, a r ∈ B.A j.castSucc) ∧
      (∀ r s, r ≠ s → ⁅a r, a s⁆ ∉ S.K (d - (j.val + 1))) ∧
      (∀ r s, r ≠ s → (a s)⁻¹ * (a r) ∉ B.A k.castSucc) := by
  let M := B.model j
  have hle_kj : B.A k.castSucc ≤ M.A :=
    (B.antitone (Fin.castSucc_le_castSucc_iff.mpr hjk.le)).trans (B.model_A_eq j).ge
  have hle_k_jsucc : B.A k.castSucc ≤ B.A j.succ :=
    B.antitone (Fin.succ_le_castSucc_iff.mpr hjk)
  let U := M.pushSubgroup (B.A k.castSucc) hle_kj
  let U_big := M.pushSubgroup (B.A j.succ) ((B.antitone_step j).trans (B.model_A_eq j).ge)
  have hU_le : U ≤ U_big := by
    rintro _ ⟨b, rfl⟩
    exact ⟨⟨(b : P), hle_k_jsucc b.2⟩, rfl⟩
  have hU_iso : ∀ x ∈ U, ∀ y ∈ U, M.ϕ x y = 0 :=
    fun x hx y hy => B.next_iso j x (hU_le hx) y (hU_le hy)
  obtain ⟨v, hv_pair, hv_coset⟩ :=
    hyperbolic_transversal_clique M.ϕ M.alt M.ker_bot U hU_iso ht1 ht
  choose a_sub ha_proj using fun r => M.proj_surj (v r)
  refine ⟨fun r => (a_sub r : P), fun r => B.model_A_eq j ▸ (a_sub r).2, ?_, ?_⟩
  · intro r s hrs hmem
    rw [← B.model_K_eq j] at hmem
    have h0 : M.ϕ (M.proj (a_sub r)) (M.proj (a_sub s)) = 0 :=
      (M.pair_zero_iff (a_sub r) (a_sub s)).mpr hmem
    rw [ha_proj r, ha_proj s] at h0
    exact hv_pair r s hrs h0
  · intro r s hrs hmem
    apply hv_coset r s hrs
    have hdiff : v r - v s = M.proj ((a_sub s)⁻¹ * (a_sub r)) := by
      rw [M.proj_mul, M.proj_inv, ha_proj r, ha_proj s]; abel
    rw [hdiff]
    exact ⟨⟨((a_sub s : P)⁻¹ * (a_sub r : P)), hmem⟩, rfl⟩

/-- Lemma 5.7 (Interaction product inequality). -/
theorem DescentBranch.interaction_product_bound
    {P : Type} [Group P] [Fintype P] {p : ℕ} [hp : Fact p.Prime]
    {S : CentralFactorSeries P p} {A_root : Subgroup P}
    (B : DescentBranch S S.L A_root)
    {n ℓ : ℕ} (hG : HasNoncommutingBound P n)
    (hb : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ p ^ ℓ)
    {j k : Fin S.L} (hjk : j < k) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ B.interRank j k hjk) :
    ∃ c_card : ℕ, 1 ≤ c_card ∧
      (t + 1) * c_card ≤ n ∧
      twoKappa p * (B.rho k / 2 - (t + 1) * ℓ) + 1 ≤ c_card + creditLoss p := by
  classical
  obtain ⟨a, _, ha_comm, ha_coset⟩ := B.transversal_clique hjk ht1 ht
  let Mk := B.model k
  let Ak := Mk.A
  have hAk_eq : Ak = B.A k.castSucc := B.model_A_eq k
  let N : Fin (t + 1) → Subgroup Ak :=
    fun r => (Subgroup.centralizer ({a r} : Set P)).subgroupOf Ak
  let H_Ak : Subgroup Ak := ⨅ r : Fin (t + 1), N r
  have hH_idx : H_Ak.index ≤ p ^ ((t + 1) * ℓ) := by
    calc
      H_Ak.index ≤ ∏ r : Fin (t + 1), (N r).index := index_iInf_le_prod N
      _ ≤ ∏ _r : Fin (t + 1), p ^ ℓ :=
          Finset.prod_le_prod (fun r _ => (subgroupOf_index_le_index _ _).trans (hb (a r)))
      _ = (p ^ ℓ) ^ (t + 1) := by simp
      _ = p ^ ((t + 1) * ℓ) := by rw [← pow_mul, mul_comm]
  let H : Subgroup P := H_Ak.map Ak.subtype
  have hH_le : H ≤ Ak := Subgroup.map_subtype_le H_Ak
  have hH_sub_eq : H.subgroupOf Ak = H_Ak := by ext x; simp [H, Subgroup.mem_subgroupOf]
  let W := Mk.pushSubgroup H hH_le
  have hcodim_pow : p ^ Module.finrank (ZMod p) (Mk.V ⧸ W) ≤ p ^ ((t + 1) * ℓ) := by
    calc
      p ^ Module.finrank (ZMod p) (Mk.V ⧸ W) ≤ (H.subgroupOf Ak).index :=
        Mk.pow_codim_le_index H hH_le
      _ = H_Ak.index := by rw [hH_sub_eq]
      _ ≤ p ^ ((t + 1) * ℓ) := hH_idx
  have hcodim : Module.finrank (ZMod p) (Mk.V ⧸ W) ≤ (t + 1) * ℓ :=
    (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcodim_pow
  have halt_W : IsAlternatingForm (restrictBilin Mk.ϕ W) := fun w => Mk.alt w.1
  have hrank_W : B.rho k ≤ altRank (restrictBilin Mk.ϕ W) + 2 * ((t + 1) * ℓ) := by
    calc
      B.rho k ≤ altRank (restrictBilin Mk.ϕ W) + 2 * Module.finrank (ZMod p) (Mk.V ⧸ W) :=
        altRank_restrict_ge Mk.ϕ Mk.alt W
      _ ≤ altRank (restrictBilin Mk.ϕ W) + 2 * ((t + 1) * ℓ) := by omega
  have hhalf_W : B.rho k / 2 - (t + 1) * ℓ ≤ altRank (restrictBilin Mk.ϕ W) / 2 := by omega
  obtain ⟨CW, hCW_ne, hCW_nc, hCW_card⟩ := scalar_clique_credit (restrictBilin Mk.ϕ W) halt_W
  choose h_lift hh_lift using fun w : W => (w.2 : ∃ h : H, Mk.proj ⟨(h : P), hH_le h.2⟩ = w.1)
  let pairs : Finset (Fin (t + 1) × W) := Finset.univ.product CW
  let prodFun : Fin (t + 1) × W → P := fun rw => a rw.1 * (h_lift rw.2 : P)
  have h_cent_ad : ∀ (r : Fin (t + 1)) (w : W), a r * (h_lift w : P) = (h_lift w : P) * a r := by
    intro r w
    rcases (h_lift w).2 with ⟨x, hx, hval⟩
    have hxr : x ∈ N r := Subgroup.mem_iInf.mp hx r
    have hcomm_x : a r * (x : P) = (x : P) * a r :=
      Subgroup.mem_centralizer_iff.mp hxr (a r) rfl
    simpa [← hval] using hcomm_x
  have hinj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, prodFun p₁ = prodFun p₂ → p₁ = p₂ := by
    rintro ⟨r₁, w₁⟩ _ ⟨r₂, w₂⟩ _ heq
    dsimp [prodFun] at heq
    by_cases hr : r₁ = r₂
    · subst hr
      have hd_eq : (h_lift w₁ : P) = (h_lift w₂ : P) := mul_left_cancel heq
      have hw_eq : w₁ = w₂ := by
        ext; rw [← hh_lift w₁, ← hh_lift w₂]; congr 1; ext; exact hd_eq
      rw [hw_eq]
    · exfalso
      have hcos : (a r₂)⁻¹ * (a r₁) = (h_lift w₂ : P) * (h_lift w₁ : P)⁻¹ := by
        calc
          (a r₂)⁻¹ * (a r₁) = (a r₂)⁻¹ * ((a r₁ * (h_lift w₁ : P)) * (h_lift w₁ : P)⁻¹) := by group
          _ = (a r₂)⁻¹ * ((a r₂ * (h_lift w₂ : P)) * (h_lift w₁ : P)⁻¹) := by rw [heq]
          _ = (h_lift w₂ : P) * (h_lift w₁ : P)⁻¹ := by group
      have hmem_Ak : (a r₂)⁻¹ * (a r₁) ∈ B.A k.castSucc := by
        rw [← hAk_eq, hcos]
        exact Ak.mul_mem (hH_le (h_lift w₂).2) (Ak.inv_mem (hH_le (h_lift w₁).2))
      exact ha_coset r₁ r₂ hr hmem_Ak
  let S_clique : Finset P := pairs.image prodFun
  have hS_card : S_clique.card = (t + 1) * CW.card := by
    rw [Finset.card_image_of_injOn hinj]
    simp [pairs, Finset.card_product]
  have hS_nc : ∀ x ∈ S_clique, ∀ y ∈ S_clique, x ≠ y → x * y ≠ y * x := by
    intro x hx y hy hne hxy_comm
    rcases Finset.mem_image.mp hx with ⟨⟨r₁, w₁⟩, hp₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨r₂, w₂⟩, hp₂, rfl⟩
    have hw₁ : w₁ ∈ CW := (Finset.mem_product.mp hp₁).2
    have hw₂ : w₂ ∈ CW := (Finset.mem_product.mp hp₂).2
    dsimp [prodFun] at hxy_comm hne
    let d₁ : P := (h_lift w₁ : P)
    let d₂ : P := (h_lift w₂ : P)
    have hc₁₁ : a r₁ * d₁ = d₁ * a r₁ := h_cent_ad r₁ w₁
    have hc₁₂ : a r₁ * d₂ = d₂ * a r₁ := h_cent_ad r₁ w₂
    have hc₂₁ : a r₂ * d₁ = d₁ * a r₂ := h_cent_ad r₂ w₁
    have hc₂₂ : a r₂ * d₂ = d₂ * a r₂ := h_cent_ad r₂ w₂
    have hprod_eq : (a r₁ * a r₂) * (d₁ * d₂) = (a r₂ * a r₁) * (d₂ * d₁) := by
      calc
        (a r₁ * a r₂) * (d₁ * d₂) = a r₁ * (a r₂ * d₁) * d₂ := by group
        _ = a r₁ * (d₁ * a r₂) * d₂ := by rw [hc₂₁]
        _ = (a r₁ * d₁) * (a r₂ * d₂) := by group
        _ = (a r₂ * d₂) * (a r₁ * d₁) := hxy_comm
        _ = a r₂ * (d₂ * a r₁) * d₁ := by group
        _ = a r₂ * (a r₁ * d₂) * d₁ := by rw [← hc₁₂]
        _ = (a r₂ * a r₁) * (d₂ * d₁) := by group
    by_cases hr : r₁ = r₂
    · subst hr
      have hw_ne : w₁ ≠ w₂ := fun hweq => hne (by rw [hweq])
      have hd_comm : d₁ * d₂ = d₂ * d₁ := mul_left_cancel hprod_eq
      have hmem_low : ⁅d₁, d₂⁆ ∈ Mk.K_low := by
        rw [commutatorElement_eq_one_iff_mul_comm.mpr hd_comm]
        exact Mk.K_low.one_mem
      have hϕ0 : Mk.ϕ (Mk.proj ⟨d₁, hH_le (h_lift w₁).2⟩)
          (Mk.proj ⟨d₂, hH_le (h_lift w₂).2⟩) = 0 :=
        (Mk.pair_zero_iff _ _).mpr hmem_low
      rw [hh_lift w₁, hh_lift w₂] at hϕ0
      exact hCW_nc w₁ hw₁ w₂ hw₂ hw_ne hϕ0
    · have hcomm_eq : ⁅a r₁, a r₂⁆ = (d₂ * d₁) * (d₁ * d₂)⁻¹ := by
        calc
          ⁅a r₁, a r₂⁆ = (a r₁ * a r₂) * (a r₂ * a r₁)⁻¹ := by group
          _ = ((a r₁ * a r₂) * (d₁ * d₂)) * (d₁ * d₂)⁻¹ * (a r₂ * a r₁)⁻¹ := by group
          _ = ((a r₂ * a r₁) * (d₂ * d₁)) * (d₁ * d₂)⁻¹ * (a r₂ * a r₁)⁻¹ := by rw [hprod_eq]
          _ = (a r₂ * a r₁) * ((d₂ * d₁) * (d₁ * d₂)⁻¹) * (a r₂ * a r₁)⁻¹ := by group
          _ = (d₂ * d₁) * (d₁ * d₂)⁻¹ := by
            have h1 : Commute (a r₂) d₂ := hc₂₂
            have h2 : Commute (a r₂) d₁ := hc₂₁
            have h3 : Commute (a r₁) d₂ := hc₁₂
            have h4 : Commute (a r₁) d₁ := hc₁₁
            have hcomm_ar : Commute (a r₂ * a r₁) ((d₂ * d₁) * (d₁ * d₂)⁻¹) :=
              (h1.mul_right h2).mul_left (h3.mul_right h4) |>.mul_right
                ((h2.mul_right h1).mul_left (h4.mul_right h3)).inv_right
            rw [hcomm_ar.eq]; group
      have hd_comm_mem : (d₂ * d₁) * (d₁ * d₂)⁻¹ ∈ S.K (S.L - k.val) := by
        have heq_c : (d₂ * d₁) * (d₁ * d₂)⁻¹ = ⁅d₂, d₁⁆ := by group
        rw [heq_c]
        exact B.comm_le k.castSucc d₂ (hAk_eq ▸ hH_le (h_lift w₂).2)
          d₁ (hAk_eq ▸ hH_le (h_lift w₁).2)
      have hjk_val : j.val < k.val := hjk
      have hle_K : S.K (S.L - k.val) ≤ S.K (S.L - (j.val + 1)) :=
        S.mono (by omega) (by omega)
      exact ha_comm r₁ r₂ hr (hle_K (hcomm_eq ▸ hd_comm_mem))
  have hle_n : (t + 1) * CW.card ≤ n := hS_card ▸ hG S_clique hS_nc
  refine ⟨CW.card, Finset.card_pos.mpr hCW_ne, hle_n, ?_⟩
  calc
    twoKappa p * (B.rho k / 2 - (t + 1) * ℓ) + 1
        ≤ twoKappa p * (altRank (restrictBilin Mk.ϕ W) / 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hhalf_W) 1
    _ ≤ CW.card + creditLoss p := hCW_card

/-- Single-stage clique bound `twoKappa p * (B.rho k / 2) + 1 ≤ n + creditLoss p` (and `C.card ≤ n`). -/
lemma DescentBranch.single_stage_credit_le
    {P : Type} [Group P] [Fintype P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {A_root : Subgroup P}
    (B : DescentBranch S S.L A_root)
    {n : ℕ} (hG : HasNoncommutingBound P n) (k : Fin S.L) :
    twoKappa p * (B.rho k / 2) + 1 ≤ n + creditLoss p := by
  classical
  let Mk := B.model k
  obtain ⟨C₀, _, hC₀_nc, hC₀_card⟩ := scalar_clique_credit Mk.ϕ Mk.alt
  choose lift₀ hlift₀ using fun v : Mk.V => Mk.proj_surj v
  have hinj₀ : ∀ v₁ ∈ C₀, ∀ v₂ ∈ C₀, (lift₀ v₁ : P) = (lift₀ v₂ : P) → v₁ = v₂ := by
    intro v₁ _ v₂ _ heq
    have hsub : lift₀ v₁ = lift₀ v₂ := Subtype.ext heq
    rw [← hlift₀ v₁, ← hlift₀ v₂, hsub]
  have hC₀_le_n : C₀.card ≤ n := by
    rw [← Finset.card_image_of_injOn hinj₀]
    refine hG (C₀.image (fun v => (lift₀ v : P))) ?_
    intro x hx y hy hne hcomm
    rcases Finset.mem_image.mp hx with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v₂, hv₂, rfl⟩
    have hv_ne : v₁ ≠ v₂ := fun h => hne (congrArg (fun v => (lift₀ v : P)) h)
    have h1 : ⁅(lift₀ v₁ : P), (lift₀ v₂ : P)⁆ ∈ Mk.K_low := by
      rw [commutatorElement_eq_one_iff_mul_comm.mpr hcomm]
      exact Mk.K_low.one_mem
    have h0 : Mk.ϕ (Mk.proj (lift₀ v₁)) (Mk.proj (lift₀ v₂)) = 0 :=
      (Mk.pair_zero_iff _ _).mpr h1
    rw [hlift₀ v₁, hlift₀ v₂] at h0
    exact hC₀_nc v₁ hv₁ v₂ hv₂ hv_ne h0
  exact hC₀_card.trans (Nat.add_le_add_right hC₀_le_n _)

/-- Corollary 5.8 (Expensive stages have small interaction). -/
theorem DescentBranch.expensive_small_interaction
    {P : Type} [Group P] [Fintype P] {p : ℕ} [hp : Fact p.Prime]
    {S : CentralFactorSeries P p} {A_root : Subgroup P}
    (B : DescentBranch S S.L A_root)
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hG : HasNoncommutingBound P n)
    (hb : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ p ^ ℓ)
    {j k : Fin S.L} (hjk : j < k)
    (hexp : 50 * n * ℓ ≤ (twoKappa p * (B.rho k / 2)) * (B.rho k / 2)) :
    B.interRank j k hjk ≤ 4 * n / (twoKappa p * (B.rho k / 2)) := by
  classical
  set mk := B.rho k / 2
  set K := twoKappa p
  set wk := K * mk
  have h50 : 50 ≤ wk * mk := by
    calc
      50 = 50 * 1 * 1 := by norm_num
      _ ≤ 50 * n * ℓ := Nat.mul_le_mul (Nat.mul_le_mul_left 50 hn) hℓ
      _ ≤ wk * mk := hexp
  have hmk_pos : 1 ≤ mk := by
    by_contra h0; have : mk = 0 := by omega
    rw [this, mul_zero] at h50; omega
  have hwk_pos : 1 ≤ wk := by
    by_contra h0; have : wk = 0 := by omega
    rw [this, zero_mul] at h50; omega
  have hwk_n : wk + 1 ≤ n + creditLoss p := B.single_stage_credit_le hG k
  have hp2 : 2 ≤ p := hp.out.two_le
  have h3wk : 3 * wk ≤ 4 * n := by
    by_cases hp3 : p = 3
    · subst hp3
      have hK4 : K = 4 := rfl
      have hc2 : creditLoss 3 = 2 := rfl
      have h1 : 4 * mk + 1 ≤ n + 2 := by simpa [wk, hK4, hc2] using hwk_n
      have : wk = 4 * mk := rfl
      omega
    · have hc0 : creditLoss p = 0 := by simp [creditLoss, hp3]
      rw [hc0, add_zero] at hwk_n
      omega
  have h37 : 37 * ℓ ≤ mk := by
    have h1 : 150 * ℓ * wk ≤ 4 * mk * wk := by
      calc
        150 * ℓ * wk = 50 * (3 * wk) * ℓ := by ring
        _ ≤ 50 * (4 * n) * ℓ := by nlinarith
        _ = 4 * (50 * n * ℓ) := by ring
        _ ≤ 4 * (wk * mk) := Nat.mul_le_mul_left 4 hexp
        _ = 4 * mk * wk := by ring
    have h2 : 150 * ℓ ≤ 4 * mk := Nat.le_of_mul_le_mul_right h1 hwk_pos
    omega
  set d := 4 * n / wk + 1
  by_contra hgt
  have hd_le_t : d ≤ B.interRank j k hjk := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨c_card, _, hprod_le, hcredit_d⟩ :=
    B.interaction_product_bound hG hb hjk hd1 hd_le_t
  have hdiv_le : (d - 1) * wk ≤ 4 * n := by
    have hd_sub : d - 1 = 4 * n / wk := Nat.add_sub_cancel _ _
    rw [hd_sub]; exact Nat.div_mul_le_self (4 * n) wk
  have hdiv_gt : 4 * n < d * wk := by
    calc
      4 * n < wk * (4 * n / wk + 1) := Nat.lt_mul_div_succ (4 * n) hwk_pos
      _ = d * wk := mul_comm wk d
  have h50_d : 50 * (d - 1) * ℓ ≤ 4 * mk := by
    have h1 : (50 * (d - 1) * ℓ) * wk ≤ (4 * mk) * wk := by
      calc
        (50 * (d - 1) * ℓ) * wk = 50 * ((d - 1) * wk) * ℓ := by ring
        _ ≤ 50 * (4 * n) * ℓ := by nlinarith
        _ = 4 * (50 * n * ℓ) := by ring
        _ ≤ 4 * (wk * mk) := Nat.mul_le_mul_left 4 hexp
        _ = (4 * mk) * wk := by ring
    exact Nat.le_of_mul_le_mul_right h1 hwk_pos
  have h3q : 3 * ((d + 1) * ℓ) ≤ mk := by
    have hsplit : (d + 1) * ℓ = (d - 1) * ℓ + 2 * ℓ := by
      have : d + 1 = (d - 1) + 2 := by omega
      rw [this, add_mul]
    nlinarith
  have hwk_3c : wk ≤ 3 * c_card := by
    by_cases hp3 : p = 3
    · subst hp3
      have hK4 : K = 4 := rfl
      have hc2 : creditLoss 3 = 2 := rfl
      have h1 : 4 * (mk - (d + 1) * ℓ) + 1 ≤ c_card + 2 := by
        simpa [K, hK4, hc2, mk] using hcredit_d
      have : wk = 4 * mk := rfl
      omega
    · have hc0 : creditLoss p = 0 := by simp [creditLoss, hp3]
      have h1 : K * (mk - (d + 1) * ℓ) + 1 ≤ c_card := by
        simpa [K, hc0, mk] using hcredit_d
      have hsub : 2 * mk ≤ 3 * (mk - (d + 1) * ℓ) := by omega
      have : wk = K * mk := rfl
      nlinarith
  have hcontra : 4 * n < 3 * n := by
    calc
      4 * n < d * wk := hdiv_gt
      _ ≤ (d + 1) * wk := Nat.mul_le_mul_right wk (Nat.le_succ d)
      _ ≤ (d + 1) * (3 * c_card) := Nat.mul_le_mul_left (d + 1) hwk_3c
      _ = 3 * ((d + 1) * c_card) := by ring
      _ ≤ 3 * n := Nat.mul_le_mul_left 3 hprod_le
  omega

/-! ### 4. Corollary 5.6: Selected-Stage Nested-Anchor Composition -/

private def prodRange {P : Type} [Group P] (f : ℕ → P) : ℕ → ℕ → P
  | _, 0 => 1
  | a, len + 1 => prodRange f a len * f (a + len)

private lemma prodRange_split {P : Type} [Group P] (f : ℕ → P) (u r : ℕ) (hur : u < r) :
    prodRange f 0 r = prodRange f 0 u * f u * prodRange f (u + 1) (r - 1 - u) := by
  have haux : ∀ t : ℕ, prodRange f 0 (u + 1 + t) = prodRange f 0 u * f u * prodRange f (u + 1) t := by
    intro t
    induction t with
    | zero => simp [prodRange]
    | succ t ih =>
        have h1 : u + 1 + (t + 1) = (u + 1 + t) + 1 := by omega
        rw [h1, prodRange, ih, prodRange]
        simp [Nat.add_assoc, mul_assoc]
  have hr : r = u + 1 + (r - 1 - u) := by omega
  conv_lhs => rw [hr]
  exact haux (r - 1 - u)

private lemma commute_prodRange {P : Type} [Group P] (f : ℕ → P) (x : P) (a : ℕ) :
    ∀ len : ℕ, (∀ i, a ≤ i → i < a + len → Commute x (f i)) →
      Commute x (prodRange f a len)
  | 0, _ => Commute.one_right x
  | len + 1, h =>
      (commute_prodRange f x a len (fun i h1 h2 => h i h1 (by omega))).mul_right
        (h (a + len) (by omega) (by omega))

private lemma commutator_mul_left_cancel_of_commute {P : Type} [Group P]
    {z u v : P} (hzu : Commute z u) (hzv : Commute z v) :
    ⁅z * u, z * v⁆ = ⁅u, v⁆ := by
  calc
    ⁅z * u, z * v⁆ = z * u * (z * v) * u⁻¹ * z⁻¹ * v⁻¹ * z⁻¹ := by group
    _ = z * (u * z) * v * u⁻¹ * (z⁻¹ * v⁻¹) * z⁻¹ := by group
    _ = z * (z * u) * v * u⁻¹ * (v⁻¹ * z⁻¹) * z⁻¹ := by
        rw [hzu.symm.eq, hzv.inv_left.inv_right.eq]
    _ = (z * z) * ⁅u, v⁆ * (z⁻¹ * z⁻¹) := by group
    _ = ⁅u, v⁆ * (z * z) * (z⁻¹ * z⁻¹) := by
        have hc : Commute (z * z) ⁅u, v⁆ := by
          unfold commutatorElement; simp [Bracket.bracket]
          exact ((hzu.mul_right hzv).mul_right hzu.inv_right).mul_right hzv.inv_right
            |>.mul_left ((hzu.mul_right hzv).mul_right hzu.inv_right |>.mul_right hzv.inv_right)
        rw [hc.eq]
    _ = ⁅u, v⁆ := by group

noncomputable def DescentBranch.interRankTotal {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {d : ℕ} {A_root : Subgroup P}
    (B : DescentBranch S d A_root) (j k : Fin d) : ℕ :=
  if hjk : j < k then B.interRank j k hjk else 0

@[simp]
lemma DescentBranch.interRankTotal_of_lt {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {d : ℕ} {A_root : Subgroup P}
    (B : DescentBranch S d A_root) {j k : Fin d} (hjk : j < k) :
    B.interRankTotal j k = B.interRank j k hjk := by
  simp [DescentBranch.interRankTotal, hjk]

lemma DescentBranch.interRankTotal_of_not_lt {P : Type} [Group P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {d : ℕ} {A_root : Subgroup P}
    (B : DescentBranch S d A_root) {j k : Fin d} (h : ¬ j < k) :
    B.interRankTotal j k = 0 := by
  simp [DescentBranch.interRankTotal, h]

/-- Corollary 5.6 (Selected-stage composition) along an arbitrary strictly increasing subset
`e : Fin s → Fin S.L` of stages (`StrictMono e`). -/
theorem DescentBranch.selected_stage_bound
    {P : Type} [Group P] [Fintype P] {p : ℕ} [hp : Fact p.Prime]
    {S : CentralFactorSeries P p} {A_root : Subgroup P}
    (B : DescentBranch S S.L A_root)
    {n ℓ : ℕ} (hG : HasNoncommutingBound P n)
    (hb : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ p ^ ℓ)
    {s : ℕ} (e : Fin s → Fin S.L) (he : StrictMono e) :
    (∑ idx : Fin s, twoKappa p * (B.rho (e idx) / 2)) ≤
      n + creditLoss p * s +
        twoKappa p * (∑ idx : Fin s,
          (idx.val * ℓ + ∑ u : Fin s, B.interRankTotal (e u) (e idx))) := by
  classical
  -- Inductive nested-anchor construction for the first `r ≤ s` selected stages
  have hrec : ∀ (r : ℕ) (hr : r ≤ s),
      ∃ (anc : ℕ → P) (S_set : Finset P),
        (∀ (u : ℕ) (_hu : u < r), anc u ∈ B.A (e ⟨u, by omega⟩).castSucc) ∧
        (∀ (u v : ℕ), u < v → v < r → Commute (anc u) (anc v)) ∧
        (∀ (u v : ℕ) (_huv : u < v) (_hvr : v < r),
          ∀ x ∈ (B.model (e ⟨u, by omega⟩)).A,
            ⁅x, anc v⁆ ∈ (B.model (e ⟨u, by omega⟩)).K_low) ∧
        prodRange anc 0 r ∈ S_set ∧
        (∀ x ∈ S_set, ∀ y ∈ S_set, x ≠ y → x * y ≠ y * x) ∧
        (∀ x ∈ S_set.erase (prodRange anc 0 r),
          ∃ (u : ℕ) (hu : u < r) (c : P),
            c ∈ (B.model (e ⟨u, by omega⟩)).A ∧
            x = prodRange anc 0 u * c ∧
            (∀ v, v < u → Commute (anc v) c) ∧
            ⁅c, anc u⁆ ∉ (B.model (e ⟨u, by omega⟩)).K_low) ∧
        (∑ u : Fin r, twoKappa p * (B.rho (e ⟨u.val, by omega⟩) / 2)) + 1 ≤
          S_set.card + creditLoss p * r +
            twoKappa p * (∑ u : Fin r,
              (u.val * ℓ + ∑ v : Fin r,
                B.interRankTotal (e ⟨v.val, by omega⟩) (e ⟨u.val, by omega⟩))) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨fun _ => 1, {1}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu; exact absurd hu (Nat.not_lt_zero u)
        · intro u v _ hv; exact absurd hv (Nat.not_lt_zero v)
        · intro u v _ hv; exact absurd hv (Nat.not_lt_zero v)
        · simp [prodRange]
        · intro x hx y hy hne
          rw [Finset.mem_singleton] at hx hy
          exact absurd (hx.trans hy.symm) hne
        · intro x hx
          simp [prodRange] at hx
        · simp
    | succ r ih =>
        intro hr
        obtain ⟨anc, S_prev, hanc_mem, hanc_comm, hanc_ker, hz_mem, hS_nc, hS_birth, hS_card⟩ :=
          ih (Nat.le_of_succ_le hr)
        let k_idx : Fin s := ⟨r, hr⟩
        let k : Fin S.L := e k_idx
        let Mk := B.model k
        let Ak := Mk.A
        have hAk_eq : Ak = B.A k.castSucc := B.model_A_eq k
        -- Intersect interaction kernels and anchor centralizers for u : Fin r inside Ak
        let h_le_u : ∀ u : Fin r, Ak ≤ (B.model (e ⟨u.val, by omega⟩)).A := fun u => by
          rw [hAk_eq, B.model_A_eq (e ⟨u.val, by omega⟩)]
          have hlt_s : (⟨u.val, by omega⟩ : Fin s) < k_idx := u.isLt
          exact B.antitone (Fin.castSucc_le_castSucc_iff.mpr (he hlt_s).le)
        let Ker : Fin r → Subgroup Ak :=
          fun u => (B.model (e ⟨u.val, by omega⟩)).interKer Ak (h_le_u u)
        let Cent : Fin r → Subgroup Ak :=
          fun u => (Subgroup.centralizer ({anc u.val} : Set P)).subgroupOf Ak
        let H_Ak : Subgroup Ak := (⨅ u : Fin r, Ker u) ⊓ (⨅ u : Fin r, Cent u)
        have hKer_idx : ∀ u : Fin r,
            (Ker u).index = p ^ B.interRankTotal (e ⟨u.val, by omega⟩) k := by
          intro u
          have hlt_e : e ⟨u.val, by omega⟩ < k := he (show (⟨u.val, by omega⟩ : Fin s) < k_idx from u.isLt)
          rw [B.interRankTotal_of_lt hlt_e, StageFormModel.interKer_index_eq]
          dsimp [DescentBranch.interRank]
          have hpush : (B.model (e ⟨u.val, by omega⟩)).pushSubgroup Ak (h_le_u u) =
              (B.model (e ⟨u.val, by omega⟩)).pushSubgroup (B.A k.castSucc)
                ((B.antitone (Fin.castSucc_le_castSucc_iff.mpr hlt_e.le)).trans
                  (B.model_A_eq (e ⟨u.val, by omega⟩)).ge) := by
            ext v
            simp only [StageFormModel.pushSubgroup, addSubgroupToZModSubmodule]
            change (∃ b : Ak, (B.model (e ⟨u.val, by omega⟩)).proj ⟨(b : P), _⟩ = v) ↔
              (∃ b : B.A k.castSucc, (B.model (e ⟨u.val, by omega⟩)).proj ⟨(b : P), _⟩ = v)
            constructor
            · rintro ⟨⟨g, hg⟩, rfl⟩
              exact ⟨⟨g, hAk_eq ▸ hg⟩, rfl⟩
            · rintro ⟨⟨g, hg⟩, rfl⟩
              exact ⟨⟨g, hAk_eq.symm ▸ hg⟩, rfl⟩
          rw [hpush]
        let qr : ℕ := r * ℓ + ∑ u : Fin r, B.interRankTotal (e ⟨u.val, by omega⟩) k
        have hH_idx : H_Ak.index ≤ p ^ qr := by
          calc
            H_Ak.index ≤ (⨅ u : Fin r, Ker u).index * (⨅ u : Fin r, Cent u).index :=
              index_inf_le_mul _ _
            _ ≤ (∏ u : Fin r, (Ker u).index) * (∏ u : Fin r, (Cent u).index) :=
              Nat.mul_le_mul (index_iInf_le_prod Ker) (index_iInf_le_prod Cent)
            _ ≤ (∏ u : Fin r, p ^ B.interRankTotal (e ⟨u.val, by omega⟩) k) *
                (∏ _u : Fin r, p ^ ℓ) := by
              refine Nat.mul_le_mul ?_ ?_
              · exact Finset.prod_le_prod (fun u _ => (hKer_idx u).le)
              · exact Finset.prod_le_prod (fun u _ =>
                  (subgroupOf_index_le_index _ _).trans (hb (anc u.val)))
            _ = p ^ (∑ u : Fin r, B.interRankTotal (e ⟨u.val, by omega⟩) k) * p ^ (r * ℓ) := by
              rw [Finset.prod_pow_eq_pow_sum]
              simp [← pow_mul, mul_comm]
            _ = p ^ qr := by
              rw [← pow_add, add_comm]
        let H : Subgroup P := H_Ak.map Ak.subtype
        have hH_le : H ≤ Ak := Subgroup.map_subtype_le H_Ak
        have hH_sub_eq : H.subgroupOf Ak = H_Ak := by ext x; simp [H, Subgroup.mem_subgroupOf]
        let W := Mk.pushSubgroup H hH_le
        have hcodim : Module.finrank (ZMod p) (Mk.V ⧸ W) ≤ qr := by
          apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
          calc
            p ^ Module.finrank (ZMod p) (Mk.V ⧸ W) ≤ (H.subgroupOf Ak).index :=
              Mk.pow_codim_le_index H hH_le
            _ = H_Ak.index := by rw [hH_sub_eq]
            _ ≤ p ^ qr := hH_idx
        have halt_W : IsAlternatingForm (restrictBilin Mk.ϕ W) := fun w => Mk.alt w.1
        have hrank_W : B.rho k ≤ altRank (restrictBilin Mk.ϕ W) + 2 * qr := by
          calc
            B.rho k ≤ altRank (restrictBilin Mk.ϕ W) + 2 * Module.finrank (ZMod p) (Mk.V ⧸ W) :=
              altRank_restrict_ge Mk.ϕ Mk.alt W
            _ ≤ altRank (restrictBilin Mk.ϕ W) + 2 * qr := by omega
        have hhalf_W : B.rho k / 2 - qr ≤ altRank (restrictBilin Mk.ϕ W) / 2 := by omega
        obtain ⟨CW, hCW_ne, hCW_nc, hCW_card⟩ :=
          scalar_clique_credit (restrictBilin Mk.ϕ W) halt_W
        obtain ⟨w_anc, hw_anc⟩ := hCW_ne
        choose h_lift hh_lift using
          fun w : W => (w.2 : ∃ h : H, Mk.proj ⟨(h : P), hH_le h.2⟩ = w.1)
        let cOf : W → P := fun w => (h_lift w : P)
        have hcOf_Ak : ∀ w : W, cOf w ∈ Ak := fun w => hH_le (h_lift w).2
        have hcOf_HAk : ∀ w : W, (⟨cOf w, hcOf_Ak w⟩ : Ak) ∈ H_Ak := by
          intro w
          rcases (h_lift w).2 with ⟨x, hx, hval⟩
          have heq : (⟨cOf w, hcOf_Ak w⟩ : Ak) = x := Subtype.ext hval.symm
          rwa [heq]
        have hcOf_cent : ∀ (w : W) (u : ℕ) (hu : u < r), Commute (anc u) (cOf w) := by
          intro w u hu
          have hmem := Subgroup.mem_iInf.mp (hcOf_HAk w).2 ⟨u, hu⟩
          exact Subgroup.mem_centralizer_iff.mp hmem (anc u) rfl
        have hcOf_ker : ∀ (w : W) (u : ℕ) (hu : u < r),
            ∀ x ∈ (B.model (e ⟨u, by omega⟩)).A,
              ⁅x, cOf w⁆ ∈ (B.model (e ⟨u, by omega⟩)).K_low := by
          intro w u hu x hx
          have hmem := Subgroup.mem_iInf.mp (hcOf_HAk w).1 ⟨u, hu⟩
          exact (B.model (e ⟨u, by omega⟩)).interKer_comm_mem Ak (h_le_u ⟨u, hu⟩) hmem hx
        have hcOf_pair : ∀ w₁ ∈ CW, ∀ w₂ ∈ CW, w₁ ≠ w₂ →
            ⁅cOf w₁, cOf w₂⁆ ∉ Mk.K_low := by
          intro w₁ hw₁ w₂ hw₂ hne hmem
          have h0 : Mk.ϕ (Mk.proj ⟨cOf w₁, hcOf_Ak w₁⟩) (Mk.proj ⟨cOf w₂, hcOf_Ak w₂⟩) = 0 :=
            (Mk.pair_zero_iff _ _).mpr hmem
          rw [hh_lift w₁, hh_lift w₂] at h0
          exact hCW_nc w₁ hw₁ w₂ hw₂ hne h0
        -- Extend anc at index r
        let anc' : ℕ → P := fun i => if i = r then cOf w_anc else anc i
        have hprod_eq : ∀ m, m ≤ r → prodRange anc' 0 m = prodRange anc 0 m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
              have hne : m ≠ r := by omega
              simp [prodRange, ihm (Nat.le_of_succ_le hm), anc', hne]
        let zr : P := prodRange anc 0 r
        have hzr_eq : prodRange anc' 0 r = zr := hprod_eq r le_rfl
        have hzr1_eq : prodRange anc' 0 (r + 1) = zr * cOf w_anc := by
          simp [prodRange, hzr_eq, anc']
        -- Every cOf w commutes with zr
        have hzr_comm : ∀ w : W, Commute zr (cOf w) := by
          intro w
          exact (commute_prodRange anc (cOf w) 0 r
            (fun i _ hi => (hcOf_cent w i (by omega)).symm)).symm
        let newBlock : Finset P := CW.image (fun w => zr * cOf w)
        have hinj_new : ∀ w₁ ∈ CW, ∀ w₂ ∈ CW, zr * cOf w₁ = zr * cOf w₂ → w₁ = w₂ := by
          intro w₁ _ w₂ _ heq
          have hc_eq : cOf w₁ = cOf w₂ := mul_left_cancel heq
          ext
          rw [← hh_lift w₁, ← hh_lift w₂]
          congr 1; ext; exact hc_eq
        have hnew_card : newBlock.card = CW.card := Finset.card_image_of_injOn hinj_new
        -- Crucial cross-noncommutation between any old element x ∈ S_prev.erase zr and any zr * cOf w
        have hcross : ∀ x ∈ S_prev.erase zr, ∀ w ∈ CW,
            x * (zr * cOf w) ≠ (zr * cOf w) * x := by
          intro x hx w _ hcomm_xy
          obtain ⟨u, hu, c_u, hc_uA, rfl, hc_u_cent, hc_u_noncomm⟩ := hS_birth x hx
          let Mu := B.model (e ⟨u, by omega⟩)
          have hMu_K : Mu.K_low = S.K (S.L - ((e ⟨u, by omega⟩).val + 1)) :=
            B.model_K_eq (e ⟨u, by omega⟩)
          have hsplit := prodRange_split anc u r hu
          let zu := prodRange anc 0 u
          let su := prodRange anc (u + 1) (r - 1 - u)
          -- zu commutes with c_u, anc u, su, and cOf w
          have hzu_cu : Commute zu c_u :=
            (commute_prodRange anc c_u 0 u (fun i _ hi => (hc_u_cent i (by omega)).symm)).symm
          have hzu_au : Commute zu (anc u) :=
            (commute_prodRange anc (anc u) 0 u (fun i _ hi => (hanc_comm i u (by omega) hu).symm)).symm
          have hzu_su : Commute zu su := by
            have hall : ∀ j, u + 1 ≤ j → j < (u + 1) + (r - 1 - u) → Commute zu (anc j) := by
              intro j hj1 hj2
              exact (commute_prodRange anc (anc j) 0 u
                (fun i _ hi => (hanc_comm i j (by omega) (by omega)).symm)).symm
            exact commute_prodRange anc zu (u + 1) (r - 1 - u) hall
          have hzu_cw : Commute zu (cOf w) :=
            (commute_prodRange anc (cOf w) 0 u
              (fun i _ hi => (hcOf_cent w i (by omega)).symm)).symm
          have hy_eq : zr * cOf w = zu * (anc u * (su * cOf w)) := by
            change prodRange anc 0 r * cOf w = _
            rw [hsplit]
            simp [zu, su, mul_assoc]
          have hcomm1 : ⁅zu * c_u, zr * cOf w⁆ = 1 :=
            commutatorElement_eq_one_iff_mul_comm.mpr hcomm_xy
          rw [hy_eq, commutator_mul_left_cancel_of_commute hzu_cu
            (hzu_au.mul_right (hzu_su.mul_right hzu_cw))] at hcomm1
          -- Now evaluate in Q_u := P ⧸ Mu.K_low using OAI!
          have hK_norm : Mu.K_low.Normal := by
            rw [hMu_K]; exact S.normal _
          let πu := QuotientGroup.mk' Mu.K_low
          let Qu := P ⧸ Mu.K_low
          -- πu c_u commutes with πu (su * cOf w)
          have hπ_su : Commute (πu c_u) (πu su) := by
            have hstep_su : ∀ len, u + 1 + len ≤ r →
                Commute (πu c_u) (πu (prodRange anc (u + 1) len)) := by
              intro len
              induction len with
              | zero => intro _; simp [prodRange]
              | succ len ih_len =>
                  intro hlen
                  rw [prodRange, map_mul]
                  refine (ih_len (by omega)).mul_right ?_
                  have hmem_k : ⁅c_u, anc (u + 1 + len)⁆ ∈ Mu.K_low :=
                    hanc_ker u (u + 1 + len) (by omega) (by omega) c_u hc_uA
                  have hπ1 : πu ⁅c_u, anc (u + 1 + len)⁆ = 1 :=
                    (QuotientGroup.eq_one_iff _).mpr hmem_k
                  rw [map_commutatorElement] at hπ1
                  exact commutatorElement_eq_one_iff_mul_comm.mp hπ1
            exact hstep_su (r - 1 - u) (by omega)
          have hπ_cw : Commute (πu c_u) (πu (cOf w)) := by
            have hmem_k : ⁅c_u, cOf w⁆ ∈ Mu.K_low := hcOf_ker w u hu c_u hc_uA
            have hπ1 : πu ⁅c_u, cOf w⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem_k
            rw [map_commutatorElement] at hπ1
            exact commutatorElement_eq_one_iff_mul_comm.mp hπ1
          have hπ_tail : ⁅πu c_u, πu (su * cOf w)⁆ = 1 := by
            rw [map_mul]
            exact commutatorElement_eq_one_iff_mul_comm.mpr (hπ_su.mul_right hπ_cw)
          have hπ_cent : ⁅πu c_u, πu (su * cOf w)⁆ ∈ Subgroup.center Qu := by
            rw [hπ_tail]; exact (Subgroup.center Qu).one_mem
          have hoai := OAI.PolycyclicRecognition.commutator_mul_right_of_central
            (πu c_u) (πu (anc u)) (πu (su * cOf w)) hπ_cent
          have hπ_zero : πu ⁅c_u, anc u * (su * cOf w)⁆ = 1 := by
            rw [hcomm1, map_one]
          rw [map_commutatorElement, map_mul, hoai, hπ_tail, mul_one,
            ← map_commutatorElement] at hπ_zero
          exact hc_u_noncomm ((QuotientGroup.eq_one_iff _).mp hπ_zero)
        -- Disjointness follows immediately from hcross!
        have hdisj : Disjoint (S_prev.erase zr) newBlock := by
          rw [Finset.disjoint_left]
          intro x hx hy
          rcases Finset.mem_image.mp hy with ⟨w, hw, heq⟩
          exact hcross x hx w hw (by rw [heq])
        let S_next : Finset P := (S_prev.erase zr) ∪ newBlock
        refine ⟨anc', S_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          by_cases hur : u = r
          · subst u
            simp only [anc', ↓reduceIte]
            exact hAk_eq ▸ hcOf_Ak w_anc
          · simp only [anc', hur, ↓reduceIte]
            exact hanc_mem u (by omega)
        · intro u v huv hv
          by_cases hvr : v = r
          · subst v
            have hur : u ≠ r := by omega
            simp only [anc', hur, ↓reduceIte]
            exact hcOf_cent w_anc u huv
          · have hur : u ≠ r := by omega
            simp only [anc', hur, hvr, ↓reduceIte]
            exact hanc_comm u v huv (by omega)
        · intro u v huv hv
          by_cases hvr : v = r
          · subst v
            simp only [anc', ↓reduceIte]
            exact hcOf_ker w_anc u huv
          · simp only [anc', hvr, ↓reduceIte]
            exact hanc_ker u v huv (by omega)
        · rw [hzr1_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw_anc)
        · intro x hx y hy hne
          rcases Finset.mem_union.mp hx with hx_old | hx_new <;>
            rcases Finset.mem_union.mp hy with hy_old | hy_new
          · exact hS_nc x (Finset.mem_of_mem_erase hx_old) y (Finset.mem_of_mem_erase hy_old) hne
          · rcases Finset.mem_image.mp hy_new with ⟨w, hw, rfl⟩
            exact hcross x hx_old w hw
          · rcases Finset.mem_image.mp hx_new with ⟨w, hw, rfl⟩
            intro hcomm
            exact hcross y hy_old w hw hcomm.symm
          · rcases Finset.mem_image.mp hx_new with ⟨w₁, hw₁, rfl⟩
            rcases Finset.mem_image.mp hy_new with ⟨w₂, hw₂, rfl⟩
            have hw_ne : w₁ ≠ w₂ := fun h => hne (by rw [h])
            intro hcomm
            have hcomm1 : ⁅zr * cOf w₁, zr * cOf w₂⁆ = 1 :=
              commutatorElement_eq_one_iff_mul_comm.mpr hcomm
            rw [commutator_mul_left_cancel_of_commute (hzr_comm w₁) (hzr_comm w₂)] at hcomm1
            exact hcOf_pair w₁ hw₁ w₂ hw₂ hw_ne
              (hcomm1 ▸ Mk.K_low.one_mem)
        · intro x hx
          rw [hzr1_eq] at hx
          have hx_mem : x ∈ S_next := Finset.mem_of_mem_erase hx
          have hx_ne : x ≠ zr * cOf w_anc := Finset.ne_of_mem_erase hx
          rcases Finset.mem_union.mp hx_mem with hx_old | hx_new
          · obtain ⟨u, hu, c_u, hc_uA, rfl, hc_u_cent, hc_u_nc⟩ := hS_birth x hx_old
            have hur : u ≠ r := by omega
            refine ⟨u, by omega, c_u, hc_uA, ?_, ?_, ?_⟩
            · rw [hprod_eq u (by omega)]
            · intro v hv
              have hvr : v ≠ r := by omega
              simp only [anc', hvr, ↓reduceIte]
              exact hc_u_cent v hv
            · simp only [anc', hur, ↓reduceIte]
              exact hc_u_nc
          · rcases Finset.mem_image.mp hx_new with ⟨w, hw, rfl⟩
            have hw_ne : w ≠ w_anc := fun h => hx_ne (by rw [h])
            refine ⟨r, Nat.lt_succ_self r, cOf w, hcOf_Ak w, ?_, ?_, ?_⟩
            · rw [hzr_eq]
            · intro v hv
              have hvr : v ≠ r := by omega
              simp only [anc', hvr, ↓reduceIte]
              exact hcOf_cent w v hv
            · simp only [anc', ↓reduceIte]
              exact hcOf_pair w hw w_anc hw_anc hw_ne
        · -- Size credit inequality
          have hcard_next : S_next.card + 1 = S_prev.card + CW.card := by
            rw [Finset.card_union_of_disjoint hdisj, hnew_card]
            have hpos : 1 ≤ S_prev.card := Finset.card_pos.mpr ⟨zr, hz_mem⟩
            have her : (S_prev.erase zr).card = S_prev.card - 1 := Finset.card_erase_of_mem hz_mem
            rw [her]
            omega
          have hstage_cr : twoKappa p * (B.rho k / 2) ≤
              CW.card + creditLoss p + twoKappa p * qr - 1 := by
            have h1 : twoKappa p * (B.rho k / 2 - qr) + 1 ≤ CW.card + creditLoss p :=
              (Nat.add_le_add_right (Nat.mul_le_mul_left _ hhalf_W) 1).trans hCW_card
            have h2 : twoKappa p * (B.rho k / 2) ≤
                twoKappa p * (B.rho k / 2 - qr) + twoKappa p * qr := by
              rw [← mul_add]
              exact Nat.mul_le_mul_left _ (by omega)
            omega
          -- Rewrite Fin (r + 1) sums via Fin.sum_univ_castSucc
          rw [Fin.sum_univ_castSucc]
          have hsum_rhs :
              (∑ u : Fin (r + 1),
                (u.val * ℓ + ∑ v : Fin (r + 1),
                  B.interRankTotal (e ⟨v.val, by omega⟩) (e ⟨u.val, by omega⟩))) =
              (∑ u : Fin r,
                (u.val * ℓ + ∑ v : Fin r,
                  B.interRankTotal (e ⟨v.val, by omega⟩) (e ⟨u.val, by omega⟩))) + qr := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun u _ => ?_
              congr 1
              rw [Fin.sum_univ_castSucc]
              have hzero : B.interRankTotal (e ⟨r, hr⟩) (e ⟨u.val, by omega⟩) = 0 := by
                apply B.interRankTotal_of_not_lt
                intro hlt
                have : (⟨r, hr⟩ : Fin s) < ⟨u.val, by omega⟩ := he.lt_iff_lt.mp hlt
                exact Nat.not_lt.mpr (Nat.le_of_lt u.isLt) this
              simp [hzero]
            · dsimp [qr, k, k_idx]
              congr 1
              rw [Fin.sum_univ_castSucc]
              have hzero : B.interRankTotal (e ⟨r, hr⟩) (e ⟨r, hr⟩) = 0 :=
                B.interRankTotal_of_not_lt (lt_irrefl _)
              simp [hzero]
          rw [hsum_rhs, mul_add]
          have hlast_eq : (e ⟨(Fin.last r).val, by omega⟩) = k := rfl
          rw [hlast_eq]
          have hsum_lhs :
              (∑ i : Fin r, twoKappa p * (B.rho (e ⟨i.castSucc.val, by omega⟩) / 2)) =
              (∑ u : Fin r, twoKappa p * (B.rho (e ⟨u.val, by omega⟩) / 2)) := rfl
          rw [hsum_lhs]
          have hCW_pos : 1 ≤ CW.card := Finset.card_pos.mpr ⟨w_anc, hw_anc⟩
          have hstage_cr' : twoKappa p * (B.rho k / 2) + 1 ≤
              CW.card + creditLoss p + twoKappa p * qr := by
            have h1 : twoKappa p * (B.rho k / 2 - qr) + 1 ≤ CW.card + creditLoss p :=
              (Nat.add_le_add_right (Nat.mul_le_mul_left _ hhalf_W) 1).trans hCW_card
            have h2 : twoKappa p * (B.rho k / 2) ≤
                twoKappa p * (B.rho k / 2 - qr) + twoKappa p * qr := by
              rw [← mul_add]
              exact Nat.mul_le_mul_left _ (by omega)
            omega
          nlinarith
  -- Instantiate at r = s
  obtain ⟨_, S_final, _, _, _, hz_fin, hS_nc_fin, _, hS_card_fin⟩ := hrec s le_rfl
  have hS_le_n : S_final.card ≤ n := hG S_final hS_nc_fin
  have hfin_eq : ∀ u : Fin s, (⟨u.val, by omega⟩ : Fin s) = u := fun _ => Fin.ext rfl
  simp only [hfin_eq] at hS_card_fin
  omega

end JSP000125

