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
import JSP000125.FiniteReduction
import JSP000125.BFCNilpotent
import JSP000125.Symplectic
import JSP000125.PGroupDescent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-!
# JSP-000125 (Erdős Problem #117): Quantitative `p`-Group, Nilpotent & General Asymptotics

Assembles `FiniteReduction`, `BFCNilpotent`, `Symplectic`, and `PGroupDescent` to resolve
**Erdős Problem #117** (`JSP-000125`) unconditionally across all universes `Type u`:

1. **`erdos117H_isLeast`**: `erdos117H.{u} n` is the true minimum (`IsLeast`) number of abelian
   subgroups sufficient to cover every group `G : Type u` satisfying `Erdos117Property G n`.
2. **`erdos117_universal_upper_bound`**: uniform quantitative upper bound covering every group
   `G : Type u` satisfying `Erdos117Property G n`.
3. **`erdos117H_lower_bound`** & **`erdos117H_ge_pow`**: extraspecial `2`-group lower bound
   `2 ^ ((n - 1) / 2) + 1 ≤ erdos117H.{u} n` for all `n ≥ 3` (and `erdos117H 1 = erdos117H 2 = 1`).
4. **`erdos_117_sharp_asymptotic`**: sharp exponential asymptotic
   `|Real.logb 2 (erdos117H.{u} n : ℝ) - n / 2| ≤ C * Real.sqrt n * (Real.logb 2 (n + 2)) ^ 3`
   for all `n ≥ 1`.
5. **`erdos_117_root_limit`**: exact exponential base
   `lim_{n → ∞} (erdos117H.{u} n : ℝ) ^ (1 / (n : ℝ)) = Real.sqrt 2`.
-/

namespace JSP000125

open scoped commutatorElement

/-! ### 1. Elementary Prime-Power & Real-Analytic Polylogarithmic Absorption Lemmas -/

private lemma six_pow_fifteen_lt : (6 : ℕ) ^ 15 < 128 * 5 ^ 15 := by decide

private lemma pow_fifteen_le_two_pow_seven_mul (p : ℕ) (hp : 5 ≤ p) :
    p ^ 15 ≤ 2 ^ (7 * p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction d with
  | zero => decide
  | succ d ih =>
    have hp5 : 5 ≤ 5 + d := by omega
    have hlin : 5 * (5 + d + 1) ≤ 6 * (5 + d) := by omega
    have hpow : (5 * (5 + d + 1)) ^ 15 ≤ (6 * (5 + d)) ^ 15 := Nat.pow_le_pow_left hlin 15
    rw [mul_pow, mul_pow] at hpow
    have hstep : 5 ^ 15 * (5 + d + 1) ^ 15 ≤ 128 * 5 ^ 15 * (5 + d) ^ 15 :=
      hpow.trans (Nat.mul_le_mul_right _ (le_of_lt six_pow_fifteen_lt))
    have hcancel : (5 + d + 1) ^ 15 ≤ 128 * (5 + d) ^ 15 := by
      have hpos : 0 < 5 ^ 15 := by positivity
      exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm, mul_comm] using hstep) hpos
    calc
      (5 + (d + 1)) ^ 15 = (5 + d + 1) ^ 15 := by ring_nf
      _ ≤ 128 * (5 + d) ^ 15 := hcancel
      _ ≤ 2 ^ 7 * 2 ^ (7 * (5 + d)) := Nat.mul_le_mul_left 128 (ih hp5)
      _ = 2 ^ (7 * (5 + (d + 1))) := by rw [← pow_add]; ring_nf

/-- For every odd prime `p ≥ 3`, `Real.logb 2 p / twoKappa p ≤ 7 / 15` (`= 28 / 60 < 1 / 2`). -/
private lemma odd_prime_alpha_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    Real.logb 2 (p : ℝ) / (twoKappa p : ℝ) ≤ (7 : ℝ) / 15 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases heq3 : p = 3
  · subst heq3
    have hK : (twoKappa 3 : ℝ) = 4 := by norm_num [twoKappa]
    rw [hK, Real.logb, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow : ((3 : ℝ) ^ (15 : ℕ)) ≤ (2 : ℝ) ^ (28 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    norm_num at hlog ⊢
    linarith
  · have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp.out (by decide)
    have hp5 : 5 ≤ p := by omega
    have hK : twoKappa p = p := by simp [twoKappa, show p ≠ 2 by omega, heq3]
    rw [hK, Real.logb, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow_nat : p ^ 15 ≤ 2 ^ (7 * p) := pow_fifteen_le_two_pow_seven_mul p hp5
    have hpow_real : ((p : ℝ) ^ (15 : ℕ)) ≤ (2 : ℝ) ^ (7 * p) := by exact_mod_cast hpow_nat
    have hlog := Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    nlinarith

private lemma logb_two_ge_one (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  calc
    (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

private lemma natLog_add_two_le_three_logb (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 3 * Real.logb 2 ((n : ℝ) + 2) := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) + 2 := by
    have hr : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    calc
      (Nat.log 2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
  have hge1 := logb_two_ge_one n hn
  push_cast
  linarith

private lemma one_le_sqrt_nat {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
  simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (-((1 : ℝ) / 2)) + 1 < Real.exp (-((1 : ℝ) / 2)) :=
    Real.add_one_lt_exp (by norm_num)
  have hprod : Real.exp (-((1 : ℝ) / 2)) * Real.exp ((1 : ℝ) / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at this

private lemma logb_sq_le_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (Real.logb 2 ((n : ℝ) + 2)) ^ 2 ≤ 128 * Real.sqrt (n : ℝ) := by
  have hlog2 := half_lt_log_two
  have hx2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog_quarter : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (((n : ℝ) + 2) ^ ((1 : ℝ) / 4)) = ((1 : ℝ) / 4) * Real.log ((n : ℝ) + 2) :=
      Real.log_rpow hx2 _
    have h2 : Real.log (((n : ℝ) + 2) ^ ((1 : ℝ) / 4)) ≤ ((n : ℝ) + 2) ^ ((1 : ℝ) / 4) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx2 _)).trans (by linarith)
    linarith
  have hlogb_le : Real.logb 2 ((n : ℝ) + 2) ≤ 8 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 4) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have hpos_r : 0 ≤ ((n : ℝ) + 2) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx2.le _
    nlinarith
  have hlogb_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := zero_le_one.trans (logb_two_ge_one n hn)
  have hsq1 : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 ≤ 64 * (((n : ℝ) + 2) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by
    have hc := pow_le_pow_left₀ hlogb_nn hlogb_le 2
    nlinarith
  have hrpow2 : (((n : ℝ) + 2) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = Real.sqrt ((n : ℝ) + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx2.le, Real.sqrt_eq_rpow]
    norm_num
  rw [hrpow2] at hsq1
  have hsqrt_le : Real.sqrt ((n : ℝ) + 2) ≤ 2 * Real.sqrt (n : ℝ) := by
    calc
      Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (n : ℝ) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  linarith

private lemma sqrt_mul_logb_pow7_le_linear (A : ℝ) (hA : 0 < A) :
    ∃ C₇ : ℝ, 0 < C₇ ∧ ∀ n : ℕ, 1 ≤ n →
      A * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 7 ≤
        ((1 : ℝ) / 120) * (n : ℝ) + C₇ := by
  have hlog2 := half_lt_log_two
  let T : ℝ := 360 * A * (32 : ℝ) ^ 7
  let M : ℝ := A * (32 : ℝ) ^ 7 * T ^ (15 : ℕ)
  refine ⟨M + 1, by positivity, fun n hn => ?_⟩
  have hx2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set u : ℝ := ((n : ℝ) + 2) ^ ((1 : ℝ) / 16)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx2 _
  have hu16 : u ^ (16 : ℕ) = (n : ℝ) + 2 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx2.le]; norm_num
  have hlog_u : Real.log ((n : ℝ) + 2) ≤ 16 * u := by
    have h1 : Real.log u = ((1 : ℝ) / 16) * Real.log ((n : ℝ) + 2) := Real.log_rpow hx2 _
    have h2 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    linarith
  have hlogb_u : Real.logb 2 ((n : ℝ) + 2) ≤ 32 * u := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hsqrt_u : Real.sqrt (n : ℝ) ≤ u ^ (8 : ℕ) := by
    have hu8 : u ^ (8 : ℕ) = Real.sqrt ((n : ℝ) + 2) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx2.le, Real.sqrt_eq_rpow]; norm_num
    rw [hu8]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogb_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := zero_le_one.trans (logb_two_ge_one n hn)
  have hprod : A * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 7 ≤
      A * (32 : ℝ) ^ 7 * u ^ (15 : ℕ) := by
    have hp7 : (Real.logb 2 ((n : ℝ) + 2)) ^ 7 ≤ (32 * u) ^ 7 := pow_le_pow_left₀ hlogb_nn hlogb_u 7
    calc
      A * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 7
          = A * (Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 7) := by ring
      _ ≤ A * (u ^ (8 : ℕ) * (32 * u) ^ 7) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsqrt_u hp7 (by positivity) (by positivity)) hA.le
      _ = A * (32 : ℝ) ^ 7 * u ^ (15 : ℕ) := by ring
  by_cases huT : u ≤ T
  · have hbound : A * (32 : ℝ) ^ 7 * u ^ (15 : ℕ) ≤ M := by
      dsimp [M]; gcongr
    linarith
  · push Not at huT
    have hu15_pos : 0 < u ^ (15 : ℕ) := pow_pos hu_pos 15
    have hmul_u : T * u ^ (15 : ℕ) ≤ u ^ (16 : ℕ) := by
      calc
        T * u ^ (15 : ℕ) ≤ u * u ^ (15 : ℕ) := mul_le_mul_of_nonneg_right huT.le hu15_pos.le
        _ = u ^ (16 : ℕ) := by ring
    rw [hu16] at hmul_u
    have hlin1 : A * (32 : ℝ) ^ 7 * u ^ (15 : ℕ) ≤ ((n : ℝ) + 2) / 360 := by
      dsimp [T] at hmul_u
      linarith
    have hlin2 : ((n : ℝ) + 2) / 360 ≤ ((1 : ℝ) / 120) * (n : ℝ) := by linarith
    have hM_nn : 0 ≤ M := by positivity
    linarith

/-! ### 2. Master Branch Sum & Quantitative `p`-Group Bounds (`p = 2` and `p ≥ 3`) -/

private lemma cover_top_iff {G : Type} [Group G] (k : ℕ) :
    CanBeCoveredByAbelianSubgroups (⊤ : Subgroup G) k → CanBeCoveredByAbelianSubgroups G k := by
  rintro ⟨m, H, hm, hab, hcov⟩
  refine ⟨m, fun i => (H i).map (⊤ : Subgroup G).subtype, hm, ?_, ?_⟩
  · intro i
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hab i hx hy)
  · intro g
    obtain ⟨i, hi⟩ := hcov ⟨g, Subgroup.mem_top g⟩
    exact ⟨i, ⟨g, Subgroup.mem_top g⟩, hi, rfl⟩

private lemma pGroup_index_le_pow_log {P : Type} [Group P] [Fintype P] {p : ℕ}
    [hp : Fact p.Prime] (hP : IsPGroup p P) {B_max : ℕ}
    (hB : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ B_max) :
    ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ p ^ Nat.log p B_max := by
  intro g
  let C := Subgroup.centralizer ({g} : Set P)
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hmul := Subgroup.card_mul_index C
  rw [hk] at hmul
  have hdvd : C.index ∣ p ^ k := ⟨Nat.card C, by linarith⟩
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  rw [he]
  have hBe : p ^ e ≤ B_max := he ▸ hB g
  have he_le : e ≤ Nat.log p B_max := Nat.le_log_of_pow_le hp.out.one_lt hBe
  exact Nat.pow_le_pow_right hp.out.pos he_le

/-- Master pure-`ℕ` branch rank-sum bound unifying Corollary 5.6 and Corollary 5.8 for any
threshold `W ≥ 1` satisfying `100 * n * twoKappa p * ℓ ≤ W ^ 2`. -/
private lemma master_branch_rank_sum_le
    {P : Type} [Group P] [Fintype P] {p : ℕ} [Fact p.Prime]
    {S : CentralFactorSeries P p} {A_root : Subgroup P}
    (B : DescentBranch S S.L A_root)
    {n ℓ W : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hW : 1 ≤ W)
    (hG : HasNoncommutingBound P n)
    (hb : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ p ^ ℓ)
    (hW_sq : 100 * n * twoKappa p * ℓ ≤ W ^ 2) :
    (∑ j : Fin S.L, twoKappa p * (B.rho j / 2)) ≤
      n + S.L * W + creditLoss p * S.L +
        twoKappa p * S.L ^ 2 * ℓ + twoKappa p * S.L ^ 2 * (4 * n / W) := by
  classical
  set K := twoKappa p
  have hK_pos : 1 ≤ K := by
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    dsimp [K, twoKappa]; split_ifs <;> omega
  let E_set : Finset (Fin S.L) := Finset.univ.filter (fun j => W ≤ K * (B.rho j / 2))
  let C_set : Finset (Fin S.L) := Finset.univ.filter (fun j => ¬ (W ≤ K * (B.rho j / 2)))
  have hsplit : (∑ j : Fin S.L, K * (B.rho j / 2)) =
      (∑ j ∈ E_set, K * (B.rho j / 2)) + (∑ j ∈ C_set, K * (B.rho j / 2)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin S.L => W ≤ K * (B.rho j / 2)) (fun j => K * (B.rho j / 2))).symm
  have hcheap : (∑ j ∈ C_set, K * (B.rho j / 2)) ≤ S.L * W := by
    calc
      (∑ j ∈ C_set, K * (B.rho j / 2)) ≤ ∑ _j ∈ C_set, W := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnot : ¬ (W ≤ K * (B.rho j / 2)) := (Finset.mem_filter.mp hj).2
        omega
      _ = C_set.card * W := by simp
      _ ≤ S.L * W := Nat.mul_le_mul_right W (C_set.card_le_univ.trans (by simp))
  let s := E_set.card
  have hs_le : s ≤ S.L := E_set.card_le_univ.trans (by simp)
  let emb := E_set.orderEmbOfFin rfl
  have he_sum : (∑ j ∈ E_set, K * (B.rho j / 2)) =
      ∑ idx : Fin s, K * (B.rho (emb idx) / 2) := by
    have hmap : E_set = Finset.univ.map emb.toEmbedding :=
      (Finset.map_orderEmbOfFin_univ E_set rfl).symm
    conv_lhs => rw [hmap, Finset.sum_map]
    rfl
  -- Bound each interaction entering an expensive stage emb idx
  have hinter_le : ∀ u idx : Fin s,
      B.interRankTotal (emb u) (emb idx) ≤ 4 * n / W := by
    intro u idx
    by_cases hlt : emb u < emb idx
    · rw [B.interRankTotal_of_lt hlt]
      have hmem : emb idx ∈ E_set := E_set.orderEmbOfFin_mem rfl idx
      have hW_le : W ≤ K * (B.rho (emb idx) / 2) := (Finset.mem_filter.mp hmem).2
      have hexp : 50 * n * ℓ ≤ (K * (B.rho (emb idx) / 2)) * (B.rho (emb idx) / 2) := by
        have h1 : K * (50 * n * ℓ) ≤ K * ((K * (B.rho (emb idx) / 2)) * (B.rho (emb idx) / 2)) := by
          calc
            K * (50 * n * ℓ) ≤ 2 * (K * (50 * n * ℓ)) :=
              Nat.le_mul_of_pos_left _ (by norm_num)
            _ = 100 * n * K * ℓ := by ring
            _ ≤ W ^ 2 := hW_sq
            _ ≤ (K * (B.rho (emb idx) / 2)) ^ 2 := Nat.pow_le_pow_left hW_le 2
            _ = K * ((K * (B.rho (emb idx) / 2)) * (B.rho (emb idx) / 2)) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hK_pos
      exact (B.expensive_small_interaction hn hℓ hG hb hlt hexp).trans
        (Nat.div_le_div_left hW_le hW)
    · rw [B.interRankTotal_of_not_lt hlt]
      exact Nat.zero_le _
  have hsel := B.selected_stage_bound hG hb emb emb.strictMono
  have hsel_rhs :
      (∑ idx : Fin s, (idx.val * ℓ + ∑ u : Fin s, B.interRankTotal (emb u) (emb idx))) ≤
        S.L ^ 2 * ℓ + S.L ^ 2 * (4 * n / W) := by
    calc
      (∑ idx : Fin s, (idx.val * ℓ + ∑ u : Fin s, B.interRankTotal (emb u) (emb idx)))
          ≤ ∑ _idx : Fin s, (S.L * ℓ + ∑ _u : Fin s, (4 * n / W)) := by
            refine Finset.sum_le_sum fun idx _ => Nat.add_le_add ?_ ?_
            · exact Nat.mul_le_mul_right ℓ ((Nat.le_of_lt idx.isLt).trans hs_le)
            · exact Finset.sum_le_sum (fun u _ => hinter_le u idx)
      _ = s * (S.L * ℓ + s * (4 * n / W)) := by simp
      _ ≤ S.L * (S.L * ℓ + S.L * (4 * n / W)) := by
            gcongr
      _ = S.L ^ 2 * ℓ + S.L ^ 2 * (4 * n / W) := by ring
  have hexp_sum : (∑ j ∈ E_set, K * (B.rho j / 2)) ≤
      n + creditLoss p * S.L + K * S.L ^ 2 * ℓ + K * S.L ^ 2 * (4 * n / W) := by
    rw [he_sum]
    calc
      (∑ idx : Fin s, K * (B.rho (emb idx) / 2))
          ≤ n + creditLoss p * s +
              K * (∑ idx : Fin s, (idx.val * ℓ + ∑ u : Fin s, B.interRankTotal (emb u) (emb idx))) := hsel
      _ ≤ n + creditLoss p * S.L + K * (S.L ^ 2 * ℓ + S.L ^ 2 * (4 * n / W)) := by
            refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs_le) n)
              (Nat.mul_le_mul_left K hsel_rhs)
      _ = n + creditLoss p * S.L + K * S.L ^ 2 * ℓ + K * S.L ^ 2 * (4 * n / W) := by ring
  rw [hsplit]
  linarith

/-- Proposition 6.2 (`p = 2` quantitative upper bound): every finite `2`-group `P` with
`HasNoncommutingBound P n` (`1 ≤ n`) is covered by `k ≥ 1` abelian subgroups with
`Real.logb 2 k ≤ n / 2 + C₂ * √n * (logb 2 (n + 2)) ^ 3`. -/
theorem pGroup_two_cover_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (P : Type) [Group P] [Fintype P] (n : ℕ),
        1 ≤ n → IsPGroup 2 P → HasNoncommutingBound P n →
        ∃ k : ℕ, 1 ≤ k ∧ CanBeCoveredByAbelianSubgroups P k ∧
          Real.logb 2 (k : ℝ) ≤
            (n : ℝ) / 2 + C₂ * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨5000000, by norm_num, fun P _ _ n hn hP hG => ?_⟩
  obtain ⟨S⟩ := nonempty_centralFactorSeries hP
  let ℓ := Nat.log 2 (4 * n ^ 2)
  have hb : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ 2 ^ ℓ :=
    pGroup_index_le_pow_log hP (centralizer_index_le_four_sq hn hG)
  have hL_le : S.L ≤ ℓ ^ 2 := by
    have hcard := pGroup_commutator_card_le hP hb
    rw [← S.pow_eq_card] at hcard
    have hexp : S.L ≤ ℓ * (ℓ + 1) / 2 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
    have hsq : ℓ * (ℓ + 1) / 2 ≤ ℓ ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
    exact hexp.trans hsq
  by_cases hL0 : S.L = 0
  · -- Abelian case: commutator P = ⊥, covered by 1 subgroup
    have hcomm_bot : commutator P = ⊥ := by
      rw [← S.last_eq, hL0, S.bot_eq]
    refine ⟨1, le_rfl, ⟨1, fun _ => ⊤, le_rfl, ?_, fun g => ⟨0, Subgroup.mem_top g⟩⟩, ?_⟩
    · intro _ x _ y _
      have h1 : ⁅x, y⁆ ∈ (⊥ : Subgroup P) :=
        hcomm_bot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
    · rw [Nat.cast_one, Real.logb_one]
      have hge1 := logb_two_ge_one n hn
      positivity
  · have hL_pos : 1 ≤ S.L := by omega
    have hℓ_pos : 1 ≤ ℓ := by
      by_contra h0; have : ℓ = 0 := by omega
      rw [this] at hL_le; omega
    obtain ⟨B, hcov_top⟩ := exists_worst_branch S S.L le_rfl ⊤ (fun x _ y _ => by
      rw [S.last_eq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
    let k := ∏ j : Fin S.L, (2 ^ (B.rho j / 2) + 1)
    have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Finset.prod_pos (fun _ _ => Nat.succ_pos _))
    have hcov_P : CanBeCoveredByAbelianSubgroups P k := cover_top_iff k hcov_top
    have hk_pow : k ≤ 2 ^ (S.L + ∑ j : Fin S.L, (B.rho j / 2)) := by
      calc
        k ≤ ∏ j : Fin S.L, (2 * 2 ^ (B.rho j / 2)) :=
          Finset.prod_le_prod (fun j _ => by
            have : 1 ≤ 2 ^ (B.rho j / 2) := Nat.one_le_two_pow
            omega)
        _ = (∏ _j : Fin S.L, 2) * (∏ j : Fin S.L, 2 ^ (B.rho j / 2)) := Finset.prod_mul_distrib
        _ = 2 ^ S.L * 2 ^ (∑ j : Fin S.L, (B.rho j / 2)) := by
          rw [Finset.prod_pow_eq_pow_sum]; simp
        _ = 2 ^ (S.L + ∑ j : Fin S.L, (B.rho j / 2)) := (pow_add 2 _ _).symm
    let W := 15 * (Nat.sqrt n + 1) * (Nat.sqrt (S.L + ℓ) + 1)
    have hW_pos : 1 ≤ W := Nat.succ_le_of_lt (by dsimp [W]; positivity)
    have hW_sq : 100 * n * twoKappa 2 * ℓ ≤ W ^ 2 := by
      have hn_sq : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
      have hℓ_sq : S.L + ℓ < (Nat.sqrt (S.L + ℓ) + 1) ^ 2 := Nat.lt_succ_sqrt' (S.L + ℓ)
      have hK2 : twoKappa 2 = 2 := rfl
      rw [hK2]
      dsimp [W]
      nlinarith
    have hmaster := master_branch_rank_sum_le B hn hℓ_pos hW_pos hG hb hW_sq
    have hK2 : twoKappa 2 = 2 := rfl
    have hc2 : creditLoss 2 = 0 := rfl
    rw [hK2, hc2, zero_mul, add_zero] at hmaster
    have hsum_two : 2 * (∑ j : Fin S.L, (B.rho j / 2)) = ∑ j : Fin S.L, 2 * (B.rho j / 2) :=
      Finset.mul_sum Finset.univ _ _
    -- Bound ℓ and S.L in terms of L₂ := Real.logb 2 (n + 2)
    set L₂ : ℝ := Real.logb 2 ((n : ℝ) + 2)
    have hL₂_ge : 1 ≤ L₂ := logb_two_ge_one n hn
    have hℓ_bound : (ℓ : ℝ) ≤ 4 * L₂ := by
      have h1 : 2 ^ ℓ ≤ 4 * n ^ 2 := Nat.pow_log_le_self 2 (by positivity)
      have h2 : ((2 : ℝ) ^ ℓ) ≤ ((n : ℝ) + 2) ^ (4 : ℕ) := by
        have hr : ((2 : ℝ) ^ ℓ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast h1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        nlinarith
      calc
        (ℓ : ℝ) = Real.logb 2 ((2 : ℝ) ^ ℓ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (((n : ℝ) + 2) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
        _ = 4 * L₂ := by rw [Real.logb_pow]; ring
    have hSL_bound : (S.L : ℝ) ≤ 16 * L₂ ^ 2 := by
      have hr : (S.L : ℝ) ≤ (ℓ : ℝ) ^ 2 := by exact_mod_cast hL_le
      nlinarith
    have hsqrt_n : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity), sq]
        exact_mod_cast Nat.sqrt_le n
      have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        linarith
      push_cast; linarith
    have hsqrt_L : ((Nat.sqrt (S.L + ℓ) + 1 : ℕ) : ℝ) ≤ 6 * L₂ := by
      have h1 : ((Nat.sqrt (S.L + ℓ) : ℕ) : ℝ) ^ 2 ≤ (S.L : ℝ) + (ℓ : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le (S.L + ℓ)
      have h2 : (S.L : ℝ) + (ℓ : ℝ) ≤ (5 * L₂) ^ 2 := by nlinarith
      have h3 : ((Nat.sqrt (S.L + ℓ) : ℕ) : ℝ) ≤ 5 * L₂ := by
        nlinarith [show 0 ≤ ((Nat.sqrt (S.L + ℓ) : ℕ) : ℝ) by positivity]
      push_cast; linarith
    have hW_real : (W : ℝ) ≤ 180 * Real.sqrt (n : ℝ) * L₂ := by
      have hW_def : (W : ℝ) = 15 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.sqrt (S.L + ℓ) + 1 : ℕ) : ℝ) := by
        dsimp [W]; push_cast; ring
      rw [hW_def]
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    -- Bound 2 * S.L ^ 2 * (4 * n / W) in ℝ
    have hexp_loss : ((2 * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) ≤ 1024 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
      have hdiv_nat : (4 * n / W) * W ≤ 4 * n := Nat.div_mul_le_self (4 * n) W
      -- Also W ≥ (Nat.sqrt n + 1) * (Nat.sqrt (S.L + ℓ) + 1), and (Nat.sqrt n + 1) > √n,
      -- (Nat.sqrt (S.L + ℓ) + 1) > √S.L!
      have hW_lower : Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ) ≤ (W : ℝ) := by
        have ha : Real.sqrt (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          exact_mod_cast le_of_lt (Nat.lt_succ_sqrt' n)
        have hb' : Real.sqrt (S.L : ℝ) ≤ ((Nat.sqrt (S.L + ℓ) + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have : S.L ≤ (Nat.sqrt (S.L + ℓ) + 1) ^ 2 :=
            (Nat.le_add_right S.L ℓ).trans (le_of_lt (Nat.lt_succ_sqrt' (S.L + ℓ)))
          exact_mod_cast this
        have hW_ge : ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.sqrt (S.L + ℓ) + 1 : ℕ) : ℝ) ≤ (W : ℝ) := by
          have : (Nat.sqrt n + 1) * (Nat.sqrt (S.L + ℓ) + 1) ≤ W := by
            dsimp [W]; nlinarith
          exact_mod_cast this
        exact (mul_le_mul ha hb' (by positivity) (by positivity)).trans hW_ge
      have hSL_32 : (S.L : ℝ) * Real.sqrt (S.L : ℝ) ≤ 64 * L₂ ^ 3 := by
        have hsq_SL : Real.sqrt (S.L : ℝ) ≤ 4 * L₂ := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          nlinarith
        nlinarith [Real.sqrt_nonneg (S.L : ℝ)]
      have hdiv_real : ((4 * n / W : ℕ) : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ)) ≤ 4 * (n : ℝ) := by
        calc
          ((4 * n / W : ℕ) : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ))
              ≤ ((4 * n / W : ℕ) : ℝ) * (W : ℝ) := by gcongr
          _ ≤ 4 * (n : ℝ) := by exact_mod_cast hdiv_nat
      have hpos_sq : 0 < Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have : (0 : ℝ) < (S.L : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      -- Multiply target by √n * √S.L!
      apply le_of_mul_le_mul_right _ hpos_sq
      calc
        ((2 * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ))
            = 2 * (S.L : ℝ) ^ 2 * (((4 * n / W : ℕ) : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ))) := by
              push_cast; ring
        _ ≤ 2 * (S.L : ℝ) ^ 2 * (4 * (n : ℝ)) := by gcongr
        _ = 8 * ((S.L : ℝ) * Real.sqrt (S.L : ℝ)) * (Real.sqrt (S.L : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
              symm
              calc
                8 * ((S.L : ℝ) * Real.sqrt (S.L : ℝ)) *
                    (Real.sqrt (S.L : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)))
                    = 8 * (S.L : ℝ) * (Real.sqrt (S.L : ℝ) * Real.sqrt (S.L : ℝ)) *
                        (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
                _ = 8 * (S.L : ℝ) * (S.L : ℝ) * (n : ℝ) := by
                    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
                _ = 2 * (S.L : ℝ) ^ 2 * (4 * (n : ℝ)) := by ring
        _ ≤ 8 * (64 * L₂ ^ 3) * (Real.sqrt (S.L : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
              gcongr
        _ = (1024 * Real.sqrt (n : ℝ) * L₂ ^ 3) * (Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ)) / 2 := by ring
        _ ≤ (1024 * Real.sqrt (n : ℝ) * L₂ ^ 3) * (Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ)) := by
              have : 0 ≤ (1024 * Real.sqrt (n : ℝ) * L₂ ^ 3) * (Real.sqrt (n : ℝ) * Real.sqrt (S.L : ℝ)) := by
                positivity
              linarith
    have hsq_L₂ : L₂ ^ 2 ≤ 128 * Real.sqrt (n : ℝ) := logb_sq_le_sqrt n hn
    have hL₂_5 : L₂ ^ 5 ≤ 128 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
      calc
        L₂ ^ 5 = L₂ ^ 2 * L₂ ^ 3 := by ring
        _ ≤ (128 * Real.sqrt (n : ℝ)) * L₂ ^ 3 := by gcongr
        _ = 128 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by ring
    have hSL_err : (S.L : ℝ) ≤ 2048 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
      have hL2_5 : L₂ ^ 2 ≤ L₂ ^ 5 := pow_le_pow_right₀ hL₂_ge (by omega)
      calc
        (S.L : ℝ) ≤ 16 * L₂ ^ 2 := hSL_bound
        _ ≤ 16 * L₂ ^ 5 := by gcongr
        _ ≤ 16 * (128 * Real.sqrt (n : ℝ) * L₂ ^ 3) := by gcongr
        _ = 2048 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by ring
    have hcheap_err : (S.L : ℝ) * (W : ℝ) ≤ 2880 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
      calc
        (S.L : ℝ) * (W : ℝ) ≤ (16 * L₂ ^ 2) * (180 * Real.sqrt (n : ℝ) * L₂) :=
          mul_le_mul hSL_bound hW_real (by positivity) (by positivity)
        _ = 2880 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by ring
    have hanchor_err : 2 * (S.L : ℝ) ^ 2 * (ℓ : ℝ) ≤ 262144 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
      calc
        2 * (S.L : ℝ) ^ 2 * (ℓ : ℝ) ≤ 2 * (16 * L₂ ^ 2) ^ 2 * (4 * L₂) := by gcongr
        _ = 2048 * L₂ ^ 5 := by ring
        _ ≤ 2048 * (128 * Real.sqrt (n : ℝ) * L₂ ^ 3) := by gcongr
        _ = 262144 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by ring
    have hmaster_real : 2 * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) ≤
        (n : ℝ) + (S.L : ℝ) * (W : ℝ) + 2 * (S.L : ℝ) ^ 2 * (ℓ : ℝ) +
          ((2 * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) := by
      have hm : 2 * (∑ j : Fin S.L, (B.rho j / 2)) ≤
          n + S.L * W + 2 * S.L ^ 2 * ℓ + 2 * S.L ^ 2 * (4 * n / W) := by
        rw [hsum_two]; exact hmaster
      have hmr : ((2 * (∑ j : Fin S.L, (B.rho j / 2)) : ℕ) : ℝ) ≤
          ((n + S.L * W + 2 * S.L ^ 2 * ℓ + 2 * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) := by
        exact_mod_cast hm
      rw [Nat.cast_mul, Nat.cast_ofNat] at hmr
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at hmr
      rw [Nat.cast_mul S.L W, Nat.cast_mul (2 * S.L ^ 2) ℓ, Nat.cast_mul 2 (S.L ^ 2),
        Nat.cast_ofNat, Nat.cast_pow] at hmr
      exact hmr
    have hlog_k : Real.logb 2 (k : ℝ) ≤
        (S.L : ℝ) + ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) := by
      calc
        Real.logb 2 (k : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (S.L + ∑ j : Fin S.L, (B.rho j / 2))) := by
          refine Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hk_pos) ?_
          exact_mod_cast hk_pow
        _ = (S.L : ℝ) + ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add]
    refine ⟨k, hk_pos, hcov_P, ?_⟩
    have hZ_nn : 0 ≤ Real.sqrt (n : ℝ) * L₂ ^ 3 := by positivity
    linarith [hlog_k, hmaster_real, hSL_err, hcheap_err, hanchor_err, hexp_loss, hZ_nn]

/-- Theorem 6.1 (Uniform odd-prime upper bound with strict linear slack `29 / 60 < 1 / 2`):
there is an absolute constant `C_odd > 0` (independent of both `p` and `n`) such that for every
odd prime `p ≥ 3` and every finite `p`-group `P` with `HasNoncommutingBound P n` (`1 ≤ n`),
`P` is covered by `k ≥ 1` abelian subgroups with `Real.logb 2 k ≤ (29 / 60) * n + C_odd`. -/
theorem pGroup_odd_cover_bound :
    ∃ C_odd : ℝ, 0 < C_odd ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
        ∀ (P : Type) [Group P] [Fintype P] (n : ℕ),
          1 ≤ n → IsPGroup p P → HasNoncommutingBound P n →
          ∃ k : ℕ, 1 ≤ k ∧ CanBeCoveredByAbelianSubgroups P k ∧
            Real.logb 2 (k : ℝ) ≤ ((29 : ℝ) / 60) * (n : ℝ) + C_odd := by
  obtain ⟨C₇, hC₇_pos, hC₇⟩ := sqrt_mul_logb_pow7_le_linear (10 ^ 9 : ℝ) (by norm_num)
  refine ⟨C₇ + 1000, by positivity, fun p hp hp3 P _ _ n hn hP hG => ?_⟩
  obtain ⟨S⟩ := nonempty_centralFactorSeries hP
  let ℓ := Nat.log p (4 * n ^ 2)
  have hb : ∀ g : P, (Subgroup.centralizer ({g} : Set P)).index ≤ p ^ ℓ :=
    pGroup_index_le_pow_log hP (centralizer_index_le_four_sq hn hG)
  have hL_le : S.L ≤ ℓ ^ 2 := by
    have hcard := pGroup_commutator_card_le hP hb
    rw [← S.pow_eq_card] at hcard
    have hexp : S.L ≤ ℓ * (ℓ + 1) / 2 :=
      (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard
    have hsq : ℓ * (ℓ + 1) / 2 ≤ ℓ ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
    exact hexp.trans hsq
  by_cases hL0 : S.L = 0
  · have hcomm_bot : commutator P = ⊥ := by rw [← S.last_eq, hL0, S.bot_eq]
    refine ⟨1, le_rfl, ⟨1, fun _ => ⊤, le_rfl, ?_, fun g => ⟨0, Subgroup.mem_top g⟩⟩, ?_⟩
    · intro _ x _ y _
      have h1 : ⁅x, y⁆ ∈ (⊥ : Subgroup P) :=
        hcomm_bot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
    · rw [Nat.cast_one, Real.logb_one]; positivity
  · have hL_pos : 1 ≤ S.L := by omega
    have hℓ_pos : 1 ≤ ℓ := by
      by_contra h0; have : ℓ = 0 := by omega
      rw [this] at hL_le; omega
    obtain ⟨B, hcov_top⟩ := exists_worst_branch S S.L le_rfl ⊤ (fun x _ y _ => by
      rw [S.last_eq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
    let k := ∏ j : Fin S.L, (p ^ (B.rho j / 2) + 1)
    have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Finset.prod_pos (fun _ _ => Nat.succ_pos _))
    have hcov_P : CanBeCoveredByAbelianSubgroups P k := cover_top_iff k hcov_top
    have hk_pow : k ≤ 2 ^ S.L * p ^ (∑ j : Fin S.L, (B.rho j / 2)) := by
      calc
        k ≤ ∏ j : Fin S.L, (2 * p ^ (B.rho j / 2)) :=
          Finset.prod_le_prod (fun j _ => by
            have : 1 ≤ p ^ (B.rho j / 2) := Nat.one_le_pow _ p hp.out.pos
            omega)
        _ = (∏ _j : Fin S.L, 2) * (∏ j : Fin S.L, p ^ (B.rho j / 2)) := Finset.prod_mul_distrib
        _ = 2 ^ S.L * p ^ (∑ j : Fin S.L, (B.rho j / 2)) := by
          rw [Finset.prod_pow_eq_pow_sum]; simp
    have hlog_k : Real.logb 2 (k : ℝ) ≤
        (S.L : ℝ) + Real.logb 2 (p : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) := by
      calc
        Real.logb 2 (k : ℝ) ≤
            Real.logb 2 (((2 : ℝ) ^ S.L) * ((p : ℝ) ^ (∑ j : Fin S.L, (B.rho j / 2)))) := by
          refine Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hk_pos) ?_
          exact_mod_cast hk_pow
        _ = Real.logb 2 ((2 : ℝ) ^ S.L) +
            Real.logb 2 ((p : ℝ) ^ (∑ j : Fin S.L, (B.rho j / 2))) :=
          Real.logb_mul (by positivity) (by positivity)
        _ = (S.L : ℝ) + Real.logb 2 (p : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          ring
    set L₂ : ℝ := Real.logb 2 ((n : ℝ) + 2)
    have hL₂_ge : 1 ≤ L₂ := logb_two_ge_one n hn
    have hlog_p_ge : 1 ≤ Real.logb 2 (p : ℝ) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (p : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ p by omega))
    have hℓ_logp : (ℓ : ℝ) * Real.logb 2 (p : ℝ) ≤ 4 * L₂ := by
      have h1 : p ^ ℓ ≤ 4 * n ^ 2 := Nat.pow_log_le_self p (by positivity)
      have h2 : ((p : ℝ) ^ ℓ) ≤ ((n : ℝ) + 2) ^ (4 : ℕ) := by
        have hr : ((p : ℝ) ^ ℓ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast h1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        nlinarith
      calc
        (ℓ : ℝ) * Real.logb 2 (p : ℝ) = Real.logb 2 ((p : ℝ) ^ ℓ) := (Real.logb_pow _ _ _).symm
        _ ≤ Real.logb 2 (((n : ℝ) + 2) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
        _ = 4 * L₂ := by rw [Real.logb_pow]; ring
    have hℓ_bound : (ℓ : ℝ) ≤ 4 * L₂ := by nlinarith
    have hSL_logp : (S.L : ℝ) * Real.logb 2 (p : ℝ) ≤ 16 * L₂ ^ 2 := by
      have hr : (S.L : ℝ) ≤ (ℓ : ℝ) ^ 2 := by exact_mod_cast hL_le
      calc
        (S.L : ℝ) * Real.logb 2 (p : ℝ) ≤ (ℓ : ℝ) ^ 2 * Real.logb 2 (p : ℝ) := by gcongr
        _ = (ℓ : ℝ) * ((ℓ : ℝ) * Real.logb 2 (p : ℝ)) := by ring
        _ ≤ (4 * L₂) * (4 * L₂) := mul_le_mul hℓ_bound hℓ_logp (by positivity) (by positivity)
        _ = 16 * L₂ ^ 2 := by ring
    have hSL_bound : (S.L : ℝ) ≤ 16 * L₂ ^ 2 :=
      le_of_mul_le_mul_right (by simpa using hSL_logp.trans (by
        calc 16 * L₂ ^ 2 = (16 * L₂ ^ 2) * 1 := (mul_one _).symm
          _ ≤ (16 * L₂ ^ 2) * Real.logb 2 (p : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_p_ge (by positivity)))
        (lt_of_lt_of_le zero_lt_one hlog_p_ge)
    have hC₇_n : (10 ^ 9 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7 ≤ ((1 : ℝ) / 120) * (n : ℝ) + C₇ :=
      hC₇ n hn
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hSL_tiny : (S.L : ℝ) ≤ (10 ^ 9 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := one_le_sqrt_nat hn
      have h2 : L₂ ^ 2 ≤ L₂ ^ 7 := pow_le_pow_right₀ hL₂_ge (by omega)
      calc
        (S.L : ℝ) ≤ 16 * 1 * L₂ ^ 2 := by linarith [hSL_bound]
        _ ≤ (10 ^ 9 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7 := by gcongr; norm_num
    -- Split on large prime p ≥ 64 * L₂ ^ 2 vs moderate prime p < 64 * L₂ ^ 2
    by_cases hp_large : 64 * L₂ ^ 2 ≤ (p : ℝ)
    · have hp5 : 5 ≤ p := by
        have h1 : (1 : ℝ) ≤ L₂ ^ 2 := one_le_pow₀ hL₂_ge
        have : (64 : ℝ) ≤ (p : ℝ) := by linarith [hp_large, h1]
        have hp_nat : 64 ≤ p := by exact_mod_cast this
        omega
      have hK_p : twoKappa p = p := by simp [twoKappa, show p ≠ 2 by omega, show p ≠ 3 by omega]
      have hc_p : creditLoss p = 0 := by simp [creditLoss, show p ≠ 3 by omega]
      have hsingle : ∀ j : Fin S.L, p * (B.rho j / 2) ≤ n := by
        intro j
        have hcr := B.single_stage_credit_le hG j
        rw [hK_p, hc_p, add_zero] at hcr
        omega
      have hsum_p : p * (∑ j : Fin S.L, (B.rho j / 2)) ≤ S.L * n := by
        rw [Finset.mul_sum]
        calc
          (∑ j : Fin S.L, p * (B.rho j / 2)) ≤ ∑ _j : Fin S.L, n :=
            Finset.sum_le_sum (fun j _ => hsingle j)
          _ = S.L * n := by simp
      have hsum_real : ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) * (p : ℝ) ≤ (S.L : ℝ) * (n : ℝ) := by
        have hr : ((p * (∑ j : Fin S.L, (B.rho j / 2)) : ℕ) : ℝ) ≤ ((S.L * n : ℕ) : ℝ) := by
          exact_mod_cast hsum_p
        rw [Nat.cast_mul, Nat.cast_mul, mul_comm (p : ℝ)] at hr
        exact hr
      have hmain_term : Real.logb 2 (p : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) ≤
          ((1 : ℝ) / 4) * (n : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        apply le_of_mul_le_mul_right _ hp_pos
        calc
          (Real.logb 2 (p : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ)) * (p : ℝ)
              = Real.logb 2 (p : ℝ) * (((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) * (p : ℝ)) := by ring
          _ ≤ Real.logb 2 (p : ℝ) * ((S.L : ℝ) * (n : ℝ)) := by gcongr
          _ = ((S.L : ℝ) * Real.logb 2 (p : ℝ)) * (n : ℝ) := by ring
          _ ≤ (16 * L₂ ^ 2) * (n : ℝ) := by gcongr
          _ = ((1 : ℝ) / 4) * (n : ℝ) * (64 * L₂ ^ 2) := by ring
          _ ≤ (((1 : ℝ) / 4) * (n : ℝ)) * (p : ℝ) := by gcongr
      refine ⟨k, hk_pos, hcov_P, ?_⟩
      linarith [hlog_k, hSL_tiny, hC₇_n, hmain_term, hn_nn, hC₇_pos]
    · push Not at hp_large
      let K := twoKappa p
      have hK_pos : 1 ≤ K := by dsimp [K, twoKappa]; split_ifs <;> omega
      have hK_bound : (K : ℝ) ≤ 65 * L₂ ^ 2 := by
        have hK_le : K ≤ p + 1 := by dsimp [K, twoKappa]; split_ifs <;> omega
        have hr : (K : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hK_le
        have h1 : (1 : ℝ) ≤ L₂ ^ 2 := one_le_pow₀ hL₂_ge
        linarith [hr, hp_large, h1]
      let W := 15 * (Nat.sqrt n + 1) * K * (S.L + ℓ)
      have hW_pos : 1 ≤ W := by
        dsimp [W]
        exact Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) hK_pos)
          (by omega)
      have hW_sq : 100 * n * K * ℓ ≤ W ^ 2 := by
        have hn_sq : n ≤ (Nat.sqrt n + 1) ^ 2 := le_of_lt (Nat.lt_succ_sqrt' n)
        have hK_sq : K ≤ K ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right K hK_pos
        have hℓ_sq : ℓ ≤ (S.L + ℓ) ^ 2 := by
          calc
            ℓ ≤ S.L + ℓ := Nat.le_add_left ℓ S.L
            _ ≤ (S.L + ℓ) * (S.L + ℓ) := Nat.le_mul_of_pos_right _ (by omega)
            _ = (S.L + ℓ) ^ 2 := (sq _).symm
        calc
          100 * n * K * ℓ = 100 * n * (K * ℓ) := by ring
          _ ≤ 225 * (Nat.sqrt n + 1) ^ 2 * (K ^ 2 * (S.L + ℓ) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn_sq) (Nat.mul_le_mul hK_sq hℓ_sq)
          _ = W ^ 2 := by dsimp [W]; ring
      have hmaster := master_branch_rank_sum_le B hn hℓ_pos hW_pos hG hb hW_sq
      have hsum_K : K * (∑ j : Fin S.L, (B.rho j / 2)) = ∑ j : Fin S.L, K * (B.rho j / 2) :=
        Finset.mul_sum Finset.univ _ _
      rw [← hsum_K] at hmaster
      -- Bound W and all error terms by ≤ (10^7) * √n * L₂ ^ 7
      have hsqrt_n : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]
          exact_mod_cast Nat.sqrt_le n
        have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := one_le_sqrt_nat hn
        push_cast; linarith
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := one_le_sqrt_nat hn
      have hW_real : (W : ℝ) ≤ 39000 * Real.sqrt (n : ℝ) * L₂ ^ 4 := by
        have hW_eq : (W : ℝ) = 15 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * (K : ℝ) * ((S.L : ℝ) + (ℓ : ℝ)) := by
          dsimp [W]; push_cast; ring
        have hL1_2 : L₂ ≤ L₂ ^ 2 := by
          calc
            L₂ = L₂ ^ 1 := (pow_one L₂).symm
            _ ≤ L₂ ^ 2 := pow_le_pow_right₀ hL₂_ge (by omega)
        have hSL_l : (S.L : ℝ) + (ℓ : ℝ) ≤ 20 * L₂ ^ 2 := by
          linarith [hSL_bound, hℓ_bound, hL1_2]
        rw [hW_eq]
        calc
          15 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * (K : ℝ) * ((S.L : ℝ) + (ℓ : ℝ))
              ≤ 15 * (2 * Real.sqrt (n : ℝ)) * (65 * L₂ ^ 2) * (20 * L₂ ^ 2) := by
                gcongr
          _ = 39000 * Real.sqrt (n : ℝ) * L₂ ^ 4 := by ring
      have hcheap_err : (S.L : ℝ) * (W : ℝ) ≤ 624000 * Real.sqrt (n : ℝ) * L₂ ^ 6 := by
        calc
          (S.L : ℝ) * (W : ℝ) ≤ (16 * L₂ ^ 2) * (39000 * Real.sqrt (n : ℝ) * L₂ ^ 4) :=
            mul_le_mul hSL_bound hW_real (by positivity) (by positivity)
        _ = 624000 * Real.sqrt (n : ℝ) * L₂ ^ 6 := by ring
      have hcred_err : ((creditLoss p * S.L : ℕ) : ℝ) ≤ 32 * L₂ ^ 2 := by
        have hc_le : creditLoss p ≤ 2 := by dsimp [creditLoss]; split_ifs <;> omega
        have hr : (creditLoss p : ℝ) ≤ 2 := by exact_mod_cast hc_le
        rw [Nat.cast_mul]
        calc
          (creditLoss p : ℝ) * (S.L : ℝ) ≤ 2 * (16 * L₂ ^ 2) :=
            mul_le_mul hr hSL_bound (by positivity) (by norm_num)
          _ = 32 * L₂ ^ 2 := by ring
      have hanc_err : (K : ℝ) * (S.L : ℝ) ^ 2 * (ℓ : ℝ) ≤ 66560 * L₂ ^ 7 := by
        calc
          (K : ℝ) * (S.L : ℝ) ^ 2 * (ℓ : ℝ) ≤ (65 * L₂ ^ 2) * (16 * L₂ ^ 2) ^ 2 * (4 * L₂) := by
            gcongr
          _ = 66560 * L₂ ^ 7 := by ring
      have hexp_err : ((K * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) ≤ 64 * Real.sqrt (n : ℝ) * L₂ ^ 2 := by
        have hdiv_nat : (4 * n / W) * W ≤ 4 * n := Nat.div_mul_le_self (4 * n) W
        have hW_low : Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ) ≤ (W : ℝ) := by
          have ha : Real.sqrt (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
            rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
            exact_mod_cast le_of_lt (Nat.lt_succ_sqrt' n)
          have hW_ge_nat : (Nat.sqrt n + 1) * K * S.L ≤ W := by
            dsimp [W]
            calc
              (Nat.sqrt n + 1) * K * S.L = 1 * (Nat.sqrt n + 1) * K * S.L := by ring
              _ ≤ 15 * (Nat.sqrt n + 1) * K * (S.L + ℓ) :=
                Nat.mul_le_mul
                  (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (by norm_num)))
                  (Nat.le_add_right S.L ℓ)
          have hW_ge : ((Nat.sqrt n + 1 : ℕ) : ℝ) * (K : ℝ) * (S.L : ℝ) ≤ (W : ℝ) := by
            exact_mod_cast hW_ge_nat
          calc
            Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ)
                ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) * (K : ℝ) * (S.L : ℝ) := by gcongr
            _ ≤ (W : ℝ) := hW_ge
        have hpos_low : 0 < Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ) := by
          have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (0 : ℝ) < (S.L : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        apply le_of_mul_le_mul_right _ hpos_low
        have hdiv_r : ((4 * n / W : ℕ) : ℝ) * (Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ)) ≤ 4 * (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hW_low (by positivity)).trans (by exact_mod_cast hdiv_nat)
        calc
          ((K * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) * (Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ))
              = (K : ℝ) * (S.L : ℝ) ^ 2 *
                  (((4 * n / W : ℕ) : ℝ) * (Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ))) := by
                push_cast; ring
          _ ≤ (K : ℝ) * (S.L : ℝ) ^ 2 * (4 * (n : ℝ)) := by gcongr
          _ = (4 * (S.L : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ)) := by
                symm
                calc
                  (4 * (S.L : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ))
                      = (K : ℝ) * (S.L : ℝ) ^ 2 * (4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by ring
                  _ = (K : ℝ) * (S.L : ℝ) ^ 2 * (4 * (n : ℝ)) := by
                      rw [Real.mul_self_sqrt (by positivity)]
          _ ≤ (64 * Real.sqrt (n : ℝ) * L₂ ^ 2) * (Real.sqrt (n : ℝ) * (K : ℝ) * (S.L : ℝ)) := by
                have h4SL : 4 * (S.L : ℝ) * Real.sqrt (n : ℝ) ≤ 64 * Real.sqrt (n : ℝ) * L₂ ^ 2 := by
                  calc
                    4 * (S.L : ℝ) * Real.sqrt (n : ℝ) ≤ 4 * (16 * L₂ ^ 2) * Real.sqrt (n : ℝ) := by gcongr
                    _ = 64 * Real.sqrt (n : ℝ) * L₂ ^ 2 := by ring
                gcongr
      -- Combine total error E_tot ≤ (10 ^ 7) * √n * L₂ ^ 7
      have hpow6_7 : L₂ ^ 6 ≤ L₂ ^ 7 := pow_le_pow_right₀ hL₂_ge (by omega)
      have hpow2_7 : L₂ ^ 2 ≤ L₂ ^ 7 := pow_le_pow_right₀ hL₂_ge (by omega)
      have hmaster_r : (K : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) ≤
          (n : ℝ) + (10 ^ 7 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
        have hmr : (K : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) ≤
            (n : ℝ) + (S.L : ℝ) * (W : ℝ) + ((creditLoss p * S.L : ℕ) : ℝ) +
              (K : ℝ) * (S.L : ℝ) ^ 2 * (ℓ : ℝ) + ((K * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) := by
          have h1 : ((K * (∑ j : Fin S.L, (B.rho j / 2)) : ℕ) : ℝ) ≤
              ((n + S.L * W + creditLoss p * S.L + K * S.L ^ 2 * ℓ + K * S.L ^ 2 * (4 * n / W) : ℕ) : ℝ) := by
            exact_mod_cast hmaster
          rw [Nat.cast_mul] at h1
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h1
          rw [Nat.cast_mul S.L W, Nat.cast_mul (K * S.L ^ 2) ℓ, Nat.cast_mul K (S.L ^ 2), Nat.cast_pow] at h1
          exact h1
        have h_c1 : 624000 * Real.sqrt (n : ℝ) * L₂ ^ 6 ≤ 624000 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
          gcongr
        have h_c2 : 32 * L₂ ^ 2 ≤ 32 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
          calc
            32 * L₂ ^ 2 = 32 * 1 * L₂ ^ 2 := by ring
            _ ≤ 32 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by gcongr
        have h_c3 : 66560 * L₂ ^ 7 ≤ 66560 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
          calc
            66560 * L₂ ^ 7 = 66560 * 1 * L₂ ^ 7 := by ring
            _ ≤ 66560 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by gcongr
        have h_c4 : 64 * Real.sqrt (n : ℝ) * L₂ ^ 2 ≤ 64 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
          gcongr
        have hZ_nn : 0 ≤ Real.sqrt (n : ℝ) * L₂ ^ 7 := by positivity
        linarith [hmr, hcheap_err, hcred_err, hanc_err, hexp_err, h_c1, h_c2, h_c3, h_c4, hZ_nn]
      have halpha := odd_prime_alpha_le hp3
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmain_term : Real.logb 2 (p : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) ≤
          ((7 : ℝ) / 15) * ((n : ℝ) + (10 ^ 7 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7) := by
        have hdiv : Real.logb 2 (p : ℝ) ≤ ((7 : ℝ) / 15) * (K : ℝ) :=
          (div_le_iff₀ hK_pos_r).mp halpha
        calc
          Real.logb 2 (p : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ)
              ≤ (((7 : ℝ) / 15) * (K : ℝ)) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ) := by gcongr
          _ = ((7 : ℝ) / 15) * ((K : ℝ) * ((∑ j : Fin S.L, (B.rho j / 2) : ℕ) : ℝ)) := by ring
          _ ≤ ((7 : ℝ) / 15) * ((n : ℝ) + (10 ^ 7 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7) := by gcongr
      refine ⟨k, hk_pos, hcov_P, ?_⟩
      have herr_tot : (S.L : ℝ) + ((7 : ℝ) / 15) * ((10 ^ 7 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7) ≤
          (10 ^ 9 : ℝ) * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
        have hZ_nn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) * L₂ ^ 7 := by positivity
        have hSL16 : (S.L : ℝ) ≤ 16 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
          calc
            (S.L : ℝ) ≤ 16 * 1 * L₂ ^ 2 := by linarith [hSL_bound]
            _ ≤ 16 * Real.sqrt (n : ℝ) * L₂ ^ 7 := by gcongr
        linarith [hSL16, hZ_nn]
      linarith [hlog_k, hmain_term, herr_tot, hC₇_n, hn_nn, hC₇_pos]

/-! ### 3. Nilpotent Groups via Sylow Direct Products (Theorem 7.1) -/

private lemma cover_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) {k : ℕ}
    (hA : CanBeCoveredByAbelianSubgroups A k) : CanBeCoveredByAbelianSubgroups B k := by
  rcases hA with ⟨m, H, hm, hab, hcov⟩
  refine ⟨m, fun i => (H i).map e.toMonoidHom, hm, ?_, ?_⟩
  · intro i
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change e x * e y = e y * e x
    rw [← map_mul, ← map_mul, hab i hx hy]
  · intro b
    obtain ⟨i, hi⟩ := hcov (e.symm b)
    exact ⟨i, e.symm b, hi, e.apply_symm_apply b⟩

private lemma hasNoncommutingBound_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) {n : ℕ}
    (hB : HasNoncommutingBound B n) : HasNoncommutingBound A n := by
  classical
  intro F hF
  have hinj : ∀ x ∈ F, ∀ y ∈ F, e x = e y → x = y := fun _ _ _ _ h => e.injective h
  rw [← Finset.card_image_of_injOn hinj]
  refine hB (F.image e) ?_
  intro u hu v hv hne hcomm
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy_ne : x ≠ y := fun h => hne (congrArg e h)
  rw [← map_mul, ← map_mul] at hcomm
  exact hF x hx y hy hxy_ne (e.injective hcomm)

private lemma cover_pi_fintype {ι : Type} [Fintype ι] (G : ι → Type) [∀ i, Group (G i)]
    (k : ι → ℕ) (hk : ∀ i, CanBeCoveredByAbelianSubgroups (G i) (k i)) :
    CanBeCoveredByAbelianSubgroups (∀ i : ι, G i) (∏ i : ι, k i) := by
  classical
  have hk' : ∀ i, ∃ (m : ℕ) (H : Fin m → Subgroup (G i)),
      m ≤ k i ∧ (∀ j, IsAbelianSubgroup (H j)) ∧ ∀ g : G i, ∃ j, g ∈ H j := hk
  choose m H hm hab hcov using hk'
  let Choice := ∀ i : ι, Fin (m i)
  let e := Fintype.equivFin Choice
  refine ⟨Fintype.card Choice,
    fun idx => Subgroup.pi Set.univ (fun i => H i ((e.symm idx) i)), ?_, ?_, ?_⟩
  · rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_le_prod (fun i _ => hm i)
  · intro idx x hx y hy
    ext i
    exact hab i ((e.symm idx) i) (hx i trivial) (hy i trivial)
  · intro f
    choose c hc using fun i => hcov i (f i)
    refine ⟨e c, ?_⟩
    intro i _
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact hc i

private lemma exists_pi_clique_fintype {ι : Type} [Fintype ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, DecidableEq (G i)] (c : ι → ℕ)
    (hc : ∀ i, ∃ S : Finset (G i), S.card = c i ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x) :
    ∃ S : Finset (∀ i : ι, G i),
      S.card = (∏ i : ι, c i) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x := by
  classical
  choose S hS_card hS_nc using hc
  refine ⟨Fintype.piFinset S, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl (fun i _ => hS_card i)
  · intro x hx y hy hne hcomm
    have hnotall : ¬ ∀ i : ι, x i = y i := fun h => hne (funext h)
    push Not at hnotall
    obtain ⟨i, hi_ne⟩ := hnotall
    have hxi : x i ∈ S i := Fintype.mem_piFinset.mp hx i
    have hyi : y i ∈ S i := Fintype.mem_piFinset.mp hy i
    exact hS_nc i (x i) hxi (y i) hyi hi_ne (congrFun hcomm i)

private lemma exists_max_clique (H : Type) [Group H] [Fintype H] :
    ∃ m : ℕ, 1 ≤ m ∧ HasNoncommutingBound H m ∧
      (∃ S : Finset H, S.card = m ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x) ∧
      ((∃ x y : H, x * y ≠ y * x) → 3 ≤ m) := by
  classical
  let fam : Finset (Finset H) :=
    Finset.univ.filter (fun S : Finset H => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x * y ≠ y * x)
  have h1_mem : ({(1 : H)} : Finset H) ∈ fam := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro x hx y hy hne
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  obtain ⟨S_max, hS_mem, hS_max⟩ :=
    Finset.exists_max_image fam Finset.card ⟨{(1 : H)}, h1_mem⟩
  have hS_nc : ∀ x ∈ S_max, ∀ y ∈ S_max, x ≠ y → x * y ≠ y * x :=
    (Finset.mem_filter.mp hS_mem).2
  have hm_pos : 1 ≤ S_max.card := by simpa using hS_max {(1 : H)} h1_mem
  have hbound : HasNoncommutingBound H S_max.card :=
    fun F hF => hS_max F (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩)
  refine ⟨S_max.card, hm_pos, hbound, ⟨S_max, rfl, hS_nc⟩, ?_⟩
  rintro ⟨x, y, hxy⟩
  by_contra hlt3
  exact hxy (isAbelian_of_hasNoncommutingBound_le_two (by omega) hbound x y)

private lemma sum_three_ge_le_two_thirds_prod {ι : Type*} (I : Finset ι) (f : ι → ℕ)
    (hI : 2 ≤ I.card) (hf : ∀ i ∈ I, 3 ≤ f i) :
    3 * (∑ i ∈ I, f i) ≤ 2 * (∏ i ∈ I, f i) ∧ 3 ^ I.card ≤ ∏ i ∈ I, f i := by
  classical
  have hpow : 3 ^ I.card ≤ ∏ i ∈ I, f i := by
    calc
      3 ^ I.card = ∏ _i ∈ I, 3 := by simp
      _ ≤ ∏ i ∈ I, f i := Finset.prod_le_prod (fun i hi => hf i hi)
  refine ⟨?_, hpow⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let I₁ := I.erase a
  have hI₁_pos : 1 ≤ I₁.card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hI₁_pos
  let J := I₁.erase b
  have hI_eq : I = insert a (insert b J) := by
    rw [Finset.insert_erase hb, Finset.insert_erase ha]
  have ha_not : a ∉ insert b J := by
    rw [Finset.insert_erase hb]; exact Finset.notMem_erase a I
  have hb_not : b ∉ J := Finset.notMem_erase b I₁
  have hfJ : ∀ i ∈ J, 3 ≤ f i := fun i hi =>
    hf i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hfa : 3 ≤ f a := hf a ha
  have hfb : 3 ≤ f b := hf b (Finset.mem_of_mem_erase hb)
  rw [hI_eq, Finset.sum_insert ha_not, Finset.sum_insert hb_not,
    Finset.prod_insert ha_not, Finset.prod_insert hb_not]
  have hgen : ∀ (K₀ : Finset ι), (∀ i ∈ K₀, 3 ≤ f i) →
      3 * (f a + (f b + ∑ i ∈ K₀, f i)) ≤ 2 * (f a * (f b * ∏ i ∈ K₀, f i)) := by
    intro K₀
    induction K₀ using Finset.cons_induction with
    | empty =>
        intro _
        simp only [Finset.sum_empty, Finset.prod_empty, add_zero, mul_one]
        nlinarith
    | cons c K hcNot ih =>
        intro hfK₀
        have hfc : 3 ≤ f c := hfK₀ c (Finset.mem_cons_self c K)
        have hfK : ∀ i ∈ K, 3 ≤ f i := fun i hi => hfK₀ i (Finset.mem_cons_of_mem hi)
        have ihK := ih hfK
        rw [Finset.sum_cons, Finset.prod_cons]
        have hprodK_pos : 1 ≤ ∏ i ∈ K, f i :=
          Nat.succ_le_of_lt (Finset.prod_pos (fun i hi => lt_of_lt_of_le (by norm_num) (hfK i hi)))
        set P_prev := f a * (f b * ∏ i ∈ K, f i)
        have hP9 : 9 ≤ P_prev := by
          dsimp [P_prev]
          calc
            9 = 3 * (3 * 1) := by norm_num
            _ ≤ f a * (f b * ∏ i ∈ K, f i) :=
              Nat.mul_le_mul hfa (Nat.mul_le_mul hfb hprodK_pos)
        have h_rearrange : f a * (f b * (f c * ∏ i ∈ K, f i)) = f c * P_prev := by
          dsimp [P_prev]; ring
        rw [h_rearrange]
        have h_add : f a + (f b + (f c + ∑ i ∈ K, f i)) = f c + (f a + (f b + ∑ i ∈ K, f i)) := by
          ring
        rw [h_add]
        nlinarith
  exact hgen J hfJ

/-- Theorem 7.1 (Uniform Nilpotent Upper Bound): every finite nilpotent group `F` with
`HasNoncommutingBound F n` (`1 ≤ n`) is covered by `k ≥ 1` abelian subgroups satisfying
`Real.logb 2 k ≤ n / 2 + C_nil * √n * (logb 2 (n + 2)) ^ 3`. -/
theorem nilpotent_cover_bound :
    ∃ C_nil : ℝ, 0 < C_nil ∧
      ∀ (F : Type) [Group F] [Fintype F] [Group.IsNilpotent F] (n : ℕ),
        1 ≤ n → HasNoncommutingBound F n →
        ∃ k : ℕ, 1 ≤ k ∧ CanBeCoveredByAbelianSubgroups F k ∧
          Real.logb 2 (k : ℝ) ≤
            (n : ℝ) / 2 + C_nil * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3 := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := pGroup_two_cover_bound
  obtain ⟨C_odd, hC_odd_pos, hC_odd⟩ := pGroup_odd_cover_bound
  let C_p := C₂ + C_odd + 1
  have hCp_pos : 0 < C_p := by positivity
  obtain ⟨C₇, hC₇_pos, hC₇⟩ := sqrt_mul_logb_pow7_le_linear C_p hCp_pos
  refine ⟨C_p + C₇ + 1, by positivity, fun F _ _ _ n hn hF => ?_⟩
  classical
  let e_syl : (∀ p : (Nat.card F).primeFactors, ∀ P : Sylow p.1 F, (↑P : Subgroup F)) ≃* F :=
    Sylow.directProductOfNormal (fun {p hp hP} => inferInstance)
  let ι := Σ p : (Nat.card F).primeFactors, Sylow p.1 F
  let G : ι → Type := fun ij => ↥(ij.2 : Subgroup F)
  let e_sigma : (∀ ij : ι, G ij) ≃*
      (∀ p : (Nat.card F).primeFactors, ∀ P : Sylow p.1 F, (↑P : Subgroup F)) :=
    { toFun := fun g p P => g ⟨p, P⟩
      invFun := fun f ij => f ij.1 ij.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let e_tot : (∀ ij : ι, G ij) ≃* F := e_sigma.trans e_syl
  have hPi_bound : HasNoncommutingBound (∀ ij : ι, G ij) n :=
    hasNoncommutingBound_mulEquiv e_tot hF
  -- Extract max clique size m_i ≥ 1 for each Sylow factor G i
  choose m hm_pos hm_bound hm_clique hm_ge3 using fun i : ι => exists_max_clique (G i)
  obtain ⟨S_pi, hSpi_card, hSpi_nc⟩ := exists_pi_clique_fintype G m hm_clique
  have hprod_m_le_n : (∏ i : ι, m i) ≤ n := hSpi_card ▸ hPi_bound S_pi hSpi_nc
  have hm_le_n : ∀ i : ι, m i ≤ n := by
    intro i
    have hrest_pos : 1 ≤ ∏ j ∈ Finset.univ.erase i, m j :=
      Nat.succ_le_of_lt (Finset.prod_pos (fun j _ => hm_pos j))
    have hmul : m i * (∏ j ∈ Finset.univ.erase i, m j) = ∏ j : ι, m j :=
      Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)
    nlinarith
  -- For each factor i : ι, if G i is abelian choose cover k_i = 1; else apply pGroup cover bound!
  let NA : Finset ι := Finset.univ.filter (fun i : ι => ∃ x y : G i, x * y ≠ y * x)
  have hfactor_cov : ∀ i : ι,
      ∃ ki : ℕ, 1 ≤ ki ∧ CanBeCoveredByAbelianSubgroups (G i) ki ∧
        (i ∉ NA → ki = 1) ∧
        (i ∈ NA → Real.logb 2 (ki : ℝ) ≤
          (m i : ℝ) / 2 + C_p * Real.sqrt (m i : ℝ) * (Real.logb 2 ((m i : ℝ) + 2)) ^ 3) := by
    intro i
    by_cases hi : i ∈ NA
    · have hp_prime : Nat.Prime i.1.1 := Nat.prime_of_mem_primeFactors i.1.2
      have : Fact (Nat.Prime i.1.1) := ⟨hp_prime⟩
      have hP_i : IsPGroup i.1.1 (G i) := i.2.isPGroup'
      by_cases hp2 : i.1.1 = 2
      · have hP2 : IsPGroup 2 (G i) := hp2 ▸ hP_i
        obtain ⟨ki, hki_pos, hki_cov, hki_log⟩ := hC₂ (G i) (m i) (hm_pos i) hP2 (hm_bound i)
        refine ⟨ki, hki_pos, hki_cov, fun hnot => absurd hi hnot, fun _ => ?_⟩
        have hsqrt_nn : 0 ≤ Real.sqrt (m i : ℝ) * (Real.logb 2 ((m i : ℝ) + 2)) ^ 3 := by
          have := logb_two_ge_one (m i) (hm_pos i)
          positivity
        dsimp [C_p]; nlinarith
      · have hp3 : 3 ≤ i.1.1 := by have := hp_prime.two_le; omega
        obtain ⟨ki, hki_pos, hki_cov, hki_log⟩ :=
          hC_odd i.1.1 hp3 (G i) (m i) (hm_pos i) hP_i (hm_bound i)
        refine ⟨ki, hki_pos, hki_cov, fun hnot => absurd hi hnot, fun _ => ?_⟩
        have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (m i : ℝ) * (Real.logb 2 ((m i : ℝ) + 2)) ^ 3 := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (m i : ℝ) := one_le_sqrt_nat (hm_pos i)
          have h2 : (1 : ℝ) ≤ (Real.logb 2 ((m i : ℝ) + 2)) ^ 3 :=
            one_le_pow₀ (logb_two_ge_one (m i) (hm_pos i))
          nlinarith
        dsimp [C_p]; nlinarith
    · have hab_i : ∀ x y : G i, x * y = y * x := by
        intro x y
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, y, hne⟩⟩)
      refine ⟨1, le_rfl, ⟨1, fun _ => ⊤, le_rfl, fun _ x _ y _ => hab_i x y,
        fun g => ⟨0, Subgroup.mem_top g⟩⟩, fun _ => rfl, fun hmem => absurd hmem hi⟩
  choose ki hki_pos hki_cov hki_one hki_log using hfactor_cov
  let k_tot := ∏ i : ι, ki i
  have hktot_pos : 1 ≤ k_tot := Nat.succ_le_of_lt (Finset.prod_pos (fun i _ => hki_pos i))
  have hcov_F : CanBeCoveredByAbelianSubgroups F k_tot :=
    cover_mulEquiv e_tot (cover_pi_fintype G ki hki_cov)
  -- Express logb 2 k_tot as sum over NA
  have hktot_eq : k_tot = ∏ i ∈ NA, ki i := by
    dsimp [k_tot]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : ι => ∃ x y : G i, x * y ≠ y * x) ki]
    have hrest : (∏ i ∈ Finset.univ.filter (fun i : ι => ¬ ∃ x y : G i, x * y ≠ y * x), ki i) = 1 := by
      refine Finset.prod_eq_one fun i hi => hki_one i ?_
      intro hNA
      exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hNA).2
    rw [hrest, mul_one]
  have hlog_sum : Real.logb 2 (k_tot : ℝ) = ∑ i ∈ NA, Real.logb 2 (ki i : ℝ) := by
    rw [hktot_eq, Nat.cast_prod]
    -- Induction on Finset for Real.logb 2 of product of positive terms
    have haux : ∀ S : Finset ι, (∏ i ∈ S, (ki i : ℝ)) > 0 ∧
        Real.logb 2 (∏ i ∈ S, (ki i : ℝ)) = ∑ i ∈ S, Real.logb 2 (ki i : ℝ) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a T ha ih =>
          have ha_pos : (0 : ℝ) < (ki a : ℝ) := Nat.cast_pos.mpr (hki_pos a)
          rw [Finset.prod_cons, Finset.sum_cons]
          refine ⟨mul_pos ha_pos ih.1, ?_⟩
          rw [Real.logb_mul (ne_of_gt ha_pos) (ne_of_gt ih.1), ih.2]
    exact (haux NA).2
  set L₂ : ℝ := Real.logb 2 ((n : ℝ) + 2)
  have hL₂_ge : 1 ≤ L₂ := logb_two_ge_one n hn
  have h1_sqrt_n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * L₂ ^ 3 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := one_le_sqrt_nat hn
    have h2 : (1 : ℝ) ≤ L₂ ^ 3 := one_le_pow₀ hL₂_ge
    nlinarith
  -- Split on NA.card = 0, NA.card = 1, or 2 ≤ NA.card
  by_cases hNA0 : NA.card = 0
  · have hempty : NA = ∅ := Finset.card_eq_zero.mp hNA0
    refine ⟨k_tot, hktot_pos, hcov_F, ?_⟩
    rw [hlog_sum, hempty, Finset.sum_empty]
    positivity
  · by_cases hNA1 : NA.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hNA1
      have hmem₀ : i₀ ∈ NA := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      refine ⟨k_tot, hktot_pos, hcov_F, ?_⟩
      rw [hlog_sum, hi₀, Finset.sum_singleton]
      have hmi_le : (m i₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hm_le_n i₀)
      have hsq_le : Real.sqrt (m i₀ : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hmi_le
      have hlog_le : Real.logb 2 ((m i₀ : ℝ) + 2) ≤ L₂ :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hpow_le : (Real.logb 2 ((m i₀ : ℝ) + 2)) ^ 3 ≤ L₂ ^ 3 :=
        pow_le_pow_left₀ (zero_le_one.trans (logb_two_ge_one (m i₀) (hm_pos i₀))) hlog_le 3
      have hprod_le : Real.sqrt (m i₀ : ℝ) * (Real.logb 2 ((m i₀ : ℝ) + 2)) ^ 3 ≤
          Real.sqrt (n : ℝ) * L₂ ^ 3 :=
        mul_le_mul hsq_le hpow_le
          (pow_nonneg (zero_le_one.trans (logb_two_ge_one (m i₀) (hm_pos i₀))) 3)
          (Real.sqrt_nonneg _)
      have hlog₀ := hki_log i₀ hmem₀
      change Real.logb 2 (ki i₀ : ℝ) ≤ (n : ℝ) / 2 + (C_p + C₇ + 1) * Real.sqrt (n : ℝ) * L₂ ^ 3
      have hCp_mul : C_p * (Real.sqrt (m i₀ : ℝ) * (Real.logb 2 ((m i₀ : ℝ) + 2)) ^ 3) ≤
          C_p * (Real.sqrt (n : ℝ) * L₂ ^ 3) :=
        mul_le_mul_of_nonneg_left hprod_le hCp_pos.le
      have hextra : 0 ≤ (C₇ + 1) * (Real.sqrt (n : ℝ) * L₂ ^ 3) := by positivity
      have hexp_C : (C_p + C₇ + 1) * Real.sqrt (n : ℝ) * L₂ ^ 3 =
          C_p * (Real.sqrt (n : ℝ) * L₂ ^ 3) + (C₇ + 1) * (Real.sqrt (n : ℝ) * L₂ ^ 3) := by ring
      rw [hexp_C]
      have hlog₀' : Real.logb 2 (ki i₀ : ℝ) ≤
          (m i₀ : ℝ) / 2 + C_p * (Real.sqrt (m i₀ : ℝ) * (Real.logb 2 ((m i₀ : ℝ) + 2)) ^ 3) := by
        linarith [hlog₀]
      linarith [hlog₀', hmi_le, hCp_mul, hextra]
    · have hNA2 : 2 ≤ NA.card := by omega
      have hm_NA_ge3 : ∀ i ∈ NA, 3 ≤ m i := fun i hi =>
        hm_ge3 i (Finset.mem_filter.mp hi).2
      have hprod_NA_le_n : (∏ i ∈ NA, m i) ≤ n := by
        have hsub : (∏ i ∈ NA, m i) ≤ ∏ i : ι, m i :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ NA) (fun i _ _ => hm_pos i)
        exact hsub.trans hprod_m_le_n
      obtain ⟨hsum_23, hpow3⟩ := sum_three_ge_le_two_thirds_prod NA m hNA2 hm_NA_ge3
      have hsum_m_le : 3 * (∑ i ∈ NA, m i) ≤ 2 * n := hsum_23.trans (by omega)
      have hcard_NA_le : (NA.card : ℝ) ≤ L₂ := by
        have h2pow : (2 : ℕ) ^ NA.card ≤ n + 2 := by
          calc
            2 ^ NA.card ≤ 3 ^ NA.card := Nat.pow_le_pow_left (by norm_num) NA.card
            _ ≤ ∏ i ∈ NA, m i := hpow3
            _ ≤ n := hprod_NA_le_n
            _ ≤ n + 2 := by omega
        calc
          (NA.card : ℝ) = Real.logb 2 ((2 : ℝ) ^ NA.card) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          _ ≤ L₂ := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h2pow)
      have hterm_le : ∀ i ∈ NA, Real.logb 2 (ki i : ℝ) ≤
          (m i : ℝ) / 2 + C_p * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
        intro i hi
        have hmi_le : (m i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hm_le_n i)
        have hsq_le : Real.sqrt (m i : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hmi_le
        have hlog_le : Real.logb 2 ((m i : ℝ) + 2) ≤ L₂ :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
        have hpow_le : (Real.logb 2 ((m i : ℝ) + 2)) ^ 3 ≤ L₂ ^ 3 :=
          pow_le_pow_left₀ (zero_le_one.trans (logb_two_ge_one (m i) (hm_pos i))) hlog_le 3
        have hprod_le : Real.sqrt (m i : ℝ) * (Real.logb 2 ((m i : ℝ) + 2)) ^ 3 ≤
            Real.sqrt (n : ℝ) * L₂ ^ 3 :=
          mul_le_mul hsq_le hpow_le
            (pow_nonneg (zero_le_one.trans (logb_two_ge_one (m i) (hm_pos i))) 3)
            (Real.sqrt_nonneg _)
        have hCp_mul : C_p * (Real.sqrt (m i : ℝ) * (Real.logb 2 ((m i : ℝ) + 2)) ^ 3) ≤
            C_p * (Real.sqrt (n : ℝ) * L₂ ^ 3) :=
          mul_le_mul_of_nonneg_left hprod_le hCp_pos.le
        have hlog_i := hki_log i hi
        calc
          Real.logb 2 (ki i : ℝ) ≤
              (m i : ℝ) / 2 + C_p * (Real.sqrt (m i : ℝ) * (Real.logb 2 ((m i : ℝ) + 2)) ^ 3) := by
            linarith [hlog_i]
          _ ≤ (m i : ℝ) / 2 + C_p * (Real.sqrt (n : ℝ) * L₂ ^ 3) := by linarith [hCp_mul]
          _ = (m i : ℝ) / 2 + C_p * Real.sqrt (n : ℝ) * L₂ ^ 3 := by ring
      have hsum_tot : Real.logb 2 (k_tot : ℝ) ≤
          (n : ℝ) / 3 + C_p * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
        rw [hlog_sum]
        have h1 : (∑ i ∈ NA, Real.logb 2 (ki i : ℝ)) ≤
            (∑ i ∈ NA, (m i : ℝ) / 2) + (NA.card : ℝ) * (C_p * Real.sqrt (n : ℝ) * L₂ ^ 3) := by
          calc
            (∑ i ∈ NA, Real.logb 2 (ki i : ℝ))
                ≤ ∑ i ∈ NA, ((m i : ℝ) / 2 + C_p * Real.sqrt (n : ℝ) * L₂ ^ 3) :=
                  Finset.sum_le_sum hterm_le
            _ = (∑ i ∈ NA, (m i : ℝ) / 2) +
                (NA.card : ℝ) * (C_p * Real.sqrt (n : ℝ) * L₂ ^ 3) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h2 : (∑ i ∈ NA, (m i : ℝ) / 2) ≤ (n : ℝ) / 3 := by
          rw [← Finset.sum_div]
          have hr : 3 * ((∑ i ∈ NA, m i : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hsum_m_le
          push_cast at hr
          linarith
        have hL4_7 : L₂ ^ 4 ≤ L₂ ^ 7 := pow_le_pow_right₀ hL₂_ge (by omega)
        have h3 : (NA.card : ℝ) * (C_p * Real.sqrt (n : ℝ) * L₂ ^ 3) ≤
            C_p * Real.sqrt (n : ℝ) * L₂ ^ 7 := by
          calc
            (NA.card : ℝ) * (C_p * Real.sqrt (n : ℝ) * L₂ ^ 3)
                ≤ L₂ * (C_p * Real.sqrt (n : ℝ) * L₂ ^ 3) := by gcongr
            _ = C_p * Real.sqrt (n : ℝ) * L₂ ^ 4 := by ring
            _ ≤ C_p * Real.sqrt (n : ℝ) * L₂ ^ 7 := by gcongr
        linarith
      have hC₇_n : C_p * Real.sqrt (n : ℝ) * L₂ ^ 7 ≤ ((1 : ℝ) / 120) * (n : ℝ) + C₇ := hC₇ n hn
      refine ⟨k_tot, hktot_pos, hcov_F, ?_⟩
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hC₇_le : C₇ ≤ C₇ * (Real.sqrt (n : ℝ) * L₂ ^ 3) :=
        le_mul_of_one_le_right hC₇_pos.le h1_sqrt_n
      have hextra : 0 ≤ (C_p + 1) * (Real.sqrt (n : ℝ) * L₂ ^ 3) := by positivity
      have hexp_C : (C_p + C₇ + 1) * Real.sqrt (n : ℝ) * L₂ ^ 3 =
          C₇ * (Real.sqrt (n : ℝ) * L₂ ^ 3) + (C_p + 1) * (Real.sqrt (n : ℝ) * L₂ ^ 3) := by ring
      rw [hexp_C]
      linarith [hsum_tot, hC₇_n, hn_nn, hC₇_le, hextra]

/-! ### 4. Arbitrary-Group Upper Bound, `IsLeast` Specification & Sharp Asymptotics -/

/-- Universal quantitative upper bound valid across all universes `Type u` and all groups `G`
(finite or infinite, solvable or non-solvable, without CFSG). -/
theorem erdos117_universal_upper_bound.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∃ K : ℕ, 1 ≤ K ∧
          Real.logb 2 (K : ℝ) ≤
            (n : ℝ) / 2 + C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3 ∧
          ∀ (G : Type u) [Group G], Erdos117Property G n →
            CanBeCoveredByAbelianSubgroups G K := by
  obtain ⟨C_idx, hC_idx⟩ := exists_nilpotent_normal_index_bound
  obtain ⟨C_nil, hC_nil_pos, hC_nil⟩ := nilpotent_cover_bound
  let C_tot : ℝ := C_nil + (C_idx : ℝ) * 243 * 128 + 2
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot_pos, fun n hn => ?_⟩
  set L₂ : ℝ := Real.logb 2 ((n : ℝ) + 2)
  have hL₂_ge : 1 ≤ L₂ := logb_two_ge_one n hn
  let E_n : ℝ := (n : ℝ) / 2 + C_tot * Real.sqrt (n : ℝ) * L₂ ^ 3
  have hEn_nn : 0 ≤ E_n := by positivity
  let K : ℕ := Nat.floor ((2 : ℝ) ^ E_n)
  have h2En_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ E_n :=
    Real.one_le_rpow (by norm_num) hEn_nn
  have hK_pos : 1 ≤ K := Nat.le_floor (by simpa using h2En_ge1)
  have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ E_n := Nat.floor_le (by positivity)
  have hK_log : Real.logb 2 (K : ℝ) ≤ E_n := by
    calc
      Real.logb 2 (K : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ E_n) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK_pos) hK_le
      _ = E_n := Real.logb_rpow (by norm_num) (by norm_num)
  refine ⟨K, hK_pos, hK_log, fun G _ hErdos => ?_⟩
  have hG : HasNoncommutingBound G n := (erdos117Property_iff_hasNoncommutingBound n).mp hErdos
  obtain ⟨H, instGH, instFH, hH_bound, hH_lift⟩ := exists_finite_type0_reduction hG
  let _ : Group H := instGH
  let _ : Fintype H := instFH
  obtain ⟨F, hF_norm, hF_nil, hF_idx⟩ := hC_idx H n hn hH_bound
  have : F.Normal := hF_norm
  have : Group.IsNilpotent F := hF_nil
  let _ : Fintype F := Fintype.ofFinite F
  have hF_bound : HasNoncommutingBound F n := by
    classical
    intro S hS
    have hinj : ∀ x ∈ S, ∀ y ∈ S, (x : H) = (y : H) → x = y :=
      fun _ _ _ _ h => Subtype.ext h
    rw [← Finset.card_image_of_injOn hinj]
    refine hH_bound (S.image Subtype.val) ?_
    intro u hu v hv hne hcomm
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact hS x hx y hy (fun h => hne (congrArg Subtype.val h)) (Subtype.ext hcomm)
  obtain ⟨k_F, hkF_pos, hkF_cov, hkF_log⟩ := hC_nil F n hn hF_bound
  have hcov_H : CanBeCoveredByAbelianSubgroups H (F.index * n * k_F) :=
    cover_of_normal_subgroup F hn hH_bound hkF_cov
  have hF_idx_pos : 1 ≤ F.index := by
    have hmul := Subgroup.card_mul_index F
    have hcard_pos : 1 ≤ Nat.card H := Nat.card_pos
    by_contra h0; have : F.index = 0 := by omega
    rw [this, mul_zero] at hmul; omega
  have hprod_pos : 1 ≤ F.index * n * k_F :=
    Nat.mul_pos (Nat.mul_pos hF_idx_pos hn) hkF_pos
  have hlog_prod : Real.logb 2 ((F.index * n * k_F : ℕ) : ℝ) ≤ E_n := by
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity)]
    have hlog_idx : Real.logb 2 (F.index : ℝ) ≤ (C_idx : ℝ) * 243 * 128 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
      have h1 : Real.logb 2 (F.index : ℝ) ≤ ((C_idx * (Nat.log 2 n + 2) ^ 5 : ℕ) : ℝ) := by
        calc
          Real.logb 2 (F.index : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (C_idx * (Nat.log 2 n + 2) ^ 5)) := by
            refine Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hF_idx_pos) ?_
            exact_mod_cast hF_idx
          _ = ((C_idx * (Nat.log 2 n + 2) ^ 5 : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have h2 := natLog_add_two_le_three_logb n hn
      have hpow5 : ((Nat.log 2 n + 2 : ℕ) : ℝ) ^ 5 ≤ 243 * L₂ ^ 5 := by
        have hp := pow_le_pow_left₀ (by positivity) h2 5
        calc
          ((Nat.log 2 n + 2 : ℕ) : ℝ) ^ 5 ≤ (3 * L₂) ^ 5 := hp
          _ = 243 * L₂ ^ 5 := by ring
      have hsq : L₂ ^ 2 ≤ 128 * Real.sqrt (n : ℝ) := logb_sq_le_sqrt n hn
      have hL5 : L₂ ^ 5 ≤ 128 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
        calc
          L₂ ^ 5 = L₂ ^ 2 * L₂ ^ 3 := by ring
          _ ≤ (128 * Real.sqrt (n : ℝ)) * L₂ ^ 3 := by gcongr
          _ = 128 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by ring
      rw [Nat.cast_mul, Nat.cast_pow] at h1
      calc
        Real.logb 2 (F.index : ℝ) ≤ (C_idx : ℝ) * ((Nat.log 2 n + 2 : ℕ) : ℝ) ^ 5 := h1
        _ ≤ (C_idx : ℝ) * (243 * L₂ ^ 5) := by gcongr
        _ ≤ (C_idx : ℝ) * (243 * (128 * Real.sqrt (n : ℝ) * L₂ ^ 3)) := by gcongr
        _ = (C_idx : ℝ) * 243 * 128 * Real.sqrt (n : ℝ) * L₂ ^ 3 := by ring
    have hlog_n : Real.logb 2 (n : ℝ) ≤ Real.sqrt (n : ℝ) * L₂ ^ 3 := by
      have h1 : Real.logb 2 (n : ℝ) ≤ L₂ :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn) (by linarith)
      have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := one_le_sqrt_nat hn
      have h3 : L₂ ≤ L₂ ^ 3 := by
        calc
          L₂ = L₂ ^ 1 := (pow_one L₂).symm
          _ ≤ L₂ ^ 3 := pow_le_pow_right₀ hL₂_ge (by omega)
      calc
        Real.logb 2 (n : ℝ) ≤ 1 * L₂ := by linarith
        _ ≤ Real.sqrt (n : ℝ) * L₂ ^ 3 :=
          mul_le_mul h2 h3 (zero_le_one.trans hL₂_ge) (Real.sqrt_nonneg _)
    have hkF_log' : Real.logb 2 (k_F : ℝ) ≤ (n : ℝ) / 2 + C_nil * Real.sqrt (n : ℝ) * L₂ ^ 3 :=
      hkF_log
    have hEn_expand : E_n = (n : ℝ) / 2 + C_nil * Real.sqrt (n : ℝ) * L₂ ^ 3 +
        (C_idx : ℝ) * 243 * 128 * Real.sqrt (n : ℝ) * L₂ ^ 3 +
        2 * (Real.sqrt (n : ℝ) * L₂ ^ 3) := by
      dsimp [E_n, C_tot]; ring
    have hZ_nn : 0 ≤ Real.sqrt (n : ℝ) * L₂ ^ 3 := by positivity
    rw [hEn_expand]
    linarith [hlog_idx, hlog_n, hkF_log', hZ_nn]
  have hle_K : F.index * n * k_F ≤ K := by
    apply Nat.le_floor
    have h1 : ((F.index * n * k_F : ℕ) : ℝ) = (2 : ℝ) ^ (Real.logb 2 ((F.index * n * k_F : ℕ) : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hprod_pos)).symm
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_prod
  exact hH_lift K (canBeCoveredByAbelianSubgroups_mono hle_K hcov_H)

/-- `erdos117H.{u} n` is genuinely the least element (`IsLeast`) of the set of valid covering bounds
for all `n : ℕ` and all universes `u` (eliminating any `sInf ∅ = 0` vacuity). -/
theorem erdos117H_isLeast.{u} (n : ℕ) :
    IsLeast {k : ℕ | ∀ (G : Type u) [Group G],
      Erdos117Property G n → CanBeCoveredByAbelianSubgroups G k} (erdos117H.{u} n) := by
  have hne : {k : ℕ | ∀ (G : Type u) [Group G],
      Erdos117Property G n → CanBeCoveredByAbelianSubgroups G k}.Nonempty := by
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, fun G _ hErdos => ?_⟩
      exact absurd ((erdos117Property_iff_hasNoncommutingBound 0).mp hErdos)
        not_hasNoncommutingBound_zero
    · obtain ⟨_, _, hU⟩ := erdos117_universal_upper_bound.{u}
      obtain ⟨K, _, _, hK⟩ := hU n (by omega)
      exact ⟨K, hK⟩
  exact ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

/-- Extraspecial `2`-group lower bound: `2 ^ ((n - 1) / 2) + 1 ≤ erdos117H.{u} n` for all `n ≥ 3`. -/
theorem erdos117H_lower_bound.{u} (n : ℕ) (hn : 3 ≤ n) :
    2 ^ ((n - 1) / 2) + 1 ≤ erdos117H.{u} n := by
  rw [erdos117H_univ_eq.{u} n]
  set m := (n - 1) / 2
  have hm : 1 ≤ m := by omega
  obtain ⟨E, instGE, instFE, hE_bound, hE_nocov⟩ := extraspecial_lower_bound m hm
  let _ : Group E := instGE
  let _ : Fintype E := instFE
  have hE_n : Erdos117Property E n := by
    rw [erdos117Property_iff_hasNoncommutingBound]
    intro F hF
    exact (hE_bound F hF).trans (by omega)
  have hcov_H : CanBeCoveredByAbelianSubgroups E (erdos117H.{0} n) :=
    (erdos117H_isLeast.{0} n).1 E hE_n
  by_contra hlt
  exact hE_nocov (canBeCoveredByAbelianSubgroups_mono (by omega) hcov_H)

/-- Uniform exponential lower bound `2 ^ ((n - 1) / 2) ≤ erdos117H.{u} n` for all `n ≥ 1`. -/
theorem erdos117H_ge_pow.{u} (n : ℕ) (hn : 1 ≤ n) :
    2 ^ ((n - 1) / 2) ≤ erdos117H.{u} n := by
  rw [erdos117H_univ_eq.{u} n]
  by_cases hn3 : 3 ≤ n
  · exact (Nat.le_succ _).trans (erdos117H_lower_bound.{0} n hn3)
  · interval_cases n
    · rw [erdos117H_one]; norm_num
    · rw [erdos117H_two]; norm_num

/-- **Main Theorem 1 (Lecomte Theorem 1.1 — Sharp Exponential Asymptotic for Erdős Problem #117)**:
there exists an absolute constant `C > 0` such that for every `n ≥ 1` and every universe `u`,
`|Real.logb 2 (erdos117H.{u} n) - n / 2| ≤ C * Real.sqrt n * (Real.logb 2 (n + 2)) ^ 3`. -/
theorem erdos_117_sharp_asymptotic.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        |Real.logb 2 (erdos117H.{u} n : ℝ) - (n : ℝ) / 2| ≤
          C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3 := by
  obtain ⟨C_up, hCup_pos, hU⟩ := erdos117_universal_upper_bound.{0}
  refine ⟨C_up + 2, by positivity, fun n hn => ?_⟩
  rw [erdos117H_univ_eq.{u} n]
  set L₂ : ℝ := Real.logb 2 ((n : ℝ) + 2)
  have hL₂_ge : 1 ≤ L₂ := logb_two_ge_one n hn
  have h1_err : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * L₂ ^ 3 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := one_le_sqrt_nat hn
    have h2 : (1 : ℝ) ≤ L₂ ^ 3 := one_le_pow₀ hL₂_ge
    nlinarith
  -- Upper bound on logb 2 (erdos117H n)
  obtain ⟨K, hK_pos, hK_log, hK_cov⟩ := hU n hn
  have hH_le_K : erdos117H.{0} n ≤ K := (erdos117H_isLeast.{0} n).2 hK_cov
  have hH_pos : 1 ≤ erdos117H.{0} n :=
    (Nat.one_le_two_pow).trans (erdos117H_ge_pow.{0} n hn)
  have hupper : Real.logb 2 (erdos117H.{0} n : ℝ) - (n : ℝ) / 2 ≤
      (C_up + 2) * Real.sqrt (n : ℝ) * L₂ ^ 3 := by
    have hlog_le : Real.logb 2 (erdos117H.{0} n : ℝ) ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hH_pos) (by exact_mod_cast hH_le_K)
    nlinarith
  -- Lower bound on logb 2 (erdos117H n)
  have hlower : -((C_up + 2) * Real.sqrt (n : ℝ) * L₂ ^ 3) ≤
      Real.logb 2 (erdos117H.{0} n : ℝ) - (n : ℝ) / 2 := by
    have hpow_le := erdos117H_ge_pow.{0} n hn
    have hlog_ge : (((n - 1) / 2 : ℕ) : ℝ) ≤ Real.logb 2 (erdos117H.{0} n : ℝ) := by
      calc
        (((n - 1) / 2 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ ((n - 1) / 2)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (erdos117H.{0} n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow_le)
    have hdiv_ge : (n : ℝ) / 2 - 1 ≤ (((n - 1) / 2 : ℕ) : ℝ) := by
      have hnat : n - 2 ≤ 2 * ((n - 1) / 2) := by omega
      have hnat' : n ≤ 2 * ((n - 1) / 2) + 2 := by omega
      have hr : (n : ℝ) ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat'
      linarith
    nlinarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Main Theorem 2 (Lecomte Corollary 1.2 — Exact Exponential Base `lim_{n → ∞} h(n)^{1/n} = √2`)**:
resolving Erdős's 1990/1997 question on the base of the exponential growth of `h(n)`. -/
theorem erdos_117_root_limit.{u} :
    Filter.Tendsto (fun n : ℕ => (erdos117H.{u} n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (Real.sqrt 2)) := by
  obtain ⟨C, hC, hasymp⟩ := erdos_117_sharp_asymptotic.{u}
  have hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ erdos117H.{u} n := fun n hn =>
    Nat.one_le_two_pow.trans (erdos117H_ge_pow.{u} n hn)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hquot : Filter.Tendsto (fun n : ℕ => Real.logb 2 (erdos117H.{u} n : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsmall : Filter.Tendsto
        (fun n : ℕ => C * Real.sqrt (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ 3 / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have haux : Filter.Tendsto
          (fun x : ℝ => C / (Real.log 2) ^ 3 * (Real.log (x + 2)) ^ 3 / Real.sqrt x)
          Filter.atTop (nhds 0) := by
        have hpow_lim : Filter.Tendsto (fun x : ℝ => (x + 2) ^ (-((1 : ℝ) / 8)))
            Filter.atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
            (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        have hzero : Filter.Tendsto
            (fun x : ℝ => |C| / (Real.log 2) ^ 3 * 512 * 2 * (x + 2) ^ (-((1 : ℝ) / 8)))
            Filter.atTop (nhds 0) := by
          simpa using hpow_lim.const_mul (|C| / (Real.log 2) ^ 3 * 512 * 2)
        refine squeeze_zero_norm' ?_ hzero
        filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
        have hx2 : (0 : ℝ) < x + 2 := by linarith
        have hx0 : (0 : ℝ) < x := by linarith
        have hlog_le : Real.log (x + 2) ≤ 8 * (x + 2) ^ ((1 : ℝ) / 8) := by
          have h1 : Real.log ((x + 2) ^ ((1 : ℝ) / 8)) = ((1 : ℝ) / 8) * Real.log (x + 2) :=
            Real.log_rpow hx2 _
          have h2 : Real.log ((x + 2) ^ ((1 : ℝ) / 8)) ≤ (x + 2) ^ ((1 : ℝ) / 8) :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx2 _)).trans (by linarith)
          linarith
        have hlog_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
        have hcube : (Real.log (x + 2)) ^ 3 ≤ 512 * (x + 2) ^ ((3 : ℝ) / 8) := by
          have hc : (Real.log (x + 2)) ^ 3 ≤ (8 * (x + 2) ^ ((1 : ℝ) / 8)) ^ 3 :=
            pow_le_pow_left₀ hlog_nn hlog_le 3
          have hr3 : ((x + 2) ^ ((1 : ℝ) / 8)) ^ (3 : ℕ) = (x + 2) ^ ((3 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx2.le]; norm_num
          calc
            (Real.log (x + 2)) ^ 3 ≤ 8 ^ 3 * ((x + 2) ^ ((1 : ℝ) / 8)) ^ (3 : ℕ) := by
              simpa [mul_pow] using hc
            _ = 512 * (x + 2) ^ ((3 : ℝ) / 8) := by rw [hr3]; norm_num
        have hsqrt_ge : (x + 2) ^ ((1 : ℝ) / 2) ≤ 2 * Real.sqrt x := by
          rw [← Real.sqrt_eq_rpow]
          calc
            Real.sqrt (x + 2) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num)]; norm_num
        have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_div, abs_of_pos (pow_pos hlog2 3),
          abs_of_nonneg (pow_nonneg hlog_nn 3), abs_of_pos hsqrt_pos]
        have hdiv : (Real.log (x + 2)) ^ 3 / Real.sqrt x ≤
            512 * 2 * (x + 2) ^ (-((1 : ℝ) / 8)) := by
          rw [div_le_iff₀ hsqrt_pos]
          have hrpow_split : (x + 2) ^ ((3 : ℝ) / 8) =
              (x + 2) ^ (-((1 : ℝ) / 8)) * (x + 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hx2]; norm_num
          calc
            (Real.log (x + 2)) ^ 3 ≤ 512 * (x + 2) ^ ((3 : ℝ) / 8) := hcube
            _ = 512 * (x + 2) ^ (-((1 : ℝ) / 8)) * (x + 2) ^ ((1 : ℝ) / 2) := by
              rw [hrpow_split]; ring
            _ ≤ 512 * (x + 2) ^ (-((1 : ℝ) / 8)) * (2 * Real.sqrt x) := by gcongr
            _ = 512 * 2 * (x + 2) ^ (-((1 : ℝ) / 8)) * Real.sqrt x := by ring
        calc
          |C| / Real.log 2 ^ 3 * Real.log (x + 2) ^ 3 / Real.sqrt x
              = |C| / Real.log 2 ^ 3 * (Real.log (x + 2) ^ 3 / Real.sqrt x) := by ring
          _ ≤ |C| / Real.log 2 ^ 3 * (512 * 2 * (x + 2) ^ (-((1 : ℝ) / 8))) := by gcongr
          _ = |C| / Real.log 2 ^ 3 * 512 * 2 * (x + 2) ^ (-((1 : ℝ) / 8)) := by ring
      have hcomp := haux.comp tendsto_natCast_atTop_atTop
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      dsimp
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt hn0) (ne_of_gt (Real.sqrt_pos.mpr hn0)), one_mul,
          Real.mul_self_sqrt hn0.le]
      rw [Real.logb]
      calc
        C / Real.log 2 ^ 3 * Real.log ((n : ℝ) + 2) ^ 3 / Real.sqrt (n : ℝ)
            = C / Real.log 2 ^ 3 * Real.log ((n : ℝ) + 2) ^ 3 * (1 / Real.sqrt (n : ℝ)) := by ring
        _ = C * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2) / Real.log 2) ^ 3 / (n : ℝ) := by
            rw [← hsq]; ring
    rw [Metric.tendsto_atTop] at hsmall
    obtain ⟨N, hN⟩ := hsmall ε hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdist : Real.logb 2 (erdos117H.{u} n : ℝ) / (n : ℝ) - 1 / 2 =
        (Real.logb 2 (erdos117H.{u} n : ℝ) - (n : ℝ) / 2) / (n : ℝ) := by field_simp
    rw [Real.dist_eq, hdist, abs_div, abs_of_pos hn_pos]
    have hb1 := div_le_div_of_nonneg_right (hasymp n hn1) hn_pos.le
    have hb2 := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hb2
    · exact lt_of_le_of_lt hb1 hb2
    · have hlogb_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      positivity
  have hexp : Filter.Tendsto
      (fun n : ℕ => Real.exp (Real.log 2 * (Real.logb 2 (erdos117H.{u} n : ℝ) / (n : ℝ))))
      Filter.atTop (nhds (Real.exp (Real.log 2 * ((1 : ℝ) / 2)))) :=
    (Real.continuous_exp.tendsto _).comp (hquot.const_mul (Real.log 2))
  have hsqrt2 : Real.exp (Real.log 2 * ((1 : ℝ) / 2)) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsqrt2] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hhn : (0 : ℝ) < (erdos117H.{u} n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hpos n hn))
  rw [Real.rpow_def_of_pos hhn, Real.logb]
  congr 1
  field_simp [ne_of_gt hlog2]

end JSP000125
