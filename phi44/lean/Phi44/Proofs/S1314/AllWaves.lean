module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The response at every momentum (Corollary 13.6, lines 4662–4673) -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem allWaves_omega_le_momNorm_sq {N : ℕ} [NeZero N] (k : TorusSite N) :
    omegaSymbol (torusMomentum k) ≤ momNorm k ^ 2 := by
  let p := torusMomentumBZ k
  have hcos (i : Fin 4) : Real.cos (torusMomentum k i) = Real.cos (p i) := by
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    unfold torusMomentum p torusMomentumBZ
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · norm_cast
    · push_cast
      have h : 2 * Real.pi * ((↑(k i).val : ℝ) - ↑N) / ↑N =
          2 * Real.pi * (↑(k i).val : ℝ) / ↑N + (-1 : ℤ) * (2 * Real.pi) := by
        field_simp
        ring
      rw [h, Real.cos_add_int_mul_two_pi]
  unfold momNorm omegaSymbol
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Finset.sum_le_sum
  intro i _
  change 2 * (1 - Real.cos (torusMomentum k i)) ≤ p i ^ 2
  rw [hcos, show p i = 2 * (p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [Real.sin_sq_le_sq (x := p i / 2)]

private theorem allWaves_momentumLevel_le (D : TunedSetup) {m N : ℕ} [NeZero N] (k : TorusSite N)
    (h : ¬ omegaSymbol (torusMomentum k) ≤ (D.ell m ^ 2)⁻¹) :
    k ≠ 0 ∧ momentumLevel D.b (momNorm k) ≤ m := by
  have hb : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have he : 0 < D.ell m := pow_pos hb _
  refine ⟨?_, ?_⟩
  · intro hk
    subst k
    exact h (by simpa [omegaSymbol, torusMomentum] using (inv_nonneg.mpr (sq_nonneg (D.ell m))))
  have hnorm : 0 ≤ momNorm k := Real.sqrt_nonneg _
  have hp : (D.ell m)⁻¹ < momNorm k := by
    by_contra! hle
    apply h
    simpa only [inv_pow] using (allWaves_omega_le_momNorm_sq k).trans
      (pow_le_pow_left₀ hnorm hle 2)
  have hcut : (D.b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast D.b_pos)
  unfold momentumLevel
  apply csInf_le (OrderBot.bddBelow _)
  have hprod := mul_lt_mul_of_pos_left hp he
  rw [mul_inv_cancel₀ he.ne'] at hprod
  exact hcut.trans hprod.le

private theorem allWaves_decay {b a x : ℝ} (hb : 1 < b) (ha : 0 < a) (hx : 0 ≤ x) :
    (1 + x) * b ^ (-(a * x / 2)) ≤ 1 + (Real.log b * a / 2)⁻¹ := by
  let d := Real.log b * a / 2
  have hd : 0 < d := div_pos (mul_pos (Real.log_pos hb) ha) (by norm_num)
  have h1 : 0 ≤ d * x := mul_nonneg hd.le hx
  have h2 : 1 + d * x ≤ Real.exp (d * x) := by
    simpa only [add_comm] using Real.add_one_le_exp (d * x)
  have hx' : x ≤ d⁻¹ * Real.exp (d * x) := by
    calc
      x = d⁻¹ * (d * x) := by rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h2]) (inv_nonneg.mpr hd.le)
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hb),
    show Real.log b * -(a * x / 2) = -(d * x) by dsimp [d]; ring, Real.exp_neg]
  apply (mul_inv_le_iff₀ (Real.exp_pos _)).2
  rw [add_mul, one_mul]
  exact add_le_add (by linarith only [h1, h2]) hx'

private theorem allWaves_coupling_le {g c C u v : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (hc : 0 < c)
    (hC : 0 < C) {i m : ℕ} (hi : i ≤ m) (hu : u ≤ C / (g⁻¹ + i)) (hv : c / (g⁻¹ + m) ≤ v) :
    u ≤ (C / c) * (1 + ((m : ℝ) - i)) * v := by
  let x : ℝ := g⁻¹ + i
  let y : ℝ := g⁻¹ + m
  have hx₁ : 1 ≤ x := by
    have hgi : 1 ≤ g⁻¹ := (one_le_inv₀ hg).2 hg₁
    dsimp [x]
    linarith only [hgi, Nat.cast_nonneg (α := ℝ) i]
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hy : 0 < y := by dsimp [y]; positivity
  have hd : 0 ≤ (m : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
  have hratio : y / x ≤ 1 + ((m : ℝ) - i) := by
    apply (div_le_iff₀ hx).2
    have hmul := mul_le_mul_of_nonneg_left hx₁ hd
    have hyx : y = x + ((m : ℝ) - i) := by dsimp [x, y]; ring
    rw [hyx, add_mul, one_mul]
    linarith only [hmul]
  calc
    u ≤ C / x := hu
    _ = (C / c) * (y / x) * (c / y) := by field_simp
    _ ≤ (C / c) * (1 + ((m : ℝ) - i)) * v :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hv
        (by positivity) (by positivity)

/-- Corollary 13.6 on the tuned tori, from the bounds at and beyond a wavelength. -/
public theorem responseAllMomenta_of (h1 : Phi44.ShortWaves.Stmt)
    (h2 : Phi44.ResponseUpToWavelength.Stmt) (h3 : Phi44.ResponseComparison.Stmt)
    (h4 : Phi44.TunedMass.Stmt) (_h5 : Phi44.ChainConsistency.Stmt)
    (_h6 : Phi44.ChainDomination.Stmt) : Phi44.ResponseAllMomenta.Stmt := by
  unfold ShortWaves.Stmt TunedSetup.Eventually at h1
  unfold ResponseUpToWavelength.Stmt TunedSetup.Eventually at h2
  unfold ResponseComparison.Stmt TunedSetup.Eventually at h3
  unfold TunedMass.Stmt at h4
  unfold ResponseAllMomenta.Stmt TunedSetup.Eventually
  obtain ⟨ϱ, h4⟩ := h4.exists
  filter_upwards [h1, h2, h3, h4, self_mem_nhdsWithin] with κ h1 h2 h3 h4 hκ
  have hκ₀ : 0 < κ := hκ
  obtain ⟨δ, h4⟩ := h4.exists
  obtain ⟨Λ, h4⟩ := h4.exists
  obtain ⟨ϱ', h4⟩ := h4.exists
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (3 : ℕ)] with b h1 h2 h3 h4 hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  filter_upwards [h1 bpos hodd, h2 bpos hodd, h3 bpos hodd, h4 hodd] with θ h1 h2 h3 h4
  obtain ⟨Λ', h4⟩ := h4.exists
  obtain ⟨ς, h4⟩ := h4.exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, c, hc, C, hC, h4⟩ := (h4 Q hratio).exists
  filter_upwards [h1 Q Qpos hratio, h2 Q Qpos hratio, h3 Q Qpos hratio, h4] with Cbar h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with K' h1 h2 h3 h4
  let B : ℝ := 1 + (Real.log b * κ / 2)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', bpos, Qpos⟩
  obtain ⟨Cs, hCs, h1⟩ := h1
  obtain ⟨Cl, hCl, h2⟩ := h2
  obtain ⟨_, _, h3⟩ := h3
  let Cshort : ℝ := b * Cs * (C / c) * B
  have hCshort : 0 < Cshort := by dsimp [Cshort]; positivity
  refine ⟨max Cl Cshort, hCl.trans_le (le_max_left _ _), ?_⟩
  have hgSmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [h1, h2, h3, h4, self_mem_nhdsWithin, hgSmall] with g h1 h2 h3 h4 hg hg₁
  have hg₀ : 0 < g := hg
  intro T m
  obtain ⟨M₀, hshort⟩ := h1 T m
  refine ⟨max M₀ m, ?_⟩
  intro M hM hMpos k A Z G hfamily R hR
  have hmM : m ≤ M := (le_max_right _ _).trans hM
  let s : Stop b θ M := Stop.last b θ M hMpos hb hodd hratio.1
  obtain ⟨α, β, hα, hβ, hUnique, hBounds⟩ := (h4 M s).2 (T.lam M) (T.isTunedMass M hMpos)
  obtain ⟨ν, r, gm, hCoords⟩ := hUnique.exists_isFlowCoords
  obtain ⟨rt, htCoords⟩ := T.isFlowCoords M hMpos
  have hCoupling (j : ℕ) (hj : j ≤ M) :
      c / (g⁻¹ + j) ≤ T.coup M j ∧ T.coup M j ≤ C / (g⁻¹ + j) := by
    have hl : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
    have hTriple : (ν j (T.lam M), r j (T.lam M), gm j (T.lam M)) =
        (T.nu M j, rt j (T.lam M), T.coup M j) :=
      (hUnique j hj _ hl).unique (hCoords j hj _ hl) (htCoords j hj _ rfl)
    have heq : gm j (T.lam M) = T.coup M j := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hTriple
    obtain ⟨_, _, _, hlo, hup, _, _⟩ := (hBounds ν r gm hCoords).2.2.2.2 j hj
    exact ⟨heq ▸ hlo, heq ▸ hup⟩
  have hCoupPos (j : ℕ) (hj : j ≤ M) : 0 < T.coup M j :=
    (div_pos hc (by positivity)).trans_le (hCoupling j hj).1
  have hell : 0 < D.ell m := pow_pos (by exact_mod_cast bpos) m
  have hRpos : 0 < R := hell.trans_le hR.1
  by_cases hw : omegaSymbol (torusMomentum k) ≤ (D.ell m ^ 2)⁻¹
  · have hl := ((h2 T M hMpos m hmM k hw A Z G hfamily).2.1 R hR).1
    have hnonneg : 0 ≤ Cl * T.coup M m * R :=
      mul_nonneg (mul_nonneg hCl.le (hCoupPos m hmM).le) hRpos.le
    refine hl.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hnonneg ?_ 2))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hCoupPos m hmM).le) hRpos.le
  · obtain ⟨hk, hi⟩ := allWaves_momentumLevel_le D k hw
    let i := momentumLevel b (momNorm k)
    have hiM : i ≤ M := hi.trans hmM
    let q : ℝ := (b : ℝ) ^ (-(κ * ((m : ℝ) - i) / 2))
    have hq : 0 < q := Real.rpow_pos_of_pos (zero_lt_one.trans hb₁) _
    have hs := hshort M ((le_max_left _ _).trans hM) hMpos k hk hi A Z G hfamily
    have hcomp := (h3 T M hMpos k A Z G hfamily R (D.ell m) hell hR.1).2.1
    have hratioR : R / D.ell m ≤ b := by
      apply (div_le_iff₀ hell).2
      simpa only [TunedSetup.ell, pow_succ'] using hR.2
    have hcouple := allWaves_coupling_le hg₀ hg₁.le hc hC hi (hCoupling i hiM).2 (hCoupling m hmM).1
    have hdecay : (1 + ((m : ℝ) - i)) * q ≤ B :=
      allWaves_decay hb₁ hκ₀ (sub_nonneg.mpr (by exact_mod_cast hi))
    have hamb : (R / D.ell m) ^ 2 * (Cs * T.coup M i * q * D.ell m) ≤
        max Cl Cshort * T.coup M m * R := by
      have hgi := hCoupPos i hiM
      have hgm := hCoupPos m hmM
      calc
        _ = (R / D.ell m) * Cs * (T.coup M i * q) * R := by field_simp
        _ ≤ b * Cs * (T.coup M i * q) * R := by gcongr
        _ ≤ b * Cs * (((C / c) * (1 + ((m : ℝ) - i)) * T.coup M m) * q) * R := by gcongr
        _ = (b * Cs * (C / c)) * ((1 + ((m : ℝ) - i)) * q) * T.coup M m * R := by ring
        _ ≤ Cshort * T.coup M m * R := by dsimp [Cshort]; gcongr
        _ ≤ _ := by gcongr; exact le_max_right _ _
    refine hcomp.trans ((mul_le_mul' le_rfl hs).trans ?_)
    change ENNReal.ofReal ((R / D.ell m) ^ 4) *
      ENNReal.ofReal ((Cs * T.coup M i * q * D.ell m) ^ 2) ≤ _
    rw [← ENNReal.ofReal_mul (by positivity), show (R / D.ell m) ^ 4 *
      (Cs * T.coup M i * q * D.ell m) ^ 2 =
        ((R / D.ell m) ^ 2 * (Cs * T.coup M i * q * D.ell m)) ^ 2 by ring]
    have hnonneg : 0 ≤ (R / D.ell m) ^ 2 * (Cs * T.coup M i * q * D.ell m) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg
        (mul_nonneg (mul_nonneg hCs.le (hCoupPos i hiM).le) hq.le) hell.le)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hnonneg hamb 2)

end Phi44.Proofs
