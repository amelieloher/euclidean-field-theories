module

public import Phi44Eps.Statements.P1a.LateCoupling
public import Phi44Eps.Statements.S8.GaussianComparison
import Phi44Eps.Proofs.S8.Coefficient.Proof
import Phi44Eps.Proofs.S8.CouplingSize.Flow
import Phi44Eps.Proofs.S8.CouplingSize.Size
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The late coupling

Paper `paper/phi44eps.tex`, lines 2620–2630. The length `T₁` of the paper is replaced by the length (e.Rg) with `C₀ = 1`: from there on `e^{-εT} ≤ min(ε, min(g,1))`, so the term of (e.crit.ginv) with the constant that depends on
`R_*` is bounded, and `1/g_R` is of order `1/ε` with absolute constants. Between the lengths with `C₀ = 1` and `C₀ = 2` the number `e^{-ε(T-T₁)}` falls to `ε`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LateCoupling

/-- The number `log(1/ε) + log₊(ε/min(g,1))` of (e.Rg). -/
private noncomputable def lateExponent (ε : ℝ) (g : ℝ≥0∞) : ℝ := Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal)

private theorem log_inv_le (ε : ℝ) (g : ℝ≥0∞) : Real.log (1 / ε) ≤ lateExponent ε g := le_add_of_nonneg_right Real.posLog_nonneg

private theorem exp_neg_log_inv {ε : ℝ} (hε : 0 < ε) : Real.exp (-Real.log (1 / ε)) = ε := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]

private theorem exp_neg_le {ε : ℝ} (hε : 0 < ε) (g : ℝ≥0∞) : Real.exp (-lateExponent ε g) ≤ ε :=
  (Real.exp_le_exp.2 (neg_le_neg (log_inv_le ε g))).trans_eq (exp_neg_log_inv hε)

private theorem exp_neg_le_min {ε : ℝ} (hε : 0 < ε) {g : ℝ≥0∞} (hg : 0 < g) : Real.exp (-lateExponent ε g) ≤ (min g 1).toReal := by
  have hm := CouplingSize.min_toReal_pos hg
  have h1 : Real.log (ε / (min g 1).toReal) ≤ Real.posLog (ε / (min g 1).toReal) := le_max_right _ _
  have h2 : -lateExponent ε g ≤ Real.log (min g 1).toReal := by
    rw [Real.log_div hε.ne' hm.ne'] at h1
    rw [lateExponent, one_div, Real.log_inv]
    linarith only [h1]
  exact (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log hm)

/-- `log(1/ε) ≥ 1` for `ε ≤ 1/4`. -/
private theorem one_le_log_inv {ε : ℝ} (hε : 0 < ε) (h : ε ≤ 1 / 4) : 1 ≤ Real.log (1 / ε) := by
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hε]
  have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp 1 * ε ≤ 4 * (1 / 4) := mul_le_mul h1.le h hε.le (by norm_num)
  linarith only [h2]

private theorem lateLengthWith_eq (C₀ Rstar ε : ℝ) (g : ℝ≥0∞) : lateLengthWith C₀ Rstar ε g = Rstar * Real.exp (C₀ / ε * lateExponent ε g) := rfl

/-- The numbers of (e.crit.ginv) and (e.crit.beta) at the lengths from (e.Rg) with `C₀ = 1` on. -/
private theorem at_late {ε Rstar S : ℝ} {g : ℝ≥0∞} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hg : 0 < g) (hR : 0 < Rstar) (hS : lateLengthWith 1 Rstar ε g ≤ S) :
    Rstar ≤ S ∧ Real.exp (-(ε * Real.log (S / Rstar))) / (min g 1).toReal ≤ 1 ∧ 1 / (1 + Real.log (S / Rstar)) ≤ ε ∧ (S / Rstar) ^ (-(1 / 4 : ℝ)) ≤ ε := by
  have hL := one_le_log_inv hε hε4
  have hΛ := log_inv_le ε g
  rw [lateLengthWith_eq] at hS
  have hS0 : 0 < S := (by positivity : 0 < Rstar * Real.exp (1 / ε * lateExponent ε g)).trans_le hS
  have hT : 1 / ε * lateExponent ε g ≤ Real.log (S / Rstar) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hR, mul_comm]
    exact hS
  have hT' : lateExponent ε g ≤ ε * Real.log (S / Rstar) := by
    calc lateExponent ε g = ε * (1 / ε * lateExponent ε g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hε.le
  have hrpow : (S / Rstar) ^ (-(1 / 4 : ℝ)) = Real.exp (Real.log (S / Rstar) * -(1 / 4)) := Real.rpow_def_of_pos (by positivity) _
  rw [hrpow]
  generalize hTT : Real.log (S / Rstar) = T at *
  have hT0 : 0 ≤ T := by
    by_contra h
    have := mul_neg_of_pos_of_neg hε (not_le.1 h)
    linarith only [this, hT', hΛ, hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hTT] at hT0
    exact (one_le_div hR).1 (by by_contra h; exact absurd (Real.log_neg (by positivity) (not_le.1 h)) (not_lt.2 hT0))
  · rw [div_le_one (CouplingSize.min_toReal_pos hg)]
    exact (Real.exp_le_exp.2 (neg_le_neg hT')).trans (exp_neg_le_min hε hg)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hT', hΛ, hL, hε]
  · have h1 : ε * T ≤ 1 / 4 * T := mul_le_mul_of_nonneg_right hε4 hT0
    exact (Real.exp_le_exp.2 (by linarith only [h1, hT', hΛ])).trans_eq (exp_neg_log_inv hε)

/-- The factor `e^{-ε(T-T₁)}` at the lengths from (e.Rg) with `C₀ = 2` on. -/
private theorem exp_between {ε Rstar R : ℝ} {g : ℝ≥0∞} (hε : 0 < ε) (hR : 0 < Rstar) (h : lateLengthWith 2 Rstar ε g ≤ R) :
    Real.exp (-(ε * Real.log (R / lateLengthWith 1 Rstar ε g))) ≤ ε := by
  rw [lateLengthWith_eq] at h ⊢
  have hR0 : 0 < R := (by positivity : 0 < Rstar * Real.exp (2 / ε * lateExponent ε g)).trans_le h
  have h1 : 1 / ε * lateExponent ε g ≤ Real.log (R / (Rstar * Real.exp (1 / ε * lateExponent ε g))) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    calc Real.exp (1 / ε * lateExponent ε g) * (Rstar * Real.exp (1 / ε * lateExponent ε g))
        = Rstar * (Real.exp (1 / ε * lateExponent ε g) * Real.exp (1 / ε * lateExponent ε g)) := by ring
      _ = Rstar * Real.exp (2 / ε * lateExponent ε g) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ R := h
  have h2 : lateExponent ε g ≤ ε * Real.log (R / (Rstar * Real.exp (1 / ε * lateExponent ε g))) := by
    calc lateExponent ε g = ε * (1 / ε * lateExponent ε g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hε.le
  exact (Real.exp_le_exp.2 (neg_le_neg h2)).trans (exp_neg_le hε g)

/-- The last step: a bounded error of `1/g_R` is an error `O(ε²)` of `g_R`. -/
private theorem coupling_of_inv {γ ε b A Z : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hb : 0 < b) (hA : γ ≤ A * ε) (hZ : |γ⁻¹ - b / ε| ≤ Z) :
    |γ - b⁻¹ * ε| ≤ A * Z / b * ε ^ 2 := by
  have h1 : γ - b⁻¹ * ε = -(γ * ε / b * (γ⁻¹ - b / ε)) := by field_simp; ring
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hZ
  rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity)]
  have h2 : γ * ε / b ≤ A * ε * ε / b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hε.le) hb.le
  calc γ * ε / b * |γ⁻¹ - b / ε| ≤ A * ε * ε / b * Z := mul_le_mul h2 hZ (abs_nonneg _) ((by positivity : 0 ≤ γ * ε / b).trans h2)
    _ = A * Z / b * ε ^ 2 := by ring

end LateCoupling

open Phi44Eps.Proofs.LateCoupling

/-- **The late coupling** (e.thm.Alate, lines 2620–2628), with an absolute constant. -/
theorem lateCoupling : Phi44Eps.LateCoupling.Stmt := by
  filter_upwards [criticalMassFlowCritical, inverseCouplingEquation, couplingSize, flowCoefficient] with Cw ⟨_, h1⟩ ⟨_, _, C₁, _, h2⟩ ⟨_, _, C₂, h3⟩ ⟨C₃, h4⟩
  have hb : (0 : ℝ) < 9 / (2 * Real.pi ^ 2) := by positivity
  have hbinv : 2 * Real.pi ^ 2 / 9 = (9 / (2 * Real.pi ^ 2))⁻¹ := (inv_div _ _).symm
  rw [hbinv]
  generalize 9 / (2 * Real.pi ^ 2) = b at hb h4 ⊢
  -- `B` bounds `(β_R - b)/ε`, `D` the whole error of the equation divided by `ε`, `Z` the number `1/g_R - b/ε`.
  obtain ⟨B, hB⟩ : ∃ B, B = |C₃| * (2 + |C₂|) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = B + |C₁| * |C₂| := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = |C₂| + 1 + b + D := ⟨_, rfl⟩
  refine ⟨max B (|C₂| * Z / b), ((h1.and h2).and ((h3.and h4).and (forStaticConstants_bounds Cw (δ₀ := 1) one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1))).mono
    fun K _ ⟨⟨⟨ε₁, hε₁, H1⟩, ε₂, hε₂, H2⟩, ⟨⟨CR, ε₃, hε₃, H3⟩, ε₄, hε₄, H4⟩, _, _, hK⟩ => ?_⟩
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (1 / 4) (1 / (|CR| + 1))), by positivity, fun ε h0 hε g hg => ?_⟩
  obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, e5, e6⟩ : ((ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < ε₄) ∧ ε < 1 / 4 ∧ ε < 1 / (|CR| + 1) := by simpa only [lt_min_iff] using hε
  obtain ⟨hwd, hferro, hweak, -, -⟩ := H1 ε h0.le e1 g hg
  have H4 := (H4 ε h0.le e4 g hg).2
  have H2 := H2 ε h0.le e2 g _ hferro
  have H3 := H3 ε h0.le e3 g _ hferro
  refine ⟨hwd, fun R hR => ?_⟩
  generalize criticalMass ε g = lam at hferro hweak H2 H3 H4 ⊢
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  -- The bounds at every length `S ≥ r`, `r` the length with `C₀ = 1`.
  have key : ∀ S : ℝ, lateLengthWith 1 K.Rstar ε g ≤ S → K.Rstar ≤ S ∧ 0 < runningCoupling ε g lam S ∧ runningCoupling ε g lam S ≤ |C₂| * ε ∧
      (runningCoupling ε g lam S)⁻¹ ≤ (|C₂| + 1) / ε ∧ |runningBeta ε g lam S - b| ≤ B * ε := by
    intro S hS
    obtain ⟨hKS, hE, hT, hP⟩ := at_late h0 e5.le hg hK0 hS
    obtain ⟨hγ, -, hup, hγ'⟩ := H3 S hKS (hweak.mono Icc_subset_Ici_self)
    have hβ := H4 S hKS
    have hT0 : 0 ≤ Real.log (S / K.Rstar) := Real.log_nonneg ((one_le_div hK0).2 hKS)
    have hG0 := inverseCouplingGrowth_nonneg h0.le hT0
    have hG := CouplingSize.growth_le (T := Real.log (S / K.Rstar)) h0
    have hE0 : 0 ≤ Real.exp (-(ε * Real.log (S / K.Rstar))) / (min g 1).toReal := div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    have hγε : runningCoupling ε g lam S ≤ |C₂| * ε := by
      rw [max_eq_left hT] at hγ'
      exact hγ'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0.le)
    refine ⟨hKS, hγ, hγε, ?_, ?_⟩
    · have hCR : |CR| ≤ 1 / ε := by
        rw [le_div_iff₀ h0]
        have := (lt_div_iff₀ (by positivity)).1 e6
        linarith only [this, h0]
      calc _ ≤ _ := hup
        _ ≤ |CR| * 1 + |C₂| * (1 / ε) := add_le_add
            ((mul_le_mul_of_nonneg_right (le_abs_self _) hE0).trans (mul_le_mul_of_nonneg_left hE (abs_nonneg _)))
            ((mul_le_mul_of_nonneg_right (le_abs_self _) hG0).trans (mul_le_mul_of_nonneg_left hG (abs_nonneg _)))
        _ ≤ 1 / ε + |C₂| * (1 / ε) := by linarith only [hCR]
        _ = (|C₂| + 1) / ε := by ring
    · have hP0 : 0 ≤ (S / K.Rstar) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (div_nonneg (hK0.le.trans hKS) hK0.le) _
      calc _ ≤ _ := hβ
        _ ≤ |C₃| * (ε + runningCoupling ε g lam S + (S / K.Rstar) ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₃| * (ε + |C₂| * ε + ε) := mul_le_mul_of_nonneg_left (by linarith only [hγε, hP]) (abs_nonneg _)
        _ = B * ε := by rw [hB]; ring
  have hrR : lateLengthWith 1 K.Rstar ε g ≤ R := (lateLengthWith_mono g one_le_two hK0.le h0 (by linarith only [e5])).trans hR
  have hr0 : 0 < lateLengthWith 1 K.Rstar ε g := by rw [lateLengthWith_eq]; positivity
  obtain ⟨-, hγ, hγε, -, hβ⟩ := key R hrR
  obtain ⟨-, hγr, -, hur, -⟩ := key _ le_rfl
  refine ⟨hβ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le), ?_⟩
  -- Integration from `r` to `R`.
  obtain ⟨hlo, hup⟩ := CouplingSize.integrate (u := fun S => (runningCoupling ε g lam S)⁻¹) (ε := ε) (c := b - D * ε) (C := b + D * ε) hr0 hrR
    (fun S hS => (H2 S (key S hS.1).1 (hweak S (key S hS.1).1)).2.1) fun S hS => by
      obtain ⟨hKS, hγS, hγSε, -, hβS⟩ := key S hS.1
      have h5 := (H2 S hKS (hweak S hKS)).2.2.1
      have h6 : C₁ * runningCoupling ε g lam S ≤ |C₁| * |C₂| * ε := by
        calc _ ≤ |C₁| * runningCoupling ε g lam S := mul_le_mul_of_nonneg_right (le_abs_self _) hγS.le
          _ ≤ |C₁| * (|C₂| * ε) := mul_le_mul_of_nonneg_left hγSε (abs_nonneg _)
          _ = _ := by ring
      have h7 := abs_le.1 (h5.trans h6)
      have h8 := abs_le.1 hβS
      rw [div_eq_mul_inv] at h7
      rw [hD]
      exact ⟨by linarith only [h7.1, h8.1], by linarith only [h7.2, h8.2]⟩
  have hE := exp_between h0 hK0 hR
  have hE0 := Real.exp_pos (-(ε * Real.log (R / lateLengthWith 1 K.Rstar ε g)))
  have hG : inverseCouplingGrowth ε (Real.log (R / lateLengthWith 1 K.Rstar ε g)) = (1 - Real.exp (-(ε * Real.log (R / lateLengthWith 1 K.Rstar ε g)))) / ε :=
    ite_eq_right h0.ne'
  rw [hG] at hlo hup
  generalize Real.exp (-(ε * Real.log (R / lateLengthWith 1 K.Rstar ε g))) = E at *
  have hu0 := inv_pos.2 hγr
  generalize (runningCoupling ε g lam (lateLengthWith 1 K.Rstar ε g))⁻¹ = u at *
  have hEu : E * u ≤ |C₂| + 1 := by
    calc E * u ≤ ε * ((|C₂| + 1) / ε) := mul_le_mul hE hur hu0.le h0.le
      _ = |C₂| + 1 := by field_simp
  have hEb : E * (b / ε) ≤ b := by
    calc E * (b / ε) ≤ ε * (b / ε) := mul_le_mul_of_nonneg_right hE (by positivity)
      _ = b := by field_simp
  have hEb0 : 0 ≤ E * (b / ε) := by positivity
  have hEu0 : 0 ≤ E * u := by positivity
  have hED : 0 ≤ D * E := by positivity
  have h5 : (b - D * ε) * ((1 - E) / ε) = b / ε - E * (b / ε) - D + D * E := by field_simp; ring
  have h6 : (b + D * ε) * ((1 - E) / ε) = b / ε - E * (b / ε) + D - D * E := by field_simp; ring
  rw [h5] at hlo
  rw [h6] at hup
  have hfin : |(runningCoupling ε g lam R)⁻¹ - b / ε| ≤ Z := by
    rw [hZ, abs_le]
    have := abs_nonneg C₂
    exact ⟨by linarith only [hlo, hEb, hEu0, hED, this], by linarith only [hup, hEu, hEb0, hED, hb]⟩
  exact (coupling_of_inv hγ h0 hb hγε hfin).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε))

/-- **The late coupling for every `C₀ ≥ 2`** (lines 2627 and 3425), with the thresholds of Theorem A. -/
theorem lateRunningCoupling : Phi44Eps.LateRunningCoupling.Stmt := by
  obtain ⟨Cw, C, H⟩ := lateCoupling.exists
  obtain ⟨δ, H⟩ := Eventually.exists H
  obtain ⟨gw, H⟩ := H.exists
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 H
  refine ⟨max R₀ 1, by positivity, fun Rstar hR => ?_⟩
  obtain ⟨ε₁, hε₁, H1⟩ := hR₀ Rstar ((le_max_left _ _).trans hR)
  refine ⟨|C| + 1, ε₁, by positivity, hε₁, fun ε h0 h1 g hg => ⟨(H1 ε h0 h1 g hg).1, fun R hR' => ?_⟩⟩
  obtain ⟨a, b⟩ := (H1 ε h0 h1 g hg).2 R hR'
  have hC : C ≤ |C| + 1 := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨a.trans (mul_le_mul_of_nonneg_right hC h0.le), b.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg ε))⟩

end Phi44Eps.Proofs
