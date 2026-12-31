module

public import SigmaModel.Proofs.Pin.Comparison.Run
public import SigmaModel.Proofs.Lift.Gradient.Prediction
public import SigmaModel.Proofs.Lift.SourceExpansion.Prediction
public import SigmaModel.Proofs.Tools.Chain.Scales

/-! The free prediction rows and truncation estimate in L4653–L4656. -/

public section

namespace SigmaModel.PinComparisonAux

open Filter
open scoped Matrix

variable {n L : ℕ} [NeZero L]

/-- Scalar threshold for the compensated prediction tail. -/
theorem prediction_scales {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    ∃ T : ℝ, Real.exp 1 ≤ T ∧ ∀ b ≥ T,
      spinNoise b * Real.log b ≤ 1 ∧
        2 * (Real.exp (-r * Real.log b ^ 6) * B) ≤ (spinNoise b * Real.log b) ^ 2 := by
  have h : ∀ᶠ b : ℝ in atTop, Real.exp 1 ≤ b ∧ spinNoise b * Real.log b ≤ 1 ∧
      2 * (Real.exp (-r * Real.log b ^ 6) * B) ≤ (spinNoise b * Real.log b) ^ 2 := by
    filter_upwards [eventually_ge_atTop (Real.exp 1),
      Tools.eventually_noise_log_pow_small 1 (ε := 1) (by norm_num),
      Tools.eventually_rpow_mul_exp_log_le_inv hr (show 0 < 2 * B by positivity)
        0 1 (p := 6) (by decide)] with b hb hε ht
    have hb' := (Real.exp_pos 1).trans_le hb
    have hs : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb').mpr hb
    rw [Real.rpow_zero, mul_one, Real.rpow_neg_one] at ht
    refine ⟨hb, by simpa only [pow_one] using hε.2, ?_⟩
    calc
      _ ≤ b⁻¹ := by linarith only [ht]
      _ ≤ _ := by
        rw [mul_pow, spinNoise, inv_pow, Real.sq_sqrt hb'.le]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (show 1 ≤ Real.log b ^ 2 by nlinarith) (inv_nonneg.mpr hb'.le)
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  exact ⟨max T (Real.exp 1), le_max_right _ _, fun b hb => (hT b
    ((le_max_left _ _).trans hb)).2⟩

omit [NeZero L] in
/-- The one-step free prediction is the folded one-observation kernel. -/
theorem fullPred_eq (R : PinRun n L) (X : TorusChain) (i : ℕ)
    (hgrid : (R.lift i).grid = R.grid i) :
    fullPred R X i = Matrix.of (foldKernel (X.per i).lift (X.per (i + 1)).proj
      ((R.lift i).grid.pred (R.lift i).covariance)) := by
  simp only [fullPred, TorusChain.liftPred, predChain, Nat.add_zero,
    ObsFold.kerMul_one_left, hgrid]

/-- Uniform prediction rows, including a contracting edge majorant for large side. -/
theorem prediction_data (n : ℕ) (Ag : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ B T : ℝ, 0 < B ∧ Real.exp 1 ≤ T ∧
      ∀ (R : PinRun n L) (X : TorusChain) (i : ℕ) (φ : ℝ → ℝ) (κ : Lattice → ℝ),
        (R.lift i).grid = ordinaryGrid φ L → (R.lift i).grid = R.grid i →
        (ordinaryGrid φ L).IsRegular Ag → IsForm F κ →
        (ordinaryGrid φ L).IsCovariance κ (R.lift i).covariance →
        (X.per i).IsCoarse (ordinaryGrid φ L) (X.per (i + 1)) →
        (R.lift i).strength = R.strength i → T ≤ R.strength i →
        ∀ B' ≥ B, ∀ rate : ℝ, R.strength i / 2 ≤ R.strength (i + 1) →
          PinTransportMajorized (R.lift i) R.order X i R.transport rate B' →
          RunStep R X i rate B' (1/2) := by
  obtain ⟨C₀, Lp, hC₀, pred⟩ :=
    LiftGradientProof.free_prediction_majorant Ag F (E := Planes n)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C₀)
  refine ⟨max Lp N, ?_⟩
  intro L _ hL
  obtain ⟨r, M, hr, hM, hpred⟩ := LiftSource.fixed_side_prediction Ag F L
  obtain ⟨T, hT, hscale⟩ := prediction_scales hr hM
  let B := (1 + Real.exp (r * L)) * M
  refine ⟨B, T, by positivity, hT, ?_⟩
  intro R X i φ κ hgrid hgrid' hg hκ hcov hcomp hstr hb B' hB' rate hratio hv
  have hP := hpred hg (by rfl) hκ hcov
  obtain ⟨hcut, htail⟩ := LiftSource.folded_compensated_prediction hg hκ hcov hr.le hP
    X i hcomp (Real.log (R.lift i).strength)
  obtain ⟨W, hW, hWs, _, hWpred⟩ := pred (ordinaryGrid φ L) hg
    (by change Lp ≤ L; exact (le_max_left Lp N).trans hL) κ _ hκ hcov
    (X.per i) (X.per (i + 1)) hcomp
  have hLr : (2 * C₀) ≤ L := hN.trans (by exact_mod_cast (le_max_right Lp N).trans hL)
  have hLpos : 0 < (L : ℝ) := by linarith
  have hrow (x : X.Grp i) : ∑ y, |cutPred R X i x y| ≤ B := by
    unfold cutPred
    rw [hgrid]
    have h := (hcut.1 x).2
    rw [tsum_fintype] at h
    refine (Finset.sum_le_sum fun y _ => ?_).trans h
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hr.le (Tools.parentDist_nonneg X _ i x y)))
  have hf := fullPred_eq R X i hgrid'
  refine ⟨hstr,hT.trans hb,hratio,(hscale _ hb).1,hv,
    fun x => (hrow x).trans hB',?_,?_⟩
  · intro x
    rw [hf]
    unfold cutPred errorScale
    rw [hgrid, hstr]
    simpa only [hstr, Real.norm_eq_abs, Matrix.of_apply] using
      (htail x).trans (by rw [hstr]; exact (hscale _ hb).2)
  · let W' (e : EdgeOf (X.Grp i)) (f : EdgeOf (X.Grp (i + 1))) :=
      W ((X.per i).blockOf (ordinaryGrid φ L) (X.per (i + 1)) e.1) f / L
    refine ⟨W',fun e f => div_nonneg (hW _ _) hLpos.le,?_,?_⟩
    · intro e
      dsimp [W']
      rw [← Finset.sum_div]
      exact ((div_le_div_of_nonneg_right (hWs _) hLpos.le).trans
        ((div_le_iff₀ hLpos).mpr (by linarith)))
    · intro h e
      rw [hf, hgrid]
      exact (hWpred h).1 e.1 e.2

end SigmaModel.PinComparisonAux
