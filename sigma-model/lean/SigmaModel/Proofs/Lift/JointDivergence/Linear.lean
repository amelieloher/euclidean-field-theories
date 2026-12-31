module

public import SigmaModel.Proofs.Lift.InverseSource.ChartParameter
public import SigmaModel.Proofs.Lift.InverseSource.MeanWeights
public import SigmaModel.Proofs.Lift.GaussianBounds.Covariance
public import SigmaModel.Proofs.Lift.Flat.Linear
public import SigmaModel.Proofs.Lift.Chart.Precision
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Lift.FlatScore.Model
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Spin.Linear.Window

/-!
# Uniform common-frame linear and covariance data
For LiftJointDivergence, L3881–L3888 and L4052. All constants in this
file precede the inverse order and the supplied local remainder.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open Filter Set
namespace SigmaModel.LiftJointDivergenceProof

open Bg Matrix LiftInverseSource
open LiftFlatScore (JetAt)

noncomputable section

private theorem row_mulVec_bound {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (v : J → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i, ∑ j, |A i j| ≤ B) :
    ‖A *ᵥ v‖ ≤ B * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ ∑ j, |A i j| * ‖v j‖ := by
      simpa only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, abs_mul] using
        norm_sum_le Finset.univ (fun j => A i j * v j)
    _ ≤ ∑ j, |A i j| * ‖v‖ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact hA i

private theorem absolute_row {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (d : I → J → ℝ) {a B : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (hA : KernelLe d a A B B) :
    ∀ i, ∑ j, |A i j| ≤ B := by
  intro i
  have h := (hA.1 i).2
  rw [tsum_fintype] at h
  exact (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (abs_nonneg (A i j))
    (Real.one_le_exp (mul_nonneg ha (hd i j)))).trans (by simpa [Real.norm_eq_abs] using h)

private theorem norm_of_rows {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| ≤ K) : ‖A‖ ≤ K := by
  exact (Matrix.norm_le_iff hK).mpr fun i j => by
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (A i j))
      (Finset.mem_univ j)).trans (hrow i)

variable {n L : ℕ} [NeZero L]

private theorem flatDrift_jet (D : LiftStepData n L) (e : Sph n)
    {F : FormClass} (hF : IsForm F D.form) (s : ℝ) (hs : 1 ≤ s)
    (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ s ^ 45) :
    JetAt 4 (D.chart.flatDrift e D.fullKinetic) w
      (n * max 1 F.upper * s ^ 45) := by
  classical
  let A := D.chart.tangent (fun _ => e)
  let K := Matrix.of (spinCovCoords n D.fullKinetic)
  let P := copyMatrix (n := n) D.chart.parent
  let R := (A * K * P).mulVecLin.toContinuousLinearMap
  have hR (v : D.OutputCoord → ℝ) : ‖R v‖ ≤ n * max 1 F.upper * ‖v‖ := by
    have hA (i : D.InputCoord) : ∑ j, |A i j| ≤ n := by
      simpa [A] using tangent_weight D.chart e (fun _ => 1) (fun _ => zero_le_one) i
    have hK (i : D.InputCoord) : ∑ j, |K i j| ≤ max 1 F.upper := by
      have h := absolute_row D.fullKinetic ((liftAux L D.strength).per 0).dist
        F.rate_pos.le (Tools.dist_nonneg _) (fullKinetic_weighted D hF) i.1
      calc
        _ = ∑ y, |D.fullKinetic i.1 y| := by
          change ∑ j, |spinCovCoords n D.fullKinetic i j| = _
          simpa only [mul_one] using spinCovCoords_weight (n := n) D.fullKinetic (fun _ => 1) i
        _ ≤ _ := h.trans (le_max_right _ _)
    have hP (i : D.InputCoord) : ∑ j, |P i j| ≤ 1 := by
      simpa [P] using (copyMatrix_weight D.chart.parent (fun _ => 1) i).le
    change ‖(A * K * P) *ᵥ v‖ ≤ _
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    calc
      _ ≤ n * ‖K *ᵥ (P *ᵥ v)‖ := row_mulVec_bound A _ (by positivity) hA
      _ ≤ n * (max 1 F.upper * ‖P *ᵥ v‖) :=
        mul_le_mul_of_nonneg_left (row_mulVec_bound K _ (by positivity) hK) (by positivity)
      _ ≤ n * (max 1 F.upper * (1 * ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (row_mulVec_bound P _ zero_le_one hP) (by positivity))
          (by positivity)
      _ = _ := by ring
  have hRn : ‖R‖ ≤ n * max 1 F.upper :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hR
  have he : D.chart.flatDrift e D.fullKinetic = R := by
    funext z
    change _ = (A * K * P) *ᵥ z
    rw [← mulVec_mulVec, ← mulVec_mulVec, show P *ᵥ z =
      (fun i => z (D.chart.parent i.1, i.2)) from copyMatrix_mulVec _ _]
    rfl
  rw [he]
  refine (JetAt.linear R w).mono ?_
  calc
    _ ≤ (n * max 1 F.upper) * max 1 ‖w‖ := by gcongr
    _ ≤ _ := by gcongr; exact max_le (one_le_pow₀ hs) hw

private theorem frame_rows (D : LiftStepData n L) (e : Sph n)
    (V : Config (LiftFlatScore.Coarse D) n)
    (hV : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n)) :
    let R := D.chart.commonFrame e V
    (∀ i, ∑ j, |R i j| ≤ (n : ℝ)) ∧ (∀ i, ∑ j, |Rᵀ i j| ≤ (n : ℝ)) := by
  classical
  intro R
  have he (x : LiftFlatScore.Fine D) (i j : Fin n) :
      |spinMatrix (shortestRotation e (V (D.chart.parent x))) i j| ≤ 1 := by
    have h := PiLp.norm_apply_le
      (shortestRotation (e : Amb n) (V (D.chart.parent x)) (EuclideanSpace.single j 1)) i
    rw [(ShortestRotation.proof n e (V (D.chart.parent x)) (hV x)).1] at h
    simpa [spinMatrix] using h
  constructor
  · intro i
    rw [Fintype.sum_prod_type]
    simp only [R, LiftChart.commonFrame, Matrix.of_apply,
      apply_ite, abs_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    exact (Finset.sum_le_sum fun j _ => he _ _ _).trans_eq (by simp)
  · intro i
    rw [Fintype.sum_prod_type]
    simp only [R, Matrix.transpose_apply, LiftChart.commonFrame, Matrix.of_apply,
      apply_ite, abs_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    exact (Finset.sum_le_sum fun j _ => he _ _ _).trans_eq (by simp)

private theorem common_linear_jets (D : LiftStepData n L) (e : Sph n)
    {F : FormClass} (hform : IsForm F D.form) (s : ℝ) (hs : 1 ≤ s)
    (hgeom : |spinNoise D.strength| * n * s ^ 60 < 1)
    (K a K₁ : ℝ) (d : ℕ) (hK : 0 < K) (ha : 0 < a)
    (hprec : ∀ V, KernelLe
      (fun i j : D.InputCoord => ((liftAux L D.strength).per 0).dist i.1 j.1) a
      (D.chart.precision V) K K)
    (hsmall : K₁ * D.strength⁻¹ * s ^ d ≤ 1)
    (hflatH : LiftJetLe 4 {w | ‖w‖ ≤ s ^ 45} (K₁ * D.strength⁻¹ * s ^ d)
      (fun w => commonPrecision D.chart e w - D.chart.flatPrecision e D.fullKinetic))
    (hflatL : LiftJetLe 4 {w | ‖w‖ ≤ s ^ 45} (K₁ * D.strength⁻¹ * s ^ d)
      (fun w => commonLinear D.chart e w - D.chart.flatDrift e D.fullKinetic w))
    (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ s ^ 45) :
    JetAt 4 (commonPrecision D.chart e) w (K+2) ∧
      JetAt 4 (commonLinear D.chart e) w ((n * max 1 F.upper + 1) * s ^ 45) := by
  let H := commonPrecision D.chart e
  let linear := commonLinear D.chart e
  let B₁ := n * max 1 F.upper + 1
  have hdom := outputDomain_of_norm D.chart e
    (hw.trans (pow_le_pow_right₀ hs (by omega : 45 ≤ 60))) hgeom
  let H₀ := D.chart.flatPrecision e D.fullKinetic
  let l₀ := D.chart.flatDrift e D.fullKinetic
  have hHdiff (v : D.OutputCoord → ℝ) (hv : ‖v‖ ≤ s ^ 45) :
      JetAt 4 (fun v => H v - H₀) v 1 := by
    have hdom' := outputDomain_of_norm D.chart e
      (hv.trans (pow_le_pow_right₀ hs (by omega : 45 ≤ 60))) hgeom
    refine ⟨((commonPrecision_smooth_at D.chart e hdom').of_le
      (by simp)).sub contDiffAt_const, fun j hj => ?_⟩
    exact (hflatH.2 j hj v hv).trans hsmall
  have hl₀ := flatDrift_jet D e hform s hs w hw
  have hldiff : JetAt 4 (fun v => linear v - l₀ v) w 1 :=
    ⟨((commonLinear_smooth_at D.chart e hdom).of_le (by simp)).sub hl₀.smooth,
      fun j hj => (hflatL.2 j hj w hw).trans hsmall⟩
  have hH0 : ‖H₀‖ ≤ K + 1 := by
    have hH := hHdiff 0 (by simp; positivity)
    have h := hH.norm_le 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at h
    change ‖commonPrecision D.chart e 0 - H₀‖ ≤ 1 at h
    rw [commonPrecision_zero] at h
    let P := D.chart.precision (fun _ => e)
    let d₀ := fun i j : D.InputCoord => ((liftAux L D.strength).per 0).dist i.1 j.1
    have hrow : ∀ i : D.InputCoord, ∑ j, |P i j| ≤ K :=
      absolute_row P d₀ ha.le (fun i j => Tools.dist_nonneg _ _ _) (hprec (fun _ => e))
    have hnorm : ‖P‖ ≤ K := norm_of_rows P hK.le hrow
    calc
      _ ≤ ‖D.chart.precision (fun _ => e)‖ +
          ‖D.chart.precision (fun _ => e) - H₀‖ := by
        change ‖H₀‖ ≤ ‖P‖ + ‖P - H₀‖
        calc
          _ = ‖P + (H₀ - P)‖ := by congr 1; abel
          _ ≤ ‖P‖ + ‖H₀ - P‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev H₀ P]
      _ ≤ _ := add_le_add hnorm h
  have hHj : JetAt 4 H w (K+2) := by
    have hj := (hHdiff w hw).add ((JetAt.const 4 H₀ w).mono hH0)
    refine (hj.congr (Eventually.of_forall fun v => ?_)).mono (by ring_nf; exact le_rfl)
    change H v = H v - H₀ + H₀
    abel
  have hlj : JetAt 4 linear w (B₁ * s ^ 45) := by
    have hj := hldiff.add hl₀
    refine (hj.congr (Eventually.of_forall fun v => ?_)).mono ?_
    · change linear v = linear v - l₀ v + l₀ v
      abel
    · dsimp [B₁]
      nlinarith [show 1 ≤ s ^ 45 from one_le_pow₀ hs]
  exact ⟨hHj, hlj⟩

private theorem common_mean_bound (D : LiftStepData n L) (e : Sph n)
    (s C K' B₁ : ℝ) (hK' : 0 ≤ K') (_hB₁ : 0 ≤ B₁)
    (w : D.OutputCoord → ℝ) (hdom : w ∈ outputDomain D.chart e)
    (hlin : ‖commonLinear D.chart e w‖ ≤ B₁ * s ^ 45)
    (hProw : ∀ i : D.InputCoord, ∑ j,
      |liftGaussianCov s C (D.chart.precision (D.chart.outputAt e w)) i j| ≤ K') :
    ‖liftGaussianMean (liftGaussianCov s C (commonPrecision D.chart e w))
      (commonLinear D.chart e w)‖ ≤ (n*n*K'*B₁) * s ^ 45 := by
  let H := commonPrecision D.chart e
  let linear := commonLinear D.chart e
  let V := D.chart.outputAt e w
  let R := D.chart.commonFrame e V
  let P := liftGaussianCov s C (D.chart.precision V)
  have hor := commonFrame_orthogonal D.chart e V
    (fun x => lt_of_lt_of_le (by norm_num) (output_inner_nonneg D.chart e hdom _))
  have hrows := frame_rows D e V
    (fun x => lt_of_lt_of_le (by norm_num) (output_inner_nonneg D.chart e hdom _))
  have hR : Rᵀ * R = 1 := by
    convert hor.1 using 1
    ext i j
    simp [Matrix.one_apply]
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have hconj : liftGaussianCov s C (H w) = Rᵀ * P * R :=
    covariance_conjugate s C (D.chart.precision V) R hR hR'
  change ‖liftGaussianMean (liftGaussianCov s C (H w)) (linear w)‖ ≤ _
  rw [liftGaussianMean, hconj, norm_neg, ← mulVec_mulVec, ← mulVec_mulVec]
  calc
    _ ≤ n * ‖P *ᵥ (R *ᵥ linear w)‖ :=
      row_mulVec_bound Rᵀ _ (by positivity) hrows.2
    _ ≤ n * (K' * ‖R *ᵥ linear w‖) :=
      mul_le_mul_of_nonneg_left (row_mulVec_bound P _ hK' hProw) (by positivity)
    _ ≤ n * (K' * (n * ‖linear w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (row_mulVec_bound R _ (by positivity) hrows.1) hK') (by positivity)
    _ ≤ n * (K' * (n * (B₁ * s ^ 45))) := by gcongr
    _ = _ := by ring

/-- Uniform data for the inverse on the common output box. -/
theorem common_linear_data (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ)
    (F : FormClass) (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ B b₀ : ℝ, 1 ≤ B ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength →
        D.grid = ordinaryGrid φ L → D.grid.IsRegular A → IsForm F D.form →
        D.grid.IsCovariance D.form D.covariance →
        (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
        let s := Real.log D.strength
        (Fintype.card D.InputCoord : ℝ) ≤ B * s ^ 80 ∧
        ∀ (e : Sph n) (w : D.OutputCoord → ℝ), ‖w‖ ≤ s ^ 45 →
          let H := commonPrecision D.chart e
          let linear := commonLinear D.chart e
          MatrixInSpectralInterval c C (H w) ∧
          JetAt 4 H w (B * s ^ 45) ∧ JetAt 4 linear w (B * s ^ 45) ∧
          ‖liftGaussianMean (liftGaussianCov s C (H w)) (linear w)‖ ≤ B * s ^ 45 := by
  obtain ⟨c', C', a, K, T, _, _, ha, hK, hT, hchart⟩ := LiftChart.proof n hn φ A F L hL
  obtain ⟨a', K', _, ha', hK', _, hcov⟩ :=
    LiftGaussianCovBounds.proof c C a K (16*n+1) hc hcC ha hK (by positivity)
  obtain ⟨K₁, T₁, d, hK₁, hT₁, hflat⟩ := LiftFlatLinear.proof n hn φ A F L hL
  have hev : ∀ᶠ b : ℝ in atTop, K₁ * b⁻¹ * Real.log b ^ d ≤ 1 ∧
      |spinNoise b| * n * Real.log b ^ 60 < 1 := by
    obtain ⟨Tg, hTg, hg⟩ := SpinLinearBounds.eventual_noise_log_pow_small 60
      (ε := (2 * (n+1 : ℝ))⁻¹) (by positivity)
    filter_upwards [LocScore.logPower_eventually_le (d : ℝ) (a := 1)
      zero_lt_one (inv_pos.mpr hK₁), eventually_ge_atTop Tg] with b hb hbg
    have hb' : 0 < b := by linarith
    have h := hg b hbg
    have hg' : 0 ≤ spinNoise b := by unfold spinNoise; positivity
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_natCast, Real.rpow_one] at hb
      calc
        _ ≤ K₁ * b⁻¹ * (K₁⁻¹ * b) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 1 := by field_simp
    · rw [abs_of_nonneg hg', mul_comm (spinNoise b) (n : ℝ), mul_assoc]
      calc
        _ ≤ (n : ℝ) * (2 * (n+1 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)
        _ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hev
  let B₁ := n * max 1 F.upper + 1
  let B := 1 + K + 2 + B₁ + n * n * K' * B₁
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  have hBK : K ≤ B := by dsimp [B]; linarith [show 0 ≤ n*n*K'*B₁ by positivity]
  have hB : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ n*n*K'*B₁ by positivity]
  refine ⟨B, max T (max T₁ T₂), hB,
    hT.trans_le (le_max_left _ _), ?_⟩
  intro D hD hg hreg hform hfree hspec s
  have hD₀ := (le_max_left T (max T₁ T₂)).trans hD
  have hD₁ := ((le_max_left T₁ T₂).trans (le_max_right T _)).trans hD
  have hD₂ := ((le_max_right T₁ T₂).trans (le_max_right T _)).trans hD
  have hb : 0 < D.strength := (Real.exp_pos 1).trans (hT.trans_le hD₀)
  have hs : 1 ≤ s := (Real.le_log_iff_exp_le hb).mpr (hT.le.trans hD₀)
  obtain ⟨hsmall, hgeom⟩ := hT₂ D.strength hD₂
  obtain ⟨hcard,hclip,hprec⟩ := hchart D hD₀ hg hreg hform hfree
  refine ⟨hcard.trans (mul_le_mul_of_nonneg_right hBK (by positivity)), ?_⟩
  intro e w hw H linear
  have hdom := outputDomain_of_norm D.chart e
    (hw.trans (pow_le_pow_right₀ hs (by omega : 45 ≤ 60))) hgeom
  have hHspec : MatrixInSpectralInterval c C (H w) :=
    commonPrecision_spectrum D.chart e hspec hdom
  have hf := hflat D hD₁ hg hreg hform hfree e
  obtain ⟨hHj, hlj⟩ := common_linear_jets D e hform s hs hgeom K a K₁ d hK ha
    (fun V => (hprec V).2) hsmall hf.1 hf.2 w hw
  let V := D.chart.outputAt e w
  let P := liftGaussianCov s C (D.chart.precision V)
  let dist := fun i j : D.InputCoord => (liftAux L D.strength).per 0 |>.dist i.1 j.1
  obtain ⟨hP, hker, _⟩ := hcov dist (D.chart.precision V)
    (fun i j => ⟨Tools.dist_nonneg _ _ _, Tools.dist_symm _ _ _⟩)
    (fun i => le_antisymm
      ((ObsTorus.dist_le ((liftAux L D.strength).per 0) (z := 0) (by simp)).trans_eq
        (by simp [euclNorm])) (Tools.dist_nonneg _ _ _))
    (fun i j k => Tools.dist_triangle _ _ _ _)
    (fun i r => (coord_ball_count ((liftAux L D.strength).per 0) n i r).trans
      (by gcongr; linarith))
    (hspec V) (hprec V).2 s hs
  have hProw := absolute_row P dist ha'.le (fun i j => Tools.dist_nonneg _ _ _) hker
  have hmean := common_mean_bound D e s C K' B₁ hK'.le hB₁.le w hdom
    (by simpa using hlj.norm_le 0 (by decide)) hProw
  refine ⟨hHspec, hHj.mono ?_, hlj.mono ?_, hmean.trans ?_⟩
  · have h : K+2 ≤ B := by dsimp [B]; linarith [show 0 ≤ n*n*K'*B₁ by positivity]
    exact h.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs))
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [B]
    linarith [show 0 ≤ n*n*K'*B₁ by positivity]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [B]
    linarith

end

end SigmaModel.LiftJointDivergenceProof
