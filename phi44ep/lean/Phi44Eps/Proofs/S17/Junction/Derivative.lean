module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.FirstMoment.SpinMean
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.MeanDerivative.Tilt
import Phi44Eps.Proofs.S16.MeanDerivative.Main

/-! # The derivative of the remainder in a cell

The conditional mean of the linear part (line 7385) is a linear test of
`m_s`, by the tower law. Its derivative is the field covariance applied
to the test. This gives the identity at line 7428.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Junction

variable {M : ObsModel}

/-- The fast part has all the moments under a strictly finer law that it
has under the base law. At the same length the change of source is an
exponential tilt, and the fourth moment gives the second moment. -/
theorem fast_memLp (ha : M.IsAdmissible) {R s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R)
    (h q : M.Fld) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) :
    MemLp (M.fast (.ofReal R) h κ b) 2 (M.etaLaw (.ofReal s) q) := by
  have hb := MeanDeriv.isBase_ofReal ha (hs.trans_le hsR) h
  rcases hsR.lt_or_eq with hlt | rfl
  · exact NoiseLayer.memLp_of_finer ha hs hlt (ObsResponse.memLp_fast ha hb κ b) q
  · let Y := M.fast (.ofReal s) h κ b
    have hY₀ : Measurable Y := by
      change Measurable (M.centred (.ofReal s) h b - M.slow (.ofReal s) h κ b)
      exact (by unfold ObsModel.centred ObsModel.obs dotProduct; fun_prop : Measurable (M.centred (.ofReal s) h b)).sub
        (Lp.stronglyMeasurable (M.slowPair (.ofReal s) h κ b).fst).measurable
    have hY : MemLp Y 4 (M.etaLaw (.ofReal s) h) := by
      obtain ⟨-, h1, h2⟩ := slowPartMoments M ha _ h hb κ hκ b 4 (by norm_num) (by norm_num)
      exact h1.trans_lt (ENNReal.mul_lt_top (by norm_num) h2)
    let μ := M.fieldEtaLaw (.ofReal s) h
    let A := (M.θ • M.mobility (.ofReal s))⁻¹
    let w : M.Fld × M.Fld → ℝ := fun p => (A *ᵥ (q - h)) ⬝ᵥ p.2
    have htilt (r : M.Fld) : M.fieldEtaLaw (.ofReal s) (h + r) = μ.tilted (fun p => (A *ᵥ r) ⬝ᵥ p.2) :=
      MeanDeriv.fieldEtaLaw_add ha hb (MeanDeriv.isBase_ofReal ha hs _)
    have he (r : M.Fld) : Integrable (fun p => Real.exp ((A *ᵥ r) ⬝ᵥ p.2)) μ := by
      by_contra hn
      have e := htilt r
      rw [tilted_of_not_integrable hn] at e
      exact (MeanDeriv.isProbabilityMeasure_fieldEtaLaw ha (.ofReal s) (h + r)).ne_zero _ e
    have hw : MemLp (fun p => Real.exp (w p)) 2 μ := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).2
      refine (he (2 • (q - h))).congr (.of_forall fun p => ?_)
      dsimp [w]
      rw [Matrix.mulVec_smul, smul_dotProduct, ← Real.exp_nat_mul]
      norm_num [nsmul_eq_mul]
    have hYpair : MemLp (fun p : M.Fld × M.Fld => Y p.2) 4 μ :=
      (memLp_map_measure_iff hY₀.aestronglyMeasurable measurable_snd.aemeasurable).1 hY
    have hYs : MemLp (fun p : M.Fld × M.Fld => Y p.2 ^ 2) 2 μ := by
      have : ENNReal.HolderTriple 4 4 2 := ⟨by
        rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
      have hmul : MemLp ((fun p : M.Fld × M.Fld => Y p.2) * fun p => Y p.2) 2 μ := hYpair.mul hYpair
      exact hmul.ae_eq (.of_forall fun p => by simp only [Pi.mul_apply, pow_two])
    have hprod := hw.integrable_mul hYs
    have htiltq := htilt (q - h)
    rw [add_sub_cancel] at htiltq
    have hq : MemLp (fun p : M.Fld × M.Fld => Y p.2) 2 (M.fieldEtaLaw (.ofReal s) q) := by
      apply (memLp_two_iff_integrable_sq (hY₀.comp measurable_snd).aestronglyMeasurable).2
      rw [htiltq]
      exact (integrable_tilted_iff (he (q - h)) _).2 hprod
    exact (memLp_map_measure_iff hY₀.aestronglyMeasurable measurable_snd.aemeasurable).2 hq

private theorem mean_as_integral (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s)
    (q a : M.Fld) :
    ∫ η, a ⬝ᵥ M.mean (.ofReal M.s₀) η ∂M.etaLaw (.ofReal s) q = a ⬝ᵥ M.mean (.ofReal s) q := by
  have hb := MeanDeriv.isBase_ofReal ha hs q
  have hP := ObsForm.isProbabilityMeasure_etaLaw ha (.ofReal s) q
  have hPpair := MeanDeriv.isProbabilityMeasure_fieldEtaLaw ha (.ofReal s) q
  have he (η : M.Fld) (x : TorusSite M.N) : M.mean (.ofReal M.s₀) η x = FirstMoment.spinMean M x η := by
    rw [ObsModel.mean, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal ha.s₀_pos]
    rfl
  have hx (x : TorusSite M.N) : ∫ η, M.mean (.ofReal M.s₀) η x ∂M.etaLaw (.ofReal s) q = M.mean (.ofReal s) q x := by
    simp only [he, FirstMoment.spinMean]
    rw [← MeanDeriv.integral_fieldEtaLaw ha hb ((MeanDeriv.memLp_fst ha (.ofReal s) q x).integrable one_le_two)]
    rw [ObsModel.mean, fieldMean, ← MeanDeriv.map_fst_fieldEtaLaw ha]
    exact (integral_map measurable_fst.aemeasurable (f := fun φ : M.Fld => φ x) (continuous_apply x).aestronglyMeasurable).symm
  simp only [dotProduct]
  rw [integral_finsetSum _ (fun x _ => by simp only [he]; exact ((FirstMoment.memLp_spinMean ha hb x).integrable one_le_two).const_mul _)]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, hx]

/-- The mean of the linear part at any observation above `s₀`. -/
theorem mean_linearPart (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s)
    (R : ℝ) (h u q : M.Fld) :
    (∫ η, M.linearPart R h u η ∂M.etaLaw (.ofReal s) q) =
      (M.smooth R *ᵥ u) ⬝ᵥ M.mean (.ofReal s) q -
      ∫ η, (M.smooth R *ᵥ u) ⬝ᵥ M.mean (.ofReal M.s₀) η ∂M.etaLaw (.ofReal R) h := by
  have hb := MeanDeriv.isBase_ofReal ha hs q
  have hP := ObsForm.isProbabilityMeasure_etaLaw ha (.ofReal s) q
  unfold ObsModel.linearPart
  rw [integral_sub, mean_as_integral ha hs, integral_const, probReal_univ, one_smul]
  · simp only [dotProduct]
    apply integrable_finsetSum
    intro x _
    have he (η : M.Fld) : M.mean (.ofReal M.s₀) η x = FirstMoment.spinMean M x η := by
      rw [ObsModel.mean, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal ha.s₀_pos]
      rfl
    simp only [he]
    exact ((FirstMoment.memLp_spinMean ha hb x).integrable one_le_two).const_mul _
  · exact integrable_const _

/-- Square integrability of the linear part at any observation above `s₀`. -/
theorem memLp_linearPart (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s)
    (R : ℝ) (h u q : M.Fld) : MemLp (M.linearPart R h u) 2 (M.etaLaw (.ofReal s) q) := by
  have hb := MeanDeriv.isBase_ofReal ha hs q
  have hP := ObsForm.isProbabilityMeasure_etaLaw ha (.ofReal s) q
  unfold ObsModel.linearPart
  apply MemLp.sub _ (memLp_const _)
  simp only [dotProduct]
  apply memLp_finsetSum
  intro x _
  have he (η : M.Fld) : M.mean (.ofReal M.s₀) η x = FirstMoment.spinMean M x η := by
    rw [ObsModel.mean, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal ha.s₀_pos]
    rfl
  simp only [he]
  exact (FirstMoment.memLp_spinMean ha hb x).const_mul _

/-- The source derivative of a linear test of the mean of the field. -/
theorem gradient_mean (ha : M.IsAdmissible) {s : ℝ} (_hs : M.s₀ < s) (a q : M.Fld) :
    DifferentiableAt ℝ (fun k => a ⬝ᵥ M.mean (.ofReal s) k) q ∧
      spinGradient (fun k => a ⬝ᵥ M.mean (.ofReal s) k) q = M.covAt (.ofReal s) q *ᵥ a := by
  have h0 (k : M.Fld) (x : TorusSite M.N) : MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw (.ofReal s) k) := by
    rw [← MeanDeriv.map_fst_fieldEtaLaw ha]
    exact (memLp_map_measure_iff (continuous_apply x).aestronglyMeasurable measurable_fst.aemeasurable).2 (MeanDeriv.memLp_fst ha _ k x)
  have h1 (k : M.Fld) : MemLp (fun φ : M.Fld => a ⬝ᵥ φ) 2 (M.spinLaw (.ofReal s) k) :=
    memLp_finsetSum _ fun x _ => (h0 k x).const_mul (a x)
  have e : (fun k => a ⬝ᵥ M.mean (.ofReal s) k) = fun k => ∫ φ, a ⬝ᵥ φ ∂M.spinLaw (.ofReal s) k := by
    funext k
    have hPk := MeanDeriv.isProbabilityMeasure_spinLaw ha (.ofReal s) k
    simp only [ObsModel.mean, fieldMean, dotProduct]
    rw [integral_finsetSum _ fun x _ => ((h0 k x).integrable one_le_two).const_mul (a x)]
    exact Finset.sum_congr rfl fun x _ => (integral_const_mul _ _).symm
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw ha (.ofReal s) q
  rw [e]
  obtain ⟨hd, hg⟩ := MeanDeriv.differentiableAt_mean (μ := M.spinLaw (.ofReal s)) (h := q)
      (MeanDeriv.isProbabilityMeasure_spinLaw ha _) (A := 1) (by simp) (Y := id) measurable_id
      (fun k => MeanDeriv.spinLaw_add ha _ q k) (h1 q)
  refine ⟨hd, ?_⟩
  rw [hg, Matrix.transpose_one, Matrix.one_mulVec]
  funext x
  simp only [dotProduct, Matrix.mulVec, id_eq]
  rw [covariance_fun_sum_right (X := fun y φ => a y * φ y) (fun y => (h0 q y).const_mul (a y)) (h0 q x)]
  exact Finset.sum_congr rfl fun y _ => by rw [covariance_const_mul_right, mul_comm]; rfl

/-- Formula (e.junc.dF), including the global differentiability required
by the statement of the cell estimate. -/
theorem cellDerivative (ha : M.IsAdmissible) (J : JunctionConstants) (T : ℝ)
    {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ M.farLength J T κ)
    (h u : M.Fld) :
    let R := M.farLength J T κ
    let b := M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u
    Differentiable ℝ (fun q => ∫ η, M.cellRemainder J T κ h u η ∂M.etaLaw (.ofReal s) q) ∧
    ∀ q, M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q =
      M.covAt (.ofReal s) q *ᵥ (M.smooth R *ᵥ u) -
      M.length (.ofReal T) κ ^ (-M.α) • M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) q := by
  dsimp only
  let R := M.farLength J T κ
  let b := M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u
  let Y := M.fast (.ofReal R) h κ b
  let a := M.smooth R *ᵥ u
  let c := M.length (.ofReal T) κ ^ (-M.α)
  let C := ∫ η, a ⬝ᵥ M.mean (.ofReal M.s₀) η ∂M.etaLaw (.ofReal R) h
  have hY (q : M.Fld) := fast_memLp ha hs hsR h q hκ b
  have e : (fun q => ∫ η, M.cellRemainder J T κ h u η ∂M.etaLaw (.ofReal s) q) =
      fun q => (a ⬝ᵥ M.mean (.ofReal s) q - C) - c * ∫ η, Y η ∂M.etaLaw (.ofReal s) q := by
    funext q
    have hPq := ObsForm.isProbabilityMeasure_etaLaw ha (.ofReal s) q
    have hq := (memLp_linearPart ha hs R h u q).integrable one_le_two
    change (∫ η, M.linearPart R h u η - c * Y η ∂M.etaLaw (.ofReal s) q) = _
    rw [integral_sub hq (((hY q).integrable one_le_two).const_mul c), integral_const_mul, mean_linearPart ha hs]
  have hd (q : M.Fld) := (gradient_mean ha hs a q).1
  have hf (q : M.Fld) := ((meanDerivative M ha s q hs).2.1 Y (hY q)).1
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [e]
    exact ((hd q).sub_const C).sub ((hf q).const_mul c)
  · unfold ObsModel.meanGrad
    rw [e]
    funext x
    have eg := congrFun (gradient_mean ha hs a q).2 x
    unfold spinGradient at eg ⊢
    change (fderiv ℝ ((fun k => a ⬝ᵥ M.mean (.ofReal s) k - C) - (fun k => c * ∫ η, Y η ∂M.etaLaw (.ofReal s) k)) q) (Pi.single x 1) = _
    rw [fderiv_sub ((hd q).sub_const C) ((hf q).const_mul c), fderiv_sub_const, fderiv_const_mul (hf q)]
    simp only [sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
    rw [eg]

end Phi44Eps.Proofs.Junction
