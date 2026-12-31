module

public import SigmaModel.Proofs.Pin.Patch.ChartModel
public import SigmaModel.Proofs.Spin.Auxiliary.ChartJets

/-! PinPatchTensor, L4411: polynomial joint jets of the clipped arguments.
The variable representing the output is restricted to a compact set. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftFlatScore
open scoped RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def clipParams (V : E → Config (Coarse D) n)
    (p : E × (D.InputCoord → ℝ)) : ModelArgs D :=
  (ambientConfig (V p.1), fun x => D.chart.clip (V p.1) p.2 x)

theorem clip_eq (V : Config (Coarse D) n) (z : D.InputCoord → ℝ) (x : Fine D)
    (hs : 0 < Real.log D.strength) :
    D.chart.clip V z x = radius D • unitClip
      ((radius D)⁻¹ • spinProj (V (D.chart.parent x) : Amb n) (siteVector x z)) := by
  have he : (spinChartProject (V (D.chart.parent x)) z x : Amb n) =
      spinProj (V (D.chart.parent x) : Amb n) (siteVector x z) := by
    change spinProj _ (WithLp.toLp 2 (fun j => z (x,j))) = _
    congr 1
    ext j
    simp [siteVector_apply]
  unfold LiftChart.clip
  rw [show D.chart.strength = D.strength from rfl, clip_eq_unitClip _ _ hs]
  change ((radius D • unitClip ((radius D)⁻¹ •
    spinChartProject (V (D.chart.parent x)) z x) : Bg.SpinTangent _) : Amb n) = _
  simp only [unitClip_apply, Submodule.coe_smul, ← he]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem clipParams_bound (V : E → Config (Coarse D) n)
    (p : E × (D.InputCoord → ℝ)) (hs : 0 < Real.log D.strength) :
    clipParams D V p ∈ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 (2 * radius D) := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by simp [clipParams, ambientConfig]
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hR : 0 ≤ radius D := pow_nonneg hs.le _
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    change ‖D.chart.clip (V p.1) p.2 x‖ ≤ _
    rw [clip_eq D _ _ _ hs, norm_smul, Real.norm_of_nonneg hR, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_unitClip_le _) hR

theorem clipParams_jets (V : E → Config (Coarse D) n) (K : Set E) (hK : IsCompact K)
    (hV : ∀ w ∈ K, ContDiffAt ℝ (⊤ : ENat) (fun v => ambientConfig (V v)) w)
    (hs : 0 < Real.log D.strength) (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w ∈ K, ∀ z,
      LiftFlatScore.JetAt r (clipParams D V) (w,z) (B * (1 + ‖z‖) ^ r) := by
  classical
  let R := radius D
  have hR : 0 < R := pow_pos hs _
  obtain ⟨M,hM,hjet⟩ := LiftFlatScore.JetAt.compact (r := r) hK
    (fun w hw => (hV w hw).of_le (by simp))
  let fst := ContinuousLinearMap.fst ℝ E (D.InputCoord → ℝ)
  let snd := ContinuousLinearMap.snd ℝ E (D.InputCoord → ℝ)
  let A := M * (max 1 ‖fst‖) ^ r
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (le_max_left _ _))
  let P : Coarse D → (Coarse D → Amb n) →L[ℝ] Amb n :=
    fun j => ContinuousLinearMap.proj j
  let Z : Fine D → (E × (D.InputCoord → ℝ)) →L[ℝ] Amb n :=
    fun x => (siteVector x).comp snd
  let C := 1 + ∑ x : Fine D, ‖Z x‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hZ x : ‖Z x‖ ≤ C := (Finset.single_le_sum (fun x _ => norm_nonneg (Z x))
    (Finset.mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Mclip,hMclip,hclip⟩ := norm_iteratedFDeriv_unitClip (E := Amb n) r
  let Braw := C + 2 ^ r * (2 ^ r * A * C) * A
  let Bclip := R * r.factorial * Mclip * (max 1 (R⁻¹ * Braw)) ^ r
  let B := max A (max 1 Bclip)
  refine ⟨B, hA.trans (le_max_left _ _), fun w hw z => ?_⟩
  have hv : LiftFlatScore.JetAt r
      (fun p : E × (D.InputCoord → ℝ) => ambientConfig (V p.1)) (w,z) A := by
    have h := LiftFlatScore.JetAt.affine (x := (w,z)) fst 0
      (by simpa [fst] using hjet w hw :
        LiftFlatScore.JetAt r (fun v => ambientConfig (V v)) (0 + fst (w,z)) M)
    simpa [fst, A] using h
  have hVx (x : Fine D) : LiftFlatScore.JetAt r
      (fun p : E × (D.InputCoord → ℝ) => (V p.1 (D.chart.parent x) : Amb n)) (w,z) A := by
    have hh := hv.map (P (D.chart.parent x))
    have hn : ‖P (D.chart.parent x)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
      zero_le_one (fun v => by simpa [P] using norm_le_pi_norm v (D.chart.parent x))
    exact hh.mono (by simpa using mul_le_mul_of_nonneg_right hn hv.nonneg)
  have hz (x : Fine D) : LiftFlatScore.JetAt r (fun p : E × (D.InputCoord → ℝ) =>
      siteVector x p.2) (w,z) (C * (1 + ‖z‖)) := by
    let L : (D.InputCoord → ℝ) →L[ℝ] Amb n := siteVector x
    have h := LiftFlatScore.JetAt.affine (x := (w,z)) snd 0
      (by simpa [snd] using LiftFlatScore.JetAt.linear (r := r) L z :
        LiftFlatScore.JetAt r L (0 + snd (w,z)) (‖L‖ * max 1 ‖z‖))
    have hsnd : ‖snd‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun p => by simpa [snd] using norm_snd_le p)
    have hnorm : ‖L‖ ≤ C := by
      -- The norm of the projection-composed map equals the norm of the site map.
      have he : L = (Z x).comp (ContinuousLinearMap.inr ℝ E (D.InputCoord → ℝ)) := by
        ext v
        rfl
      rw [he]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hi : ‖ContinuousLinearMap.inr ℝ E (D.InputCoord → ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)
      exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans
        (by simpa using hZ x)
    rw [max_eq_left hsnd, one_pow, mul_one] at h
    have h' : LiftFlatScore.JetAt r (fun p : E × (D.InputCoord → ℝ) => siteVector x p.2)
        (w,z) (‖L‖ * max 1 ‖z‖) := by simpa [snd,L] using h
    exact h'.mono (mul_le_mul hnorm (max_le (by linarith [norm_nonneg z]) (by linarith))
      (by positivity) (by linarith))
  have hraw (x : Fine D) : LiftFlatScore.JetAt r
      (fun p : E × (D.InputCoord → ℝ) => spinProj (V p.1 (D.chart.parent x) : Amb n)
        (siteVector x p.2)) (w,z) (Braw * (1 + ‖z‖)) := by
    have hj := (hz x).sub (((hVx x).inner (hz x)).smul_fun (hVx x))
    convert hj using 1 <;> first | rfl | simp [Braw]; ring
  have hcl (x : Fine D) : LiftFlatScore.JetAt r (fun p : E × (D.InputCoord → ℝ) =>
      D.chart.clip (V p.1) p.2 x) (w,z) (Bclip * (1 + ‖z‖)^r) := by
    have h := (hraw x).smul R⁻¹
    have hunit : LiftFlatScore.JetAt r unitClip
        (R⁻¹ • spinProj (V w (D.chart.parent x) : Amb n) (siteVector x z)) Mclip :=
      ⟨(contDiff_unitClip r).contDiffAt, hclip _⟩
    have hh := (h.comp hunit).smul R
    have hnorm : ‖R‖ = R := Real.norm_of_nonneg hR.le
    have hnorm' : ‖R⁻¹‖ = R⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hR.le)
    rw [hnorm, hnorm'] at hh
    have hb : max 1 (R⁻¹ * (Braw * (1 + ‖z‖))) ≤
        max 1 (R⁻¹ * Braw) * (1 + ‖z‖) := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (le_add_of_nonneg_right (norm_nonneg _))
      · rw [← mul_assoc]
        gcongr
        exact le_max_right _ _
    have hfin := hh.mono (show R * (r.factorial * Mclip *
        (max 1 (R⁻¹ * (Braw * (1 + ‖z‖))))^r) ≤ Bclip * (1 + ‖z‖)^r by
      calc
        _ ≤ R * (r.factorial * Mclip *
            (max 1 (R⁻¹ * Braw) * (1 + ‖z‖))^r) := by gcongr
        _ = _ := by dsimp [Bclip]; rw [mul_pow]; ring)
    convert hfin using 1
    funext p
    exact clip_eq D _ _ _ hs
  have hp := SpinAuxPotential.jet_pi (by positivity : 0 ≤ Bclip * (1 + ‖z‖)^r) hcl
  have hpair := hv.pair hp
  have hB : 1 ≤ B := hA.trans (le_max_left _ _)
  refine hpair.mono (max_le ?_ ?_)
  · exact (le_max_left A _).trans (le_mul_of_one_le_right (zero_le_one.trans hB)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  · exact mul_le_mul_of_nonneg_right ((le_max_right 1 Bclip).trans (le_max_right A _))
      (by positivity)

end

end SigmaModel.PinPatch

