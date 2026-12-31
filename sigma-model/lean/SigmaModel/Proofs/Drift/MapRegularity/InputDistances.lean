module

public import SigmaModel.Proofs.Drift.MapRegularity.FoldLineEnvironment
public import SigmaModel.Proofs.Drift.MapRegularity.LineBound

/-!
# Comparing scalar and tensor input distances, L2341–2348.

The finite estimate only needs norms at h/4, so it can use
either the folded distance at h/2 or a multiple of the plane distance.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

theorem lineBound_mono {d m : ℕ} {X : Type} {dist : X → X → ℝ} {c C C' : ℝ}
    {δ δ' : ℝ≥0∞} (hC : C ≤ C') (hδ : δ ≤ δ')
    {D : ℝ → Fin 2 → DriftTensor d X m} (h : DriftCorrectionLineBound dist c C δ D) :
    DriftCorrectionLineBound dist c C' δ' D := by
  intro p
  exact ⟨(h p).1, fun j hj u hu => ((h p).2.1 j hj u hu).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) (pow_le_pow_left' hδ j)),
    (h p).2.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) hδ)⟩

theorem finite_variation_rate {X : Type} [AddCommGroup X] (P : Periods X)
    {d : ℕ} (T T' : DriftTensors d X) {h : ℝ} (hh : 0 < h) :
    let D := ∑ j ∈ ({2,4,6} : Finset ℕ),
      driftTensorNorm P.dist (h/2) (T.entry j - T'.entry j)
    driftTensorNorm P.dist (h/4) (T.entry 2 - T'.entry 2) ≤ D ∧
      driftTensorNorm P.dist (h/4) (T'.F - T.F) ≤ D ∧
      driftTensorNorm P.dist (h/4) (T'.G - T.G) ≤ D := by
  classical
  intro D
  obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
  have hf (m : ℕ) (hm : m ∈ ({2,4,6} : Finset ℕ)) [NeZero m] :
      driftTensorNorm P.dist (h/4) (T.entry m - T'.entry m) ≤ D :=
    (tensor_norm_rate_mono P.dist (hmetric X P).nonneg (by linarith : h/4 ≤ h/2) _).trans
      (Finset.single_le_sum (f := fun j => driftTensorNorm P.dist (h/2)
        (T.entry j - T'.entry j)) (fun _ _ => zero_le) hm)
  refine ⟨hf 2 (by decide), ?_, ?_⟩
  · rw [tensor_norm_neg P.dist (h/4)]
    exact hf 4 (by decide)
  · rw [tensor_norm_neg P.dist (h/4)]
    exact hf 6 (by decide)

theorem plane_distance_finite {d : ℕ} {h : ℝ} (_hh : 0 < h)
    {κ κ' : Lattice → ℝ} (hs : Summable (fun x => |κ x| * Real.exp (h * FreeStep.latticeSize x)))
    (hs' : Summable (fun x => |κ' x| * Real.exp (h * FreeStep.latticeSize x)))
    (A A' : DriftTensors d Lattice) {B : ℝ} (hB : 0 ≤ B)
    (hF : driftTensorNorm (fun x y => euclNorm (y-x)) h A.F ≤ ENNReal.ofReal B)
    (hF' : driftTensorNorm (fun x y => euclNorm (y-x)) h A'.F ≤ ENNReal.ofReal B)
    (hG : driftTensorNorm (fun x y => euclNorm (y-x)) h A.G ≤ ENNReal.ofReal B)
    (hG' : driftTensorNorm (fun x y => euclNorm (y-x)) h A'.G ≤ ENNReal.ofReal B) :
    driftStripNorm (κ-κ') h + driftTensorNorm (fun x y => euclNorm (y-x)) h (A.F-A'.F) +
      driftTensorNorm (fun x y => euclNorm (y-x)) h (A.G-A'.G) ≠ ∞ := by
  have hd : StripWeightedSummable h (κ-κ') := by
    unfold StripWeightedSummable
    exact DriftSchur.weighted_sub hs hs'
  have h₁ := strip_norm_finite hd
  have h₂ := (tensor_norm_sub_le _ h A.F A'.F hB hB hF hF').trans_lt ENNReal.ofReal_lt_top
  have h₃ := (tensor_norm_sub_le _ h A.G A'.G hB hB hG hG').trans_lt ENNReal.ofReal_lt_top
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h₁.ne, h₂.ne⟩, h₃.ne⟩

theorem folded_plane_variation {X : Type} [AddCommGroup X] (P : Periods X)
    {d : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    {κ κ' : Lattice → ℝ} (hs : Summable (fun x => |κ x| * Real.exp (h * FreeStep.latticeSize x)))
    (hs' : Summable (fun x => |κ' x| * Real.exp (h * FreeStep.latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (he' : ∀ x, κ' (-x) = κ' x)
    (A A' : DriftTensors d Lattice) (hK : A.K = convKer κ) (hK' : A'.K = convKer κ')
    (hF : IsDriftTensor h A.F) (hF' : IsDriftTensor h A'.F)
    (hG : IsDriftTensor h A.G) (hG' : IsDriftTensor h A'.G)
    (hD : driftStripNorm (κ-κ') h + driftTensorNorm (fun x y => euclNorm (y-x)) h (A.F-A'.F) +
      driftTensorNorm (fun x y => euclNorm (y-x)) h (A.G-A'.G) ≤ ENNReal.ofReal δ) :
    let T := A.fold P
    let T' := A'.fold P
    let δ' := ENNReal.ofReal (δ*foldLineFactor h)
    driftTensorNorm P.dist (h/4) (T.entry 2 - T'.entry 2) ≤ δ' ∧
      driftTensorNorm P.dist (h/4) (T'.F - T.F) ≤ δ' ∧
      driftTensorNorm P.dist (h/4) (T'.G - T.G) ≤ δ' := by
  intro T T' δ'
  have h₂ : driftStripNorm (κ-κ') h ≤ ENNReal.ofReal δ :=
    (le_add_right le_self_add).trans hD
  have h₄ : driftTensorNorm (fun x y => euclNorm (y-x)) h (A.F-A'.F) ≤ ENNReal.ofReal δ :=
    (le_add_right le_add_self).trans hD
  have h₆ : driftTensorNorm (fun x y => euclNorm (y-x)) h (A.G-A'.G) ≤ ENNReal.ofReal δ :=
    le_add_self.trans hD
  exact ⟨(folded_scalar_variation P hh hs hs' he he' hδ h₂ A A' hK hK').trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (foldLineFactor_scalar h) hδ)),
    (folded_higher_variation P hh hδ hF hF' h₄).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (foldLineFactor_four h) hδ)),
    (folded_higher_variation P hh hδ hG hG' h₆).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (foldLineFactor_six h) hδ))⟩

end SigmaModel.DriftMapRegularity


