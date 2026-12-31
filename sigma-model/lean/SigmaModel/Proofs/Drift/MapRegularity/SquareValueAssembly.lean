module

public import SigmaModel.Proofs.Drift.MapRegularity.SquareCorrectionLimit
public import SigmaModel.Proofs.Drift.MapRegularity.FoldLineEnvironment

/-!
# Pointwise square correction limits for an affine input line, L2302 and L2343.

Folding commutes with the affine combination, and the scalar covariance
and prediction have pointwise limits at the same lifted block positions.
-/

public section

open Filter
open scoped Topology Matrix ENNReal

namespace SigmaModel.DriftMapRegularity

theorem square_mix_value_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag) {d m : ℕ}
    {h a B M : ℝ} (hh : 0 < h) (ha : 0 < a) (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hscale : a*6 ≤ h/4*(ordinaryGrid φ L).side)
    (A A' : DriftTensors d Lattice) {κ κ' : Lattice → ℝ}
    (hK : A.K = convKer κ) (hK' : A'.K = convKer κ')
    (hκ : Summable (fun x => |κ x|)) (hκ' : Summable (fun x => |κ' x|))
    (hF : IsDriftTensor h A.F) (hF' : IsDriftTensor h A'.F)
    (hG : IsDriftTensor h A.G) (hG' : IsDriftTensor h A'.G)
    (hbF : driftTensorNorm (fun x y => euclNorm (y-x)) h A.F ≤ ENNReal.ofReal B)
    (hbF' : driftTensorNorm (fun x y => euclNorm (y-x)) h A'.F ≤ ENNReal.ofReal B)
    (hbG : driftTensorNorm (fun x y => euclNorm (y-x)) h A.G ≤ ENNReal.ofReal B)
    (hbG' : driftTensorNorm (fun x y => euclNorm (y-x)) h A'.G ≤ ENNReal.ofReal B)
    (u : ℝ) (hu : u ∈ Set.Icc (-1) 2) {C₀ : Lattice → Lattice → ℝ}
    (hC₀ : (ordinaryGrid φ L).IsCovariance (scalarMix κ κ' u) C₀)
    {a₀ R : ℝ} (ha₀ : 0 < a₀) (hR : 0 ≤ R)
    (hCb : ∀ x y, |C₀ x y| ≤ R * Real.exp (-a₀ * euclNorm (y-x)))
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) (p : Fin 2) :
    let g := ordinaryGrid φ L
    let P (q : ℕ) := Periods.square (L*(q+3)) (L*(q+3))
    let Q (q : ℕ) := Periods.square (q+3) (q+3)
    let Qm (q : ℕ) := driftAverageMatrix g (P q) (Q q)
    let T (q : ℕ) := (A.fold (P q)).mix (A'.fold (P q)) u
    let C (q : ℕ) : Matrix (Site (L*(q+3)) (L*(q+3))) (Site (L*(q+3)) (L*(q+3))) ℝ :=
      (Matrix.of (T q).K + (Qm q)ᵀ * Qm q)⁻¹
    let Pr (q : ℕ) := C q * (Qm q)ᵀ
    let site (q : ℕ) := ObsEnergy.blockSiteEquiv hg.lawful (ObsFold.square_coarse φ L (q+3))
    (∀ q, (C q).PosSemidef) →
    (∀ q x y k l, |C q (site q (x,k)) (site q (y,l))| ≤
      M * Real.exp (-a * (Q q).dist x y)) →
    (∀ q x y k, |Pr q (site q (x,k)) y| ≤ M * Real.exp (-a * (Q q).dist x y)) →
    ∃ V, Tendsto (fun q => let D := driftFiniteCorrections (Qm q) (T q) (m+1)
      (if p = 0 then D.1 else D.2) ((Q q).proj ∘ I) w) atTop (𝓝 V) := by
  intro g P Q Qm T C Pr site hPSD hbC hbPr
  let U := A.mix A' u
  have hU (q : ℕ) : U.fold (P q) = T q :=
    folded_mix_eq (P q) hh hκ hκ' A A' hK hK' hF hF' hG hG' u
  have hKu : U.K = convKer (scalarMix κ κ' u) := by
    funext x y
    change (1-u)*A.K x y + u*A'.K x y = _
    rw [hK,hK']
    rfl
  have hκu : Summable (fun x => ‖scalarMix κ κ' u x‖) := by
    refine ((hκ.mul_left |1-u|).add (hκ'.mul_left |u|)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun x => ?_
    rw [Real.norm_eq_abs, scalarMix]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])
  let B' := B*foldLineFactor h
  have hB' : 0 ≤ B' := mul_nonneg hB (zero_le_one.trans (foldLineFactor_ge_one h))
  have hFq (q : ℕ) : driftTensorNorm (P q).dist (h/4) ((U.fold (P q)).F) ≤
      ENNReal.ofReal (4*B') := by
    rw [hU]
    exact tensor_mix_norm_bound _ hB' hu (folded_higher_bounds (P q) hh hB A hbF hbG).1
      (folded_higher_bounds (P q) hh hB A' hbF' hbG').1
  have hGq (q : ℕ) : driftTensorNorm (P q).dist (h/4) ((U.fold (P q)).G) ≤
      ENNReal.ofReal (4*B') := by
    rw [hU]
    exact tensor_mix_norm_bound _ hB' hu (folded_higher_bounds (P q) hh hB A hbF hbG).2
      (folded_higher_bounds (P q) hh hB A' hbF' hbG').2
  have hlim := square_correction_value_limit hg hh (by positivity : 0 ≤ h/4) ha
    (by positivity : 0 ≤ 4*B') hM hscale U hKu
    (tensor_mix_local hF hF' u) (tensor_mix_local hG hG' u) I w hw p hFq hGq
  refine hlim ?_ ?_ ?_ ?_ ?_ |>.imp fun V hv => hv.congr fun q => ?_
  · intro q
    change ((Matrix.of (U.fold (P q)).K + (Qm q)ᵀ * Qm q)⁻¹ :
      Matrix (Site (L*(q+3)) (L*(q+3))) (Site (L*(q+3)) (L*(q+3))) ℝ).PosSemidef
    rw [hU]
    exact hPSD q
  · intro q x y k l
    change |((Matrix.of (U.fold (P q)).K + (Qm q)ᵀ * Qm q)⁻¹ :
      Matrix (Site (L*(q+3)) (L*(q+3))) (Site (L*(q+3)) (L*(q+3))) ℝ)
        (site q (x,k)) (site q (y,l))| ≤ _
    rw [hU]
    exact hbC q x y k l
  · intro q x y k
    change |(((Matrix.of (U.fold (P q)).K + (Qm q)ᵀ * Qm q)⁻¹ :
      Matrix (Site (L*(q+3)) (L*(q+3))) (Site (L*(q+3)) (L*(q+3))) ℝ) * (Qm q)ᵀ)
        (site q (x,k)) y| ≤ _
    rw [hU]
    exact hbPr q x y k
  · intro x y k l
    refine ⟨C₀ (g.mat *ᵥ x + k.val) (g.mat *ᵥ y + l.val), ?_⟩
    simp_rw [DriftTensors.fold, hKu]
    exact square_covariance_block_limit hg hκu hC₀ ha₀ hR hCb x y k l
  · intro x y k
    refine ⟨∑ l : g.block, g.weight l * C₀ (g.mat *ᵥ x + k.val) (g.mat *ᵥ y + l.val), ?_⟩
    simp_rw [DriftTensors.fold, hKu]
    exact square_prediction_block_limit hg hκu hC₀ ha₀ hR hCb x y k
  · rw [hU]

end SigmaModel.DriftMapRegularity
