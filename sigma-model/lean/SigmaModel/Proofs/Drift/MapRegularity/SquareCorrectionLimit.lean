module

public import SigmaModel.Proofs.Drift.MapRegularity.SquareSingleLimit
public import SigmaModel.Proofs.Drift.MapRegularity.SquareJoinedLimit

/-!
# Plane limits of the two Gaussian corrections, L2302 and L2343.

All fixed-volume shape factors have pointwise limits in block coordinates.
Their uniform exponential bound allows the shared graph limit lemma
to be applied to each member of the finite family.
-/

public section

open Filter Finset
open scoped ENNReal Topology Matrix

namespace SigmaModel.DriftMapRegularity

theorem square_correction_value_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {d m : ℕ} {h h' a B M : ℝ} (hh : 0 < h) (hh' : 0 ≤ h') (ha : 0 < a)
    (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hscale : a*6 ≤ h'*(ordinaryGrid φ L).side)
    (T : DriftTensors d Lattice) {κ : Lattice → ℝ} (_hK : T.K = convKer κ)
    (hF : IsDriftTensor h T.F) (hG : IsDriftTensor h T.G)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1)
    (p : Fin 2) :
    let g := ordinaryGrid φ L
    let P (q : ℕ) := Periods.square (L*(q+3)) (L*(q+3))
    let Q (q : ℕ) := Periods.square (q+3) (q+3)
    let Qm (q : ℕ) := driftAverageMatrix g (P q) (Q q)
    let C (q : ℕ) : Matrix (Site (L*(q+3)) (L*(q+3))) (Site (L*(q+3)) (L*(q+3))) ℝ :=
      (Matrix.of (T.fold (P q)).K + (Qm q)ᵀ * Qm q)⁻¹
    let Pr (q : ℕ) := C q * (Qm q)ᵀ
    let site (q : ℕ) := ObsEnergy.blockSiteEquiv hg.lawful (ObsFold.square_coarse φ L (q+3))
    (∀ q, driftTensorNorm (P q).dist h' (T.fold (P q)).F ≤ ENNReal.ofReal B) →
    (∀ q, driftTensorNorm (P q).dist h' (T.fold (P q)).G ≤ ENNReal.ofReal B) →
    (∀ q, (C q).PosSemidef) →
    (∀ q x y k l, |C q (site q (x,k)) (site q (y,l))| ≤
      M * Real.exp (-a * (Q q).dist x y)) →
    (∀ q x y k, |Pr q (site q (x,k)) y| ≤ M * Real.exp (-a * (Q q).dist x y)) →
    (∀ x y : Lattice, ∀ k l : g.block, ∃ V, Tendsto (fun q =>
      C q (site q ((Q q).proj x,k)) (site q ((Q q).proj y,l))) atTop (𝓝 V)) →
    (∀ x y : Lattice, ∀ k : g.block, ∃ V, Tendsto (fun q =>
      Pr q (site q ((Q q).proj x,k)) ((Q q).proj y)) atTop (𝓝 V)) →
    ∃ V, Tendsto (fun q => let D := driftFiniteCorrections (Qm q) (T.fold (P q)) (m+1)
      (if p = 0 then D.1 else D.2) ((Q q).proj ∘ I) w) atTop (𝓝 V) := by
  intro g P Q Qm C Pr site hbF hbG hPSD hbC hbPr hlC hlPr
  have hscale₄ : a * (3+1) ≤ h' * g.side :=
    (mul_le_mul_of_nonneg_left (by norm_num) ha.le).trans hscale
  obtain ⟨V₁,hV₁⟩ := square_single_family_limit (k := 1) hg T.F hh hh' ha hB hM
    hscale₄ hF (1/24) (-(1/2)) I w hw C Pr hbF hbC hbPr hlC hlPr
  obtain ⟨V₂,hV₂⟩ := square_single_family_limit (k := 2) hg T.G hh hh' ha hB hM
    (by norm_num; exact hscale) hG (1/720) (-(1/4)) I w hw C Pr hbG hbC hbPr hlC hlPr
  obtain ⟨V₃,hV₃⟩ := square_joined_family_limit (k := 1) hg T.F hh hh' ha hB hM
    hscale₄ hF (1/24) (-(1/2)) I w hw C Pr hbF hbC hbPr hlC hlPr
  have he (q : ℕ) := correction_family_eq hg (P q) (Q q) (ObsFold.square_coarse φ L (q+3))
    (T.fold (P q)) (fold_tensor_multilinear (P q) hh hF) (fold_tensor_multilinear (P q) hh hG)
    a 0 ((Q q).proj ∘ I) w (hPSD q)
  by_cases hp : p = 0
  · refine ⟨V₁,hV₁.congr fun q => ?_⟩
    simp only [hp, ite_true]
    exact (congrArg Prod.fst (he q)).symm
  · refine ⟨V₂-V₃/2,(hV₂.sub (hV₃.div_const 2)).congr fun q => ?_⟩
    simp only [hp, ite_false]
    exact (congrArg Prod.snd (he q)).symm

end SigmaModel.DriftMapRegularity
