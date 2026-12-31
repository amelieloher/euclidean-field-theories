module

public import SigmaModel.Proofs.Exp.WeightFactor.MeanJets
public import SigmaModel.Proofs.Exp.CentreMean.Jets
import SigmaModel.Proofs.Exp.MarkedJet.RotationJets
import SigmaModel.Proofs.Exp.MarkedJet.Smooth

/-! # Uniform jets of the common spin and coordinate arrays (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore

variable {n j r : ℕ} {I : Type}

/-- Rotation jets are bounded in terms of the fixed parameter dimension and direction bound. -/
theorem rotation_jet (A : Fin j → I → Skew n) (V : Config I n) (x : I)
    {w : ℝ} (hw : 0 ≤ w)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w*‖v‖) :
    LiftFlatScore.JetAt r (fun z => (rotateSpins A z V x : Amb n)) 0 ((max 1 ((j : ℝ)*w))^r) := by
  refine ⟨(MarkedJets.rotation_smooth A V x).contDiffAt,fun k hk => ?_⟩
  calc
    _ ≤ ((j : ℝ)*w)^k := MarkedJets.rotation_derivative A V x w hw hA k
    _ ≤ (max 1 ((j : ℝ)*w))^k :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hk

/-- The affine cutoff coordinate bound in the pointwise jet convention. -/
theorem cutoff_coordinate_jet (n : ℕ) : ∃ C ≥ 1,
    ∀ {I : Type} {j r : ℕ} (A : Fin j → I → Skew n) (V : Config I n) (x : I)
      (q : Sph n) (u w Kc : ℝ), 0 < u → 0 < w → w ≤ 2*u → 8*w ≤ 1 →
      1 ≤ Kc → j ≤ 8 → r ≤ 8 →
      (∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w*‖v‖) →
      LiftFlatScore.JetAt r (fun z => Bg.descendingCutoff ((Kc*u)^2) ((2*(Kc*u))^2)
        (‖(q : Amb n)-(rotateSpins A z V x : Amb n)‖^2) •
        tang (rotateSpins A z V x : Amb n) q) 0 (C*Kc*u) := by
  obtain ⟨C,hC,h⟩ := ExpCentreMean.cutCoord_bound n
  refine ⟨C,hC,?_⟩
  intro I j r A V x q u w Kc hu hw hw' hw'' hKc hj hr hA
  have H := h A V x q u w Kc hu hw hw' hw'' hKc hj hA
  refine ⟨H.1.contDiffAt.of_le (by simp),fun k hk => ?_⟩
  simpa only [one_pow,mul_one] using H.2 k (hk.trans hr)

end SigmaModel.WeightFactor

