module

public import SigmaModel.Proofs.Exp.WeightFactor.AffineJets
public import SigmaModel.Proofs.Exp.WeightFactor.RotationBounds

/-! # Affine source comparison on a physical-spin rotation chart (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

open Classical in
/-- A common finite affine jet budget and a linear smallness bound hold on the rotating chart. -/
theorem affine_rotation_difference (n : ℕ) :
    ∃ Ccut ≥ 1, ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
      (X Y : StepOn 𝕜 n G G') (s : StepState n G G') (j r : ℕ) (A : Fin j → G' → Skew n)
      (B t M : ℝ) (Ag : ℕ → ℝ), Common X Y → KernelComparison X Y B t →
      X.g.IsRegular Ag → Y.g.IsRegular Ag → X.T.IsCoarse X.g X.T' → Y.T.IsCoarse Y.g Y.T' →
      0 ≤ B → 0 ≤ t → 4 ≤ M → Ccut*X.Kc*X.u ≤ M →
      0 < X.u → 0 < X.u' → X.u' ≤ 2*X.u → 8*X.u' ≤ 1 → 1 ≤ X.Kc →
      j ≤ 8 → r ≤ 8 →
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u'*‖v‖) →
      ∀ h ∈ ((Finset.univ ×ˢ X.edges s.B).disjSum s.B),
        LiftFlatScore.JetAt r
          (fun z => X.affine (varyingState s (fun y => rotateSpins A y s.V) z) h) 0
          (affineAmplitude X s B M) ∧
        LiftFlatScore.JetAt r
          (fun z => X.affine (varyingState s (fun y => rotateSpins A y s.V) z) h -
          Y.affine (varyingState s (fun y => rotateSpins A y s.V) z) h) 0
          (affineDifferenceAmplitude X s B M t) := by
  obtain ⟨Ccut,hCcut,hcut⟩ := cutoff_coordinate_jet n
  refine ⟨Ccut,hCcut,?_⟩
  intro 𝕜 _ G G' _ _ X Y s j r A B t M Ag h hK hg hg' hc hc' hB ht hM hM'
    hu hu' huU hsmall hKc hj hr hA i hi
  let V := fun z => rotateSpins A z s.V
  have hV (y : G') : LiftFlatScore.JetAt r (fun z => (V z y : Amb n)) 0 2 := by
    have H := ExpCentreMean.rotatedSpin_bound A s.V y hu' hsmall hj (fun j => hA j y)
    exact ⟨H.1.contDiffAt.of_le (by simp),fun k hk => by
      simpa only [one_pow,mul_one] using H.2 k (hk.trans hr)⟩
  have hgrad (e : EdgeOf G) : LiftFlatScore.JetAt r (fun z => X.T.diff (X.parent (V z)) e) 0 M := by
    exact ((hV (X.T.blockOf X.g X.T' (X.T.tip e))).sub
      (hV (X.T.blockOf X.g X.T' e.1))).mono (by linarith)
  have hgrad' (e : EdgeOf G') : LiftFlatScore.JetAt r (fun z => X.T'.diff (V z) e) 0 M := by
    exact ((hV (X.T'.tip e)).sub (hV e.1)).mono (by linarith)
  have hq (x : G) : LiftFlatScore.JetAt r (fun z => X.cutA (X.turnSq (V z) s.q x) •
      X.coord (V z) s.q x) 0 M := by
    have H := hcut (r := r) A s.V (X.T.blockOf X.g X.T' x) (s.q x)
      X.u X.u' X.Kc hu hu' huU hsmall hKc hj hr (fun j => hA j _)
    apply H.mono hM' |>.congr
    filter_upwards [] with z
    simp only [V,StepOn.cutA,StepOn.turnSq,StepOn.coord,StepOn.parent]
    congr 3
    ring
  exact affine_jet_difference (s := s) h hK hB ht (by linarith) hg hg' hc hc'
    hgrad hgrad' (fun x _ => hq x) i hi

end SigmaModel.WeightFactor


