module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Phase
public import SigmaModel.Proofs.Lift.Chart.Fourier
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import all SigmaModel.Proofs.Drift.FiniteCoarse.Phase
import all SigmaModel.Proofs.Drift.Finite.PartitionGaussian

/-! # The pinned Hessian in DriftFiniteCoarseLaplace and DriftFinitePinnedBounds,
L2458–2467. -/

public section

open Finset
open scoped Matrix Kronecker

namespace SigmaModel.DriftFiniteCoarseAux

open DriftFinite DriftTorus

noncomputable section

theorem scalar_fold_symmetric {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) :
    (Matrix.of ((T.eval t).fold P).K).IsSymm := by
  have he (j : Fin 3) (x y : X) :
      foldKernel P.lift P.proj (T.K j) x y =
        foldKernel P.lift P.proj (T.K j) y x := by
    obtain ⟨κ, hK, _, _, hturn⟩ := hT.1 j
    rw [hK]
    exact LiftChartBounds.fold_conv_symmetric P
      (FreeStep.even_of_turn fun z => (hturn z).1) x y
  ext x y
  change ((T.eval t).fold P).K y x = ((T.eval t).fold P).K x y
  simp only [scalar_fold_eval hh hT]
  exact sum_congr rfl fun j _ => congrArg (t ^ j.val * ·) (he j y x)

theorem unpin_quadratic {d s : ℕ} [NeZero s] (e : Sph (d+1))
    (K : Matrix (Site s s) (Site s s) ℝ) (z : DriftFinitePin s d → ℝ) :
    driftFiniteQuadratic K (driftFiniteUnpin z) =
      (∑ x : FreeSites (0 : Site s s), ∑ y : FreeSites (0 : Site s s),
        Bg.pinnedMatrix K 0 x y * inner ℝ (frameEquiv e z x) (frameEquiv e z y)) / 2 := by
  unfold driftFiniteQuadratic
  congr 1
  rw [sum_free _ (by simp [driftFiniteUnpin])]
  apply sum_congr rfl
  intro x _
  rw [sum_free _ (by simp [driftFiniteUnpin])]
  apply sum_congr rfl
  intro y _
  have hi := (unpin_inner e z x.val y.val).symm
  rw [show extendTangent 0 e (frameEquiv e z) x.val = frameEquiv e z x by
    simp only [extendTangent, dite_eq_left x.property],
    show extendTangent 0 e (frameEquiv e z) y.val = frameEquiv e z y by
      simp only [extendTangent, dite_eq_left y.property]] at hi
  rw [hi]
  rfl

private theorem matrix_eq_of_quadratic {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ z : I → ℝ, z ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (B *ᵥ z)) : A = B := by
  have hsingle (M : Matrix I I ℝ) (i j : I) :
      Pi.single i (1:ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
    rw [single_dotProduct, Matrix.mulVec_single_one]
    simp
  ext i j
  have hi := h (Pi.single i 1)
  have hj := h (Pi.single j 1)
  have hij := h (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsingle] at hij
  rw [hA.apply i j, hB.apply i j] at hij
  simp only [hsingle] at hi hj
  linarith only [hi, hj, hij]

theorem pinned_leading {d s : ℕ} [NeZero s] (hd : 0 < d) (hs : 3 ≤ s)
    (e : Sph (d+1)) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet univ κ a T) :
    Bg.pinnedMatrix (Matrix.of ((T.eval 0).fold (Periods.square s s)).K) 0 =
      Bg.pinnedMatrix (kinetic s κ) 0 := by
  let K := Matrix.of ((T.eval 0).fold (Periods.square s s)).K
  let H := Bg.pinnedMatrix K 0
  let H₀ := Bg.pinnedMatrix (kinetic s κ) 0
  let I := (1 : Matrix (Fin d) (Fin d) ℝ)
  have hq (z : DriftFinitePin s d → ℝ) :
      z ⬝ᵥ ((H ⊗ₖ I) *ᵥ z) = z ⬝ᵥ ((H₀ ⊗ₖ I) *ᵥ z) := by
    have hm := phase_matches_action e hκ ha hh hT hjet hs z 0
    simp only [driftFiniteCoeff, Fin.val_zero, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at hm
    change phaseRay e κ a z 0 =
      -(driftFiniteEnergyAction ((T.eval 0).fold (Periods.square s s)) 0
        (driftFiniteUnpin z) + driftFiniteAreaAction 0 (driftFiniteUnpin z)) at hm
    simp only [driftFiniteEnergyAction, driftFiniteAreaAction, zero_mul, zero_pow
      (by decide : (2:ℕ) ≠ 0), zero_div, add_zero, neg_zero, sub_zero] at hm
    have hphase := scaled_phase_zero_eq_quadratic e hκ a (frameEquiv e z)
    change -phaseRay e κ a z 0 = _ at hphase
    have hquad := unpin_quadratic e K z
    rw [frame_quadratic] at hphase hquad
    change -phaseRay e κ a z 0 = (z ⬝ᵥ ((H₀ ⊗ₖ I) *ᵥ z)) / 2 at hphase
    change driftFiniteQuadratic K (driftFiniteUnpin z) =
      (z ⬝ᵥ ((H ⊗ₖ I) *ᵥ z)) / 2 at hquad
    change phaseRay e κ a z 0 = -driftFiniteQuadratic K (driftFiniteUnpin z) at hm
    linarith only [hm, hquad, hphase]
  have hH : H.IsSymm := by
    ext x y
    exact (scalar_fold_symmetric hh hT (Periods.square s s) 0).apply x y
  have hH₀ : H₀.IsSymm := by
    ext x y
    exact LiftChartBounds.fold_conv_symmetric (Periods.square s s)
      (FreeStep.even_of_turn hκ.turn) y x
  have hsymmetric (A : Matrix (FreeSites (0 : Site s s)) (FreeSites 0) ℝ)
      (hA : A.IsSymm) : (A ⊗ₖ I).IsSymm := by
    ext x y
    change A y.1 x.1 * I y.2 x.2 = A x.1 y.1 * I x.2 y.2
    rw [hA.apply, show I y.2 x.2 = I x.2 y.2 from Matrix.isSymm_one.apply _ _]
  have he := matrix_eq_of_quadratic _ _ (hsymmetric H hH) (hsymmetric H₀ hH₀) hq
  ext i j
  have he' := congrArg (fun M => M (i, (⟨0,hd⟩ : Fin d)) (j, ⟨0,hd⟩)) he
  simpa [I, Matrix.kronecker_apply] using he'

end

end SigmaModel.DriftFiniteCoarseAux
