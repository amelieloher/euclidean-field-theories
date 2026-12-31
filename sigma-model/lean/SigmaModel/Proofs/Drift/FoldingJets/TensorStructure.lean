module

public import SigmaModel.Proofs.Drift.PlaneMap.TensorLimit
public import SigmaModel.Proofs.Drift.PlaneMap.CorrectionLimits
public import SigmaModel.Proofs.Drift.MapRegularity.TensorFoldInputs
import SigmaModel.Proofs.Drift.PlaneMap.FoldTensor
import SigmaModel.Proofs.Drift.PlaneMap.Grid
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSymmetry
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Tensor structure of time jets

Paper L2296–L2302 and L2430. Multilinearity and translation invariance
are preserved by the plane limit and time differentiation.

The basis expansion and convolution translation arguments are adapted
from sigma-model, `Drift/PlaneMap/TensorLimit.lean` and
`Drift/PlaneMap/CorrectionLimits.lean`.
-/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.DriftFoldingJets

private theorem folded_conv_translate {X : Type} [AddCommGroup X] (P : Periods X)
    (κ : Lattice → ℝ) (a x y : X) :
    foldKernel P.lift P.proj (convKer κ) (a + x) (a + y) =
      foldKernel P.lift P.proj (convKer κ) x y := by
  let b := P.lift (a + x) - P.lift x
  have hb : P.proj b = a := by simp [b, P.proj_lift]
  let e : {z : Lattice // P.proj z = y} ≃ {z : Lattice // P.proj z = a + y} :=
    { toFun := fun z => ⟨b + z.val, by rw [map_add, hb, z.property]⟩
      invFun := fun z => ⟨z.val - b, by simp [map_sub, z.property, hb, add_comm a]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_left _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel _ _) }
  unfold foldKernel
  rw [← e.tsum_eq]
  refine tsum_congr fun z => congrArg κ ?_
  change b + z.val - P.lift (a + x) = z.val - P.lift x
  dsimp only [b]
  abel

theorem square_higher_translate {d L s m : ℕ} [NeZero L] [NeZero s]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {h : ℝ} (hh : 0 < h) (T : DriftTensors d Lattice) {κ : Lattice → ℝ}
    (hK : T.K = convKer κ) (hF : IsDriftTensor h T.F) (hG : IsDriftTensor h T.G)
    (hm : m = 4 ∨ m = 6) (t : ℝ) (z : Lattice) (I : Fin m → Lattice)
    (w : Fin m → Amb d) :
    let Q := Periods.square s s
    driftSquareMap φ L s T t m (fun i => Q.proj (z + I i)) w =
      driftSquareMap φ L s T t m (fun i => Q.proj (I i)) w := by
  classical
  intro Q
  let P := Periods.square (L*s) (L*s)
  let g := ordinaryGrid φ L
  let Qm := driftAverageMatrix g P Q
  let a := P.proj (g.mat *ᵥ z)
  let b := Q.proj z
  let eX : Equiv.Perm (Site (L*s) (L*s)) := Equiv.addLeft a
  let eY : Equiv.Perm (Site s s) := Equiv.addLeft b
  have hQ (Y x) : Qm (eY Y) (eX x) = Qm Y x := by
    change Qm (b + Y) (a + x) = _
    rw [add_comm b, add_comm a]
    exact DriftPlaneMap.average_matrix_translate P Q (ObsFold.square_coarse φ L s) z Y x
  have hK' (x y) : (T.fold P).K (eX x) (eX y) = (T.fold P).K x y := by
    change foldKernel P.lift P.proj T.K (a+x) (a+y) = foldKernel P.lift P.proj T.K x y
    rw [hK]
    exact folded_conv_translate P κ a x y
  have hcorr (p : Fin 2) :=
    DriftPlaneMap.finite_corrections_relabel_rotate Qm (T.fold P) eX eY
      (LinearIsometryEquiv.refl ℝ (Amb d)) hQ hK'
      (fun J v => (DriftPlaneMap.fold_tensor_translate P hF.2.2 a J v).symm)
      (fun J v => (DriftPlaneMap.fold_tensor_translate P hG.2.2 a J v).symm)
      p (fun i => Q.proj (z+I i)) w
  have hJ (i : Fin m) : eY.symm (Q.proj (z + I i)) = Q.proj (I i) := by
    rw [map_add]
    exact eY.symm_apply_apply (Q.proj (I i))
  have hw : (fun i => LinearIsometryEquiv.refl ℝ (Amb d) (w i)) = w := rfl
  have h₀ := hcorr 0
  have h₁ := hcorr 1
  simp only [hJ, hw, eq_self, ite_true] at h₀
  simp only [hJ, hw, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h₁
  have hs (J : Fin m → Site s s) :=
    DriftPlaneMap.finite_map_split Qm (T.fold P) t
      (fun y => by rw [DriftPlaneMap.average_matrix_row_sum hg]; exact one_ne_zero)
      (DriftMapRegularity.fold_tensor_multilinear P hh hF)
      (DriftMapRegularity.fold_tensor_multilinear P hh hG) m J w
  change driftFiniteMap Qm (T.fold P) t m _ w = driftFiniteMap Qm (T.fold P) t m _ w
  rw [hs, hs]
  have hm' : m ≠ 2 := by rcases hm with rfl | rfl <;> decide
  simp only [hm', ite_false, zero_add, h₀, h₁]

private theorem basis_expansion {d m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ) (w : Fin m → Amb d) :
    A w = ∑ k : Fin m → Fin d,
      (∏ i, w i (k i)) * A (fun i => EuclideanSpace.single (k i) 1) := by
  classical
  have hw (i : Fin m) :
      (∑ j, w i j • EuclideanSpace.single j 1) = w i := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (w i)
  conv_lhs => rw [← funext hw]
  rw [A.map_sum]
  exact Finset.sum_congr rfl fun k _ => A.map_smul_univ _ _

/-- Differentiating a smooth family of multilinear forms preserves multilinearity. -/
theorem time_jet_multilinear {d m j : ℕ} (f : ℝ → (Fin m → Amb d) → ℝ)
    (hs : ∀ w, ContDiffAt ℝ j (fun t => f t w) 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ, ∀ w, f t w = A w) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, iteratedDeriv j (fun t => f t w) 0 = A w := by
  classical
  let e (k : Fin m → Fin d) := fun i => EuclideanSpace.single (k i) (1 : ℝ)
  let b (k : Fin m → Fin d) := iteratedDeriv j (fun t => f t (e k)) 0
  let A := ∑ k : Fin m → Fin d,
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (b k)).compContinuousLinearMap
      (fun i => EuclideanSpace.proj (k i))
  refine ⟨A, fun w => ?_⟩
  have he : (fun t => f t w) =ᶠ[𝓝 0] fun t =>
      ∑ k : Fin m → Fin d, (∏ i, w i (k i)) * f t (e k) := by
    filter_upwards [hm] with t ht
    obtain ⟨D,hD⟩ := ht
    simp_rw [hD]
    exact basis_expansion D w
  rw [he.iteratedDeriv_eq j, iteratedDeriv_fun_sum
    (fun k _ => contDiffAt_const.mul (hs (e k)))]
  simp only [iteratedDeriv_const_mul_field, A, b, sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul]
  rfl

theorem square_map_limit_multilinear {d L m : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (T : DriftTensors d Lattice) (t : ℝ) (U : DriftTensor d Lattice m)
    (hU : ∀ I w, Tendsto (fun s : ℕ => driftSquareMap φ L (s+3) T t m
      (fun i => (Periods.square (s+3) (s+3)).proj (I i)) w) atTop (𝓝 (U I w)))
    (I : Fin m → Lattice) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ, ∀ w, U I w = A w := by
  have h (s : ℕ) :
      ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, driftSquareMap φ L (s+3) T t m
          (fun i => (Periods.square (s+3) (s+3)).proj (I i)) w = A w :=
    DriftPlaneMap.derivative_multilinear _ _
  choose A hA using h
  exact DriftPlaneMap.multilinear_limit A (U I) (fun w => (hU I w).congr fun s => hA s w)

end SigmaModel.DriftFoldingJets
