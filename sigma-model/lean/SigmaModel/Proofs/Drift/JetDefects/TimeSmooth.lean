module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Statements.Drift.MapRegularity
import all SigmaModel.Proofs.Drift.MapRegularity.FiniteSmoothness
import SigmaModel.Proofs.Drift.FiniteConditional.Density
import SigmaModel.Proofs.Drift.MapFolding.FiniteMapAlgebra
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth

/-!
# Smooth time paths for the finite map, L2264–2271 and L2424–2440

The quartic and sextic families enter the Gaussian correction through
an affine line. The scalar covariance may follow an arbitrary smooth path.
The polynomial parameter argument follows sigma-model,
`SigmaModel/Proofs/Drift/MapRegularity/FiniteSmoothness.lean`.

-/

public section

open Filter MvPolynomial
open scoped Matrix Topology

namespace SigmaModel.DriftJetDefects

open DriftMapRegularity

noncomputable section

variable {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y]

/-- Smoothness of the external derivatives of both cumulants along a finite path.
Uses the joint polynomial in time, prediction and covariance entries. -/
theorem correction_path_smooth (weight : J → ℝ) (hw : ∑ j, weight j = 1)
    (site : Y → J → X) (Q : Matrix Y X ℝ)
    (hQ : Q = (fun y x => ∑ j, if site y j = x then weight j else 0))
    (T : ℝ → DriftTensors d X) (n m : ℕ)
    (hF : ∀ t I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T t).F I w = A w)
    (hG : ∀ t I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T t).G I w = A w)
    (hFm : ∀ t, (T t).F = ((T 0).mix (T 1) t).F)
    (hGm : ∀ t, (T t).G = ((T 0).mix (T 1) t).G)
    (I : Fin m → Y) [DecidableEq Y] (w : Fin m → Amb d)
    (hK : ∀ x y, ContDiffAt ℝ n (fun t => (T t).K x y) 0)
    (hH : (Matrix.of (T 0).K + Qᵀ * Q).PosDef)
    (hCov : ∀ᶠ t in 𝓝 0, ((Matrix.of (T t).K + Qᵀ * Q)⁻¹ : Matrix X X ℝ).PosSemidef) :
    ContDiffAt ℝ n (fun t => (driftFiniteCorrections Q (T t) m).1 I w) 0 ∧
    ContDiffAt ℝ n (fun t => (driftFiniteCorrections Q (T t) m).2 I w) 0 := by
  classical
  obtain ⟨p₁, p₂, hp⟩ := gaussian_terms_polynomial weight hw site (T 0) (T 1)
    (hF 0) (hG 0) (hF 1) (hG 1)
  let H (t : ℝ) := Matrix.of (T t).K + Qᵀ * Q
  let C (t : ℝ) := (H t)⁻¹
  let P (t : ℝ) : Matrix X Y ℝ := C t * Qᵀ
  let a (t : ℝ) : Params X Y ⊕ (Noise d X × Noise d X) → ℝ :=
    Sum.elim (parameters t (P t)) (fun ij => noiseCov (C t) ij.1 ij.2)
  let f (v : Y → Amb d) (i : Y × Fin d) := v i.1 i.2
  let reindex : (Params X Y ⊕ (Y × Fin d)) ⊕ (Noise d X × Noise d X) →
      (Params X Y ⊕ (Noise d X × Noise d X)) ⊕ (Y × Fin d)
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr i) => .inr i
    | .inr i => .inl (.inr i)
  have hCs (x y : X) : ContDiffAt ℝ n (fun t => C t x y) 0 :=
    DriftFiniteConditionalAux.inv_smooth H (fun i j => (hK i j).add contDiffAt_const)
      hH.det_pos.ne' x y
  have hPred (xy : X × Y) : ContDiffAt ℝ n (fun t => P t xy.1 xy.2) 0 := by
    change ContDiffAt ℝ n (fun t => ∑ x, C t xy.1 x * Q xy.2 x) 0
    exact ContDiffAt.sum fun x _ => (hCs xy.1 x).mul contDiffAt_const
  have ha (i : Params X Y ⊕ (Noise d X × Noise d X)) :
      ContDiffAt ℝ n (fun t => a t i) 0 := by
    rcases i with (i | i) | ⟨i, j⟩
    · exact contDiffAt_id
    · exact hPred i
    · by_cases he : i.2 = j.2
      · simpa only [a, Sum.elim_inr, noiseCov, he, ite_true] using hCs i.1 j.1
      · simp only [a, Sum.elim_inr, noiseCov, he, ite_false]
        exact contDiffAt_const
  have hf (i : Y × Fin d) : ContDiffAt ℝ m (fun v => f v i) 0 := by
    let e : (Y → Amb d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i.2).comp (ContinuousLinearMap.proj i.1)
    exact e.contDiff.contDiffAt
  have heval (t : ℝ) (ht : (C t).PosSemidef) (v : Y → Amb d) :
      driftGaussianTerms Q (T t) (C t) v =
        ((rename reindex p₁).eval (Sum.elim (a t) (f v)),
          (rename reindex p₂).eval (Sum.elim (a t) (f v))) := by
    have he : Sum.elim (a t) (f v) ∘ reindex =
        Sum.elim (Sum.elim (parameters t (P t)) (f v)) (fun ij => noiseCov (C t) ij.1 ij.2) := by
      funext i
      rcases i with (i | i) | i <;> rfl
    simp only [eval_rename, he]
    have hpoly := hp t v (C t) (noiseCov_nonneg ht)
    rw [← hQ] at hpoly
    rw [← hpoly]
    unfold driftGaussianTerms driftActionTerms
    simp only [hFm t, hGm t]
  constructor
  · refine (polynomial_jet_smooth (rename reindex p₁) a f 0 0
      (fun i => Pi.single (I i) (w i)) ha hf).congr_of_eventuallyEq ?_
    filter_upwards [hCov] with t ht
    have hh := congrArg (fun F => driftDerivative F I w)
      (funext fun v => congrArg Prod.fst (heval t ht v))
    exact hh
  · refine (polynomial_jet_smooth (rename reindex p₂) a f 0 0
      (fun i => Pi.single (I i) (w i)) ha hf).congr_of_eventuallyEq ?_
    filter_upwards [hCov] with t ht
    have hh := congrArg (fun F => driftDerivative F I w)
      (funext fun v => congrArg Prod.snd (heval t ht v))
    exact hh

/-- Smoothness of the three time-dependent tensors of the finite map. -/
theorem map_path_smooth (weight : J → ℝ) (hw : ∑ j, weight j = 1)
    (site : Y → J → X) (Q : Matrix Y X ℝ)
    (hQ : Q = (fun y x => ∑ j, if site y j = x then weight j else 0))
    (T : ℝ → DriftTensors d X) (n m : ℕ)
    (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (hF : ∀ t I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T t).F I w = A w)
    (hG : ∀ t I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T t).G I w = A w)
    (hFm : ∀ t, (T t).F = ((T 0).mix (T 1) t).F)
    (hGm : ∀ t, (T t).G = ((T 0).mix (T 1) t).G)
    [DecidableEq Y] (I : Fin m → Y) (w : Fin m → Amb d)
    (hK : ∀ x y, ContDiffAt ℝ n (fun t => (T t).K x y) 0)
    (hH : (Matrix.of (T 0).K + Qᵀ * Q).PosDef)
    (hCov : ∀ᶠ t in 𝓝 0, ((Matrix.of (T t).K + Qᵀ * Q)⁻¹ : Matrix X X ℝ).PosSemidef) :
    ContDiffAt ℝ n (fun t => driftFiniteMap Q (T t) t m I w) 0 := by
  let H (t : ℝ) := Matrix.of (T t).K + Qᵀ * Q
  let C (t : ℝ) := (H t)⁻¹
  let S (t : ℝ) : Matrix Y Y ℝ := 1 - Q * C t * Qᵀ
  have hQ' (y : Y) : (∑ x, Q y x) ≠ 0 := by
    rw [hQ, Finset.sum_comm]
    simpa using hw.trans_ne one_ne_zero
  have hCorr := correction_path_smooth weight hw site Q hQ T n m hF hG hFm hGm I w
    hK hH hCov
  have hform (t : ℝ) :=
    DriftMapFold.finite_map_eq_corrections Q (T t) t m
      (DriftPlaneMap.gaussian_terms_smooth (n := m) Q (T t) (C t) hQ' (hF t) (hG t)).1.contDiffAt
      (DriftPlaneMap.gaussian_terms_smooth (n := m) Q (T t) (C t) hQ' (hF t) (hG t)).2.contDiffAt
      I w
  rcases hm with rfl | rfl | rfl
  · have hCs (x y : X) : ContDiffAt ℝ n (fun t => C t x y) 0 :=
      DriftFiniteConditionalAux.inv_smooth H (fun i j => (hK i j).add contDiffAt_const)
        hH.det_pos.ne' x y
    have hS (x y : Y) : ContDiffAt ℝ n (fun t => S t x y) 0 := by
      change ContDiffAt ℝ n (fun t => (1 : Matrix Y Y ℝ) x y - ∑ z, (∑ a,
        Q x a * C t a z) * Q y z) 0
      exact contDiffAt_const.sub (ContDiffAt.sum fun z _ =>
        (ContDiffAt.sum fun a _ => contDiffAt_const.mul (hCs a z)).mul contDiffAt_const)
    have hs := (hS (I 0) (I 1)).mul (contDiffAt_const (c := inner ℝ (w 0) (w 1)))
    refine ((hs.add (contDiffAt_id.mul hCorr.1)).add
      ((contDiffAt_id.pow 2).mul hCorr.2)).congr_of_eventuallyEq ?_
    filter_upwards [hCov] with t ht
    have hCt : (C t)ᵀ = C t := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        ht.isHermitian.eq
    have hs' : (S t)ᵀ = S t := by
      simp only [S, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, hCt, Matrix.mul_assoc]
    have hsym (x y : Y) : S t x y = S t y x := congrFun (congrFun hs' y) x
    have he := hform t
    change driftFiniteMap Q (T t) t 2 I w =
      driftDerivative (fun v => (∑ x, ∑ y, S t x y * inner ℝ (v x) (v y)) / 2) I w +
      t * (driftFiniteCorrections Q (T t) 2).1 I w +
      t ^ 2 * (driftFiniteCorrections Q (T t) 2).2 I w at he
    rw [DriftMapFold.quadratic_entry (S t) hsym] at he
    exact he
  · refine (hCorr.1.add (contDiffAt_id.mul hCorr.2)).congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro t
    have he := hform t
    change driftFiniteMap Q (T t) t 4 I w = 0 +
      (driftFiniteCorrections Q (T t) 4).1 I w +
      t ^ 1 * (driftFiniteCorrections Q (T t) 4).2 I w at he
    simpa only [zero_add, pow_one, id_eq] using he
  · refine hCorr.2.congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro t
    have he := hform t
    change driftFiniteMap Q (T t) t 6 I w = 0 + 0 +
      t ^ 0 * (driftFiniteCorrections Q (T t) 6).2 I w at he
    simpa only [zero_add, pow_zero, one_mul] using he

end

end SigmaModel.DriftJetDefects
