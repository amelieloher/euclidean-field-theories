module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S7.ReferenceSmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiation of the projected shape in Definition 8.1 and equation (1700). -/

open Matrix Filter Set
open Finset (sum_sub_distrib)
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Fit

variable {b m N : ℕ} [NeZero b] [NeZero N] {t ν : ℝ} {H : TorusField N → ℝ}

@[expose] public noncomputable def avgSlope (b m N : ℕ) [NeZero b] [NeZero N] (t : ℝ)
    (H : TorusField N → ℝ) (u : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y => deriv (fun v => refAvgHessian b m N v t H x y) u

@[expose] public noncomputable def shapeSlope (b m N : ℕ) [NeZero b] [NeZero N] (t : ℝ)
    (H : TorusField N → ℝ) (q u : ℝ) : ℝ :=
  secondMoment (avgSlope b m N t H u) - secondMoment (refInvDerivNu b m N u t) -
    (matrixTotal (avgSlope b m N t H u) * secondMoment (refInvDerivT b m N u t) +
      matrixTotal (coordB b m N t H u) *
        deriv (fun v => secondMoment (refInvDerivT b m N v t)) u) / q

private theorem total_deriv {F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ}
    {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (h : ∀ x y, HasDerivAt (fun u => F u x y) (D x y) ν) :
    HasDerivAt (fun u => matrixTotal (F u)) (matrixTotal D) ν :=
  HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => h 0 y)

private theorem moment_deriv {F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ}
    {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (h : ∀ x y, HasDerivAt (fun u => F u x y) (D x y) ν) :
    HasDerivAt (fun u => secondMoment (F u)) (secondMoment D) ν :=
  HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => (h 0 y).const_mul (firstCoordSq y))

public theorem coord_total_deriv
    (havg : ∀ x y, DifferentiableAt ℝ (fun u => refAvgHessian b m N u t H x y) ν)
    (hinv : ∀ x y, DifferentiableAt ℝ (fun u => (refCov b m N u t)⁻¹ x y) ν)
    (hzero : matrixTotal (refInvDerivNu b m N ν t) = 0) :
    HasDerivAt (fun u => matrixTotal (coordB b m N t H u))
      (matrixTotal (avgSlope b m N t H ν)) ν := by
  have ha := total_deriv (D := avgSlope b m N t H ν) fun x y => (havg x y).hasDerivAt
  have hi := total_deriv (D := refInvDerivNu b m N ν t) fun x y => (hinv x y).hasDerivAt
  rw [hzero] at hi
  have hd := (ha.sub hi).congr_deriv (sub_zero _)
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun u => by simp only [coordB, matrixTotal, Matrix.sub_apply, sum_sub_distrib, Pi.sub_apply]

/-- The denominator has the same value throughout the fitting interval. Its
derivative at an endpoint is zero by uniqueness of the within derivative. -/
public theorem shape_deriv {q : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2)
    (havg : ∀ x y, DifferentiableAt ℝ (fun u => refAvgHessian b m N u t H x y) ν)
    (hinv : ∀ x y, DifferentiableAt ℝ (fun u => (refCov b m N u t)⁻¹ x y) ν)
    (hzero : matrixTotal (refInvDerivNu b m N ν t) = 0)
    (htD : DifferentiableAt ℝ (fun u => secondMoment (refInvDerivT b m N u t)) ν)
    (hden : DifferentiableAt ℝ (fun u => matrixTotal (refInvDerivT b m N u t)) ν)
    (hdenq : ∀ u ∈ Icc (1 / 2 : ℝ) 2, matrixTotal (refInvDerivT b m N u t) = q)
    (hq : q ≠ 0) :
    HasDerivAt (coordPsi b m N t H) (shapeSlope b m N t H q ν) ν := by
  let f := fun u => matrixTotal (refInvDerivT b m N u t)
  have he : f ν = q := hdenq ν hν
  have hd0 : HasDerivWithinAt f 0 (Icc (1 / 2 : ℝ) 2) ν :=
    ((hasDerivAt_const ν q).hasDerivWithinAt).congr hdenq he
  have hu := uniqueDiffOn_Icc (show (1 / 2 : ℝ) < 2 by norm_num) ν hν
  have hd : HasDerivAt f 0 ν :=
    hden.hasDerivAt.congr_deriv ((hden.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans
      (hd0.derivWithin hu))
  have hB := coord_total_deriv havg hinv hzero
  have ha := moment_deriv (D := avgSlope b m N t H ν) fun x y => (havg x y).hasDerivAt
  have hi := moment_deriv (D := refInvDerivNu b m N ν t) fun x y => (hinv x y).hasDerivAt
  have hm : HasDerivAt (fun u => secondMoment (coordB b m N t H u))
      (secondMoment (avgSlope b m N t H ν) - secondMoment (refInvDerivNu b m N ν t)) ν := by
    apply (ha.sub hi).congr_of_eventuallyEq
    exact Eventually.of_forall fun u => by
      simp only [coordB, secondMoment, Matrix.sub_apply, mul_sub, sum_sub_distrib, Pi.sub_apply]
  have hnum := hB.mul htD.hasDerivAt
  have hdiv := hnum.div hd (he ▸ hq)
  rw [he, mul_zero, sub_zero, sq] at hdiv
  have hadd := hm.sub hdiv
  refine hadd.congr_deriv (by rw [shapeSlope, add_comm]; congr 1; field_simp)

private theorem derivT_smooth (h : ReferenceMatrices.contDiff.Stmt) (ht : 0 < t)
    (x y : TorusSite N) :
    ContDiffOn ℝ ∞ (fun u => refInvDerivT b m N u t x y) (Ioi 0) := by
  let f (p : ℝ × ℝ) := (refCov b m N p.1 p.2)⁻¹ x y
  have hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Ioi 0) := ((h b N m).1 x y).2
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  let P (u : ℝ) := (u, t)
  have hP : ContDiff ℝ ∞ P := contDiff_id.prodMk contDiff_const
  have hg := ((hf.fderiv_of_isOpen (m := ∞) hopen (by simp)).clm_apply
    (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).comp hP.contDiffOn
    (show MapsTo P (Ioi 0) (Ioi 0 ×ˢ Ioi 0) from fun _ hu => ⟨hu, ht⟩)
  apply hg.congr
  intro u hu
  let Q (s : ℝ) := (u, s)
  have hQ : HasDerivAt Q (0, 1) t := (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  have hn := hopen.mem_nhds (show (u, t) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hu, ht⟩)
  have hdf := ((hf.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  exact (hdf.comp_hasDerivAt t hQ).deriv

public theorem totalT_diff (h : ReferenceMatrices.contDiff.Stmt) (ht : 0 < t) (hν : 0 < ν) :
    DifferentiableAt ℝ (fun u => matrixTotal (refInvDerivT b m N u t)) ν :=
  DifferentiableAt.fun_sum fun y _ =>
    ((derivT_smooth (b := b) (m := m) h ht 0 y).contDiffAt (Ioi_mem_nhds hν)).differentiableAt (by simp)

/-- Continuity of the expression obtained by differentiating the shape. -/
public theorem shape_slope_continuous (h : ReferenceMatrices.contDiff.Stmt) (ht : 0 < t)
    (ha : ∀ x y, ContinuousOn (fun u => avgSlope b m N t H u x y) (Ioi 0))
    (hB : ∀ x y, ContinuousOn (fun u => coordB b m N t H u x y) (Ioi 0)) (q : ℝ) :
    ContinuousOn (shapeSlope b m N t H q) (Ioi 0) := by
  have hT : ContDiffOn ℝ ∞ (fun u => secondMoment (refInvDerivT b m N u t)) (Ioi 0) := by
    exact ContDiffOn.sum fun y _ =>
      contDiffOn_const.mul (derivT_smooth (b := b) (m := m) h ht 0 y)
  have hi (y : TorusSite N) :
      ContinuousOn (fun u => refInvDerivNu b m N u t 0 y) (Ioi 0) := by
    let f (p : ℝ × ℝ) := (refCov b m N p.1 p.2)⁻¹ 0 y
    have hg : ContDiff ℝ ∞ (fun u : ℝ => (u, t)) := contDiff_id.prodMk contDiff_const
    have hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Ioi 0) := ((h b N m).1 0 y).2
    exact (hf.comp hg.contDiffOn (fun _ hu => ⟨hu, ht⟩)).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  have hsum (F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ)
      (hF : ∀ y, ContinuousOn (fun u => F u 0 y) (Ioi 0)) :
      ContinuousOn (fun u => matrixTotal (F u)) (Ioi 0) :=
    continuousOn_finsetSum _ fun y _ => hF y
  have hmom (F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ)
      (hF : ∀ y, ContinuousOn (fun u => F u 0 y) (Ioi 0)) :
      ContinuousOn (fun u => secondMoment (F u)) (Ioi 0) :=
    continuousOn_finsetSum _ fun y _ => continuousOn_const.mul (hF y)
  exact ((hmom _ (ha 0)).sub (hmom _ hi)).sub
    ((((hsum _ (ha 0)).mul hT.continuousOn).add
      ((hsum _ (hB 0)).mul (hT.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)))).div_const q)

end Phi44.Proofs.Fit
