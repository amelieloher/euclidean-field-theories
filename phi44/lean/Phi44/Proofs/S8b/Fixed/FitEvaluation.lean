module

public import Phi44.Proofs.S8b.Fixed.FitScalars
public import Phi44.Defs.S8b.BareDerivative
public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S8a.Fit.Analytic
import Phi44.Proofs.S8b.Fixed.DifferentiatedFit
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth

/-! Evaluation of the fixed-level fitting equations and of the bare-mass
differentiation in paper equation e.fitdiff. -/

open Finset Filter Matrix Set
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Fixed

variable {b N m : ℕ} [NeZero b] [NeZero N]

/-- Covariance stiffness derivative, entered into the heat equation for
the reference average. -/
@[expose] public noncomputable def covSlope (b m N : ℕ) [NeZero b] [NeZero N] (v t : ℝ) :
    Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => deriv (fun u => refCov b m N u t x y) v

/-- The projections read by the differentiated fit. -/
@[expose] public noncomputable def evaluateFit (b m N : ℕ) [NeZero b] [NeZero N]
    (F : ℝ → TorusField N → ℝ) (l v t : ℝ) : FitScalars :=
  let B := coordB b m N t (F l) v
  let D := refAvgHessian b m N v t (fun φ => deriv (fun u => F u φ) l)
  let Aν := hessianSlope (covSlope b m N v t) (refAvgDeriv b m N v t 4 (F l))
  let Bν := Aν - refInvDerivNu b m N v t
  ⟨1 + t * tau b m, v, matrixTotal B, secondMoment B, secondMoment (refInvDerivT b m N v t),
    matrixTotal D, secondMoment D, matrixTotal Bν, secondMoment Bν,
    secondMoment (fun x y => deriv (fun u => refInvDerivT b m N u t x y) v), matrixTotal Aν,
    tensorTotal (refAvgDeriv b m N v t 4 (F l))⟩

private theorem fixed_massFactor_pos (b m : ℕ) [NeZero b] {t : ℝ} (ht : 0 < t) :
    0 < 1 + t * tau b m := by
  have hτ : 0 ≤ tau b m := by unfold tau; positivity
  positivity

/-- The displayed scalar evaluation agrees with the stated fitting equation. -/
public theorem evaluateFit_psi {F : ℝ → TorusField N → ℝ} {l v t : ℝ}
    (hT : matrixTotal (refInvDerivT b m N v t) = ((1 + t * tau b m)⁻¹) ^ 2) :
    (evaluateFit b m N F l v t).psi = coordPsi b m N t (F l) v := by
  rw [FitScalars.psi, coordPsi, shapeDefect, hT]
  simp only [evaluateFit, div_eq_mul_inv, inv_pow, inv_inv]

/-- The scalar coupling is the unique value read by the quartic equation. -/
public theorem evaluateFit_coupling {F : ℝ → TorusField N → ℝ} {l v t θ r g : ℝ}
    (hc : IsCoords b m N θ t (F l) v r g)
    (hP : tensorTotal (quarticProfile b m N v t) = ((1 + t * tau b m)⁻¹) ^ 4) :
    (evaluateFit b m N F l v t).coupling = g := by
  have h := hc.2.2.2.2.2.2
  rw [hP] at h
  have hv : 0 < v := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc.2.1.1
  have ht := fixed_massFactor_pos b m hc.1.1.1
  simp only [FitScalars.coupling, evaluateFit, ← h]
  field_simp [hv.ne', ht.ne']

private theorem sum_total_deriv {F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ}
    {l : ℝ} {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hF : ∀ x y, HasDerivAt (fun u => F u x y) (D x y) l) :
    HasDerivAt (fun u => matrixTotal (F u)) (matrixTotal D) l := by
  dsimp only [matrixTotal]
  exact HasDerivAt.fun_sum fun y _ => hF 0 y

private theorem sum_moment_deriv {F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ}
    {l : ℝ} {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hF : ∀ x y, HasDerivAt (fun u => F u x y) (D x y) l) :
    HasDerivAt (fun u => secondMoment (F u)) (secondMoment D) l := by
  dsimp only [secondMoment]
  exact HasDerivAt.fun_sum fun y _ => (hF 0 y).const_mul _

private theorem inv_joint_smooth {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x y : TorusSite N) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (refCov b m N q.1 q.2)⁻¹ x y) (v, t) :=
  ((referenceMatricesContDiff b N m).1 x y).2.contDiffAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hv, ht⟩)

private theorem massKernel_smooth {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x y : TorusSite N) :
    ContDiffAt ℝ 1 (fun u => refInvDerivT b m N u t x y) v := by
  let K (p : ℝ × ℝ) := (refCov b m N p.1 p.2)⁻¹ x y
  have hK : ContDiffAt ℝ 1 (fun u : ℝ => fderiv ℝ K (u, t)) v :=
    ((inv_joint_smooth (b := b) (m := m) hv ht x y).fderiv_right (by simp)).comp v
      (contDiffAt_id.prodMk contDiffAt_const)
  apply (hK.clm_apply (contDiffAt_const (c := (0, 1)))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with u hu
  have hs := (inv_joint_smooth (b := b) (m := m) hu ht x y).differentiableAt (by simp)
  exact (hs.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv

/-- The stiffness derivative of the fitted equation is the scalar formula
obtained by the Gaussian heat equation and the constant mass-kernel total. -/
public theorem evaluateFit_stiff_deriv {F : ℝ → TorusField N → ℝ} {l v t ρ E : ℝ}
    (hv : v ∈ Ioo (1 / 2 : ℝ) 2) (ht : 0 < t) (hρ : 0 ≤ ρ) (hE : 0 ≤ E)
    (hF : ContDiff ℝ 8 (F l)) (h4 : DerivBound ρ 4 (F l) E)
    (hT : ∀ u ∈ Icc (1 / 2 : ℝ) 2, matrixTotal (refInvDerivT b m N u t) = ((1 + t * tau b m)⁻¹) ^ 2) :
    HasDerivAt (coordPsi b m N t (F l)) (evaluateFit b m N F l v t).psiStiff v := by
  let B (u : ℝ) := coordB b m N t (F l) u
  let K (u : ℝ) := refInvDerivT b m N u t
  let Aν := hessianSlope (covSlope b m N v t) (refAvgDeriv b m N v t 4 (F l))
  let Bν := Aν - refInvDerivNu b m N v t
  have hv' : 0 < v := (by norm_num : (0 : ℝ) < 1 / 2).trans hv.1
  have hAvg (x y : TorusSite N) :
      HasDerivAt (fun u => refAvgHessian b m N u t (F l) x y) (Aν x y) v :=
    Fit.hessian_deriv (b := b) (m := m) referenceMatricesContDiff ht hv' hρ hE hF h4 x y
  have hB (x y : TorusSite N) : HasDerivAt (fun u => B u x y) (Bν x y) v :=
    (hAvg x y).sub (((Fit.inv_smooth (b := b) (m := m) referenceMatricesContDiff x y ht).contDiffAt
      (Ioi_mem_nhds hv')).differentiableAt (by simp)).hasDerivAt
  have hK (x y : TorusSite N) :
      HasDerivAt (fun u => K u x y) (deriv (fun u => K u x y) v) v :=
    (massKernel_smooth (b := b) (m := m) hv' ht x y).differentiableAt (by decide) |>.hasDerivAt
  have hd := (sum_moment_deriv hB).sub (((sum_total_deriv hB).mul (sum_moment_deriv hK)).mul_const
    ((1 + t * tau b m) ^ 2))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv] with u hu
  simp only [coordPsi, shapeDefect, hT u (Ioo_subset_Icc_self hu), div_eq_mul_inv, inv_pow, inv_inv, B, K, Pi.sub_apply, Pi.mul_apply]

/-- The normalized response coordinate is given by the scalar inputs at
the fitted stiffness. The fit is differentiated on its open mass domain. -/
public theorem evaluateFit_z {F : ℝ → TorusField N → ℝ} {l t θ ρ E : ℝ} {U : Set ℝ}
    {ν r g : ℝ → ℝ} (hU : IsOpen U) (hl : l ∈ U) (ht : 0 < t)
    (hν : DifferentiableAt ℝ ν l) (hr : DifferentiableAt ℝ r l)
    (hco : ∀ u ∈ U, IsCoords b m N θ t (F u) (ν u) (r u) (g u))
    (hv : ν l ∈ Ioo (1 / 2 : ℝ) 2) (hρ : 0 ≤ ρ) (hE : 0 ≤ E)
    (h4 : DerivBound ρ 4 (F l) E)
    (hA : ∀ x y : TorusSite N, ContDiffAt ℝ 1
      (fun p : ℝ × ℝ => refAvgHessian b m N p.2 t (F p.1) x y) (l, ν l))
    (hBare : ∀ x y : TorusSite N, HasDerivAt
      (fun u => refAvgHessian b m N (ν l) t (F u) x y)
      (refAvgHessian b m N (ν l) t (fun φ => deriv (fun a => F a φ) l) x y) l)
    (hTot : ∀ u ∈ Icc (1 / 2 : ℝ) 2,
      matrixTotal (refInvDerivT b m N u t) = ((1 + t * tau b m)⁻¹) ^ 2 ∧
        matrixTotal (refCov b m N u t)⁻¹ = t * (1 + t * tau b m)⁻¹)
    (hd : 1 / 2 ≤ (evaluateFit b m N F l (ν l) t).psiStiff) :
    zCoord b m ν r l = ((b : ℝ) ^ m)⁻¹ ^ 2 * (evaluateFit b m N F l (ν l) t).scaledZ := by
  let s := evaluateFit b m N F l (ν l) t
  let B (p : ℝ × ℝ) := coordB b m N t (F p.1) p.2
  let K (v : ℝ) := refInvDerivT b m N v t
  let h := 1 + t * tau b m
  have hh : 0 < h := fixed_massFactor_pos b m ht
  have hv' : 0 < ν l := (by norm_num : (0 : ℝ) < 1 / 2).trans hv.1
  have hB (x y : TorusSite N) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => B p x y) (l, ν l) :=
    (hA x y).sub (((inv_joint_smooth (b := b) (m := m) hv' ht x y).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
      (l, ν l) (contDiffAt_snd.prodMk contDiffAt_const))
  have hK (x y : TorusSite N) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => K p.2 x y) (l, ν l) :=
    (massKernel_smooth (b := b) (m := m) hv' ht x y).comp (l, ν l) contDiffAt_snd
  have hΨ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => coordPsi b m N t (F p.1) p.2) (l, ν l) := by
    have hSB : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => secondMoment (B p)) (l, ν l) :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hB 0 y)
    have hSK : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => secondMoment (K p.2)) (l, ν l) :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hK 0 y)
    have hTB : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => matrixTotal (B p)) (l, ν l) :=
      ContDiffAt.sum fun y _ => hB 0 y
    have hTK : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => matrixTotal (K p.2)) (l, ν l) :=
      ContDiffAt.sum fun y _ => hK 0 y
    have hne : matrixTotal (K (ν l)) ≠ 0 := by
      rw [(hTot (ν l) (Ioo_subset_Icc_self hv)).1]
      positivity
    exact hSB.sub ((hTB.mul hSK).div hTK hne)
  have hfit : ∀ᶠ u in 𝓝 l, coordPsi b m N t (F u) (ν u) = 0 :=
    Filter.mem_of_superset (hU.mem_nhds hl) fun u hu => (hco u hu).2.2.2.2.1
  have hmass : ∀ᶠ u in 𝓝 l,
      matrixTotal (refAvgHessian b m N (ν u) t (F u)) =
        ν u * r u * h⁻¹ ^ 2 + t * h⁻¹ := by
    filter_upwards [hU.mem_nhds hl] with u hu
    have hc := hco u hu
    have hr := hc.2.2.2.2.2.1
    have hT := hTot (ν u) hc.2.1
    rw [hT.1] at hr
    simp only [coordB, matrixTotal, Matrix.sub_apply, sum_sub_distrib] at hr
    have hi := hT.2
    unfold matrixTotal at hi ⊢
    dsimp only [h]
    linarith only [hr, hi]
  have hΨl := hasDerivAt_coordPsi_mass hBare
  have hΨl' : HasDerivAt (fun u => coordPsi b m N t (F u) (ν l)) s.psiBare l := by
    simpa only [s, evaluateFit, FitScalars.psiBare, shapeDefect, (hTot (ν l) (Ioo_subset_Icc_self hv)).1,
      div_eq_mul_inv, inv_pow, inv_inv] using hΨl
  have hΨv := evaluateFit_stiff_deriv hv ht hρ hE (hco l hl).1.2.2.1 h4 (fun v hv => (hTot v hv).1)
  have hAl := sum_total_deriv hBare
  have hAv : HasDerivAt (fun v => matrixTotal (refAvgHessian b m N v t (F l))) s.stiffAverageTotal (ν l) := by
    exact sum_total_deriv (fun x y => Fit.hessian_deriv (b := b) (m := m)
      referenceMatricesContDiff ht hv' hρ hE (hco l hl).1.2.2.1 h4 x y)
  have hAt : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => matrixTotal (refAvgHessian b m N p.2 t (F p.1))) (l, ν l) :=
    ContDiffAt.sum fun y _ => hA 0 y
  have hz := (fit_derivatives (b := b) (m := m) hν hr hfit hmass
    (hΨ.differentiableAt (by simp)) (hAt.differentiableAt (by simp)) hΨl' hΨv hAl hAv
    (show s.psiStiff ≠ 0 from ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hd).ne')
    (by positivity : h⁻¹ ^ 2 ≠ 0)).2
  rw [FitScalars.scaledZ]
  change zCoord b m ν r l = _ * (h ^ 2 * (s.bareTotal + s.stiffAverageTotal * (-s.psiBare * s.psiStiff⁻¹)))
  rw [hz, inv_pow h 2, inv_inv, div_eq_mul_inv, mul_assoc]
  rfl

end Phi44.Proofs.Fixed
