module

public import SigmaModel.Statements.Geom.ProfileSampling
public import SigmaModel.Proofs.Geom.Profile.Regular
public import SigmaModel.Proofs.Geom.CutEnergy.Grid
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! InsertionProfileRiemann, P2:L3982–3990. -/

public section

namespace SigmaModel

open MeasureTheory Set

namespace CutEnergy

private theorem density_lipschitz (q : E2 → Amb 3) {B C : ℝ}
    (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hfirst : ∀ x, ‖fderiv ℝ q x‖ ≤ B)
    (hsecond : ∀ x y, ‖fderiv ℝ q x - fderiv ℝ q y‖ ≤ C * ‖x - y‖) :
    ∀ x y, |insertionEnergyDensity q x - insertionEnergyDensity q y| ≤
      (2 * B * C) * ‖x - y‖ := by
  intro x y
  have hterm (i : Fin 2) :
      |‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ^ 2 -
        ‖fderiv ℝ q y (EuclideanSpace.single i 1)‖ ^ 2| ≤
          (2 * B * C) * ‖x - y‖ := by
    let v : E2 := EuclideanSpace.single i 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hx : ‖fderiv ℝ q x v‖ ≤ B := by
      simpa [hv] using ((fderiv ℝ q x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hfirst x) (norm_nonneg v))
    have hy : ‖fderiv ℝ q y v‖ ≤ B := by
      simpa [hv] using ((fderiv ℝ q y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hfirst y) (norm_nonneg v))
    have hd : |‖fderiv ℝ q x v‖ - ‖fderiv ℝ q y v‖| ≤ C * ‖x - y‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have h := (fderiv ℝ q x - fderiv ℝ q y).le_opNorm v
      rw [hv, mul_one, sub_apply] at h
      exact h.trans (hsecond x y)
    change |‖fderiv ℝ q x v‖ ^ 2 - ‖fderiv ℝ q y v‖ ^ 2| ≤ _
    rw [show ‖fderiv ℝ q x v‖ ^ 2 - ‖fderiv ℝ q y v‖ ^ 2 =
      (‖fderiv ℝ q x v‖ - ‖fderiv ℝ q y v‖) *
        (‖fderiv ℝ q x v‖ + ‖fderiv ℝ q y v‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖fderiv ℝ q x v‖ + ‖fderiv ℝ q y v‖)]
    calc
      _ ≤ (C * ‖x - y‖) * (2 * B) :=
        mul_le_mul hd (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  unfold insertionEnergyDensity
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ← sub_div, abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have h := abs_add_le
    (‖fderiv ℝ q x (EuclideanSpace.single 0 1)‖ ^ 2 -
      ‖fderiv ℝ q y (EuclideanSpace.single 0 1)‖ ^ 2)
    (‖fderiv ℝ q x (EuclideanSpace.single 1 1)‖ ^ 2 -
      ‖fderiv ℝ q y (EuclideanSpace.single 1 1)‖ ^ 2)
  rw [show _ + _ - (_ + _) =
      (‖fderiv ℝ q x (EuclideanSpace.single 0 1)‖ ^ 2 -
        ‖fderiv ℝ q y (EuclideanSpace.single 0 1)‖ ^ 2) +
      (‖fderiv ℝ q x (EuclideanSpace.single 1 1)‖ ^ 2 -
        ‖fderiv ℝ q y (EuclideanSpace.single 1 1)‖ ^ 2) by ring]
  linarith [hterm 0, hterm 1]

private theorem density_zero_of_exterior (q : E2 → Amb 3) (p : Amb 3) (R : ℝ)
    (hq : ∀ x, R ≤ ‖x‖ → q x = p) (x : E2) (hx : R < ‖x‖) :
    insertionEnergyDensity q x = 0 := by
  have he : q =ᶠ[nhds x] (fun _ => p) := by
    have hn : {y : E2 | R < ‖y‖} ∈ nhds x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    filter_upwards [hn] with y hy
    change R < ‖y‖ at hy
    exact hq y hy.le
  have hd : fderiv ℝ q x = 0 := he.fderiv_eq.trans (by simp)
  simp [insertionEnergyDensity, hd]

private theorem derivative_lipschitz (q : E2 → Amb 3) (hq : ContDiff ℝ 2 q)
    {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ 2 q x‖ ≤ C) :
    ∀ x y, ‖fderiv ℝ q x - fderiv ℝ q y‖ ≤ C * ‖x - y‖ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  have hb (x : E2) : ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ C := by
    have h := hC x
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
    exact h
  intro x y
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hd.differentiable (by norm_num) _) (fun z _ => hb z)
    convex_univ (mem_univ y) (mem_univ x)

end CutEnergy

private theorem riemann_of_regular (hreg : InsertionProfileRegular.Stmt) :
    InsertionProfileRiemann.Stmt := by
  intro ψ hψ D hD
  obtain ⟨B, hB, h⟩ := hreg ψ hψ 1 le_rfl D hD
  let A := ContinuousLinearEquiv.refl ℝ E2
  have hA : ‖A.toContinuousLinearMap‖ ≤ 1 := by
    simp [A]
  obtain ⟨hsmooth, hprop⟩ := h A hA (by simp [A])
  refine ⟨4 * B^2 * (4 * D + 7)^2, by positivity, ?_⟩
  intro t ht a q f
  have ht0 : 0 < t := by linarith
  obtain ⟨_, hext, hj, _⟩ := hprop t ht0
  have hq : ContDiff ℝ 2 q := by
    have hc : ContDiff ℝ 2 (fun x : E2 => (t, x)) := contDiff_const.prodMk contDiff_id
    apply contDiffOn_univ.mp
    exact (hsmooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)))).comp
      hc.contDiffOn (fun _ _ => ht0)
  have hfirst (x : E2) : ‖fderiv ℝ q x‖ ≤ B / t := by
    have h' := hj 1 (by norm_num) (by norm_num) x
    simpa only [pow_one, norm_iteratedFDeriv_one] using h'
  have hsecond := CutEnergy.derivative_lipschitz q hq (fun x => hj 2 (by norm_num)
    (by norm_num) x)
  have hf : Continuous (insertionEnergyDensity q) := by
    have hd := hq.continuous_fderiv (by norm_num)
    unfold insertionEnergyDensity
    exact (continuous_finsetSum _ (fun i _ =>
      (hd.clm_apply continuous_const).norm.pow 2)).div_const 2
  have hzero (x : E2) (hx : 2 * D * t < ‖x‖) : insertionEnergyDensity q x = 0 :=
    CutEnergy.density_zero_of_exterior q _ _ hext x hx
  have hLip := CutEnergy.density_lipschitz q (by positivity : 0 ≤ B / t)
    (by positivity : 0 ≤ B / t^2) hfirst hsecond
  obtain ⟨hs, hi, herr⟩ := CutEnergy.grid_riemann (insertionEnergyDensity q) hf (-a)
    (by positivity : 0 ≤ 2 * D * t) (by positivity : 0 ≤ 2 * (B / t) * (B / t^2))
    hzero hLip
  simp only [neg_add_eq_sub] at hs herr
  refine ⟨hs, hi, herr.trans ?_⟩
  have hlin : 2 * (2 * D * t) + 7 ≤ (4 * D + 7) * t := by nlinarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (2 * D * t) + 7) hlin 2
  calc
    _ ≤ ((4 * D + 7) * t)^2 * (2 * (2 * (B / t) * (B / t^2))) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by field_simp; ring

theorem InsertionProfileRiemann.proof : InsertionProfileRiemann.Stmt :=
  riemann_of_regular InsertionProfileRegular.proof

end SigmaModel
