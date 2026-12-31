module

public import SigmaModel.Proofs.Euclid.Flow.Gradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! EuclidFlowContraction, P2:L2570. The squared distance has derivative
at most minus twice the convexity constant times the squared distance. -/

public section

open MeasureTheory Finset
namespace SigmaModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem energy_decay {f f' : ℝ → ℝ} {γ T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Set.Icc 0 T))
    (hd : ∀ s ∈ Set.Ioo 0 T, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Set.Ioo 0 T, f' s ≤ -2 * γ * f s) :
    f T ≤ Real.exp (-2 * γ * T) * f 0 := by
  let g : ℝ → ℝ := fun s => Real.exp (2 * γ * s) * f s
  have hg (s) (hs : s ∈ Set.Ioo 0 T) :
      HasDerivAt g (Real.exp (2 * γ * s) * (2 * γ * f s + f' s)) s := by
    convert (((hasDerivAt_id s).const_mul (2 * γ)).exp.mul (hd s hs)) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have hm : AntitoneOn g (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
    · rw [interior_Icc]
      exact fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hb s hs])
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩)
    (show T ∈ Set.Icc 0 T from ⟨hT,le_rfl⟩) hT
  change Real.exp (2 * γ * T) * f T ≤ Real.exp (2 * γ * 0) * f 0 at h
  rw [mul_zero, Real.exp_zero, one_mul] at h
  rw [show -2 * γ * T = -(2 * γ * T) by ring, Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr h

private theorem contraction_path {γ : ℝ} {W : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) {a b : ℝ → EuclidCoords ι d}
    (ha : Continuous a) (hb : Continuous b)
    (hd : ∀ s > 0, HasDerivAt (fun r => a r - b r)
      (-(euclidGrad W (a s) - euclidGrad W (b s))) s)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖(WithLp.toLp 2 (a T - b T) : EuclideanSpace ℝ (EuclidCoord ι d))‖ ≤
      Real.exp (-γ * T) *
        ‖(WithLp.toLp 2 (a 0 - b 0) : EuclideanSpace ℝ (EuclidCoord ι d))‖ := by
  let f : ℝ → ℝ := fun s => ∑ c, (a s c - b s c)^2
  have hf : Continuous f := continuous_finsetSum _ fun c _ =>
    ((continuous_apply c).comp ha |>.sub ((continuous_apply c).comp hb)).pow _
  have hder (s : ℝ) (hs : 0 < s) :
      HasDerivAt f (∑ c, 2 * (a s c - b s c) *
        -(euclidGrad W (a s) c - euclidGrad W (b s) c)) s := by
    have hc (c : EuclidCoord ι d) := (hasDerivAt_pi.mp (hd s hs)) c
    convert HasDerivAt.sum (u := Finset.univ) (fun c _ => (hc c).pow 2) using 1
    · ext r
      simp [f, Pi.sub_apply]
    · apply sum_congr rfl
      intro c _
      simp
  have hbound (s : ℝ) :
      (∑ c, 2 * (a s c - b s c) *
        -(euclidGrad W (a s) c - euclidGrad W (b s) c)) ≤ -2 * γ * f s := by
    have h := EuclidFlowTools.grad_mono hW (a s) (b s)
    rw [show (∑ c, 2 * (a s c - b s c) *
        -(euclidGrad W (a s) c - euclidGrad W (b s) c)) =
        -2 * ∑ c, (a s c - b s c) *
          (euclidGrad W (a s) c - euclidGrad W (b s) c) by
      rw [mul_sum]
      apply sum_congr rfl
      intro c _
      ring]
    dsimp [f]
    linarith
  have h := energy_decay hT hf.continuousOn (fun s hs => hder s hs.1)
    (fun s _ => hbound s)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← Real.exp_nat_mul]
  have hn (s : ℝ) :
      ‖(WithLp.toLp 2 (a s - b s) : EuclideanSpace ℝ (EuclidCoord ι d))‖ ^ 2 = f s := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [f, Real.norm_eq_abs, sq_abs]
  rw [hn, hn]
  have he : (2 : ℝ) * (-γ * T) = -2 * γ * T := by ring
  change f T ≤ Real.exp (2 * (-γ*T)) * f 0
  rw [he]
  exact h

theorem EuclidFlowContraction.proof : EuclidFlowContraction.Stmt := by
  intro ι _ _ d γ b W N X _ hN hW hX ξ z u t ht
  have ha := (hX.2 ξ z).1
  have hb := (hX.2 ξ u).1
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun r => X ξ z r - X ξ u r)
        (-(euclidGrad W (X ξ z s) - euclidGrad W (X ξ u s))) s := by
    let g : ℝ → EuclidCoords ι d := fun r =>
      euclidGrad W (X ξ z r) - euclidGrad W (X ξ u r)
    have hg : Continuous g := ((EuclidFlowTools.contDiff_grad hW.2.1).continuous.comp ha).sub
      ((EuclidFlowTools.contDiff_grad hW.2.1).continuous.comp hb)
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 s) hg.stronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt
    apply ((hi.neg).const_add (z - u)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with r hr
    rw [(hX.2 ξ z).2 r hr.le, (hX.2 ξ u).2 r hr.le]
    change _ = z - u + -(∫ x in 0..r, g x)
    dsimp only [g]
    rw [intervalIntegral.integral_sub (f := fun s => euclidGrad W (X ξ z s))
      (g := fun s => euclidGrad W (X ξ u s))
      (((EuclidFlowTools.contDiff_grad hW.2.1).continuous.comp ha).intervalIntegrable 0 r)
      (((EuclidFlowTools.contDiff_grad hW.2.1).continuous.comp hb).intervalIntegrable 0 r)]
    abel
  have h := contraction_path hW ha hb hd ht
  rw [(hX.2 ξ z).2 0 le_rfl, (hX.2 ξ u).2 0 le_rfl] at h
  simpa [ (hN.2.2.1 ξ).2 ] using h

end SigmaModel
