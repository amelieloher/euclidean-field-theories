module

public import SigmaModel.Proofs.Bg.Forms.GradientFibre.LocalCore
public import SigmaModel.Proofs.Point.SlowTests.Cylinder
public import SigmaModel.Statements.FormCalc.Subdivision

/-!
# Smooth trials for the response (L5635–L5649)
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Additive

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} (μ : Measure (Config ι n)) [IsFiniteMeasure μ]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure μ] in
/-- The squared distance of a trial from a represented input in scalar L². -/
theorem scalar_error {X : Config ι n → ℂ} (u v : FunL2 μ) (hu : u =ᵐ[μ] X) :
    (∫ q, ‖X q - v q‖ ^ 2 ∂μ) = ‖u - v‖ ^ 2 := by
  symm
  apply PointDual.lp_norm_sq_eq_integral
  filter_upwards [Lp.coeFn_sub u v, hu] with q hq hx
  simpa only [Pi.sub_apply, hx] using hq

/-- The response is bounded below by any uniform lower bound on smooth trial energies. -/
theorem le_response_of_smooth (X : LocalFun ι n) {z b : ℝ}
    (h : ∀ F : LocalFun ι n,
      b ≤ (∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂μ) +
        z * ∫ q, ‖X.val q - F.val q‖ ^ 2 ∂μ) :
    b ≤ responseMin μ X.val z := by
  classical
  let u := (PointSlow.val_memLp μ X).toLp X.val
  have hu : u =ᵐ[μ] X.val := (PointSlow.val_memLp μ X).coeFn_toLp
  let E (p : WithLp 2 (FunL2 μ × FormL2 μ)) := ‖p.snd‖ ^ 2 + z * ‖u - p.fst‖ ^ 2
  have hE : Continuous E :=
    ((WithLp.continuous_snd 2 _ _).norm.pow 2).add
      (continuous_const.mul ((continuous_const.sub (WithLp.continuous_fst 2 _ _)).norm.pow 2))
  unfold responseMin
  apply le_csInf
  · exact ⟨_, 0, Submodule.zero_mem _, rfl⟩
  · rintro e ⟨p, hp, rfl⟩
    rw [scalar_error μ u p.fst hu]
    change b ≤ E p
    have hs : {p : WithLp 2 (FunL2 μ × FormL2 μ) | ∃ F : LocalFun ι n,
      p.fst =ᵐ[μ] F.val ∧ p.snd =ᵐ[μ.prod Measure.count] fun q => F.grad q.1 q.2} ⊆
        {p | b ≤ E p} := by
      rintro v ⟨F, hF, hd⟩
      have hpair : v = PointSlow.cylinderPair μ F := by
        apply WithLp.ofLp_injective
        exact Prod.ext (Lp.ext (hF.trans (PointSlow.cylinderPair_val μ F).symm))
          (Lp.ext (hd.trans (PointSlow.cylinderPair_grad μ F).symm))
      subst v
      have hgrad := PointSlow.cylinderPair_energy μ F
      have hsum (q : Config ι n) :
          ∑ x ∈ F.sites, ‖F.grad q x‖ ^ 2 = ∑ x, ‖F.grad q x‖ ^ 2 := by
        exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
          simp [PointSlow.grad_off F q hx]
      simp_rw [hsum] at hgrad
      change b ≤ E (PointSlow.cylinderPair μ F)
      rw [show E (PointSlow.cylinderPair μ F) =
        ‖(PointSlow.cylinderPair μ F).snd‖ ^ 2 +
          z * ‖u - (PointSlow.cylinderPair μ F).fst‖ ^ 2 from rfl,
        hgrad, ← scalar_error μ u _ hu]
      refine le_of_le_of_eq (h F) (congrArg (fun v => _ + z * v) ?_)
      apply integral_congr_ae
      filter_upwards [PointSlow.cylinderPair_val μ F] with q hq
      rw [hq]
    apply closure_minimal hs (isClosed_le continuous_const hE)
    rwa [← gradGraph_eq_closure_local]

end SigmaModel.FormCalc.Additive
