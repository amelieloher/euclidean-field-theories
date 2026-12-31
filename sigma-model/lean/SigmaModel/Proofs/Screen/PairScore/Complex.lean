module

public import SigmaModel.Proofs.FormCalc.Score.ComplexPair
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.FormCalc.Subdivision.Integral

/-! Real sources in the complex tensor estimate for ScreenPairScore, L5924–L5933. -/

public section

open MeasureTheory

namespace SigmaModel.ScreenPairScore

open FormCalc Bg

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

private theorem cls_eq_of_class {𝕜 : Type} [RCLike 𝕜]
    {W : Config ι n → Idx ι n p → 𝕜} {R : FormSp 𝕜 ν p} (hR : IsClass R W) :
    cls ν W = R := by
  have hf : ∀ᵐ q ∂ν, arr (W q) ∈ fibre 𝕜 q p := by
    filter_upwards [hR, R.property] with q hq hf
    rwa [← hq]
  exact Subtype.ext (Lp.ext (((FieldClass.proof 𝕜 ι n p ν).1 _
    (FormCalc.Subdivision.class_memLp hR) hf).trans hR.symm))

/-- Casting a real form class to the complex scalars preserves its norm and its minimum. -/
theorem complex_cast_class (hC : FormComplexify.Stmt) [IsFiniteMeasure ν]
    (R : FormSp ℝ ν p) (W : Config ι n → Idx ι n p → ℝ) (hR : IsClass R W) :
    let S : FormSp ℂ ν p := cls ν (fun q I => (W q I : ℂ))
    IsClass S (fun q I => (W q I : ℂ)) ∧ ‖S‖ ^ 2 = ‖R‖ ^ 2 ∧
      ∀ w : ι → ℝ, minCost w S = minCost w R := by
  intro S
  obtain ⟨C, _, hC, hnorm, hpair⟩ := hC ι n p ν
  have hzero : ∀ᵐ q ∂ν, (0 : FormSp ℝ ν p).val q = 0 := Lp.coeFn_zero _ _ _
  have hcl : IsClass (C p (R, 0)) (fun q I => (W q I : ℂ)) := by
    filter_upwards [hC p (R, 0), hR, hzero] with q hq hr hz
    apply PiLp.ext
    intro I
    rw [hq I, show R.val q = arr (W q) from hr, hz]
    simp only [arr, WithLp.ofLp_toLp, RCLike.ofReal_real_eq_id, id_eq,
      PiLp.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_mul]
    rfl
  have he : S = C p (R, 0) := cls_eq_of_class hcl
  rw [he]
  refine ⟨hcl, by simpa using hnorm p (R, 0), fun w => ?_⟩
  unfold minCost
  rw [(hpair w (R, 0) (0, 0)).2.2]
  have hz : minPair (extGraph ℝ ν w p) 0 = 0 := by
    unfold minPair
    change (extGraph ℝ ν w p).starProjection 0 = 0
    exact map_zero _
  simp only [hz, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    hnorm, WithLp.zero_fst, WithLp.zero_snd, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

end SigmaModel.ScreenPairScore
