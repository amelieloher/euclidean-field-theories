module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Graph
import SigmaModel.Proofs.FormCalc.Response.Graph

/-!
# Real and complex exterior derivative graphs

Proof of `Bg.FormComplexify.Stmt`, the splitting at L416–L423 and L5425.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.FormComplexify

open FormCalc

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

private theorem combine_inner_re (V W : FormSp ℝ ν p × FormSp ℝ ν p) :
    (⟪combine V, combine W⟫_ℂ).re = ⟪V.1, W.1⟫_ℝ + ⟪V.2, W.2⟫_ℝ := by
  change Complex.reCLM ⟪(combine V).val, (combine W).val⟫_ℂ =
    ⟪V.1.val, W.1.val⟫_ℝ + ⟪V.2.val, W.2.val⟫_ℝ
  rw [L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _),
    L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [combine_ae V, combine_ae W] with q hv hw
  simp only [Complex.reCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Complex.re_sum, star_trivial, hw, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  change ((_ : ℂ) * star ((combine V).val q I)).re = _
  rw [hv I, Complex.star_def]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private theorem combine_inner_im (V W : FormSp ℝ ν p × FormSp ℝ ν p) :
    (⟪combine V, combine W⟫_ℂ).im = ⟪V.1, W.2⟫_ℝ - ⟪V.2, W.1⟫_ℝ := by
  change Complex.imCLM ⟪(combine V).val, (combine W).val⟫_ℂ =
    ⟪V.1.val, W.2.val⟫_ℝ - ⟪V.2.val, W.1.val⟫_ℝ
  rw [L2.inner_def, ← Complex.imCLM.integral_comp_comm (L2.integrable_inner _ _),
    L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [combine_ae V, combine_ae W] with q hv hw
  simp only [Complex.imCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Complex.im_sum, star_trivial, hw, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I _
  change ((_ : ℂ) * star ((combine V).val q I)).im = _
  rw [hv I, Complex.star_def]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

private theorem combine_norm (V : FormSp ℝ ν p × FormSp ℝ ν p) :
    ‖combine V‖ ^ 2 = ‖V.1‖ ^ 2 + ‖V.2‖ ^ 2 := by
  have h := combine_inner_re V V
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  change (↑‖combine V‖ ^ 2 : ℂ).re = ‖V.1‖ ^ 2 + ‖V.2‖ ^ 2 at h
  rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h

private theorem combine_adjoint (w : ι → ℝ) (V : FormSp ℝ ν p × FormSp ℝ ν p)
    (T : FormSp ℝ ν (p + 1) × FormSp ℝ ν (p + 1)) :
    GraphAdjoint (extGraph ℂ ν w p) (combine T) (combine V) ↔
      GraphAdjoint (extGraph ℝ ν w p) T.1 V.1 ∧
      GraphAdjoint (extGraph ℝ ν w p) T.2 V.2 := by
  constructor
  · intro h
    have ht (Q : WithLp 2 (FormSp ℝ ν p × FormSp ℝ ν (p + 1)))
        (hQ : Q ∈ extGraph ℝ ν w p) :
        ⟪combine V, combine (Q.fst, 0)⟫_ℂ = ⟪combine T, combine (Q.snd, 0)⟫_ℂ := by
      have hmem : WithLp.toLp 2 (combine (Q.fst, 0), combine (Q.snd, 0)) ∈
          extGraph ℂ ν w p := (combine_graph w (Q.fst, 0) (Q.snd, 0)).mpr
            ⟨hQ, (extGraph ℝ ν w p).zero_mem⟩
      exact h (WithLp.toLp 2 (combine (Q.fst, 0), combine (Q.snd, 0))) hmem
    refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
    · have hr := congrArg Complex.re (ht Q hQ)
      simpa only [combine_inner_re, inner_zero_right, add_zero] using hr
    · have hi := congrArg Complex.im (ht Q hQ)
      have he : -⟪V.2, Q.fst⟫_ℝ = -⟪T.2, Q.snd⟫_ℝ := by
        simpa only [combine_inner_im, inner_zero_right, zero_sub] using hi
      exact neg_injective he
  · rintro ⟨h₁, h₂⟩ Q hQ
    let X := (mapForm Complex.reCLM Q.fst, mapForm Complex.imCLM Q.fst)
    let Y := (mapForm Complex.reCLM Q.snd, mapForm Complex.imCLM Q.snd)
    have hx : combine X = Q.fst := combine_parts _
    have hy : combine Y = Q.snd := combine_parts _
    have hg := (combine_graph w X Y).mp
      (show WithLp.toLp 2 (combine X, combine Y) ∈ extGraph ℂ ν w p by
        rw [hx, hy]; exact hQ)
    have hg₁ := h₁ _ hg.1
    have hg₂ := h₂ _ hg.2
    have hg₃ := h₁ _ hg.2
    have hg₄ := h₂ _ hg.1
    change ⟪combine V, Q.fst⟫_ℂ = ⟪combine T, Q.snd⟫_ℂ
    rw [← hx, ← hy]
    apply Complex.ext
    · rw [combine_inner_re, combine_inner_re]
      exact congrArg₂ (· + ·) hg₁ hg₂
    · rw [combine_inner_im, combine_inner_im]
      exact congrArg₂ (· - ·) hg₃ hg₄

private theorem combine_minPair (w : ι → ℝ) (V : FormSp ℝ ν p × FormSp ℝ ν p) :
    minPair (extGraph ℂ ν w p) (combine V) = WithLp.toLp 2
      (combine ((minPair (extGraph ℝ ν w p) V.1).fst,
        (minPair (extGraph ℝ ν w p) V.2).fst),
       combine ((minPair (extGraph ℝ ν w p) V.1).snd,
        (minPair (extGraph ℝ ν w p) V.2).snd)) := by
  let G := extGraph ℝ ν w p
  let A := minPair G V.1
  let B := minPair G V.2
  apply FormCalc.Response.minPair_unique
  · apply (combine_graph w (A.fst, B.fst) (A.snd, B.snd)).mpr
    exact ⟨FormCalc.Response.minPair_mem G V.1, FormCalc.Response.minPair_mem G V.2⟩
  · change GraphAdjoint (extGraph ℂ ν w p) (combine (A.snd, B.snd))
      (combine V - combine (A.fst, B.fst))
    rw [← combine_sub]
    apply (combine_adjoint w _ _).mpr
    exact ⟨FormCalc.Response.minPair_adj G V.1, FormCalc.Response.minPair_adj G V.2⟩

theorem proof : FormComplexify.Stmt := by
  intro ι _ n p ν _
  refine ⟨fun _ => combine, fun _ => combine_bijective, fun _ => combine_ae,
    fun _ => combine_norm, fun w V T => ?_⟩
  exact ⟨combine_graph w V T, combine_adjoint w V T, combine_minPair w V⟩

end SigmaModel.Bg.FormComplexify

