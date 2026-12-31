module

public import SigmaModel.Statements.FormCalc.CostForms
import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hodge difference for graph projections

Proof of `FormCalc.HodgeDifference` at L5425–L5428 and L5757–L5760.

-/

public section

open scoped InnerProductSpace

namespace SigmaModel

open FormCalc Bg

namespace FormCalc.Response

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem minPair_mem (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E) :
    WithLp.toLp 2 ((minPair G U).fst, (minPair G U).snd) ∈ G :=
  (G.starProjection_apply_mem _ : minPair G U ∈ G)

theorem minPair_adj (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E) :
    GraphAdjoint G (minPair G U).snd (U - (minPair G U).fst) := by
  intro w hw
  have h := (HilbertMiddle.minPair_solves G U).2 w hw
  rw [inner_sub_left, sub_eq_iff_eq_add']
  simpa only [RCLike.ofReal_one, one_mul] using h.symm

theorem minPair_unique (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E)
    (P : WithLp 2 (E × F)) (hP : P ∈ G) (hadj : GraphAdjoint G P.snd (U - P.fst)) :
    minPair G U = P := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hP fun w hw => ?_
  rw [WithLp.prod_inner_apply]
  have h := hadj w hw
  change ⟪U - P.fst, w.fst⟫_𝕜 + ⟪0 - P.snd, w.snd⟫_𝕜 = 0
  rw [zero_sub, inner_neg_left, h]; ring

theorem minPair_norm (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E) :
    ((‖minPair G U‖ ^ 2 : ℝ) : 𝕜) = ⟪U, (minPair G U).fst⟫_𝕜 := by
  have h := Submodule.starProjection_inner_eq_zero (K := G) (WithLp.toLp 2 (U, 0)) (minPair G U)
    (G.starProjection_apply_mem _)
  have h1 : ⟪WithLp.toLp 2 (U, (0 : F)), minPair G U⟫_𝕜 = ⟪minPair G U, minPair G U⟫_𝕜 := by
    rw [← sub_eq_zero, ← inner_sub_left]; exact h
  rw [inner_self_eq_norm_sq_to_K] at h1
  rw [WithLp.prod_inner_apply] at h1
  simp only [inner_zero_left, add_zero] at h1
  push_cast
  exact h1.symm

end FormCalc.Response

open FormCalc.Response

private theorem hodgeDifference.{u, v} : FormCalc.HodgeDifference.Stmt.{u, v} := by
  intro 𝕜 _ H₀ H₁ H₂ _ _ _ _ _ _ G₀ G₁ _ _ _ hd V S hS mj
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (minPair G₁ V).fst := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (minPair G₁ V).snd := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (minPair G₀ S).fst := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (minPair G₀ S).snd := ⟨_, rfl⟩
  have m0 : WithLp.toLp 2 (a, b) ∈ G₀ := by rw [ha, hb]; exact minPair_mem G₀ S
  have m1 : WithLp.toLp 2 (Y, T) ∈ G₁ := by rw [hY, hT]; exact minPair_mem G₁ V
  have j0 : GraphAdjoint G₀ b (S - a) := by rw [ha, hb]; exact minPair_adj G₀ S
  have j1 : GraphAdjoint G₁ T (V - Y) := by rw [hY, hT]; exact minPair_adj G₁ V
  have e : mj = WithLp.toLp 2 (Y - b, WithLp.toLp 2 (a, T)) := by
    refine minPair_unique (E := H₁) (F := WithLp 2 (H₀ × H₂)) _ _ _ ⟨?_, ?_⟩ ?_
    · intro w hw
      have a1 : ⟪S - a, w.fst⟫_𝕜 = ⟪b, w.snd⟫_𝕜 := j0 w hw
      have a2 : ⟪S, w.fst⟫_𝕜 = ⟪V, w.snd⟫_𝕜 := hS w hw
      have a3 : ⟪V - Y, w.snd⟫_𝕜 = ⟪T, (0 : H₂)⟫_𝕜 := j1 _ (hd w.fst w.snd hw)
      change ⟪a, w.fst⟫_𝕜 = ⟪Y - b, w.snd⟫_𝕜
      rw [inner_sub_left] at a1 a3 ⊢
      rw [inner_zero_right] at a3
      linear_combination a2 - a1 + a3
    · have h := G₁.sub_mem m1 (hd _ _ m0)
      have h' : WithLp.toLp 2 (Y - b, T - 0) ∈ G₁ := h
      rwa [sub_zero] at h'
    · rintro w ⟨h1, h2⟩
      have b1 : ⟪V - Y, w.fst⟫_𝕜 = ⟪T, w.snd.snd⟫_𝕜 := j1 _ h2
      have b2 : ⟪w.snd.fst, a⟫_𝕜 = ⟪w.fst, b⟫_𝕜 := h1 _ m0
      have b3 : ⟪a, w.snd.fst⟫_𝕜 = ⟪b, w.fst⟫_𝕜 := by
        rw [← inner_conj_symm, b2, inner_conj_symm]
      rw [WithLp.prod_inner_apply]
      change ⟪V - (Y - b), w.fst⟫_𝕜 = ⟪a, w.snd.fst⟫_𝕜 + ⟪T, w.snd.snd⟫_𝕜
      rw [inner_sub_left] at b1 ⊢
      rw [inner_sub_left]
      linear_combination b1 - b3
  refine ⟨?_, ?_⟩
  swap
  · rw [← hY, ← hT, ← ha, ← hb]
    exact e
  have n1 : ((‖minPair G₁ V‖ ^ 2 : ℝ) : 𝕜) = ⟪V, Y⟫_𝕜 := by
    rw [hY]
    exact minPair_norm G₁ V
  have n2 : ((‖mj‖ ^ 2 : ℝ) : 𝕜) = ⟪V, mj.fst⟫_𝕜 :=
    minPair_norm (E := H₁) (F := WithLp 2 (H₀ × H₂)) _ V
  have n3 : ((‖minPair G₀ S‖ ^ 2 : ℝ) : 𝕜) = ⟪S, a⟫_𝕜 := by
    rw [ha]
    exact minPair_norm G₀ S
  have n4 : ⟪S, a⟫_𝕜 = ⟪V, b⟫_𝕜 := hS _ m0
  have n5 : mj.fst = Y - b := by rw [e]; rfl
  rw [n5, inner_sub_right] at n2
  have hnorm :
      ((‖minPair G₁ V‖ ^ 2 : ℝ) : 𝕜) = ((‖mj‖ ^ 2 + ‖minPair G₀ S‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_add, n1, n2, n3, n4]; ring
  exact_mod_cast hnorm

/-- The exterior and Hodge graph projection values differ by the scalar adjoint contribution. -/
theorem FormCalc.HodgeDifference.proof : FormCalc.HodgeDifference.Stmt :=
  hodgeDifference

end SigmaModel
