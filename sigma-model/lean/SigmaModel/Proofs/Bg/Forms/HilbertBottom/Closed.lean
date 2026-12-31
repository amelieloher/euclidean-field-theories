module

public import SigmaModel.Statements.Bg.Forms.HilbertComplex
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# `HilbertComplexClosed.Stmt`

The joint form domain and its closed graph in L232–L239, using the complex identity in L7400.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg
namespace HilbertComplexClosed

open FormCalc Spectrum

private theorem adjoint_domain_dense {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (hG : IsClosedGraph G) :
    Dense {v : F | ∃ u : E, GraphAdjoint G v u} := by
  let D := Gᗮ.map (WithLp.sndL 2 ℂ E F).toLinearMap
  have hbot : Dᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => hG.single_valued v ?_
    have hmem : WithLp.toLp 2 ((0 : E), v) ∈ Gᗮᗮ := by
      refine (Submodule.mem_orthogonal' _ _).2 fun w hw => ?_
      simpa [WithLp.prod_inner_apply] using
        (Submodule.mem_orthogonal' _ _).1 hv w.snd ⟨w, hw, rfl⟩
    let : CompleteSpace G := hG.closed.completeSpace_coe
    rwa [G.orthogonal_orthogonal] at hmem
  have hd : Dense (D : Set F) := by
    rw [dense_iff_closure_eq, ← D.topologicalClosure_coe, ← D.orthogonal_orthogonal_eq_closure]
    simp [hbot]
  apply hd.mono
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨-w.fst, fun p hp => ?_⟩
  have he := (Submodule.mem_orthogonal' _ _).1 hw p hp
  rw [WithLp.prod_inner_apply] at he
  change ⟪w.fst, p.fst⟫_ℂ + ⟪w.snd, p.snd⟫_ℂ = 0 at he
  change ⟪-w.fst, p.fst⟫_ℂ = ⟪w.snd, p.snd⟫_ℂ
  rw [inner_neg_left]
  exact neg_eq_of_add_eq_zero_left (by simpa only [add_comm] using he)

section

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G₀ : Submodule ℂ (WithLp 2 (E × F))} {G₁ : Submodule ℂ (WithLp 2 (F × H))}

private theorem joint_single_valued (h₀ : IsClosedGraph G₀) (h₁ : IsClosedGraph G₁)
    (q : WithLp 2 (E × H)) (hq : WithLp.toLp 2 ((0 : F), q) ∈ jointGraph ℂ G₀ G₁) :
    q = 0 := by
  obtain ⟨hadj, hout⟩ : GraphAdjoint G₀ 0 q.fst ∧ WithLp.toLp 2 ((0 : F), q.snd) ∈ G₁ := hq
  have hf : q.fst = 0 := by
    apply h₀.dense_domain.eq_zero_of_inner_left ℂ
    rintro u ⟨v, huv⟩
    simpa using hadj (WithLp.toLp 2 (u, v)) huv
  have hs := h₁.single_valued _ hout
  change q = WithLp.toLp 2 (0, 0)
  calc
    q = WithLp.toLp 2 (q.fst, q.snd) := rfl
    _ = _ := by rw [hf, hs]

variable [CompleteSpace E] [CompleteSpace F]

private theorem joint_domain_dense (h₀ : IsClosedGraph G₀) (h₁ : IsClosedGraph G₁)
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁) :
    Dense {v : F | ∃ q, WithLp.toLp 2 (v, q) ∈ jointGraph ℂ G₀ G₁} := by
  let K : Submodule ℂ F :=
    { carrier := {v | WithLp.toLp 2 (v, (0 : H)) ∈ G₁}
      zero_mem' := G₁.zero_mem
      add_mem' := by
        intro v w hv hw
        have h := G₁.add_mem hv hw
        change WithLp.toLp 2 (v + w, (0 : H) + 0) ∈ G₁ at h
        change WithLp.toLp 2 (v + w, (0 : H)) ∈ G₁
        simpa only [add_zero] using h
      smul_mem' := by
        intro c v hv
        have h := G₁.smul_mem c hv
        change WithLp.toLp 2 (c • v, c • (0 : H)) ∈ G₁ at h
        change WithLp.toLp 2 (c • v, (0 : H)) ∈ G₁
        simpa only [smul_zero] using h }
  have hK : IsClosed (K : Set F) := h₁.closed.preimage (by fun_prop)
  let : CompleteSpace K := hK.completeSpace_coe
  let P := K.starProjection
  let J := jointGraph ℂ G₀ G₁
  let D := J.map (WithLp.fstL 2 ℂ F (WithLp 2 (E × H))).toLinearMap
  have hD (v : F) (h : ∃ q, WithLp.toLp 2 (v, q) ∈ J) : v ∈ D := by
    obtain ⟨q, hq⟩ := h
    exact ⟨_, hq, rfl⟩
  have hproj (v : F) : WithLp.toLp 2 (P v, (0 : H)) ∈ G₁ :=
    K.starProjection_apply_mem v
  have hperp (v : F) : GraphAdjoint G₀ (v - P v) 0 := by
    intro w hw
    have hwK : w.snd ∈ K := hcomplex _ _ hw
    rw [inner_zero_left, Submodule.starProjection_inner_eq_zero v w.snd hwK]
  -- Test first against the outgoing domain projected to Kᗮ, then the adjoint domain projected to K.
  have hbot : Dᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hxD := (Submodule.mem_orthogonal' _ _).1 hx
    have hPx : x - P x = 0 := by
      apply h₁.dense_domain.eq_zero_of_inner_left ℂ
      rintro v ⟨d, hv⟩
      have hv' : WithLp.toLp 2 (v - P v, d) ∈ G₁ := by
        have h := G₁.sub_mem hv (hproj v)
        change WithLp.toLp 2 (v - P v, d - 0) ∈ G₁ at h
        simpa only [sub_zero] using h
      have hz := hxD _ (hD (v - P v) ⟨WithLp.toLp 2 ((0 : E), d), hperp v, hv'⟩)
      rw [inner_sub_right, ← K.inner_starProjection_left_eq_right, ← inner_sub_left] at hz
      exact hz
    apply (adjoint_domain_dense G₀ h₀).eq_zero_of_inner_left ℂ
    rintro v ⟨u, hv⟩
    have ha : GraphAdjoint G₀ (P v) u := by
      intro w hw
      have hz := hperp v w hw
      rw [inner_zero_left, inner_sub_left] at hz
      exact (hv w hw).trans (sub_eq_zero.mp hz.symm)
    have hz := hxD _ (hD (P v) ⟨WithLp.toLp 2 (u, (0 : H)), ha, hproj v⟩)
    rw [← K.inner_starProjection_left_eq_right, ← sub_eq_zero.mp hPx] at hz
    exact hz
  have hd : Dense (D : Set F) := by
    rw [dense_iff_closure_eq, ← D.topologicalClosure_coe, ← D.orthogonal_orthogonal_eq_closure]
    simp [hbot]
  apply hd.mono
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q.snd, hq⟩

end

end HilbertComplexClosed

open HilbertComplexClosed FormCalc in
/-- The joint Hodge graph is closed, single-valued and densely defined. -/
theorem HilbertComplexClosed.proof : HilbertComplexClosed.Stmt := by
  intro H₀ H₁ H₂ _ _ _ _ _ _ _ _ _ G₀ G₁ h₀ h₁ hcomplex
  exact ⟨isClosed_jointGraph G₀ G₁ h₁.closed, joint_single_valued h₀ h₁,
    joint_domain_dense h₀ h₁ hcomplex⟩

end SigmaModel.Bg
