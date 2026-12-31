module

public import SigmaModel.Statements.Bg.Oper.Spectrum

/-! # Shifted resolvent in the generator graph and gradient stability, L8155–L8186. -/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel.FieldCouplingProof

open Bg Bg.Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))}

/-- The second coordinate of a resolvent solution gives its generator at any
strictly positive shift. -/
theorem shifted_resolvent_generator [CompleteSpace E]
    {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsFormCalculus G P)
    (s : ℝ) (hs : 0 < s) (a : E) :
    IsGenerator G (P (resolventSymbol s) a) (s⁻¹ • (a - P (resolventSymbol s) a)) := by
  obtain ⟨u, ⟨hu, hu₁⟩, _⟩ := hP.resolvent s hs a
  refine ⟨u.snd, ?_, ?_⟩
  · rw [← hu₁, WithLp.toLp_ofLp]
    exact hu.1
  · intro v hv
    rw [← hu₁, inner_smul_left_eq_smul, inner_sub_left]
    have h := hu.2 v hv
    have he : ⟪a, v.fst⟫_ℂ - ⟪u.fst, v.fst⟫_ℂ =
        (s : ℂ) * ⟪u.snd, v.snd⟫_ℂ := by linear_combination -h
    rw [he]
    simp [Complex.real_smul, hs.ne']

/-- Generator values on a dense graph domain are unique. -/
theorem generator_value_unique (hG : IsClosedGraph G) {f h₁ h₂ : E}
    (h₁g : IsGenerator G f h₁) (h₂g : IsGenerator G f h₂) : h₁ = h₂ := by
  obtain ⟨d₁, hd₁, ha₁⟩ := h₁g
  obtain ⟨d₂, hd₂, ha₂⟩ := h₂g
  have hdiff : WithLp.toLp 2 ((0 : E), d₁ - d₂) ∈ G := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using G.sub_mem hd₁ hd₂
  have he : d₁ = d₂ := sub_eq_zero.mp (hG.single_valued _ hdiff)
  have hz : ∀ v ∈ {f : E | ∃ d : F, WithLp.toLp 2 (f, d) ∈ G},
      ⟪h₁ - h₂, v⟫_ℂ = 0 := by
    rintro v ⟨d, hd⟩
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((ha₁ _ hd).trans (by rw [he]; exact (ha₂ _ hd).symm))
  have hzero : ∀ v : E, ⟪h₁ - h₂, v⟫_ℂ = 0 :=
    fun v => (closure_minimal hz
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
      (hG.dense_domain v)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero (h₁ - h₂)))

/-- The graph norm of the generator controls the form norm of its first
coordinate by integration by parts. -/
theorem generator_gradient_bound {f h : E} {d : F}
    (hd : WithLp.toLp 2 (f, d) ∈ G) (hh : GraphAdjoint G d h) :
    ‖d‖ ^ 2 ≤ ‖f‖ * ‖h‖ := by
  have he := hh (WithLp.toLp 2 (f, d)) hd
  change ⟪h, f⟫_ℂ = ⟪d, d⟫_ℂ at he
  have hn := norm_inner_le_norm (𝕜 := ℂ) h f
  have hr := (Complex.re_le_norm ⟪h, f⟫_ℂ).trans hn
  rw [he] at hr
  change RCLike.re ⟪d, d⟫_ℂ ≤ _ at hr
  rw [inner_self_eq_norm_sq] at hr
  simpa only [mul_comm] using hr

/-- The generator graph is closed under addition. -/
theorem generator_add {f g a b : E} (hf : IsGenerator G f a) (hg : IsGenerator G g b) :
    IsGenerator G (f + g) (a + b) := by
  obtain ⟨d, hd, ha⟩ := hf
  obtain ⟨e, he, hb⟩ := hg
  refine ⟨d + e, ?_, ?_⟩
  · simpa only [← WithLp.toLp_add, Prod.mk_add_mk] using G.add_mem hd he
  · intro w hw
    rw [inner_add_left, inner_add_left, ha w hw, hb w hw]

/-- The generator graph is closed under complex scalar multiplication. -/
theorem generator_smul (c : ℂ) {f a : E} (hf : IsGenerator G f a) :
    IsGenerator G (c • f) (c • a) := by
  obtain ⟨d, hd, ha⟩ := hf
  refine ⟨c • d, ?_, ?_⟩
  · simpa only [← WithLp.toLp_smul, Prod.smul_mk] using G.smul_mem c hd
  · intro w hw
    rw [inner_smul_left, inner_smul_left, ha w hw]

end SigmaModel.FieldCouplingProof
