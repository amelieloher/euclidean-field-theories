module

public import SigmaModel.Defs.Mob.Residual
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Exterior envelopes for MobConditionalLower, L5620–L5631. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobLower

variable {R n : ℕ} [NeZero R] {β : ℝ} {Q : Finset (Site R R)}

theorem exterior_mono {a b : ℝ} {p : ℝ} {P P' : Config (Site R R) n → ℝ → Prop}
    (h : MobExteriorBound β Q p a P) (hab : a ≤ b)
    (hp : ∀ η E, 0 ≤ E → P η E → P' η E) : MobExteriorBound β Q p b P' := by
  obtain ⟨E, hm, he, hnorm, hae⟩ := h
  exact ⟨E, hm, he, hnorm.trans (ENNReal.ofReal_le_ofReal hab),
    hae.mono fun η hη => ⟨hη.1,hp η _ hη.1 hη.2⟩⟩

theorem exterior_const (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    MobExteriorBound (n := n) β Q 2 c (fun _ E => c ≤ E) := by
  let := isProbabilityMeasure_torusLaw hn β R R
  refine ⟨fun _ => c, measurable_const, fun _ _ _ => rfl, ?_, ?_⟩
  · rw [eLpNorm_const _ (by norm_num) (by exact MeasureTheory.IsProbabilityMeasure.ne_zero _)]
    simp [Real.enorm_eq_ofReal hc]
  · exact ae_of_all _ fun _ => ⟨hc,le_rfl⟩

/-- Addition of two measurable exterior errors at moment two. -/
theorem exterior_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {P₁ P₂ : Config (Site R R) n → ℝ → Prop}
    (h₁ : MobExteriorBound β Q 2 a P₁) (h₂ : MobExteriorBound β Q 2 b P₂) :
    MobExteriorBound β Q 2 (a+b) (fun η E =>
      ∃ e₁ e₂, 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ E = e₁+e₂ ∧ P₁ η e₁ ∧ P₂ η e₂) := by
  obtain ⟨E₁,hm₁,he₁,hn₁,hp₁⟩ := h₁
  obtain ⟨E₂,hm₂,he₂,hn₂,hp₂⟩ := h₂
  refine ⟨E₁+E₂, hm₁.add hm₂, fun η η' h => ?_, ?_, ?_⟩
  · simp [he₁ η η' h, he₂ η η' h]
  · apply (eLpNorm_add_le (by norm_num)).trans
    rw [ENNReal.ofReal_add ha hb]
    exact add_le_add hn₁ hn₂
  · filter_upwards [hp₁,hp₂] with η h₁ h₂
    exact ⟨add_nonneg h₁.1 h₂.1, E₁ η, E₂ η, h₁.1,h₂.1,rfl,h₁.2,h₂.2⟩

/-- Multiply the envelope and its bound by a nonnegative deterministic constant. -/
theorem exterior_scale {a c : ℝ} (hc : 0 ≤ c)
    {P : Config (Site R R) n → ℝ → Prop} (h : MobExteriorBound β Q 2 a P) :
    MobExteriorBound β Q 2 (c*a) (fun η E => ∃ e, 0 ≤ e ∧ E = c*e ∧ P η e) := by
  obtain ⟨E,hm,he,hn,hp⟩ := h
  refine ⟨fun η => c*E η, measurable_const.mul hm,
    fun η η' h => congrArg (fun x => c*x) (he η η' h), ?_, ?_⟩
  · change eLpNorm (c • E) _ _ ≤ _
    rw [eLpNorm_const_smul, ENNReal.ofReal_mul hc, Real.enorm_eq_ofReal hc]
    gcongr
  · filter_upwards [hp] with η hη
    exact ⟨mul_nonneg hc hη.1,E η,hη.1,rfl,hη.2⟩

end SigmaModel.MobLower
