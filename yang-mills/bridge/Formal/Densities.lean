import Cost

/-!
Regularity of the density at every reached level. This uses the actual
pointwise push and continuity only in the output variable of the kernel.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Native

open Filter MeasureTheory Lattice Wilson RG RG.Shoot
open scoped Matrix.Norms.Frobenius Topology

variable {G : Gauge} {c f m : Side} {S : StepData c f} {β : ℝ}

private theorem push_cont (h : S.IsKernel β G) {F : Config G f → ℝ}
    (hi : Integrable F (prior G f)) :
    Continuous (S.push β F) := by
  obtain ⟨C,hC⟩ := h.bound
  refine continuous_of_dominated
    (F:=fun V U => S.density β U V • F U)
    (fun V => (StepData.push_slice h V F hi).aestronglyMeasurable)
    (fun V => Eventually.of_forall fun U => ?_)
    (hi.norm.const_mul C) (Eventually.of_forall fun U => ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.positive _ _)]
    exact mul_le_mul_of_nonneg_right (hC U V) (norm_nonneg _)
  have hc : Continuous (S.density (G:=G) β U) := by
    unfold StepData.density StepData.noise StepData.penaltyWeight
    fun_prop
  exact hc.smul continuous_const

variable {a : Levels G} {R : Recipe a} {v N k : ℕ} {T : Trail a v}

theorem continuous_eval (h : Competes R v N k T) (i : ℕ) (hi : k ≤ i) (hj : i ≤ N) :
    Continuous (T i).eval := by
  rcases hj.eq_or_lt with e|e
  · subst i
    rw [h.fromTop.raw]
    exact bare_cont _
  rw [(h.persists _ hi e).link]
  exact push_cont (a.transition_mass ..)
    ((native h _ (show k ≤ i+1 by omega) e).1.bounded.integrable _)

structure Positive (r : Rep G m) : Prop extends Genuine r where
  continuous : Continuous r.eval

theorem positive (h : Competes R v N k T) (i : ℕ) (hi : k ≤ i) (hj : i ≤ N) :
    Positive (T i) := ⟨(native h _ hi hj).1,continuous_eval h _ hi hj⟩

namespace Positive

variable {r : Rep G m} (g : Positive r)

include g

theorem continuous_density : Continuous (Flux.density r) :=
  g.continuous.div_const _

theorem density_pos (U : Config G m) : 0 < Flux.density r U :=
  div_pos (g.pos U) g.mass_pos

theorem integrate (P : Config G m → ℝ) :
    (∫ U, P U ∂law r) = ∫ U, P U * Flux.density r U ∂prior G m := by
  rw [g.toGenuine.formula,← integral_div]
  simp only [Flux.density,mul_div_assoc]

theorem comparison :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Config G m → ℝ, Continuous P →
      (∀ U, 0 ≤ P U) →
      c * (∫ U, P U ∂prior G m) ≤ ∫ U, P U ∂law r ∧
      (∫ U, P U ∂law r) ≤ C * ∫ U, P U ∂prior G m := by
  obtain ⟨X,_,hX⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous_density.continuousOn
  obtain ⟨Y,_,hY⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous_density.continuousOn
  refine ⟨_,_,g.density_pos X,g.density_pos Y,fun P hp h => ?_⟩
  have int : Integrable P (prior G m) :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have both : Integrable (fun U => P U * Flux.density r U) (prior G m) :=
    (hp.mul g.continuous_density).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [g.integrate,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono (int.const_mul _) both
    intro U
    change Flux.density r X * P U ≤ P U * Flux.density r U
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hX (Set.mem_univ _)) (h U)
  apply integral_mono both (int.const_mul _)
  intro U
  change P U * Flux.density r U ≤ Flux.density r Y * P U
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hY (Set.mem_univ _)) (h U)

end Positive

#print axioms positive

end YM.HS.Native
