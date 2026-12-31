module

public import YMFlow.M1.Proofs.Murp.Torus
import YMFlow.Lib.Torus.Torus01

/-!
# Invariance of an infinite-volume limit (Statement 9.4(a))

For continuous `Ψ`, `E_μ[Ψ ∘ sh_v] = E_μ[Ψ]` and `E_μ[Ψ ∘ refl] = E_μ[Ψ]`, along the witnessing
sequence.
-/

public section

namespace YMFlow.M1.Murp

open YMFlow MeasureTheory Filter Topology

variable {N : ℕ}

theorem continuous_translate {R : Type} [CommRing R] (v : Pt R) :
    Continuous fun U : Field R (SU N) => translate v U :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_pull {R : Type} [CommRing R] (Θ : Sym R) :
    Continuous fun U : Field R (SU N) => Θ.pull U := by
  refine continuous_pi fun e => ?_
  unfold Sym.pull
  by_cases h : (Θ.applyLink e).2
  · simp only [h, if_true]; exact continuous_apply _
  · simp only [h]; exact (continuous_apply _).inv

theorem measurable_pull {R : Type} [CommRing R] (Θ : Sym R) :
    Measurable fun U : Field R (SU N) => Θ.pull U := by
  refine measurable_pi_lambda _ fun e => ?_
  unfold Sym.pull
  by_cases h : (Θ.applyLink e).2
  · simp only [h, if_true]; exact measurable_pi_apply _
  · simp only [h]; exact (measurable_pi_apply _).inv

theorem reflect4_apply (x : Pt ℤ) (k : Dir) :
    reflect4.apply x k = if k = 3 then -x k else x k := by
  by_cases hk : k = 3 <;> simp [Sym.apply, Sym.sgn, reflect4, hk]
  all_goals rfl

theorem pull_pull_reflect4 (U : Field ℤ (SU N)) : reflect4.pull (reflect4.pull U) = U := by
  have hp : ∀ j, reflect4.perm j = j := fun _ => rfl
  have hf : ∀ j, reflect4.flip j = decide (j = 3) := fun _ => rfl
  have h2 : ∀ x, reflect4.apply (reflect4.apply x) = x := by
    intro x; funext k; by_cases hk : k = 3 <;> simp [reflect4_apply, hk]
  have h3 : ∀ x : Pt ℤ, reflect4.apply x - unit 3 = reflect4.apply (x + unit 3) := by
    intro x; funext k; by_cases hk : k = 3 <;> simp [reflect4_apply, hk, unit]
    all_goals ring
  funext ⟨x, i⟩
  by_cases hi : i = 3
  · subst hi
    simp only [Sym.pull, Sym.applyLink, hp, hf, decide_true, Bool.false_eq_true, if_true,
      if_false, inv_inv, h3, h2]
    simp
  · simp [Sym.pull, Sym.applyLink, hp, hf, hi, h2]

theorem translate_reflect4 (U : Field ℤ (SU N)) :
    translate (unit 3) (reflect4.pull U) = reflect4.pull (translate (-unit 3) U) := by
  have hp : ∀ j, reflect4.perm j = j := fun _ => rfl
  have hf : ∀ j, reflect4.flip j = decide (j = 3) := fun _ => rfl
  have h3 : ∀ x : Pt ℤ, reflect4.apply (x + unit 3) = reflect4.apply x - unit 3 := by
    intro x; funext k; by_cases hk : k = 3 <;> simp [reflect4_apply, hk, unit]
    all_goals ring
  funext ⟨x, i⟩
  by_cases hi : i = 3
  · subst hi
    simp [translate, Sym.pull, Sym.applyLink, hp, hf, h3, sub_eq_add_neg, add_assoc]
  · simp [translate, Sym.pull, Sym.applyLink, hp, hf, hi, h3, sub_eq_add_neg]

/-- The limit along the witnessing sequence is invariant under translations. -/
theorem limit_translate {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))} {L : ℕ → ℕ+}
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ))
    {Ψ : Field ℤ (SU N) → ℝ} (hΨ : Continuous Ψ) (v : Pt ℤ) :
    ∫ U, Ψ (translate v U) ∂(μ : Measure (Field ℤ (SU N))) =
      ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) := by
  have h1 := InfVol.tendsto_integral_of_tendsto hconv (hΨ.comp (continuous_translate v))
  have h2 := InfVol.tendsto_integral_of_tendsto hconv hΨ
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  have := integral_wilsonLaw_translate (N := N) (L k) β (proj (L k) v)
    (fun U => Ψ (periodic (L k) U))
  simp only [Lib.Torus.periodic_translate] at this
  exact this.symm

/-- The limit along the witnessing sequence is invariant under the reflection `Θ`. -/
theorem limit_refl (hS : SiteRP.Stmt N) {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))}
    {L : ℕ → ℕ+} (hev : ∀ k, Even (L k : ℕ)) (hL : Tendsto (fun k => (L k : ℕ)) atTop atTop)
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ))
    {Ψ : Field ℤ (SU N) → ℝ} (hΨ : Continuous Ψ) :
    ∫ U, Ψ (reflect4.pull U) ∂(μ : Measure (Field ℤ (SU N))) =
      ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) := by
  have h1 := InfVol.tendsto_integral_of_tendsto hconv (hΨ.comp (continuous_pull reflect4))
  have h2 := InfVol.tendsto_integral_of_tendsto hconv hΨ
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hL.eventually (eventually_ge_atTop 4)] with k hk
  have hmap := (hS (L k) hk (hev k) β 3 0).2
  have hm : Measurable fun U : Field (Torus (L k)) (SU N) => Ψ (periodic (L k) U) :=
    hΨ.measurable.comp (measurable_periodic (L k))
  simp only [Function.comp_apply]
  have := integral_map (μ := wilsonLaw (N := N) (L k) β)
    (measurable_pull (reflSym (L k) 3 0)).aemeasurable
    (f := fun U => Ψ (periodic (L k) U)) hm.aestronglyMeasurable
  rw [hmap] at this
  simp only [periodic_refl] at this
  exact this

end YMFlow.M1.Murp
