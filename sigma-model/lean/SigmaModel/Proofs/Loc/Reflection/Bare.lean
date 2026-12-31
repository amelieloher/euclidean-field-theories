module

public import SigmaModel.Statements.Loc.Tiles
public import SigmaModel.Proofs.Bg.Oper.Reflection.Torus
public import SigmaModel.Proofs.Bg.Oper.Reflection.Swap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Microscopic bond reflection and energy invariance for `LocObservationReflection` (L2779). -/

public section

open MeasureTheory

namespace SigmaModel.LocReflectionProof

@[expose] def HalfPositive {n : ℕ} {S : Type} (μ : Measure (Config S n)) (A : Set S)
    (r : S → S) : Prop :=
  ∀ f : Config S n → ℝ, Measurable f → (∃ C, ∀ q, |f q| ≤ C) →
    DependsOn f A → 0 ≤ ∫ q, f q * f (q ∘ r) ∂μ

theorem energy_reflect {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) (o : Site t w)
    (d : Fin 2) (q : Config (Site t w) n) :
    torusEnergy β (q ∘ locBondReflection o d) = torusEnergy β q := by
  let r := locBondReflection o d
  have hinv : Function.Involutive r := by
    fin_cases d <;> intro x <;> ext <;> simp [r, locBondReflection]
  let e : Site t w ≃ Site t w := ⟨r, r, hinv, hinv⟩
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = d
  · subst j
    have hs (x : Site t w) : r (x + step t w d) + step t w d = r x := by
      fin_cases d <;> ext <;> simp [r, locBondReflection, step] <;> ring
    refine (Fintype.sum_equiv ((Equiv.addRight (step t w d)).trans e) _ _ fun x => ?_)
    change β / 2 * ‖(q (r x) : Amb n) - q (r (x + step t w d))‖ ^ 2 =
      β / 2 * ‖(q (r (x + step t w d)) : Amb n) -
        q (r (x + step t w d) + step t w d)‖ ^ 2
    rw [hs, norm_sub_rev]
  · have hs (x : Site t w) : r (x + step t w j) = r x + step t w j := by
      fin_cases d <;> fin_cases j <;> simp_all [r, locBondReflection, step]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change β / 2 * ‖(q (r x) : Amb n) - q (r (x + step t w j))‖ ^ 2 = _
    rw [hs]
    rfl

private theorem bare_first {n t w : ℕ} [NeZero t] [NeZero w] (hn : 0 < n)
    {β : ℝ} (hβ : 0 ≤ β) (ht : 4 ≤ t) (hw : 3 ≤ w) (he : Even t) (o : Site t w) :
    HalfPositive (torusLaw β t w n) (locCutHalf o 0) (locBondReflection o 0) := by
  intro f hf ⟨C, hC⟩ hdep
  let F (q : Config (Site t w) n) : ℂ := f q
  have hF : Measurable F := Complex.continuous_ofReal.measurable.comp hf
  have hC' (q : Config (Site t w) n) : ‖F q‖ ≤ C := by
    simpa [F, Real.norm_eq_abs] using hC q
  have hd : DependsOn F (Bg.ReflectionPositivity.torusHalf t w o.1 1) :=
    fun _ _ h => congrArg Complex.ofReal (hdep h)
  have h := (Bg.ReflectionTorusBond.proof n t w β hn hβ ht hw he o.1 F C hF hC' hd).1
  change 0 ≤ (∫ q, star (F (q ∘ Bg.ReflectionPositivity.torusReflect o.1 1)) * F q
    ∂torusLaw β t w n).re at h
  have eq (q : Config (Site t w) n) :
      star (F (q ∘ Bg.ReflectionPositivity.torusReflect o.1 1)) * F q =
        ((f q * f (q ∘ locBondReflection o 0) : ℝ) : ℂ) := by
    have hEq : Bg.ReflectionPositivity.torusReflect (w := w) o.1 1 =
        locBondReflection o 0 := by
      funext x
      simp [Bg.ReflectionPositivity.torusReflect, locBondReflection]
    simp [F, hEq, mul_comm]
  simp only [eq, integral_complex_ofReal, Complex.ofReal_re] at h
  exact h

theorem bare_positive {n t w : ℕ} [NeZero t] [NeZero w] (hn : 0 < n)
    {β : ℝ} (hβ : 0 ≤ β) (ht : 3 ≤ t) (hw : 3 ≤ w)
    (o : Site t w) (d : Fin 2) (he : if d = 0 then Even t else Even w) :
    HalfPositive (torusLaw β t w n) (locCutHalf o d) (locBondReflection o d) := by
  fin_cases d
  · change Even t at he
    have ht' : 4 ≤ t := by obtain ⟨k, hk⟩ := he; omega
    exact bare_first hn hβ ht' hw he o
  · change Even w at he
    have hw' : 4 ≤ w := by obtain ⟨k, hk⟩ := he; omega
    intro f hf ⟨C, hC⟩ hd
    let swapView (q : Config (Site w t) n) (x : Site t w) := q (x.2, x.1)
    let G := f ∘ swapView
    have hm : Measurable swapView := Measurable.of_eval fun x => measurable_pi_apply (x.2, x.1)
    have hG : Measurable G := hf.comp hm
    have hdep : DependsOn G (locCutHalf (o.2, o.1) 0) := by
      intro q q' h
      exact hd fun x hx => h (x.2, x.1) (show (x.2, x.1) ∈ locCutHalf (o.2, o.1) 0 from hx)
    have hp := bare_first hn hβ hw' ht he (o.2, o.1) G hG ⟨C, fun q => hC (swapView q)⟩ hdep
    have hswap : MeasurePreserving swapView (torusLaw β w t n) (torusLaw β t w n) :=
      Bg.TorusLawSwap.proof w t n β hn
    have hr : Measurable (fun q : Config (Site t w) n => q ∘ locBondReflection o 1) :=
      Measurable.of_eval fun x => measurable_pi_apply _
    have hf' : Measurable (fun q => f q * f (q ∘ locBondReflection o 1)) :=
      hf.mul (hf.comp hr)
    change 0 ≤ ∫ q, f q * f (q ∘ locBondReflection o 1) ∂torusLaw β t w n
    rw [← hswap.map_eq, integral_map hm.aemeasurable hf'.aestronglyMeasurable]
    exact hp

end SigmaModel.LocReflectionProof
