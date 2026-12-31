module

public import SigmaModel.Statements.Loc.History
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! With the full future fixed, the one-step Bayes law gives L3078–L3082 for `LocFreeMoment`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LocFreeMoment

theorem futureIntegralEq {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} (i : Fin J) (q₀ : X.LocHistory J n)
    (μ := X.locHistoryLaw (n := n) g b β J) [IsFiniteMeasure μ]
    (W : X.LocHistory J n → ℝ) (hW : X.IsLocFuture (i.val + 1) W) (hiW : Integrable W μ)
    (hK :
      let I := {l : Fin (J + 1) // i.succ ≤ l}
      let o : I := ⟨i.succ, le_rfl⟩
      let future : X.LocHistory J n → (∀ l : I, Config (X.Grp l.val.val) n) :=
        fun q l => q l.val
      ∃ reverse : Kernel (∀ l : I, Config (X.Grp l.val.val) n) (Config (X.Grp i) n),
        IsMarkovKernel reverse ∧ (∀ V, reverse V = X.locBelow g b β i (V o)) ∧
        (μ.map future) ⊗ₘ reverse = μ.map (fun q => (future q, q i.castSucc)))
    {f h : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → ℝ}
    (hf : Measurable f) (hh : Measurable h) (M : ℝ)
    (hfM : ∀ p, ‖f p‖ ≤ M) (hhM : ∀ p, ‖h p‖ ≤ M)
    (heq : ∀ V, (∫ q, f (V, q) ∂X.locBelow g b β i V) =
      ∫ q, h (V, q) ∂X.locBelow g b β i V) :
    (∫ q, W q * f (q i.succ, q i.castSucc) ∂μ) =
      ∫ q, W q * h (q i.succ, q i.castSucc) ∂μ := by
  classical
  let I := {l : Fin (J + 1) // i.succ ≤ l}
  let o : I := ⟨i.succ, le_rfl⟩
  let V := ∀ l : I, Config (X.Grp l.val.val) n
  let future : X.LocHistory J n → V := fun q l => q l.val
  let pair (q : X.LocHistory J n) := (future q, q i.castSucc)
  let extend (p : V) : X.LocHistory J n := fun l =>
    if hl : i.succ ≤ l then p ⟨l, hl⟩ else q₀ l
  let W' (p : V) := W (extend p)
  have hw' : Measurable W' := by
    apply hW.1.comp (Measurable.of_eval fun l => ?_)
    by_cases hl : i.succ ≤ l
    · simpa only [extend, dite_eq_left hl] using (measurable_pi_apply (⟨l, hl⟩ : I))
    · simpa only [extend, dite_eq_right hl] using (measurable_const (a := q₀ l))
  have hW' (q : X.LocHistory J n) : W' (future q) = W q := by
    apply hW.2
    intro l hl
    have hle : i.succ ≤ l := hl
    simp only [extend, future, dite_eq_left hle]
  have hpair : Measurable pair :=
    (show Measurable future from Measurable.of_eval fun l => measurable_pi_apply l.val
      ).prodMk (measurable_pi_apply i.castSucc)
  obtain ⟨reverse, hrev, hrev', hjoint⟩ := hK
  let : IsMarkovKernel reverse := hrev
  let : IsFiniteMeasure (μ.map future) := inferInstance
  have integrate (F : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → ℝ)
      (hF : Measurable F) (hFB : ∀ p, ‖F p‖ ≤ M) :
      (∫ q, W q * F (q i.succ, q i.castSucc) ∂μ) =
        ∫ p, W' p * (∫ q, F (p o, q) ∂X.locBelow g b β i (p o)) ∂μ.map future := by
    let F' (p : V × Config (X.Grp i) n) := W' p.1 * F (p.1 o, p.2)
    have hp : Measurable (fun p : V × Config (X.Grp i) n => (p.1 o, p.2)) :=
      ((measurable_pi_apply o).comp measurable_fst).prodMk measurable_snd
    have hm : Measurable F' := (hw'.comp measurable_fst).mul (hF.comp hp)
    have hcongr (q : X.LocHistory J n) : (F' ∘ pair) q =
        W q * F (q i.succ, q i.castSucc) := by
      change W' (future q) * F (q i.succ, q i.castSucc) = _
      rw [hW']
    have hI : Integrable (F' ∘ pair) μ :=
      (hiW.mul_bdd (hF.comp ((measurable_pi_apply i.succ).prodMk
        (measurable_pi_apply i.castSucc))).aestronglyMeasurable
        (.of_forall fun q => hFB (q i.succ, q i.castSucc))).congr
        (.of_forall fun q => (hcongr q).symm)
    have hI' : Integrable F' (μ.map pair) :=
      (integrable_map_measure hm.aestronglyMeasurable hpair.aemeasurable).mpr hI
    calc
      _ = ∫ q, F' (pair q) ∂μ := integral_congr_ae (.of_forall fun q => (hcongr q).symm)
      _ = ∫ v, F' v ∂μ.map pair :=
        (integral_map hpair.aemeasurable hm.aestronglyMeasurable).symm
      _ = ∫ p, ∫ q, F' (p, q) ∂reverse p ∂μ.map future := by
        change (μ.map future) ⊗ₘ reverse = μ.map pair at hjoint
        rw [← hjoint] at hI' ⊢
        exact Measure.integral_compProd hI'
      _ = _ := by
        congr 1
        funext p
        rw [show reverse p = X.locBelow g b β i (p o) from hrev' p]
        simpa only [F'] using (integral_const_mul (μ := X.locBelow g b β i (p o))
          (W' p) (fun q => F (p o, q)))
  rw [integrate f hf hfM, integrate h hh hhM]
  simp_rw [heq]

end SigmaModel.LocFreeMoment
