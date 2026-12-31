module

public import KPZ.Statements.Sec05.Interval
import KPZ.Proofs.Sec05.Trial.Spatial
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec05.Trial.Insertion
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
# Measurability and periodicity of the iterated trial tests

These properties apply to the recursion of Definition 5.14 with
bounded measurable periodic input.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Trial

public theorem measurable_freeTransfer_param {A : Type*} [MeasurableSpace A] {n : ℕ}
    (l : ℝ≥0∞) {r t : A → ℝ} (hr : Measurable r) (ht : Measurable t)
    {f : A → (Fin n → Plane) → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × (Fin n → Plane) => freeTransfer l (r p.1) (t p.1) (f p.1) p.2) := by
  let V := Fin n → Plane
  let G (p : (A × V) × V) :=
    (∏ i, transferDensity l (r p.1.1) (t p.1.1) (p.1.2 i) (p.2 i)) * f p.1.1 p.2
  have hm (i : Fin n) : Measurable (fun p : (A × V) × V =>
      transferDensity l (r p.1.1) (t p.1.1) (p.1.2 i) (p.2 i)) := by
    let a (p : (A × V) × V) := ((r p.1.1,t p.1.1),(p.1.2 i,p.2 i))
    have ha : Measurable a :=
      ((hr.comp measurable_fst.fst).prodMk (ht.comp measurable_fst.fst)).prodMk
        (((measurable_pi_apply i).comp measurable_fst.snd).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    exact (KPZ.Foundations.Killing.measurable_transferDensity l).comp ha
  have hh : Measurable (fun p : A × V => f p.1 p.2) := hf
  have hproj : Measurable (fun p : (A × V) × V => (p.1.1,p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hG : Measurable G :=
    (Finset.measurable_prod _ fun i _ => hm i).mul (hh.comp hproj)
  have hi := (hG.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure V).restrict (cellPi l n))).measurable
  have hok : MeasurableSet {p : A × V | r p.1 < t p.1} :=
    measurableSet_lt (hr.comp measurable_fst) (ht.comp measurable_fst)
  exact hi.piecewise hok hf

private theorem measurable_interval_param {A : Type*} [MeasurableSpace A] {f : A → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) {t : A → ℝ} (ht : Measurable t) :
    Measurable (fun a => ∫ r in (0 : ℝ)..t a, f a r) := by
  have h₁ : MeasurableSet {p : A × ℝ | p.2 ∈ Ioc 0 (t p.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (ht.comp measurable_fst))
  have h₂ : MeasurableSet {p : A × ℝ | p.2 ∈ Ioc (t p.1) 0} :=
    (measurableSet_lt (ht.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have he₁ (a : A) :
      ∫ r, ({p : A × ℝ | p.2 ∈ Ioc 0 (t p.1)}.indicator (Function.uncurry f)) (a,r) =
        ∫ r in Ioc 0 (t a), f a r := by
    change (∫ r, (Ioc 0 (t a)).indicator (f a) r) = _
    exact integral_indicator measurableSet_Ioc
  have he₂ (a : A) :
      ∫ r, ({p : A × ℝ | p.2 ∈ Ioc (t p.1) 0}.indicator (Function.uncurry f)) (a,r) =
        ∫ r in Ioc (t a) 0, f a r := by
    change (∫ r, (Ioc (t a) 0).indicator (f a) r) = _
    exact integral_indicator measurableSet_Ioc
  have h (a : A) : (∫ r in (0 : ℝ)..t a, f a r) =
      (∫ r, ({p : A × ℝ | p.2 ∈ Ioc 0 (t p.1)}.indicator (Function.uncurry f)) (a,r)) -
      ∫ r, ({p : A × ℝ | p.2 ∈ Ioc (t p.1) 0}.indicator (Function.uncurry f)) (a,r) := by
    rw [he₁,he₂]
    rfl
  rw [funext h]
  exact ((hf.indicator h₁).stronglyMeasurable.integral_prod_right').measurable.sub
    ((hf.indicator h₂).stronglyMeasurable.integral_prod_right').measurable

private theorem measurable_duhamel {n : ℕ} (l : ℝ≥0∞) (s : ℝ)
    (g : ℝ → (Fin n → Plane) → ℝ)
    (hg : Measurable (fun p : ℝ × (Fin n → Plane) => g p.1 p.2)) :
    Measurable (fun p : ℝ × (Fin n → Plane) =>
      ∫ r in (0 : ℝ)..p.1, freeTransfer l (s+r) (s+p.1) (g r) p.2) := by
  let V := Fin n → Plane
  let F (p : ℝ × ℝ) (X : V) := g p.1 X
  have hproj : Measurable (fun p : (ℝ × ℝ) × V => (p.1.1,p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm : Measurable (Function.uncurry F) := hg.comp hproj
  have h := measurable_freeTransfer_param l (A := ℝ × ℝ) (n := n)
    (r := fun p => s+p.1) (t := fun p => s+p.2)
    (measurable_fst.const_add s) (measurable_snd.const_add s) hm
  let G (p : ℝ × V) (r : ℝ) := freeTransfer l (s+r) (s+p.1) (g r) p.2
  let a (p : (ℝ × V) × ℝ) := ((p.2,p.1.1),p.1.2)
  have ha : Measurable a :=
    (measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd
  have hG : Measurable (Function.uncurry G) := h.comp ha
  exact measurable_interval_param (f := G) hG measurable_fst

public theorem trial_measurable (η : Mollifier) {d v : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (s : ℝ) (D : ℕ → ℝ) (hD : ∀ j, 0 < D j)
    {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (j c : ℕ) :
    Measurable (fun p : ℝ × (Fin (n+2*j) → Plane) => trialTest η d v l s D f j p.1 c p.2) := by
  induction j generalizing c with
  | zero =>
    by_cases hc : c = 0
    · simp only [trialTest, ite_eq_left hc]
      exact measurable_freeTransfer_param l (r := fun _ : ℝ => s) (t := fun t => s+t)
        measurable_const (measurable_const.add measurable_id)
        (f := fun _ => f) (hf.comp measurable_snd)
    · simp only [trialTest, ite_eq_right hc, Pi.zero_apply, measurable_const]
  | succ j ih =>
    let W := periodize l (referenceMultiplier η d v (D j))
    let g (r : ℝ) := insertion W (trialTest η d v l s D f j r) c
    have hg : Measurable (fun p : ℝ × (Fin (n+2*j+2) → Plane) => g p.1 p.2) :=
      measurable_insertion_param (continuous_multiplier η hd (hD j) hl hlt).measurable ih c
    exact measurable_duhamel l s g hg

public theorem trial_periodic (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (s : ℝ) (D : ℕ → ℝ) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : IsPeriodicTest l f) (j c : ℕ) (τ : ℝ) :
    IsPeriodicTest l (trialTest η d v l s D f j τ c) := by
  induction j generalizing c τ with
  | zero =>
    by_cases hc : c = 0
    · simpa only [trialTest, ite_eq_left hc] using
        (transfer_periodic (r := s) (t := s+τ) hf)
    · simp only [trialTest, ite_eq_right hc, IsPeriodicTest, Pi.zero_apply, implies_true]
  | succ j ih =>
    intro β hβ X
    simp only [trialTest]
    apply intervalIntegral.integral_congr
    intro r _
    exact transfer_periodic (insertion_periodic (fun b => ih b r) _ c) β hβ X

end KPZ.Trial
