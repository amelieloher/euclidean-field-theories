module

public import KPZ.Proofs.Sec05.Interval.Mild
public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Sec05.Trial.Recursion
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec05.Trial.Insertion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Value identity for one weighted trial

This specializes the mild value identity to the trials in
Step 2 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace KPZ.Interval

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {s T : ℝ} {D : ℕ → ℝ}
variable {n : ℕ} {f : (Fin n → Plane) → ℝ}

/-- The weighted drift of one trial coefficient. -/
@[expose] public noncomputable def trialDrift (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (ξ : NoiseSpace l → Ω → ℝ) (s T : ℝ) (D : ℕ → ℝ) (h : Height)
    (f : (Fin n → Plane) → ℝ) (j a b : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  let y := valueAlong η d v ξ (s+T) t h 0 ω
  let m := maximiser (s+T-t) (flow η d v ξ 0 t h ω) 0
  let g := trialTest η d v l s D f j (T-t) b
  show ℝ from -(coefficient a y * ∫ X, trialSource η d v l s D f j (T-t) b X
      ∂Measure.pi (fun _ : Fin (n+2*j) => m)) +
    (∫ X, insertionJet (torusPotential η d v l) (fun Z => coefficient a y * g Z)
      (fun Z => deriv (coefficient a) y * g Z)
      (fun Z => iteratedDeriv 2 (coefficient a) y * g Z) X
      ∂Measure.pi (fun _ : Fin (n+2*j+2) => m))

private theorem trialSource_bound (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤)
    (hD : ∀ j, 0 < D j) {J : ℕ} {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ j ≤ J, ∀ c τ, τ ∈ Icc (0 : ℝ) 1 → ∀ X,
      |trialTest η d v l s D f j τ c X| ≤ B j)
    (j c : ℕ) (hj : j ≤ J) :
    ∃ C : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ X,
      |trialSource η d v l s D f j τ c X| ≤ C := by
  cases j with
  | zero => exact ⟨0, fun _ _ _ => le_of_eq abs_zero⟩
  | succ j =>
    obtain ⟨A, hA⟩ := Trial.bounded_multiplier (v := v) η hd (hD j) hl hlt
    have hA₀ := (abs_nonneg _).trans (hA 0)
    refine ⟨Trial.insertionConstant (n+2*j) * B j * A, fun τ hτ X => ?_⟩
    exact Trial.insertion_sup (hB j) hA₀ (fun b => hb j (by omega) b τ hτ) hA X

/-- ValueAlongFlow with the backward trial as test and one exponential coefficient as weight. -/
public theorem trial_value (hValue : ValueAlongFlow.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {h : Height} (hh : IsPeriodic l h) (hs : 0 < s) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hD : ∀ j, 0 < D j) (hf : f ∈ unitTests l n) {J : ℕ} {B : ℕ → ℝ}
    (hB : ∀ j, 0 ≤ B j) (hb : ∀ j ≤ J, ∀ c τ, τ ∈ Icc (0 : ℝ) 1 →
      ∀ X, |trialTest η d v l s D f j τ c X| ≤ B j)
    (j a b : ℕ) (hj : j ≤ J) :
    let E := fun ω => coefficient a (valueAlong η d v ξ (s+T) T h 0 ω) *
      ∫ X, trialTest η d v l s D f j 0 b X
        ∂Measure.pi (fun _ : Fin (n+2*j) => maximiser s (flow η d v ξ 0 T h ω) 0)
    let R := fun p : ℝ × Ω => trialDrift η d v l ξ s T D h f j a b p.1 p.2
    Integrable E P ∧ Integrable R ((volume.restrict (Icc 0 T)).prod P) ∧
      (∫ ω, E ω ∂P) =
        coefficient a 0 * (∫ X, trialTest η d v l s D f j T b X
          ∂Measure.pi (fun _ : Fin (n+2*j) => maximiser (s+T) h 0)) +
        ∫ p, R p ∂(volume.restrict (Icc 0 T)).prod P := by
  let G := fun t => trialTest η d v l s D f j (T-t) b
  let R := fun t => trialSource η d v l s D f j (T-t) b
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hproj : Measurable (fun p : ℝ × (Fin (n+2*j) → Plane) => (T-p.1,p.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hmG : Measurable (Function.uncurry G) :=
    (Trial.trial_measurable η hd hl hlt s D hD hf.1 j b).comp hproj
  have hmR : Measurable (Function.uncurry R) :=
    (trialSource_measurable η d v l s D f hd hl hlt hD hf.1 j b).comp hproj
  obtain ⟨A, hA⟩ := trialSource_bound (f := f) hd hl hlt hD hB hb j b hj
  have hbound : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ X, |G t X| ≤ C ∧ |R t X| ≤ C := by
    refine ⟨max (B j) A, fun t ht X => ?_⟩
    have hτ : T-t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    exact ⟨(hb j hj b _ hτ X).trans (le_max_left ..), (hA _ hτ X).trans (le_max_right ..)⟩
  have hp : ∀ t ∈ Icc 0 T, IsPeriodicTest l (G t) ∧ IsPeriodicTest l (R t) :=
    fun t _ => ⟨Trial.trial_periodic η d v l s D hf.2.1 j b _,
      trialSource_periodic η d v l s D f hf.2.1 j b _⟩
  have hmild : ∀ t ∈ Icc 0 T, ∀ Z : Fin (n+2*j) → Plane,
      G t Z = freeTransfer l (s+T-T) (s+T-t) (G T) Z +
        ∫ r in t..T, freeTransfer l (s+T-r) (s+T-t) (R r) Z := by
    intro t _ Z
    simpa only [G, R, sub_self] using trial_mild η d v l s D f j b T t Z
  have hV := hValue η d v l hd hv hdl hlt Ω P ξ hξ h hh (n+2*j) (s+T) T 0 hT
    (by linarith) G R hmG hmR hbound hp hmild (coefficient a) (coefficient_smooth a)
    (coefficient_growth a)
  simp only [G, R, sub_self, sub_zero, add_sub_cancel_right, zero_mul,
    neg_zero, Real.exp_zero, one_mul, sub_zero] at hV
  obtain ⟨he, hi, hEq⟩ := hV
  refine ⟨he, hi, hEq.trans ?_⟩
  congr 1
  unfold trialDrift
  rw [intervalIntegral.integral_of_le hT, integral_prod _ hi, integral_Icc_eq_integral_Ioc]

end KPZ.Interval
