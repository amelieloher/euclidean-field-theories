module

public import KPZ.Proofs.Sec06.Futures.Sampling
public import KPZ.Proofs.Sec06.Futures.ProfileKernel
public import KPZ.Proofs.Sec06.Futures.Replacement
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The truncated future trial acting on the common initial law
(the proof of Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

/-- The order-`K` future trial, averaged against versions of the initial draws
that are probability kernels at every height. -/
@[expose] public noncomputable def futureTrialAverage (η : Mollifier) (d v : ℝ)
    (l : ℝ≥0∞) (D : ℕ → ℝ) (T : ℝ) (n r K : ℕ)
    (κ : (j : ℕ) → Kernel Height (Fin j → Plane))
    (f : (Fin n → Plane) → ℝ) (h : Height) : ℝ :=
  ∑ q ∈ Finset.range (K+1),
    (∏ j ∈ Finset.range q, trialStrength η d v (D j)) *
      ∫ X, profileTrialTest η d l 1 D f q T r X ∂κ (n+2*q) h

public theorem represented_futureTrialAverage (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (D : ℕ → ℝ) (hD : ∀ j, D j ∈ Ioc (0 : ℝ) 1) {T : ℝ} (hT : 0 ≤ T)
    (n r K : ℕ) (κ : (j : ℕ) → Kernel Height (Fin j → Plane)) [∀ j, IsMarkovKernel (κ j)] :
    Represented (futureTrialAverage η d v l D T n r K κ) := by
  apply Represented.sum
  intro q _
  exact ((profileTrial_represented η hd hd₁ hl hlt one_pos hT D hD n q r).integrate
    (κ (n+2*q))).mul measurable_const (fun _ => le_rfl)

public theorem futureTrialAverage_eq_trialIntegral (η : Mollifier) (d v : ℝ)
    (l : ℝ≥0∞) (D : ℕ → ℝ) (T : ℝ) (n r K : ℕ)
    (κ : (j : ℕ) → Kernel Height (Fin j → Plane))
    (h : Height) (hκ : ∀ j, κ j h = Measure.pi (fun _ : Fin j => maximiser (1+T) h 0))
    (f : (Fin n → Plane) → ℝ) :
    futureTrialAverage η d v l D T n r K κ f h = trialIntegral η d v l 1 D T K r h f := by
  unfold futureTrialAverage trialIntegral
  simp_rw [hκ, trialTest_strength, integral_const_mul]

public theorem futureTrialAverage_abs (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (D : ℕ → ℝ) (T : ℝ) (n r K : ℕ) (κ : (j : ℕ) → Kernel Height (Fin j → Plane))
    [∀ j, IsMarkovKernel (κ j)] {C : ℝ}
    (hγ : ∀ j < K, 0 ≤ trialStrength η d v (D j) ∧ trialStrength η d v (D j) ≤ 1)
    (f : (Fin n → Plane) → ℝ)
    (hb : ∀ q ≤ K, ∀ X, |profileTrialTest η d l 1 D f q T r X| ≤ C) (h : Height) :
    |futureTrialAverage η d v l D T n r K κ f h| ≤ (1+(K:ℝ)) * C := by
  unfold futureTrialAverage
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C) fun q hq => ?_).trans_eq ?_)
  · have hq' := Finset.mem_range.mp hq
    have hg₀ : 0 ≤ ∏ j ∈ Finset.range q, trialStrength η d v (D j) :=
      Finset.prod_nonneg fun j hj => (hγ j (by have := Finset.mem_range.mp hj; omega)).1
    have hg₁ : (∏ j ∈ Finset.range q, trialStrength η d v (D j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => (hγ j (by have := Finset.mem_range.mp hj; omega)).1)
        (fun j hj => (hγ j (by have := Finset.mem_range.mp hj; omega)).2)
    rw [abs_mul, abs_of_nonneg hg₀]
    have hi : |∫ X, profileTrialTest η d l 1 D f q T r X ∂κ (n+2*q) h| ≤ C := by
      have hh := norm_integral_le_of_norm_le_const (μ := κ (n+2*q) h)
        (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hb q (by omega) X))
      rwa [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hh
    exact (mul_le_mul hg₁ hi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
    rw [add_comm]

/-- At each height the last coefficient is bounded by the sum of the coefficient errors
that appears in the one-interval estimate. -/
public theorem oneInterval_futureError_le {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T : ℝ} (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω)
    (D : ℕ → ℝ) (n r K : ℕ) (h : Height) (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) :
    ‖(∫ ω, valueAlong η d v ξ (1+T) T h 0 ω ^ r / (r.factorial : ℝ) *
      ∫ X, f X ∂Measure.pi (fun _ => maximiser 1 (flow η d v ξ 0 T h ω) 0) ∂P) -
      trialIntegral η d v l 1 D T K r h f‖ₑ ≤
      ∑ c ∈ Finset.range (r + 1), ⨆ f ∈ unitTests l n,
        ‖(∫ ω, valueAlong η d v ξ (1+T) T h 0 ω ^ c / (c.factorial : ℝ) *
          ∫ X, f X ∂Measure.pi (fun _ => maximiser 1 (flow η d v ξ 0 T h ω) 0) ∂P) -
          trialIntegral η d v l 1 D T K c h f‖ₑ := by
  let E (c : ℕ) (g : (Fin n → Plane) → ℝ) :=
    ‖(∫ ω, valueAlong η d v ξ (1+T) T h 0 ω ^ c / (c.factorial : ℝ) *
      ∫ X, g X ∂Measure.pi (fun _ => maximiser 1 (flow η d v ξ 0 T h ω) 0) ∂P) -
      trialIntegral η d v l 1 D T K c h g‖ₑ
  change E r f ≤ ∑ c ∈ Finset.range (r + 1), ⨆ g ∈ unitTests l n, E c g
  exact (le_iSup₂ (f := fun g _ => E r g) f hf).trans
    (Finset.single_le_sum (f := fun c => ⨆ g ∈ unitTests l n, E c g)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (show r < r+1 by omega)))

end KPZ.Futures
