module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.PolynomialDomination
import KPZ.Proofs.Sec06.Expansion.OutputWindow
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec08.RemovalRatio.Profile

/-! Gaussian tails of the finite observation polynomial, before passing
to variation limits (Step 5 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Foundations Trial

/-- Some coordinate leaves the torus ball of the specified radius. -/
@[expose] public def torusExit (l : ℝ≥0∞) (n : ℕ) (R : ℝ) : Set (Fin n → Plane) :=
  ⋃ i, {X | R < torusNorm l (X i)}

public theorem torusExit_measurable (l : ℝ≥0∞) (n : ℕ) (R : ℝ) : MeasurableSet (torusExit l n R) :=
  MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    ((Metric.continuous_infDist_pt (lattice l)).measurable.comp (measurable_pi_apply i))

private theorem torusExit_indicator_periodic (l : ℝ≥0∞) (n : ℕ) (R : ℝ) :
    IsPeriodicTest l ((torusExit l n R).indicator (fun _ => (1:ℝ))) := by
  intro β hβ X
  have hh : X+β ∈ torusExit l n R ↔ X ∈ torusExit l n R := by
    simp only [torusExit,mem_iUnion,mem_ofPred_eq,Pi.add_apply,fun i =>
      Removal.ratio_torusNorm_add_period l (X i) ⟨β i,hβ i⟩]
  by_cases h : X ∈ torusExit l n R
  · rw [indicator_of_mem (hh.mpr h),indicator_of_mem h]
  · rw [indicator_of_notMem (fun h' => h (hh.mp h')),indicator_of_notMem h]

private theorem torusExit_subset_norm (l : ℝ≥0∞) (n : ℕ) (R : ℝ) :
    torusExit l n R ⊆ ⋃ i, {X : Fin n → Plane | R < ‖X i‖} := by
  intro X hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hzero : (0 : Plane) ∈ lattice l := ⟨0,by ext j; simp⟩
  have hh : torusNorm l (X i) ≤ ‖X i‖ := by
    simpa only [torusNorm,dist_zero_right] using Metric.infDist_le_dist_of_mem (x := X i) hzero
  exact mem_iUnion.mpr ⟨i,hi.trans_le hh⟩

/-- The finite observation coefficient has Gaussian tails, up to the
exponential size of its absolute insertion weights. -/
public theorem finitePolynomial_gaussianTail (η : Mollifier) (K n : ℕ)
    {A αmax : ℝ} (hA : 1 ≤ A) (hαmax : 0 ≤ αmax)
    {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ}
    (hαs : ∀ m q, 3 ≤ αs m q) (hαo : ∀ m r q, 3 ≤ αo m r q)
    (hmaxs : ∀ m ≤ n + 2*K, ∀ q < K, αs m q ≤ αmax)
    (hmaxo : ∀ m ≤ n, ∀ r ≤ n, ∀ q < K, αo m r q ≤ αmax) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {N : ℕ}, 1 ≤ N →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {T : ℝ}, T ∈ Icc 0 1 →
    ∀ {n₀ n₁ n₂ r₁ r₂ : ℕ}, n₀+n₁+n₂+r₁+r₂ ≤ n →
    ∀ {P : ℕ → PositionMeasures (n₀+n₁+n₂)},
    PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P →
    ∀ j ≤ K, ∀ R : ℝ, 0 ≤ R →
      (P j).totalVariation (torusExit l (n₀+n₁+n₂) R) ≤ ENNReal.ofReal (C * Real.exp (B*N-R^2/8)) := by
  obtain ⟨B,hB,hdom⟩ := finitePolynomial_domination η K n hA hαmax hαs hαo hmaxs hmaxo
  let C := 2*((n:ℝ)+1)*Real.exp B
  refine ⟨B,C,hB,by positivity,?_⟩
  intro d hd hd₁ N hN l hl hlt T hT n₀ n₁ n₂ r₁ r₂ hn P D j hj R hR
  let m := n₀+n₁+n₂
  let S := torusExit l m R
  let W : (Fin m → Plane) → ℝ := S.indicator (fun _ => 1)
  have hS : MeasurableSet S := torusExit_measurable l m R
  have hWm : Measurable W := measurable_one.indicator hS
  have hWp : IsPeriodicTest l W := torusExit_indicator_periodic l m R
  have hW (X) : 0 ≤ W X ∧ W X ≤ 1 := by by_cases h : X ∈ S <;> simp [W,h]
  have hmass : weightedVariation W (P j) = (P j).totalVariation S := by
    unfold weightedVariation
    have he : (fun X => ENNReal.ofReal (W X)) = S.indicator (fun _ => 1) := by
      funext X
      by_cases h : X ∈ S <;> simp [W,h]
    rw [he]
    exact lintegral_indicator_one hS
  obtain ⟨hp,hf⟩ := hdom hd hd₁ hN hl hlt hT hn D j hj
  rw [← hmass,(projectedPositionVariation.1 l hl hlt m).2.2.2.2.2
    (P j) hp W hWm hWp (fun X => (hW X).1) ⟨1,fun X => (hW X).2⟩]
  refine iSup_le fun f => iSup_le fun hm => iSup_le fun hper => iSup_le fun hBf => ?_
  have hBf' (X) : |f X| ≤ 1 := (hBf X).trans (hW X).2
  have hh := hf f ⟨hm,hper,hBf'⟩
  apply ENNReal.ofReal_le_ofReal
  let μ := freeOutputLaw T n₀ n₁ n₂
  let _ : IsProbabilityMeasure μ := freeOutputLaw_probability hT.1 n₀ n₁ n₂
  have hi : Integrable (fun X => |f X|) μ := (integrable_bounded hm hBf').abs
  have hWint : (∫ X, W X ∂μ) = μ.real S := by
    dsimp only [W]
    rw [integral_indicator_const _ hS,smul_eq_mul,mul_one]
  have htail' : μ.real S ≤ 2*(m:ℝ)*Real.exp (-R^2/8) := by
    have htail := (measure_mono (torusExit_subset_norm l m R)).trans (freeOutputLaw_exit hT hR n₀ n₁ n₂)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have htail : (∫ X, |f X| ∂μ) ≤ 2*(m:ℝ)*Real.exp (-R^2/8) := by
    refine (integral_mono hi ((integrable_const _).indicator hS) hBf).trans ?_
    rwa [hWint]
  have hmn : (m:ℝ) ≤ (n:ℝ)+1 := by
    have h' : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    exact h'.trans (le_add_of_nonneg_right zero_le_one)
  calc
    _ ≤ _ := hh
    _ ≤ Real.exp (B*((N:ℝ)+1))*(2*((n:ℝ)+1)*Real.exp (-R^2/8)) := by
      exact mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmn (by norm_num)) (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by
      dsimp only [C]
      rw [show B*((N:ℝ)+1) = B*N+B by ring,Real.exp_add,
        sub_eq_add_neg,Real.exp_add,neg_div]
      ring

end KPZ.Expansion
