module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Tuples

/-!
# Covariances as path tests

Pair and cross covariances can be computed as tests of the enlarged path
laws. The time at which covariance is evaluated may differ from the active
time of the weights.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

public theorem measurable_tupleCovariance {A : Type*} [MeasurableSpace A]
    {c : Plane → ℝ} (hc : Measurable c) {r : A → ℝ} {X : A → Fin n → Path}
    (hr : Measurable r) (hX : Measurable X) :
    Measurable (fun p => tupleCovariance c (r p) (X p)) := by
  have he (i : Fin n) : Measurable (fun p => X p i (r p)) :=
    continuous_eval.measurable.comp (((measurable_pi_apply i).comp hX).prodMk hr)
  exact Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => hc.comp ((he i).sub (he j))

public theorem measurable_appendCovariance {A : Type*} [MeasurableSpace A]
    {c : Plane → ℝ} (hc : Measurable c) {r : A → ℝ} {X : A → Fin n → Path} {Y : A → Path}
    (hr : Measurable r) (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun p => appendCovariance c (r p) (X p) (Y p)) := by
  have he (i : Fin n) : Measurable (fun p => X p i (r p)) :=
    continuous_eval.measurable.comp (((measurable_pi_apply i).comp hX).prodMk hr)
  have heY : Measurable (fun p => Y p (r p)) :=
    continuous_eval.measurable.comp (hY.prodMk hr)
  exact Finset.measurable_sum _ fun i _ => hc.comp ((he i).sub heY)

public theorem tupleCovariance_bounds {c : Plane → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hc : ∀ x, 0 ≤ c x ∧ c x ≤ K) (r : ℝ) (X : Fin n → Path) :
    0 ≤ tupleCovariance c r X ∧ tupleCovariance c r X ≤ (n : ℝ) ^ 2 * K := by
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hc _).1, ?_⟩
  have hi (i : Fin n) :
      ∑ j ∈ Finset.Ioi i, c (X i r - X j r) ≤ ∑ _j : Fin n, K :=
    (Finset.sum_le_sum fun _ _ => (hc _).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hK)
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, K := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp [pow_two, mul_assoc]

public theorem appendCovariance_bounds {c : Plane → ℝ} {K : ℝ}
    (hc : ∀ x, 0 ≤ c x ∧ c x ≤ K) (r : ℝ) (X : Fin n → Path) (Y : Path) :
    0 ≤ appendCovariance c r X Y ∧ appendCovariance c r X Y ≤ n * K := by
  refine ⟨Finset.sum_nonneg fun _ _ => (hc _).1, ?_⟩
  calc
    _ ≤ ∑ _i : Fin n, K := Finset.sum_le_sum fun _ _ => (hc _).2
    _ = _ := by simp

public theorem pair_as_pathTest (μ ν : Measure Path) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t r : ℝ} {ω : Ω} {C : ℝ}
    (hc : Measurable (torusPotential η d v l)) (hC : ∀ x, ‖torusPotential η d v l x‖ ≤ C)
    (hμ : Integrable (fun Y => weight η d v ξ (Icc 0 t) Y ω) μ)
    (hν : Integrable (fun Y => weight η d v ξ (Icc 0 t) Y ω) ν) :
    testAt η d v ξ t (pairLaw μ ν)
      (fun X => torusPotential η d v l (X 0 r - X 1 r)) ω =
        ∫ X, ∫ Y, torusPotential η d v l (X r - Y r) *
          (weight η d v ξ (Icc 0 t) X ω * weight η d v ξ (Icc 0 t) Y ω) ∂ν ∂μ := by
  let G (p : Path × Path) := torusPotential η d v l (p.1 r - p.2 r)
  have hG : Measurable G := hc.comp (((ContinuousMap.measurable_eval r).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval r).comp measurable_snd))
  exact test_pairLaw μ ν hG (fun _ => hC _) hμ hν

public theorem cross_as_pathTest (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    (μ : Measure Path) [IsFiniteMeasure μ] {t r : ℝ} {ω : Ω}
    {G : (Fin n → Path) → ℝ} (hG : Measurable G)
    {C K : ℝ} (hGb : ∀ X, ‖G X‖ ≤ C)
    (hc : Measurable (torusPotential η d v l)) (hK : 0 ≤ K)
    (hKb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (hΛ : Integrable (fun X => tupleWeight η d v ξ t X ω) Λ)
    (hμ : Integrable (fun Y => weight η d v ξ (Icc 0 t) Y ω) μ) :
    testAt η d v ξ t (appendLaw Λ μ) (fun Z =>
      appendCovariance (torusPotential η d v l) r (Fin.init Z) (Z (Fin.last n)) * G (Fin.init Z)) ω =
      ∫ Y, testAt η d v ξ t Λ (fun X =>
        appendCovariance (torusPotential η d v l) r X Y * G X) ω *
          weight η d v ξ (Icc 0 t) Y ω ∂μ := by
  let W (X : Fin n → Path) := tupleWeight η d v ξ t X ω
  let w (Y : Path) := weight η d v ξ (Icc 0 t) Y ω
  let H (Z : Fin (n + 1) → Path) :=
    appendCovariance (torusPotential η d v l) r (Fin.init Z) (Z (Fin.last n)) * G (Fin.init Z)
  have hH : Measurable H := (measurable_appendCovariance hc measurable_const measurable_init
    (measurable_pi_apply _)).mul (hG.comp measurable_init)
  have hHb (Z : Fin (n + 1) → Path) : ‖H Z‖ ≤ (n * K) * C := by
    have h := appendCovariance_bounds hKb r (Fin.init Z) (Z (Fin.last n))
    dsimp only [H]
    rw [norm_mul, Real.norm_of_nonneg h.1]
    exact mul_le_mul h.2 (hGb _) (norm_nonneg _) (by positivity)
  rw [test_append_integral Λ μ hH hHb hΛ hμ]
  let f (p : (Fin n → Path) × Path) := H (appendPath p) * (W p.1 * w p.2)
  have hi : Integrable f (Λ.prod μ) := (hΛ.mul_prod hμ).bdd_mul
    (hH.comp appendPath.measurable).aestronglyMeasurable (ae_of_all _ fun _ => hHb _)
  change ∫ X, ∫ Y, f (X, Y) ∂μ ∂Λ = _
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun Y => ?_
  simp only [f, H, appendPath, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Fin.init_snoc,
    Fin.snoc_last, ← mul_assoc, integral_mul_const, testAt, W, w, tupleWeight]

end KPZ.Foundations.InterpolationMain
