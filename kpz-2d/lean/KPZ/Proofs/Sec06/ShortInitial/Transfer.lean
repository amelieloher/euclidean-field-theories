module

public import KPZ.Proofs.Sec06.ShortInitial.Projection
import KPZ.Proofs.Sec06.ShortInitial.FreeRatio
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Transfer of arbitrary periodic tests from the augmented product of laws. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

public theorem short_product (a : ObservationShape) (Z : ℝ) :
    (∏ i : Fin a.positions, if a.group i = 1 then Z else 1) = Z ^ a.initialShort := by
  let e : Fin a.initialShort ↪ Fin a.positions :=
    ⟨fun i => ⟨a.initial + i.val, by unfold ObservationShape.positions; omega⟩,
      by intro i j h; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val h)⟩
  have he : (Finset.univ.filter fun i : Fin a.positions => a.group i = 1) =
      Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      have hh : a.initial ≤ i.val ∧ i.val < a.initial + a.initialShort := by
        unfold ObservationShape.group at hi
        split_ifs at hi <;> omega
      refine ⟨⟨i.val - a.initial, by omega⟩, Fin.ext ?_⟩
      change a.initial + (i.val - a.initial) = i.val
      omega
    · rintro ⟨j, rfl⟩
      have hj : (e j).val = a.initial + j.val := rfl
      unfold ObservationShape.group
      split_ifs <;> omega
  rw [← Finset.prod_filter, he, Finset.prod_const, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

public theorem signed_of_measure {m : ℕ} (μ : Measure (Fin m → Plane)) [IsFiniteMeasure μ]
    (f : (Fin m → Plane) → ℝ) : integrateSigned μ.toSignedMeasure f = ∫ X, f X ∂μ := by
  have he : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm _ _
  unfold integrateSigned
  rw [he, VectorMeasure.integral_toSignedMeasure]

variable {l : ℝ≥0∞} {T : ℝ}

private theorem product_transfer (a : ObservationShape) (s : ℕ) (T : ℝ) (l : ℝ≥0∞)
    (μ : Fin 4 → Measure Plane) [∀ i, IsProbabilityMeasure (μ i)] (Z : ℝ)
    (hZ : ∫ x, ratio l T x - 1 ∂μ 0 = Z - 1)
    (hchange : ∀ f : Plane → ℝ, Measurable f → IsPeriodic l f → (∀ x, |f x| ≤ 1) →
      (∫ x, ratio l T x * f x ∂μ 0) = Z * ∫ x, f x ∂μ 1)
    (f : Fin a.positions → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) :
    (∫ X, weight a s l T X * ∏ i, f i (forget a s X i)
      ∂Measure.pi (fun i => μ ((augmented a s).group i))) =
      ((Z-1)^s * Z^a.initialShort) *
        ∫ X, ∏ i, f i (X i) ∂Measure.pi (fun i => μ (a.group i)) := by
  let G (i : Fin a.positions) (x : Plane) :=
    (if a.group i = 1 then ratio l T x else 1) * f i x
  let g (i : Fin (augmented a s).positions) :=
    Fin.append (fun _ : Fin s => fun x => ratio l T x - 1) G
      (finCongr (augmented_positions a s) i)
  have ge (i : Fin s) : g (extra a s i) = fun x => ratio l T x - 1 := by
    change Fin.append _ G ((finCongr (augmented_positions a s))
      ((finCongr (augmented_positions a s)).symm (Fin.castAdd a.positions i))) = _
    rw [Equiv.apply_symm_apply, Fin.append_left]
  have gr (i : Fin a.positions) : g (retained a s i) = G i := by
    change Fin.append _ G ((finCongr (augmented_positions a s))
      ((finCongr (augmented_positions a s)).symm (Fin.natAdd s i))) = _
    rw [Equiv.apply_symm_apply, Fin.append_right]
  have heq : (fun X => weight a s l T X * ∏ i, f i (forget a s X i)) =
      (fun X => ∏ i, g i (X i)) := by
    funext X
    rw [split_product a s]
    simp only [ge, gr, G, Finset.prod_mul_distrib, weight, forget, Function.comp_apply]
    ac_rfl
  have hret (i : Fin a.positions) :
      (∫ x, g (retained a s i) x ∂μ ((augmented a s).group (retained a s i))) =
        (if a.group i = 1 then Z else 1) * ∫ x, f i x ∂μ (a.group i) := by
    rw [gr, retained_group]
    by_cases hi : a.group i = 1
    · simp only [G, hi, ↓reduceIte]
      exact hchange _ (hf i).1 (hf i).2.1 (hf i).2.2
    · simp only [G, ite_eq_right hi, one_mul]
  rw [heq, integral_fintype_prod_eq_prod g, integral_fintype_prod_eq_prod f,
    split_product a s]
  simp only [ge, extra_group, hZ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hret, Finset.prod_mul_distrib, short_product, mul_assoc]

public theorem representative_data (hl : 1 ≤ l) :
    Measurable (torusRepresentative l) ∧
      ∀ β ∈ lattice l, ∀ x, torusRepresentative l (x+β) = torusRepresentative l x := by
  have hp := proj_data hl 1
  constructor
  · exact (measurable_pi_apply (0 : Fin 1)).comp
      (hp.1.comp (Measurable.of_eval (fun _ => measurable_id)))
  · intro β hβ x
    exact congrFun (hp.2.1 (fun _ => β) (fun _ => hβ) (fun _ => x)) 0

public theorem transfer (a : ObservationShape) (s : ℕ) (hl : 1 ≤ l) (T : ℝ)
    (μ : Fin 4 → Measure Plane) [∀ i, IsProbabilityMeasure (μ i)] (Z : ℝ)
    (hZ : ∫ x, ratio l T x - 1 ∂μ 0 = Z - 1)
    (hchange : ∀ f : Plane → ℝ, Measurable f → IsPeriodic l f → (∀ x, |f x| ≤ 1) →
      (∫ x, ratio l T x * f x ∂μ 0) = Z * ∫ x, f x ∂μ 1)
    (f : (Fin a.positions → Plane) → ℝ) (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ X, |f X| ≤ 1) :
    (∫ X, weight a s l T X * f (forget a s X)
      ∂Measure.pi (fun i => μ ((augmented a s).group i))) =
      ((Z-1)^s * Z^a.initialShort) * ∫ X, f X ∂Measure.pi (fun i => μ (a.group i)) := by
  let L := Measure.pi (fun i => μ ((augmented a s).group i))
  let R := Measure.pi (fun i => μ (a.group i))
  let σ := marginal a s l T L.toSignedMeasure
  let c := (Z-1)^s * Z^a.initialShort
  have action (F : (Fin a.positions → Plane) → ℝ) (hF : Measurable F) (hB : ∀ X, |F X| ≤ 1) :
      integrateSigned (σ.map (projectPositions l)) F =
        ∫ X, weight a s l T X * F (projectPositions l (forget a s X)) ∂L := by
    rw [project_integral hl _ hF hB, (marginal_spec a s hl T L.toSignedMeasure).1
      (fun X => F (projectPositions l X)) (hF.comp (proj_data hl _).1) ⟨1, fun X => hB _⟩,
      signed_of_measure]
  have right (F : (Fin a.positions → Plane) → ℝ) (hF : Measurable F) (hB : ∀ X, |F X| ≤ 1) :
      integrateSigned (c • R.toSignedMeasure.map (projectPositions l)) F =
        c * ∫ X, F (projectPositions l X) ∂R := by
    unfold integrateSigned
    rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
    exact congrArg (c * ·) ((project_integral hl R.toSignedMeasure hF hB).trans
      (signed_of_measure R _))
  have he : σ.map (projectPositions l) = c • R.toSignedMeasure.map (projectPositions l) := by
    apply rectangle_ext
    intro g hg
    have hm : Measurable (fun X : Fin a.positions → Plane => ∏ i, g i (X i)) :=
      Finset.measurable_prod _ fun i _ => (hg i).1.comp (measurable_pi_apply i)
    have hbound (X : Fin a.positions → Plane) : |∏ i, g i (X i)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (hg i).2 _
    rw [action _ hm hbound, right _ hm hbound]
    apply product_transfer a s T l μ Z hZ hchange (fun i x => g i (torusRepresentative l x))
    exact fun i => ⟨(hg i).1.comp (representative_data hl).1,
      fun β hβ x => by simp only [(representative_data hl).2 β hβ x], fun x => (hg i).2 _⟩
  have hh := action f hf hb
  rw [he, right f hf hb] at hh
  simp only [periodic_project hl hp] at hh
  exact hh.symm

public theorem lifted_test (a : ObservationShape) (s : ℕ) (hl : 1 ≤ l) (hT : T ∈ Icc 0 1)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ X, |f X| ≤ 1) :
    let g := fun X => weight a s l T X * f (forget a s X)
    Measurable g ∧ IsPeriodicTest l g ∧ ∀ X, |g X| ≤ 2 ^ a.positions := by
  refine ⟨(weight_measurable a s l T).mul (hf.comp (measurable_forget a s)), ?_, ?_⟩
  · intro β hβ X
    dsimp only
    rw [weight_periodic a s hl hT β hβ X]
    exact congrArg (_ * ·) (hp (forget a s β) (fun i => hβ (retained a s i)) (forget a s X))
  · intro X
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (weight_bound a s hl T X)

private theorem free_unproject (a : ObservationShape) (hl : 1 ≤ l) (T : ℝ)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hp : IsPeriodicTest l f) :
    observationFreeIntegral l T a f = (0 : ℝ)^a.firstPower * 0^a.secondPower *
      ∫ X, f X ∂Measure.pi (fun i => observationFreeLaw T (a.group i)) := by
  unfold observationFreeIntegral
  rw [integral_map (proj_data hl _).1.aemeasurable hf.aestronglyMeasurable]
  simp only [periodic_project hl hp]

public theorem signed_mul {m : ℕ} (ν : PositionMeasures m) (c : ℝ) (g : (Fin m → Plane) → ℝ) :
    integrateSigned ν (fun X => c * g X) = c * integrateSigned ν g :=
  VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ) c g

public theorem assemble_free (a : ObservationShape) (k : ℕ) (hl : 1 ≤ l) (hT : T ∈ Icc 0 1)
    (ν : ∀ s, PositionMeasures (augmented a s).positions)
    (hν : ∀ s ∈ terms a k, ∀ g : (Fin (augmented a s).positions → Plane) → ℝ,
      Measurable g → IsPeriodicTest l g → (∀ X, |g X| ≤ 1) →
      integrateSigned (ν s) g = observationFreeIntegral l T (augmented a s) g)
    (f : (Fin a.positions → Plane) → ℝ) (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ X, |f X| ≤ 1) :
    integrateSigned (assemble a k l T ν) f = observationFreeIntegral l T a f := by
  let _ : ∀ i, IsProbabilityMeasure (observationFreeLaw T i) := free_probability hT
  have he (s) (hs : s ∈ terms a k) :
      integrateSigned (ν s) (fun X => weight a s l T X * f (forget a s X)) =
        (0 : ℝ)^s * observationFreeIntegral l T a f := by
    let g := fun X => weight a s l T X * f (forget a s X)
    obtain ⟨hm, hper, hbound⟩ := lifted_test a s hl hT hf hp hb
    let c := ((2 : ℝ)^a.positions)⁻¹
    have hc : 0 < c := by unfold c; positivity
    have hgm : Measurable (fun X => c * g X) := measurable_const.mul hm
    have hgp : IsPeriodicTest l (fun X => c * g X) :=
      fun β hβ X => congrArg (c * ·) (hper β hβ X)
    have hgb (X) : |c * g X| ≤ 1 := by
      rw [abs_mul, abs_of_pos hc]
      exact (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ)^a.positions)).mpr
        (by rw [mul_one]; exact hbound X)
    have hv := hν s hs _ hgm hgp hgb
    rw [signed_mul, free_unproject _ hl T hgm hgp, integral_const_mul] at hv
    have ht := transfer a s hl T (observationFreeLaw T) 1
      (by rw [ratio_centered hl hT, sub_self])
      (fun _ hm hp hb => by rw [one_mul]; exact free_change hl hT hm hp hb) f hf hp hb
    unfold g at hv
    rw [ht, sub_self, one_pow, mul_one] at hv
    rw [free_unproject _ hl T hf hp]
    apply mul_left_cancel₀ hc.ne'
    refine hv.trans ?_
    simp only [augmented]
    ring
  rw [assemble_integral a k hl T ν hf hb, Finset.sum_eq_single 0]
  · have h₀ : 0 ∈ terms a k := by simp [terms]
    have hc : scalar a k 0 = 1 := by
      simpa only [scalar, Polynomial.coeff_zero_eq_eval_zero] using
        Expansion.shortInitialPolynomial_at_zero a.initialShort k
    rw [he 0 h₀, hc, pow_zero, one_mul, one_mul]
  · intro s hs hs₀
    rw [he s hs, zero_pow hs₀, zero_mul, mul_zero]
  · simp [terms]

end KPZ.ShortInitial
