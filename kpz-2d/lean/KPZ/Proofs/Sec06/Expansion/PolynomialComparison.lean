module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! Propagating free-reference integral estimates through the finite
observation polynomial (Step 4 of the proof of Theorem 6.4). -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

open Foundations Trial

/-- Two measure operators act by scaled pullbacks of periodic unit tests.
The normalized pullbacks accumulate an additive error in the reference
integral of their absolute difference. -/
public structure ControlledMap {m n : ℕ} (l L : ℝ≥0∞)
    (P : Measure (Fin m → Plane)) (Q : Measure (Fin n → Plane))
    (F G : PositionMeasures n →ₗ[ℝ] PositionMeasures m) (C ε : ℝ) : Prop where
  left_projected : ∀ ν, IsProjectedMeasure l ν → IsProjectedMeasure l (F ν)
  right_projected : ∀ ν, IsProjectedMeasure L ν → IsProjectedMeasure L (G ν)
  test : ∀ f ∈ unitTests l m, ∀ g ∈ unitTests L m,
    ∃ (f' g' : (Fin n → Plane) → ℝ), f' ∈ unitTests l n ∧ g' ∈ unitTests L n ∧
      (∀ ν, IsProjectedMeasure l ν → integrateSigned (F ν) f = C * integrateSigned ν f') ∧
      (∀ ν, IsProjectedMeasure L ν → integrateSigned (G ν) g = C * integrateSigned ν g') ∧
      (∫ X, |f' X - g' X| ∂Q) ≤ (∫ X, |f X-g X| ∂P) + ε

private theorem signed_sum_test {m : ℕ} {ι : Type*} (s : Finset ι) (V : ι → PositionMeasures m)
    {f : (Fin m → Plane) → ℝ} (hf : Measurable f) (hB : ∀ X, |f X| ≤ 1) :
    integrateSigned (∑ i ∈ s, V i) f = ∑ i ∈ s, integrateSigned (V i) f := by
  unfold integrateSigned
  exact VectorMeasure.integral_finsetSum_vectorMeasure
    (fun i _ => OneStep.signedIntegrable_bdd (V i) hf hB)

private theorem freePositions_difference {l L : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (hL : 1 ≤ L) (hLt : L < ⊤) {t : ℝ} (ht : 0 < t) (m : ℕ)
    {f g : (Fin m → Plane) → ℝ} (hf : f ∈ unitTests l m) (hg : g ∈ unitTests L m) :
    |integrateSigned (freePositions l t m) f - integrateSigned (freePositions L t m) g| ≤
      ∫ X, |f X-g X| ∂Measure.pi (fun _ : Fin m => freePositionLaw t) := by
  let μ := Measure.pi (fun _ : Fin m => freePositionLaw t)
  let _ := freePositionLaw_probability ht
  have he (l' : ℝ≥0∞) (hl' : 1 ≤ l') (hlt' : l' < ⊤)
      {f' : (Fin m → Plane) → ℝ} (hf' : f' ∈ unitTests l' m) :
      integrateSigned (freePositions l' t m) f' = ∫ X, f' X ∂μ := by
    rw [integrate_freePositions hl' hlt' ht,
      integral_map (projectedPositionVariation.1 l' hl' hlt' m).1.aemeasurable hf'.1.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (OneStep.projection_test projectedPositionVariation hl' hlt' hf'.2.1)
  have hI {l' : ℝ≥0∞} {f' : (Fin m → Plane) → ℝ} (h : f' ∈ unitTests l' m) :
      Integrable f' μ := Integrable.of_bound h.1.aestronglyMeasurable 1
        (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (h.2.2 X))
  rw [he l hl hlt hf,he L hL hLt hg,← integral_sub (hI hf) (hI hg),← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_integral_le_integral_norm (μ := μ) (f-g)

/-- Only positive degrees pay a power of the profile bound. The factor
accounting for the number of recursion steps is independent of the profile
bound and the scalar coefficient bounds at positive order. -/
public theorem intervalComparison {l L : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (hL : 1 ≤ L) (hLt : L < ⊤) {N K n : ℕ} {C B ε : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hε : 0 ≤ ε) (t : ℕ → ℝ) (ht : 0 < t N)
    (F G : ℕ → (m a : ℕ) → PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m)
    (hstep : ∀ i m a, i < N → m+2*a ≤ n → a ≤ K →
      ControlledMap l L (Measure.pi (fun _ : Fin m => freePositionLaw (t i)))
        (Measure.pi (fun _ : Fin (m+2*a) => freePositionLaw (t (i+1))))
        (F i m a) (G i m a) (C*B^a) ε) :
    ∀ i p m j, i+p = N → m+2*j ≤ n → j ≤ K →
      let P := intervalCoefficient F (freePositions l (t N)) i p m j
      let Q := intervalCoefficient G (freePositions L (t N)) i p m j
      IsProjectedMeasure l P ∧ IsProjectedMeasure L Q ∧
      ∀ f ∈ unitTests l m, ∀ g ∈ unitTests L m,
        |integrateSigned P f - integrateSigned Q g| ≤
          (((K:ℝ)+1)*C)^p * B^j *
            ((∫ X, |f X-g X| ∂Measure.pi (fun _ : Fin m => freePositionLaw (t i))) + p*ε) := by
  let R := ((K:ℝ)+1)*C
  have hR : 0 ≤ R := by positivity
  intro i p
  induction p generalizing i with
  | zero =>
    intro m j hi hm hj
    have hiN : i = N := by omega
    subst i
    by_cases hjz : j = 0
    · subst j
      refine ⟨freePositions_projected hl hlt ht m,freePositions_projected hL hLt ht m,?_⟩
      intro f hf g hg
      simpa only [intervalCoefficient,ite_true,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] using
        freePositions_difference hl hlt hL hLt ht m hf hg
    · simp only [intervalCoefficient,ite_eq_right hjz]
      refine ⟨projected_zero l m,projected_zero L m,?_⟩
      intro f hf g hg
      simp only [integrateSigned,VectorMeasure.integral_zero_vectorMeasure,sub_self,abs_zero,
        Nat.cast_zero,zero_mul,add_zero]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  | succ p ih =>
    intro m j hi hm hj
    let V (a : ℕ) := intervalCoefficient F (freePositions l (t N)) (i+1) p (m+2*a) (j-a)
    let W (a : ℕ) := intervalCoefficient G (freePositions L (t N)) (i+1) p (m+2*a) (j-a)
    let S := Finset.range (j+1)
    have hstep' (a : ℕ) (ha : a ∈ S) :=
      hstep i m a (by omega) (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp ha; omega)
    have hprev (a : ℕ) (ha : a ∈ S) :=
      ih (i+1) (m+2*a) (j-a) (by omega) (by have := Finset.mem_range.mp ha; omega) (by omega)
    have hpV (a : ℕ) (ha : a ∈ S) : IsProjectedMeasure l (V a) := (hprev a ha).1
    have hpW (a : ℕ) (ha : a ∈ S) : IsProjectedMeasure L (W a) := (hprev a ha).2.1
    dsimp only [intervalCoefficient]
    refine ⟨projected_sum _ _ (fun a ha => (hstep' a ha).left_projected _ (hpV a ha)),
      projected_sum _ _ (fun a ha => (hstep' a ha).right_projected _ (hpW a ha)),?_⟩
    intro f hf g hg
    let E := ∫ X, |f X-g X| ∂Measure.pi (fun _ : Fin m => freePositionLaw (t i))
    have hE : 0 ≤ E := integral_nonneg fun _ => abs_nonneg _
    have ht (a : ℕ) (ha : a ∈ S) :
        |integrateSigned (F i m a (V a)) f - integrateSigned (G i m a (W a)) g| ≤
          C * R^p * B^j * (E + (p+1)*ε) := by
      obtain ⟨f',g',hf',hg',hFa,hGa,hclose⟩ := (hstep' a ha).test f hf g hg
      rw [hFa _ (hpV a ha),hGa _ (hpW a ha),← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
      have h := (hprev a ha).2.2 f' hf' g' hg'
      have hpow : B^a * B^(j-a) = B^j := by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ (C*B^a) * (R^p * B^(j-a) * (E + ε + p*ε)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add_left hclose _) (by positivity)) (by positivity)
        _ = _ := by
          rw [show (C*B^a)*(R^p*B^(j-a)*(E+ε+p*ε)) =
            C*R^p*(B^a*B^(j-a))*(E+(p+1)*ε) by ring,hpow]
    simp only [signed_sum_test _ _ hf.1 hf.2.2,signed_sum_test _ _ hg.1 hg.2.2,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [show (p:ℝ)+1 = ((p+1:ℕ):ℝ) by push_cast; rfl]
    have hJK : (j:ℝ)+1 ≤ (K:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
    have hsm := mul_le_mul_of_nonneg_right hJK
      (show 0 ≤ C*R^p*B^j*(E+((p+1:ℕ):ℝ)*ε) by positivity)
    refine hsm.trans_eq ?_
    change ((K:ℝ)+1)*(C*R^p*B^j*(E+((p+1:ℕ):ℝ)*ε)) = R^(p+1)*B^j*(E+((p+1:ℕ):ℝ)*ε)
    rw [pow_succ']
    dsimp only [R]
    ring

/-- The output map adds one step to the same comparison estimate. -/
public theorem observationPolynomialComparison {l L : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (hL : 1 ≤ L) (hLt : L < ⊤) {N K n m : ℕ} (hm : m+2*K ≤ n)
    {C B ε : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hε : 0 ≤ ε) (t : ℕ → ℝ) (ht : 0 < t N)
    (F G : ℕ → (m a : ℕ) → PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m)
    (O P : (a : ℕ) → PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m)
    (hstep : ∀ i m a, i < N → m+2*a ≤ n → a ≤ K →
      ControlledMap l L (Measure.pi (fun _ : Fin m => freePositionLaw (t i)))
        (Measure.pi (fun _ : Fin (m+2*a) => freePositionLaw (t (i+1))))
        (F i m a) (G i m a) (C*B^a) ε)
    (Q : Measure (Fin m → Plane))
    (hout : ∀ a ≤ K, ControlledMap l L Q
      (Measure.pi (fun _ : Fin (m+2*a) => freePositionLaw (t 0)))
      (O a) (P a) (C * B^a) ε) :
    ∀ j ≤ K,
      let U := observationPolynomialCoefficient F O (freePositions l (t N)) N j
      let V := observationPolynomialCoefficient G P (freePositions L (t N)) N j
      IsProjectedMeasure l U ∧ IsProjectedMeasure L V ∧
      ∀ f ∈ unitTests l m, ∀ g ∈ unitTests L m,
        |integrateSigned U f - integrateSigned V g| ≤
          (((K:ℝ)+1)*C)^(N+1) * B^j *
            ((∫ X, |f X-g X| ∂Q) + (N+1)*ε) := by
  intro j hj
  let R := ((K:ℝ)+1)*C
  let V (a : ℕ) := intervalCoefficient F (freePositions l (t N)) 0 N (m+2*a) (j-a)
  let W (a : ℕ) := intervalCoefficient G (freePositions L (t N)) 0 N (m+2*a) (j-a)
  let S := Finset.range (j+1)
  have hc : ∀ a ∈ S, a ≤ K := fun a ha =>
    (Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hj
  have hprev (a : ℕ) (ha : a ∈ S) :=
    intervalComparison hl hlt hL hLt hC hB hε t ht F G hstep 0 N (m+2*a) (j-a)
      (Nat.zero_add _) (by have := Finset.mem_range.mp ha; omega) (by omega)
  dsimp only [observationPolynomialCoefficient]
  refine ⟨projected_sum _ _ (fun a ha => (hout a (hc a ha)).left_projected _ (hprev a ha).1),
    projected_sum _ _ (fun a ha => (hout a (hc a ha)).right_projected _ (hprev a ha).2.1),?_⟩
  intro f hf g hg
  let E := ∫ X, |f X-g X| ∂Q
  have hE : 0 ≤ E := integral_nonneg fun _ => abs_nonneg _
  have ht (a : ℕ) (ha : a ∈ S) :
      |integrateSigned (O a (V a)) f - integrateSigned (P a (W a)) g| ≤
        C * R^N * B^j * (E + (N+1)*ε) := by
    obtain ⟨f',g',hf',hg',hFa,hGa,hclose⟩ := (hout a (hc a ha)).test f hf g hg
    rw [hFa _ (hprev a ha).1,hGa _ (hprev a ha).2.1,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
    have h := (hprev a ha).2.2 f' hf' g' hg'
    have hpow : B^a * B^(j-a) = B^j := by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (C*B^a) * (R^N * B^(j-a) * (E + ε + N*ε)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left hclose _) (by positivity)) (by positivity)
      _ = _ := by
        rw [show (C*B^a)*(R^N*B^(j-a)*(E+ε+N*ε)) =
          C*R^N*(B^a*B^(j-a))*(E+(N+1)*ε) by ring,hpow]
  simp only [signed_sum_test _ _ hf.1 hf.2.2,signed_sum_test _ _ hg.1 hg.2.2,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [show (N:ℝ)+1 = ((N+1:ℕ):ℝ) by push_cast; rfl]
  have hJK : (j:ℝ)+1 ≤ (K:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
  have hsm := mul_le_mul_of_nonneg_right hJK
    (show 0 ≤ C*R^N*B^j*(E+((N+1:ℕ):ℝ)*ε) by positivity)
  refine hsm.trans_eq ?_
  change ((K:ℝ)+1)*(C*R^N*B^j*(E+((N+1:ℕ):ℝ)*ε)) = R^(N+1)*B^j*(E+((N+1:ℕ):ℝ)*ε)
  rw [pow_succ']
  dsimp only [R]
  ring

end KPZ.Expansion
