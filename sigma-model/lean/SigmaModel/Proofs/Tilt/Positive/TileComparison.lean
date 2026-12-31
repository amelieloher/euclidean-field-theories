module

public import SigmaModel.Proofs.Tilt.Positive.MomentComparison
public import SigmaModel.Proofs.Tilt.Positive.ExponentialComparison
public import SigmaModel.Proofs.Tilt.Positive.TranslatedSums
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Cumulant cancellation on the selected rectangles (P2:L5353–5374)
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace SigmaModel.TiltPositive

universe u

@[expose] noncomputable def moment {A : Type*} [MeasurableSpace A] (P : Measure A)
    (f : A → ℝ) (k : ℕ) : ℝ := ∫ z, f z ^ k ∂P

@[expose] noncomputable def logMGF {A : Type*} [MeasurableSpace A] (P : Measure A)
    (f : A → ℝ) (t : ℝ) : ℝ := Real.log (∫ z, Real.exp (t*f z) ∂P)

/-- The analytic comparison on one conditional rectangle, with a measurable exterior law. -/
@[expose] def ConditionalComparison (m : ℕ) (C η K : ℝ) : Prop :=
    ∀ (A B W : Type u) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace W]
      (P T : Measure A) (ν : Measure W) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
      (π : Kernel W B) [IsMarkovKernel π]
      (Z : A → ℝ) (Y : B → ℝ), Measurable Z → Measurable Y →
      ∀ M : ℝ, (∀ x, |Z x| ≤ M) → (∀ y, |Y y| ≤ M) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      let w := t^m/(m.factorial : ℝ)
      let Q := fun z => 1 + moment (π z) Y (2*m+2) + moment P Z (2*m+2)
      let e := fun z => ∑ a ∈ Icc 1 (m-1), |moment (π z) Y a - moment P Z a|
      let f := fun z => logMGF (π z) Y t
      w * (moment T Z m - moment P Z m) ≤
        (∫ z, f z ∂ν) - cumulantSum P Z m t +
        (η + C*t^(m+1)) * (∫ z, Q z ∂ν) + K * (∫ z, e z ∂ν) +
        w * |(∫ z, moment (π z) Y m ∂ν) - moment T Z m|

theorem conditional_cumulant_compare (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧
      ConditionalComparison.{u} m C η K := by
  obtain ⟨C, hC, hlow⟩ := log_mgf_lower_linear_moment.{u} m hm
  refine ⟨C, hC, fun η hη => ?_⟩
  obtain ⟨K, hK, hcmp⟩ := cumulantSum_compare.{u} m hm hη
  refine ⟨K, hK, ?_⟩
  intro A B W _ _ _ P T ν _ _ π _ Z Y hZ hY M hMZ hMY t ht ht₁ w Q e f
  have hMeas (a : ℕ) : Measurable (fun z => moment (π z) Y a) :=
    (hY.pow_const a).stronglyMeasurable.integral_kernel.measurable
  have hb (a : ℕ) (z : W) : |moment (π z) Y a| ≤ M^a := by
    have h := norm_integral_le_of_norm_le_const (μ := π z) (f := fun y => Y y ^ a)
      (C := M^a) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMY y) _)
    simpa only [moment, Real.norm_eq_abs, probReal_univ, mul_one] using h
  have hi (a : ℕ) : Integrable (fun z => moment (π z) Y a) ν :=
    EntropyKL.integrable_bounded ν (hMeas a) (hb a)
  have hQ : Integrable Q ν :=
    ((integrable_const (1 : ℝ)).add (hi (2*m+2))).add (integrable_const _)
  have he : Integrable e ν :=
    integrable_finsetSum _ fun a _ => ((hi a).sub (integrable_const _)).abs
  have hf : Integrable f ν :=
    EntropyKL.integrable_bounded ν
      (((hY.const_mul t).exp.stronglyMeasurable.integral_kernel (κ := π)).measurable.log)
      (fun z => log_integral_bounded (π z) (hY.const_mul t) fun y => by
        rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (hMY y) ht.le)
  have heven (v : ℝ) : |v|^(2*m+2) = v^(2*m+2) := by
    rw [← abs_pow, abs_of_nonneg]
    exact (show Even (2*m+2) from ⟨m+1, by omega⟩).pow_nonneg _
  have hreference : 0 ≤ moment P Z (2*m+2) :=
    integral_nonneg fun z => by rw [← heven]; positivity
  have hpoint (z : W) :
      w * (moment (π z) Y m - moment P Z m) ≤
      f z - cumulantSum P Z m t + (η+C*t^(m+1))*Q z + K*e z := by
    have ha := hcmp B A (π z) P Y Z hY hZ M M hMY hMZ t ht ht₁
    have hl := hlow B (π z) Y hY ⟨M,hMY⟩ t ht ht₁
    dsimp only at ha hl
    simp only [heven] at ha hl
    change _ ≤ cumulantSum (π z) Y m t - cumulantSum P Z m t + η * Q z + K * e z at ha
    change _ - C*t^(m+1) * (1 + moment (π z) Y (2*m+2)) ≤ f z at hl
    have hR := mul_nonneg (show 0 ≤ C*t^(m+1) by positivity) hreference
    change w * (moment (π z) Y m - moment P Z m) ≤ _ at ha
    dsimp [Q] at ha ⊢
    nlinarith only [ha, hl, hR]
  have hbound := integral_mono (((hi m).sub (integrable_const _)).const_mul w)
    (((hf.sub (integrable_const _)).add (hQ.const_mul (η+C*t^(m+1)))).add (he.const_mul K))
    hpoint
  have hbound' :
      w * ((∫ z, moment (π z) Y m ∂ν) - moment P Z m) ≤
        (∫ z, f z ∂ν) - cumulantSum P Z m t + (η+C*t^(m+1))*(∫ z, Q z ∂ν) +
          K*(∫ z, e z ∂ν) := by
    change (∫ z, w * (moment (π z) Y m - moment P Z m) ∂ν) ≤
      ∫ z, f z - cumulantSum P Z m t + (η+C*t^(m+1))*Q z + K*e z ∂ν at hbound
    rw [integral_const_mul, integral_sub (hi m) (integrable_const _), integral_const,
      probReal_univ, one_smul] at hbound
    have h₁ := integral_add ((hf.sub (integrable_const (cumulantSum P Z m t))).add
      (hQ.const_mul (η+C*t^(m+1)))) (he.const_mul K)
    have h₂ := integral_add (hf.sub (integrable_const (cumulantSum P Z m t)))
      (hQ.const_mul (η+C*t^(m+1)))
    simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
    rw [h₁, h₂, integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul] at hbound
    exact hbound
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hdiff := mul_le_mul_of_nonneg_left (neg_le_abs ((∫ z, moment (π z) Y m ∂ν) -
    moment T Z m)) hw
  linarith

theorem tile_positive_sum {I A : Type*} [Fintype I] (S : I → Finset A)
    (n : ℕ) (hn : 0 < n) (hcard : ∀ i, (S i).card = n)
    (d : A → ℝ) (L U e : I → A → ℝ) (w K : ℝ)
    (he : ∀ i x, x ∈ S i → 0 ≤ e i x)
    (hpoint : ∀ i x, x ∈ S i → w*d x ≤ L i x - U i x + e i x)
    (hsel : ∀ x : ∀ i, S i,
      ∑ i ∈ univ.filter (fun i => 0 < d (x i)), (L i (x i) - U i (x i)) ≤ K) :
    w * (∑ i, ∑ x ∈ S i, max (d x) 0) ≤ n*K + ∑ i, ∑ x ∈ S i, e i x := by
  classical
  have hS (i : I) : (S i).Nonempty := card_pos.mp (hcard i ▸ hn)
  let F := fun i x => w * max (d x) 0 - e i x
  have hsum := sum_averages_le_of_selection S hS F (K := K) (fun x => ?_)
  · simp only [hcard] at hsum
    simp only [F, sum_sub_distrib, ← mul_sum, ← sum_div] at hsum
    have hh : (0 : ℝ) < n := by exact_mod_cast hn
    have hh' := (div_le_iff₀ hh).1 hsum
    linarith
  · let J := univ.filter fun i => 0 < d (x i)
    have ha (i : I) :
        F i (x i) ≤ if i ∈ J then L i (x i) - U i (x i) else 0 := by
      have hx := hpoint i (x i) (x i).2
      by_cases hd : 0 < d (x i)
      · have hj : i ∈ J := mem_filter.mpr ⟨mem_univ _, hd⟩
        dsimp [F]
        rw [ite_eq_left hj, max_eq_left hd.le]
        linarith
      · have hj : i ∉ J := fun h => hd (mem_filter.mp h).2
        dsimp [F]
        rw [ite_eq_right hj, max_eq_right (le_of_not_gt hd), mul_zero, zero_sub]
        exact neg_nonpos.mpr (he i (x i) (x i).2)
    refine (sum_le_sum fun i _ => ha i).trans ?_
    rw [← sum_filter]
    simpa [J] using hsel x


/-- Integrating the uniform rectangle moment budgets preserves the bounds on the
total error. The number of tested sites is the product of the two cardinalities. -/
theorem sum_rectangle_errors {I A W : Type*} [Fintype I] [MeasurableSpace W]
    (ν : Measure W) [IsProbabilityMeasure ν] (S : I → Finset A)
    (n m : ℕ) (hn : ∀ i, (S i).card = n)
    (ra : I → A → ℕ → W → ℝ) (ma : A → ℕ → ℝ) (mt : A → ℝ)
    (hint : ∀ i x a, x ∈ S i → Integrable (ra i x a) ν)
    {C B ε a K w : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hlo : ∀ z k, 1 ≤ k → k < m →
      (∑ i, ∑ x ∈ S i, |ra i x k z - ma x k|) ≤ (Fintype.card I : ℝ)*n*ε)
    (hhi : ∀ z, (∑ i, ∑ x ∈ S i, ra i x (2*m+2) z) ≤ (Fintype.card I : ℝ)*n*C)
    (hB : ∀ i x, x ∈ S i → ma x (2*m+2) ≤ B)
    (htop : (∑ i, ∑ x ∈ S i, |(∫ z, ra i x m z ∂ν) - mt x|) ≤ (Fintype.card I : ℝ)*n*ε) :
    (∑ i, ∑ x ∈ S i,
      (a*(∫ z, (1 + ra i x (2*m+2) z + ma x (2*m+2)) ∂ν) +
        K*(∫ z, ∑ k ∈ Icc 1 (m-1), |ra i x k z - ma x k| ∂ν) +
        w*|(∫ z, ra i x m z ∂ν) - mt x|)) ≤
      (Fintype.card I : ℝ)*n*(a*(1+C+B)+(K*m+w)*ε) := by
  let N := (Fintype.card I : ℝ)*n
  have hn' : (∑ i, ∑ _ ∈ S i, (1 : ℝ)) = N := by simp [N, hn]
  have hsum (q : I → A → W → ℝ) (hq : ∀ i x, x ∈ S i → Integrable (q i x) ν)
      (c : ℝ) (hb : ∀ z, (∑ i, ∑ x ∈ S i, q i x z) ≤ c) :
      (∑ i, ∑ x ∈ S i, ∫ z, q i x z ∂ν) ≤ c := by
    have hi (i : I) : Integrable (fun z => ∑ x ∈ S i, q i x z) ν :=
      integrable_finsetSum _ (hq i)
    have h := integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const c) hb
    calc
      _ = ∫ z, ∑ i, ∑ x ∈ S i, q i x z ∂ν := by
        rw [integral_finsetSum _ (fun i _ => hi i)]
        exact sum_congr rfl fun i _ => (integral_finsetSum _ (hq i)).symm
      _ ≤ _ := by simpa using h
  have hA : (∑ i, ∑ x ∈ S i, ∫ z, (1+ra i x (2*m+2) z+ma x (2*m+2)) ∂ν) ≤
      N*(1+C+B) := by
    refine hsum _ (fun i x hx => ((integrable_const (1 : ℝ)).add
      (hint i x _ hx)).add (integrable_const _)) _ (fun z => ?_)
    change (∑ i, ∑ x ∈ S i, (1 + ra i x (2*m+2) z + ma x (2*m+2))) ≤ _
    simp only [sum_add_distrib, hn']
    have hc : (∑ i, ∑ x ∈ S i, ma x (2*m+2)) ≤ N*B := by
      have hx := sum_le_sum (s := (univ : Finset I)) fun i _ =>
        sum_le_sum (s := S i) (fun x hx => hB i x hx)
      simpa [hn, N, mul_assoc] using hx
    linarith only [hhi z, hc]
  have hE : (∑ i, ∑ x ∈ S i, ∫ z, ∑ k ∈ Icc 1 (m-1), |ra i x k z - ma x k| ∂ν) ≤
      N*m*ε := by
    refine hsum _ (fun i x hx => integrable_finsetSum _ (fun k _ =>
      ((hint i x k hx).sub (integrable_const _)).abs)) _ (fun z => ?_)
    have hK' (k : ℕ) (hk : k ∈ Icc 1 (m-1)) :
        (∑ i, ∑ x ∈ S i, |ra i x k z-ma x k|) ≤ N*ε :=
      hlo z k (mem_Icc.mp hk).1 (by obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk; omega)
    have he := sum_le_sum hK'
    change (∑ i, ∑ x ∈ S i, ∑ k ∈ Icc 1 (m-1), |ra i x k z-ma x k|) ≤ N*m*ε
    have hcomm : (∑ i, ∑ x ∈ S i, ∑ k ∈ Icc 1 (m-1), |ra i x k z-ma x k|) =
        ∑ k ∈ Icc 1 (m-1), ∑ i, ∑ x ∈ S i, |ra i x k z-ma x k| := by
      calc
        _ = ∑ i, ∑ k ∈ Icc 1 (m-1), ∑ x ∈ S i, |ra i x k z-ma x k| :=
          sum_congr rfl fun i _ => sum_comm
        _ = _ := sum_comm
    rw [hcomm]
    have hcard : ((Icc 1 (m-1)).card : ℝ) ≤ m := by
      simp only [Nat.card_Icc, Nat.cast_le]
      omega
    refine he.trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by dsimp [N]; positivity : 0 ≤ N*ε)).trans_eq
      (by ring)
  simp only [sum_add_distrib, ← mul_sum]
  calc
    _ ≤ a * (N*(1+C+B)) + K*(N*m*ε) + w*(N*ε) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA ha)
        (mul_le_mul_of_nonneg_left hE hK)) (mul_le_mul_of_nonneg_left htop hw)
    _ = _ := by dsimp only [N]; ring

end SigmaModel.TiltPositive

