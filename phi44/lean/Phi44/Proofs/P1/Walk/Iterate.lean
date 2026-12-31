module

public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.P1.Walk.Adjacency
import Phi44.Proofs.P1.Walk.Comparison
import Phi44.Proofs.P1.Walk.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The Langevin difference estimate (e.iterate), paper lines 4452–4460. -/

public section

open Set MeasureTheory

namespace Phi44.Proofs.Walk

private theorem primitive_deriv {q : ℝ → ℝ} (hq : Continuous q) (s : ℝ) :
    HasDerivAt (fun r => ∫ z in (0 : ℝ)..r, q z) (q s) s :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

private theorem source_step (S : Finset Site) (lam lam' : ℝ) (φ φ' : ℝ → Field) (s : ℝ) (y : Site) :
    comparisonSource S lam lam' φ φ' s y =
      |lam - lam'| * |φ' s y| +
        ∑ d, (if y + step d ∈ S then 0 else |φ s (y + step d)| + |φ' s (y + step d)|) := by
  rw [sum_step (fun z => if z ∈ S then 0 else |φ s z| + |φ' s z|)]
  rfl

private theorem drift_continuous (φ : ℝ → Field) (hφ : ∀ x, Continuous (fun s => φ s x))
    (lam g : ℝ) (x : Site) : Continuous (fun s => langevinDrift lam g (φ s) x) := by
  unfold langevinDrift
  simp only [lattice_lap_step]
  exact ((continuous_finsetSum _ (fun d _ => hφ (x + step d))).sub
    ((hφ x).const_mul 8)).sub (by fun_prop) |>.sub (by fun_prop)

private theorem source_continuous (S : Finset Site) (lam lam' : ℝ)
    (φ φ' : ℝ → Field) (hφ : ∀ x, Continuous (fun s => φ s x))
    (hφ' : ∀ x, Continuous (fun s => φ' s x)) (x : Site) :
    Continuous (fun s => comparisonSource S lam lam' φ φ' s x) := by
  simp_rw [source_step]
  apply Continuous.add ((hφ' x).abs.const_mul _)
  apply continuous_finsetSum
  intro d _
  by_cases hx : x + step d ∈ S
  · simpa only [ite_eq_left hx] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · simp only [ite_eq_right hx]
    exact (hφ (x + step d)).abs.add (hφ' (x + step d)).abs

private theorem signed_le_abs {σ a : ℝ} (hσ : |σ| ≤ 1) : σ * a ≤ |a| := by
  calc
    _ ≤ |σ * a| := le_abs_self _
    _ = _ * |a| := abs_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hσ

theorem iterate (lam lam' g : ℝ) (hg : 0 ≤ g) (S : Finset Site) (φ φ' : ℝ → Field)
    (hφ : ∀ x, Continuous fun t => φ t x) (hφ' : ∀ x, Continuous fun t => φ' t x)
    (hnoise : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t →
      φ t x - φ 0 x - ∫ s in (0 : ℝ)..t, langevinDrift lam g (φ s) x =
        φ' t x - φ' 0 x - ∫ s in (0 : ℝ)..t, langevinDrift lam' g (φ' s) x)
    (t : ℝ) (ht : 0 ≤ t) (x : Site) (hx : x ∈ S) :
    |φ t x - φ' t x| ≤ Real.exp (|lam| * t) * ∑ y ∈ S,
      (∑' k : ℕ, if siteDistOne x y ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) *
        (|φ 0 y - φ' 0 y| + ∫ s in (0 : ℝ)..t, comparisonSource S lam lam' φ φ' s y) := by
  classical
  let f (s : ℝ) (y : Site) := φ s y - φ' s y
  let q (s : ℝ) (y : Site) := comparisonSource S lam lam' φ φ' s y
  let c (s : ℝ) (y : Site) := -8 - lam - g * (φ s y ^ 2 + φ s y * φ' s y + φ' s y ^ 2)
  have hc s y : c s y ≤ |lam| - 8 := by
    have hcubic : 0 ≤ φ s y ^ 2 + φ s y * φ' s y + φ' s y ^ 2 := by
      nlinarith only [sq_nonneg (φ s y + φ' s y), sq_nonneg (φ s y), sq_nonneg (φ' s y)]
    linarith only [mul_nonneg hg hcubic, neg_le_abs lam, show c s y = _ from rfl]
  let e (s : ℝ) (y : S) := (lam' - lam) * φ' s y +
    ∑ d, (if (y : Site) + step d ∈ S then 0 else f s (y + step d))
  let A (y z : S) := adjacency Subtype.val step y z
  have hf s (hs : 0 ≤ s) (y : S) : HasDerivWithinAt (fun r => f r y)
      ((∑ z, A y z * f s z) + c s y * f s y + e s y) (Ici 0) s := by
    have h₁ := primitive_deriv (drift_continuous φ hφ lam g y) s
    have h₂ := primitive_deriv (drift_continuous φ' hφ' lam' g y) s
    have hd := ((h₁.sub h₂).const_add (f 0 y)).hasDerivWithinAt.congr_of_mem
      (s := Ici 0) (fun r hr => by
        change φ r y - φ' r y = (φ 0 y - φ' 0 y) +
          ((∫ z in (0 : ℝ)..r, langevinDrift lam g (φ z) y) -
            ∫ z in (0 : ℝ)..r, langevinDrift lam' g (φ' z) y)
        linarith only [hnoise y y.property r hr]) hs
    refine hd.congr_deriv ?_
    have hsum : ∑ d, f s (y + step d) =
        (∑ z, A y z * f s z) + ∑ d, (if (y : Site) + step d ∈ S then 0 else f s (y + step d)) := by
      rw [show (∑ z, A y z * f s z) = ∑ d, extend S (fun z => f s z) (y + step d) from
        lattice_adj_apply S y _]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : (y : Site) + step d ∈ S <;> simp [extend, h]
    simp only [langevinDrift, lattice_lap_step]
    have hsum' : (∑ d, φ s (y + step d)) - (∑ d, φ' s (y + step d)) =
        ∑ d, f s (y + step d) := by simp only [f, Finset.sum_sub_distrib]
    rw [← hsum'] at hsum
    dsimp only [c, e, f] at ⊢ hsum
    linear_combination hsum
  have he (σ : ℝ) (hσ : |σ| ≤ 1) (s : ℝ) (y : S) : σ * e s y ≤ q s y := by
    rw [show q s y = _ from source_step S lam lam' φ φ' s y]
    dsimp [e]
    rw [mul_add, Finset.mul_sum]
    apply add_le_add
    · have h := signed_le_abs (a := (lam' - lam) * φ' s y) hσ
      simpa only [abs_mul, abs_sub_comm lam' lam] using h
    · apply Finset.sum_le_sum
      intro d _
      split
      · simp
      · exact (signed_le_abs hσ).trans (abs_sub _ _)
  have hq y : Continuous (fun s => q s y) := source_continuous S lam lam' φ φ' hφ hφ' y
  have hqn s y : 0 ≤ q s y := by
    rw [show q s y = _ from source_step S lam lam' φ φ' s y]
    apply add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    apply Finset.sum_nonneg
    intro d _
    split
    · exact le_rfl
    · exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  let b (s : ℝ) (y : Site) := |f 0 y| + ∫ r in (0 : ℝ)..s, q r y
  have hb s (hs : 0 ≤ s) y : 0 ≤ b s y :=
    add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hs (fun r _ => hqn r y))
  let v (s : ℝ) (y : Site) := Real.exp (|lam| * s) * ∑ z ∈ S, rawKernel s (y - z) * b s z
  have hv s (hs : 0 ≤ s) y : 0 ≤ v s y :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun z _ =>
      mul_nonneg (rawKernel_nonneg hs _) (hb s hs z))
  let Q (s : ℝ) (y : Site) := Real.exp (|lam| * s) * ∑ z ∈ S, rawKernel s (y - z) * q s z
  have hvd s y : HasDerivAt (fun r => v r y)
      ((∑ d, v s (y + step d)) + |lam| * v s y + Q s y) s := by
    have hb' z : HasDerivAt (fun r => b r z) (q s z) s :=
      (primitive_deriv (hq z) s).const_add |f 0 z|
    have h := HasDerivAt.fun_sum (u := S) fun z _ => (rawKernel_deriv s (y - z)).mul (hb' z)
    refine ((((hasDerivAt_id s).const_mul |lam|).exp).mul h).congr_deriv ?_
    simp only [v, Q, mul_one, id_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add]
    have hsums : ∑ z ∈ S, (∑ d, rawKernel s (y - z + step d)) * b s z =
        ∑ d, ∑ z ∈ S, rawKernel s (y + step d - z) * b s z := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun z _ => by
        rw [show y - z + step d = y + step d - z by abel]
    rw [hsums]
    simp only [Pi.mul_apply]
    ring
  have hQ s (hs : 0 ≤ s) (y : S) : q s y ≤ Q s y := by
    have hl := Finset.single_le_sum (f := fun z => rawKernel s ((y : Site) - z) * q s z)
      (fun z _ => mul_nonneg (rawKernel_nonneg hs _) (hqn s z)) y.property
    have h0 : rawKernel s ((y : Site) - y) ≥ 1 := by
      rw [sub_self]
      have h := (summable_count_term s (0 : Site)).tsum_eq_zero_add
      have hn : 0 ≤ ∑' k : ℕ, term (walkCount (k + 1) 0 : ℝ) s (k + 1) :=
        tsum_nonneg fun _ => mul_nonneg (div_nonneg (pow_nonneg hs _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      change 1 ≤ generating (fun k => (walkCount k 0 : ℝ)) s
      rw [generating, h]
      simpa [term, walkCount] using hn
    have hexp : 1 ≤ Real.exp (|lam| * s) := Real.one_le_exp (mul_nonneg (abs_nonneg _) hs)
    exact (le_mul_of_one_le_left (hqn s y) h0).trans
      (hl.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun z _ =>
        mul_nonneg (rawKernel_nonneg hs _) (hqn s z)) hexp))
  have hv0 (y : S) : v 0 y = |f 0 y| := by
    simp [v, b, rawKernel_zero, sub_eq_zero, eq_comm, y.property]
  have hsign (σ : ℝ) (hσ : |σ| ≤ 1) : σ * f t x ≤ v t x := by
    apply sub_nonneg.mp
    refine nonneg_of_system A (adjacency_nonneg _ _) (fun s y => c s y)
      (fun s y => v s y - σ * f s y)
      (fun s y => ((∑ d, v s (y + step d)) + |lam| * v s y + Q s y) -
        σ * ((∑ z, A y z * f s z) + c s y * f s y + e s y))
      (|lam| + 1)
      (fun s y _ => by have := lattice_adj_sum_le S y; change ∑ z, A y z ≤ 8 at this
                       linarith only [this, hc s y])
      (fun y => sub_nonneg.mpr (hv0 y ▸ signed_le_abs hσ))
      (fun s y hs => (hvd s y).hasDerivWithinAt.sub ((hf s hs y).const_mul σ))
      (fun s y hs => ?_) ht (⟨x, hx⟩ : S)
    have hsum : ∑ z, A y z * v s z ≤ ∑ d, v s (y + step d) := by
      rw [show (∑ z, A y z * v s z) = ∑ d, extend S (fun z => v s z) (y + step d) from
        lattice_adj_apply S y _]
      apply Finset.sum_le_sum
      intro d _
      unfold extend
      split
      · exact le_rfl
      · exact hv s hs _
    have hcv : c s y * v s y ≤ |lam| * v s y :=
      mul_le_mul_of_nonneg_right ((hc s y).trans (by linarith only [])) (hv s hs y)
    simp only [mul_sub, Finset.sum_sub_distrib]
    have heq : ∑ z, A y z * (σ * f s z) = σ * ∑ z, A y z * f s z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [heq]
    linarith only [hsum, hcv, he σ hσ s y, hQ s hs y]
  have habs : |f t x| ≤ v t x := by
    rw [abs_le]
    constructor
    · have := hsign (-1) (by norm_num)
      linarith only [this]
    · simpa using hsign 1 (by norm_num)
  refine habs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
    (Real.exp_pos _).le)
  have hy := rawKernel_le_tail ht (x - y)
  have hdist : siteDistOne (x - y) 0 = siteDistOne x y := by
    simpa only [sub_add_cancel, zero_add] using (dist_translation (x - y) 0 y).symm
  rw [hdist] at hy
  exact mul_le_mul_of_nonneg_right hy (hb t ht y)

end Phi44.Proofs.Walk
