module

public import SigmaModel.Proofs.Euclid.Noise.Mesh
public import SigmaModel.Proofs.Euclid.Noise.DyadicBound
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Continuous extension of consistent dyadic grids
P2:L2570 and L2635. Summable single-increment bounds give continuous limits.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SigmaModel.EuclidNoiseProof

noncomputable section

abbrev Grid := ℕ → ℕ → ℝ

def gridIncrement (n k : ℕ) (z : Grid) : ℝ := z n (k+1) - z n k

def gridBound (z : Grid) (M n : ℕ) : ℝ := dyadicBound gridIncrement M n z

def meshEval (z : Grid) (n : ℕ) (t : ℝ≥0) : ℝ := z n (meshIndex n t)

structure GridOK (z : Grid) : Prop where
  zero : ∀ n, z n 0 = 0
  consistent : ∀ n k, z (n+1) (2*k) = z n k
  sum_bound : ∀ M, Summable (gridBound z M)

theorem gridIncrement_measurable (n k : ℕ) : Measurable (gridIncrement n k) := by
  unfold gridIncrement
  fun_prop

theorem meshEval_measurable (n : ℕ) : Measurable (fun p : Grid × ℝ≥0 => meshEval p.1 n p.2) := by
  have h : Measurable (fun p : Grid × ℝ≥0 => meshIndex n p.2) :=
    (meshIndex_measurable n).comp measurable_snd
  have hm (k : ℕ) : Measurable (fun p : Grid × ℝ≥0 => p.1 n k) := by fun_prop
  intro A hA
  rw [show (fun p : Grid × ℝ≥0 => meshEval p.1 n p.2) ⁻¹' A =
    ⋃ k : ℕ, {p | meshIndex n p.2 = k} ∩ {p | p.1 n k ∈ A} by
    ext p; simp [meshEval]]
  exact MeasurableSet.iUnion fun k => (measurableSet_eq_fun h measurable_const).inter (hm k hA)

theorem gridBound_nonneg (z : Grid) (M n : ℕ) : 0 ≤ gridBound z M n :=
  dyadicBound_nonneg _ _ _ _

private theorem meshEval_succ_dist {z : Grid} (h : GridOK z) (M n : ℕ) (t : ℝ≥0)
    (ht : (t : ℝ) ≤ M) :
    dist (meshEval z n t) (meshEval z (n+1) t) ≤ gridBound z M (n+1) := by
  rcases meshIndex_succ n t with he | he
  · simp only [meshEval, he, h.consistent, dist_self]
    exact gridBound_nonneg _ _ _
  · have hk : 2 * meshIndex n t < M * 2^(n+1) := by
      have hh := meshIndex_bound (n+1) M t ht
      omega
    rw [meshEval, meshEval, he, ← h.consistent n (meshIndex n t), dist_comm, Real.dist_eq]
    exact le_dyadicBound gridIncrement M (n+1) (2*meshIndex n t) z hk

private theorem meshEval_adjacent_dist {z : Grid} (M n : ℕ) (s t : ℝ≥0)
    (hs : (s : ℝ) ≤ M) (ht : (t : ℝ) ≤ M)
    (hd : |(s : ℝ) - (t : ℝ)| < (1/2 : ℝ)^n) :
    dist (meshEval z n s) (meshEval z n t) ≤ gridBound z M n := by
  have ⟨h₁,h₂⟩ := meshIndex_adjacent n s t hd
  rcases eq_or_ne (meshIndex n s) (meshIndex n t) with he | he
  · simp [meshEval, he, gridBound_nonneg]
  · rcases (show meshIndex n s = meshIndex n t + 1 ∨
        meshIndex n t = meshIndex n s + 1 by omega) with he' | he'
    · rw [meshEval, meshEval, he', Real.dist_eq]
      apply le_dyadicBound gridIncrement M n (meshIndex n t) z
      have hh := meshIndex_bound n M s hs
      omega
    · rw [dist_comm, meshEval, meshEval, he', Real.dist_eq]
      apply le_dyadicBound gridIncrement M n (meshIndex n s) z
      have hh := meshIndex_bound n M t ht
      omega

def gridLimit (z : Grid) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n => meshEval z n t)

theorem meshEval_tendsto {z : Grid} (h : GridOK z) (t : ℝ≥0) :
    Tendsto (fun n => meshEval z n t) atTop (𝓝 (gridLimit z t)) := by
  let M := ⌈(t : ℝ)⌉₊
  have ht : (t : ℝ) ≤ M := Nat.le_ceil _
  apply CauchySeq.tendsto_limUnder
  exact cauchySeq_of_dist_le_of_summable (fun n => gridBound z M (n+1))
    (fun n => meshEval_succ_dist h M n t ht) ((summable_nat_add_iff 1).2 (h.sum_bound _))

private theorem meshEval_dist_limit {z : Grid} (h : GridOK z) (M n : ℕ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ M) :
    dist (meshEval z n t) (gridLimit z t) ≤ ∑' j, gridBound z M (j+n+1) := by
  have ht' : Tendsto (fun m => meshEval z (n+m) t) atTop (𝓝 (gridLimit z t)) :=
    by
    simpa [Function.comp_def, Nat.add_comm] using
      (meshEval_tendsto h t).comp (tendsto_add_atTop_nat n)
  have hb (m : ℕ) : dist (meshEval z n t) (meshEval z (n+m) t) ≤
      ∑ j ∈ range m, gridBound z M (j+n+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      apply (dist_triangle _ (meshEval z (n+m) t) _).trans
      have hstep := meshEval_succ_dist h M (n+m) t ht
      exact add_le_add ih (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep)
  have hs : Summable (fun j => gridBound z M (j+n+1)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (n+1)).2 (h.sum_bound M)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist ht') hs.tendsto_sum_tsum_nat
  exact Eventually.of_forall hb

theorem continuous_gridLimit {z : Grid} (h : GridOK z) : Continuous (gridLimit z) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M := ⌈(t : ℝ)⌉₊ + 1
  have ht : (t : ℝ) ≤ M := by dsimp [M]; push_cast; linarith [Nat.le_ceil (t : ℝ)]
  have htail : Tendsto (fun n => ∑' j, gridBound z M (j+n+1)) atTop (𝓝 0) := by
    simpa only [Nat.add_assoc, Function.comp_def] using
      (tendsto_sum_nat_add (f := gridBound z M)).comp (tendsto_add_atTop_nat 1)
  have hterm : Tendsto (gridBound z M) atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using (h.sum_bound M).tendsto_cofinite_zero
  have hsum : Tendsto (fun n => (∑' j, gridBound z M (j+n+1)) * 2 + gridBound z M n)
      atTop (𝓝 0) := by
    simpa using (htail.mul_const 2).add hterm
  obtain ⟨n, hn⟩ := (eventually_atTop.1 (hsum.eventually_lt_const hε))
  refine ⟨min 1 ((1/2 : ℝ)^n), lt_min (by norm_num) (by positivity), ?_⟩
  intro s hs
  have hs' : |(s : ℝ) - (t : ℝ)| < 1 := lt_of_lt_of_le hs (min_le_left ..)
  have hsM : (s : ℝ) ≤ M := by
    rw [abs_lt] at hs'
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil (t : ℝ)]
  have hd := meshEval_adjacent_dist (z := z) M n s t hsM ht (hs.trans_le (min_le_right ..))
  have hsd := meshEval_dist_limit h M n s hsM
  have htd := meshEval_dist_limit h M n t ht
  have htri := dist_triangle4 (gridLimit z s) (meshEval z n s)
    (meshEval z n t) (gridLimit z t)
  rw [dist_comm (gridLimit z s) (meshEval z n s)] at htri
  linarith [hn n le_rfl]

theorem gridLimit_zero {z : Grid} (h : GridOK z) : gridLimit z 0 = 0 := by
  have ht := meshEval_tendsto h 0
  have he : (fun n => meshEval z n 0) = fun _ => 0 := by
    funext n
    have hzero : meshIndex n 0 = 0 := by
        have := meshIndex_le n 0
        simp at this
        exact this
    simp [meshEval, hzero, h.zero]
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem gridLimit_bound {z : Grid} (h : GridOK z) (M : ℕ) (t : ℝ≥0)
    (ht : (t : ℝ) ≤ M) :
    ‖gridLimit z t‖ ≤ (M+1 : ℝ) * ∑' n, gridBound z M n := by
  have hbase (k : ℕ) (hk : k ≤ M) : ‖z 0 k‖ ≤ k * gridBound z M 0 := by
    induction k with
    | zero => simp [h.zero]
    | succ k ih =>
      have h₁ : ‖z 0 (k+1)‖ ≤ ‖z 0 k‖ + ‖gridIncrement 0 k z‖ := by
        rw [gridIncrement]
        calc
          ‖z 0 (k+1)‖ = ‖z 0 k + (z 0 (k+1) - z 0 k)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have hh : ‖gridIncrement 0 k z‖ ≤ gridBound z M 0 :=
        le_dyadicBound gridIncrement M 0 k z (by simp; omega)
      have := ih (by omega)
      push_cast
      linarith
  have hm : meshIndex 0 t ≤ M := by simpa using meshIndex_bound 0 M t ht
  have hb : ‖meshEval z 0 t‖ ≤ (M : ℝ) * gridBound z M 0 :=
    (hbase _ hm).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
      (gridBound_nonneg _ _ _))
  have hd := meshEval_dist_limit h M 0 t ht
  have hs := (h.sum_bound M).sum_add_tsum_nat_add 1
  simp only [sum_range_one, Nat.add_zero] at hs hd
  have hnon : 0 ≤ ∑' j, gridBound z M (j+1) := tsum_nonneg fun _ => gridBound_nonneg _ _ _
  have htri : ‖gridLimit z t‖ ≤ ‖meshEval z 0 t‖ + dist (meshEval z 0 t) (gridLimit z t) := by
    rw [dist_comm, dist_eq_norm]
    calc
      ‖gridLimit z t‖ = ‖meshEval z 0 t + (gridLimit z t - meshEval z 0 t)‖ := by
        congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have hM : 0 ≤ (M : ℝ) := by positivity
  nlinarith [mul_nonneg hM hnon, gridBound_nonneg z M 0]

end
end SigmaModel.EuclidNoiseProof
