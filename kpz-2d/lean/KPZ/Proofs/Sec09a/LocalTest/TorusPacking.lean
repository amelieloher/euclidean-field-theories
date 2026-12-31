module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.Weight
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import KPZ.Proofs.Common.Lattice

/-!
# Separated positions on the plane or torus

The unit separation estimate in Step 4 of the proof of Lemma 9.10. Lift the positions
in each distance ball to the plane. Their unit separation persists there, so disjoint
half-unit disks give the bound independently of the period.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- Triangle inequality for the norm modulo the period. -/
public theorem local_torusNorm_add_le (l : ℝ≥0∞) (x y : Plane) :
    torusNorm l (x + y) ≤ torusNorm l x + torusNorm l y := by
  have hn : (lattice l).Nonempty := ⟨0, zero_mem_lattice l⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a, ha, hxa⟩ := (Metric.infDist_lt_iff hn).1
    (show torusNorm l x < torusNorm l x + ε / 2 by linarith)
  obtain ⟨b, hb, hyb⟩ := (Metric.infDist_lt_iff hn).1
    (show torusNorm l y < torusNorm l y + ε / 2 by linarith)
  rw [dist_eq_norm] at hxa hyb
  have h := Metric.infDist_le_dist_of_mem (x := x + y) (KPZ.add_mem_lattice ha hb)
  rw [dist_eq_norm, show x + y - (a + b) = (x - a) + (y - b) by abel] at h
  exact h.trans ((norm_add_le _ _).trans (by linarith))

/-- The number of unit-separated positions at torus distance at most `R` from (o)
is bounded by (4(R+1)^2). The estimate also holds for the plane. -/
public theorem local_torus_ball_card {ι : Type*} (l : ℝ≥0∞) (S : Finset ι) (x : ι → Plane)
    (o : Plane) {R : ℝ} (hR : 0 ≤ R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ torusNorm l (x i - x j))
    (hnear : ∀ i ∈ S, torusNorm l (x i - o) ≤ R) :
    (S.card : ℝ) ≤ 4 * (R + 1) ^ 2 := by
  classical
  have hn : (lattice l).Nonempty := ⟨0, zero_mem_lattice l⟩
  have hex (i : ι) (hi : i ∈ S) : ∃ β ∈ lattice l, ‖x i - o - β‖ < R + 1 / 2 := by
    obtain ⟨β, hβ, hb⟩ := (Metric.infDist_lt_iff hn).1
      ((hnear i hi).trans_lt (by linarith : R < R + 1 / 2))
    exact ⟨β, hβ, by simpa only [dist_eq_norm] using hb⟩
  let β (i : ι) := if hi : i ∈ S then (hex i hi).choose else 0
  let y (i : ι) := x i - o - β i
  have hβ (i : ι) (hi : i ∈ S) : β i ∈ lattice l ∧ ‖y i‖ < R + 1 / 2 := by
    simp only [β, y, dite_eq_left hi]
    exact (hex i hi).choose_spec
  have hysep (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : 1 ≤ dist (y i) (y j) := by
    have hc := Metric.infDist_le_dist_of_mem (x := x i - x j)
      (KPZ.sub_mem_lattice (hβ i hi).1 (hβ j hj).1)
    rw [dist_eq_norm] at hc ⊢
    have he : x i - x j - (β i - β j) = y i - y j := by dsimp [y]; abel
    rw [he] at hc
    exact (hsep i hi j hj hij).trans hc
  let B i := Metric.ball (y i) (1 / 2)
  have hdis : PairwiseDisjoint (S : Set ι) B := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun z hz₁ hz₂ => ?_
    have h₁ : dist z (y i) < 1 / 2 := hz₁
    have h₂ : dist z (y j) < 1 / 2 := hz₂
    have htriangle := dist_triangle (y i) z (y j)
    rw [dist_comm (y i) z] at htriangle
    linarith [hysep i j hi hj hij]
  have hsub : (⋃ i ∈ S, B i) ⊆ Metric.ball (0 : Plane) (R + 1) := by
    intro z hz
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 hz
    have h₁ : dist z (y i) < 1 / 2 := hz
    have h₂ := (hβ i hi).2
    have htriangle := dist_triangle z (y i) (0 : Plane)
    simp only [dist_zero_right] at htriangle
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hm := measure_mono (μ := (volume : Measure Plane)) hsub
  rw [measure_biUnion_finset hdis (fun _ _ => Metric.isOpen_ball.measurableSet)] at hm
  simp only [B, EuclideanSpace.volume_ball_fin_two, Finset.sum_const, nsmul_eq_mul] at hm
  have hπ := Real.pi_pos
  have hleft : (S.card : ℝ≥0∞) * (ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * ENNReal.ofReal Real.pi) =
      ENNReal.ofReal ((S.card : ℝ) * ((1 / 2 : ℝ) ^ 2 * Real.pi)) := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hright : ENNReal.ofReal (R + 1) ^ 2 * ENNReal.ofReal Real.pi =
      ENNReal.ofReal ((R + 1) ^ 2 * Real.pi) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [hleft, hright] at hm
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hm
  apply le_of_mul_le_mul_right _ hπ
  nlinarith

/-- The covariance bound in Step 4 of the proof of Lemma 9.10 has a uniformly summable row under
unit separation. -/
public theorem local_torus_gaussian_sum (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ι : Type} (l : ℝ≥0∞) (S : Finset ι) (x : ι → Plane) (o : Plane),
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ torusNorm l (x i - x j)) →
      (∑ i ∈ S, Real.exp (-c * torusNorm l (x i - o) ^ 2)) ≤ B := by
  let g := fun k : ℕ => 4 * ((k : ℝ) + 2) ^ 2 * Real.exp (-c * k)
  have hg : Summable g := by
    have H := ((Real.summable_pow_mul_exp_neg_nat_mul 2 hc).mul_left (4 : ℝ)).add
      (((Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left (16 : ℝ)).add
        ((Real.summable_pow_mul_exp_neg_nat_mul 0 hc).mul_left (16 : ℝ)))
    apply H.congr
    intro k
    dsimp [g]
    ring
  have hg₀ (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hpos : 0 ≤ ∑' k, g k := tsum_nonneg hg₀
  refine ⟨(∑' k, g k) + 1, by linarith, ?_⟩
  classical
  intro ι l S x o hsep
  let r := fun i => torusNorm l (x i - o)
  let m := fun i => ⌊r i⌋₊
  let Sₖ := fun k => S.filter (fun i => m i = k)
  let F := fun i => Real.exp (-c * r i ^ 2)
  have h₀ (i : ι) : 0 ≤ r i := Metric.infDist_nonneg
  have hnear (k : ℕ) (i : ι) (hi : i ∈ Sₖ k) : r i ≤ (k : ℝ) + 1 := by
    have he := (Finset.mem_filter.mp hi).2
    exact (by simpa only [m, he] using (Nat.lt_floor_add_one (r i)).le)
  have hupper (k : ℕ) (i : ι) (hi : i ∈ Sₖ k) : F i ≤ Real.exp (-c * k) := by
    have he : m i = k := (Finset.mem_filter.mp hi).2
    have hk : (k : ℝ) ≤ r i := by
      simpa only [← he] using Nat.floor_le (h₀ i)
    have hpow : (k : ℝ) ≤ r i ^ 2 := by
      cases k with
      | zero =>
        simpa only [Nat.cast_zero] using sq_nonneg (r i)
      | succ k =>
        have h₁ : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hmul := mul_nonneg (h₀ i) (sub_nonneg.mpr (h₁.trans hk))
        exact hk.trans (by nlinarith)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hc.le))
  have hshell (k : ℕ) : (∑ i ∈ Sₖ k, F i) ≤ g k := by
    have hcard := local_torus_ball_card l (Sₖ k) x o (by positivity : 0 ≤ (k : ℝ) + 1)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (hnear k)
    calc
      _ ≤ ∑ _ ∈ Sₖ k, Real.exp (-c * k) := Finset.sum_le_sum (hupper k)
      _ = ((Sₖ k).card : ℝ) * Real.exp (-c * k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ g k := by
        unfold g
        rw [show (k : ℝ) + 2 = ((k : ℝ) + 1) + 1 by ring]
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  change (∑ i ∈ S, F i) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem m hi) F]
  exact ((Finset.sum_le_sum fun k _ => hshell k).trans (hg.sum_le_tsum _ (fun k _ => hg₀ k))).trans
    (le_add_of_nonneg_right zero_le_one)

end KPZ.LocalTest
