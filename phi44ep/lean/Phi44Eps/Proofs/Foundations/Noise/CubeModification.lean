module

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Continuous versions from dyadic moment bounds. -/

section

/-! Dyadic grids and bounded coordinate offsets on the closed unit cube. -/

namespace Phi44Eps.Proofs.Noise.Kolmogorov

abbrev Cube (k : ℕ) := Set.Icc (0 : Fin k → ℝ) 1

abbrev Grid (k n : ℕ) := Fin k → Fin (2 ^ n + 1)

noncomputable def mesh (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

theorem mesh_succ (n : ℕ) : mesh (n + 1) = mesh n / 2 := by
  unfold mesh
  rw [pow_succ, div_eq_mul_inv]

noncomputable def gridPoint {k n : ℕ} (a : Grid k n) : Fin k → ℝ :=
  fun i => (a i).val * mesh n

theorem gridPoint_mem {k n : ℕ} (a : Grid k n) : gridPoint a ∈ Cube k := by
  constructor
  · intro i
    change 0 ≤ (a i).val * mesh n
    exact mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le
  · intro i
    change (a i).val * mesh n ≤ 1
    have ha : (a i).val ≤ 2 ^ n := Nat.le_of_lt_succ (a i).isLt
    calc
      (a i).val * mesh n ≤ ((2 : ℕ) ^ n : ℕ) * mesh n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (mesh_pos n).le
      _ = 1 := by
        simp [mesh]

noncomputable def roundGrid {k : ℕ} (n : ℕ) (t : Fin k → ℝ) (ht : t ∈ Cube k) : Grid k n :=
  fun i => ⟨⌊t i * (2 : ℝ) ^ n⌋₊, by
    apply Nat.lt_succ_of_le
    have hi : t i ≤ 1 := ht.2 i
    have h : t i * (2 : ℝ) ^ n ≤ ((2 : ℕ) ^ n : ℕ) := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) hi
    exact Nat.floor_le_of_le h⟩

theorem dist_roundGrid_le {k : ℕ} (n : ℕ) (t : Fin k → ℝ) (ht : t ∈ Cube k) :
    dist (gridPoint (roundGrid n t ht)) t ≤ mesh n := by
  apply (dist_pi_le_iff (mesh_pos n).le).2
  intro i
  have hti : 0 ≤ t i := ht.1 i
  have hm : (2 : ℝ) ^ n * mesh n = 1 := by simp [mesh]
  have hl := Nat.floor_le (show 0 ≤ t i * (2 : ℝ) ^ n by positivity)
  have hu := Nat.lt_floor_add_one (t i * (2 : ℝ) ^ n)
  have h1 := mul_le_mul_of_nonneg_right hl (mesh_pos n).le
  have h2 := mul_le_mul_of_nonneg_right hu.le (mesh_pos n).le
  rw [mul_assoc, hm, mul_one] at h1
  rw [mul_assoc, hm, mul_one, add_mul, one_mul] at h2
  change dist ((⌊t i * (2 : ℝ) ^ n⌋₊ : ℝ) * mesh n) (t i) ≤ mesh n
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

def refineGrid {k n : ℕ} (a : Grid k n) : Grid k (n + 1) :=
  fun i => ⟨2 * (a i).val, by
    have hi := (a i).isLt
    rw [pow_succ]
    omega⟩

theorem gridPoint_refineGrid {k n : ℕ} (a : Grid k n) :
    gridPoint (refineGrid a) = gridPoint a := by
  funext i
  simp only [gridPoint, refineGrid, Nat.cast_mul, Nat.cast_ofNat, mesh_succ]
  ring

/-- Pairs of grid points with coordinate offsets of at most three steps. -/
abbrev Nearby (k n : ℕ) :=
  {ab : Grid k n × Grid k n // ∀ i, (ab.1 i).val ≤ (ab.2 i).val + 3 ∧
    (ab.2 i).val ≤ (ab.1 i).val + 3}

theorem nearby_dist {k n : ℕ} (a : Nearby k n) :
    dist (gridPoint a.val.1) (gridPoint a.val.2) ≤ 3 * mesh n := by
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) (mesh_pos n).le : 0 ≤ 3 * mesh n)).2
  intro i
  obtain ⟨hl, hr⟩ := a.property i
  have hl' : ((a.val.1 i).val : ℝ) ≤ (a.val.2 i).val + 3 := by exact_mod_cast hl
  have hr' : ((a.val.2 i).val : ℝ) ≤ (a.val.1 i).val + 3 := by exact_mod_cast hr
  change dist ((a.val.1 i).val * mesh n) ((a.val.2 i).val * mesh n) ≤ _
  rw [Real.dist_eq, abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_right hr' (mesh_pos n).le
    rw [add_mul] at h
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_right hl' (mesh_pos n).le
    rw [add_mul] at h
    linarith only [h]

theorem nearby_of_dist {k n : ℕ} {a b : Grid k n}
    (h : dist (gridPoint a) (gridPoint b) ≤ 3 * mesh n) :
    ∀ i, (a i).val ≤ (b i).val + 3 ∧ (b i).val ≤ (a i).val + 3 := by
  intro i
  have hi := (dist_pi_le_iff (mul_nonneg (by norm_num) (mesh_pos n).le : 0 ≤ 3 * mesh n)).1 h i
  change dist ((a i).val * mesh n) ((b i).val * mesh n) ≤ _ at hi
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (mesh_pos n)] at hi
  have h' := (abs_le.mp (le_of_mul_le_mul_right hi (mesh_pos n)))
  constructor
  · have h1 : ((a i).val : ℝ) ≤ (b i).val + 3 := by linarith only [h'.2]
    exact_mod_cast h1
  · have h2 : ((b i).val : ℝ) ≤ (a i).val + 3 := by linarith only [h'.1]
    exact_mod_cast h2

theorem card_nearby_le (k n : ℕ) [DecidablePred (fun ab : Grid k n × Grid k n =>
    ∀ i, (ab.1 i).val ≤ (ab.2 i).val + 3 ∧ (ab.2 i).val ≤ (ab.1 i).val + 3)] :
    Fintype.card (Nearby k n) ≤ ((2 ^ n + 1) * 7) ^ k := by
  let f : Nearby k n → Grid k n × (Fin k → Fin 7) := fun a =>
    (a.val.1, fun i => ⟨(a.val.2 i).val + 3 - (a.val.1 i).val, by
      have h := (a.property i).2
      omega⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := congrArg Prod.fst hab
    change a.val.1 = b.val.1 at h1
    apply Subtype.ext
    apply Prod.ext h1
    funext i
    apply Fin.ext
    have h2 := congrArg (fun x => (x i).val) (congrArg Prod.snd hab)
    change (a.val.2 i).val + 3 - (a.val.1 i).val =
      (b.val.2 i).val + 3 - (b.val.1 i).val at h2
    have h3 := (a.property i).1
    have h4 := (b.property i).1
    have h5 := congrArg (fun x : Grid k n => (x i).val) h1
    omega
  simpa [Fintype.card_prod, Fintype.card_pi_const, ← mul_pow] using Fintype.card_le_of_injective f hf

end Phi44Eps.Proofs.Noise.Kolmogorov

end

section

/-! Markov estimates and Borel–Cantelli for dyadic increments on a cube. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.Noise.Kolmogorov

variable {k : ℕ} {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Ω] {P : Measure Ω}
  {X : (Fin k → ℝ) → Ω → E} {p q M : ℝ}

/-- The moment bound for pairs in the closed cube. -/
abbrev MomentBound (P : Measure Ω) (X : (Fin k → ℝ) → Ω → E) (p q M : ℝ) :=
  ∀ s ∈ Cube k, ∀ t ∈ Cube k,
    ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((k : ℝ) + q))

/-- The good samples have all sufficiently fine grid increments below the threshold. -/
def Good (X : (Fin k → ℝ) → Ω → E) (r : ℝ) : Set Ω :=
  {ω | ∃ N : ℕ, ∀ n ≥ N, ∀ a : Nearby k n,
    dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω) ≤ mesh n ^ r}

theorem measurableSet_good (hX : ∀ t, Measurable (X t)) (r : ℝ) :
    MeasurableSet (Good X r) := by
  classical
  unfold Good
  simp only [← Set.iUnion_ofPred, ← Set.iInter_ofPred]
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro hn
  apply MeasurableSet.iInter
  intro a
  exact measurableSet_le ((hX _).dist (hX _)) measurable_const

private theorem measure_large_le (hX : ∀ t, Measurable (X t)) (hp : 0 < p)
    {s t : Fin k → ℝ} {d B : ℝ} (hd : 0 < d)
    (hB : ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal B) :
    P {ω | d < dist (X s ω) (X t ω)} ≤ ENNReal.ofReal (B / d ^ p) := by
  have hdp := Real.rpow_pos_of_pos hd p
  have hf : Measurable (fun ω => edist (X s ω) (X t ω) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp ((hX s).edist (hX t))
  rw [ENNReal.ofReal_div_of_pos hdp]
  refine (measure_mono (t := {ω | ENNReal.ofReal (d ^ p) ≤ edist (X s ω) (X t ω) ^ p}) ?_).trans
    ((meas_ge_le_lintegral_div hf.aemeasurable (by simp [hdp]) (by simp)).trans
      (mul_le_mul' hB le_rfl))
  intro ω hω
  change d < dist _ _ at hω
  rw [mem_ofPred_eq, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd.le hω.le hp.le)

theorem mesh_rpow_eq (n : ℕ) (r : ℝ) :
    mesh n ^ r = (((2 : ℝ)⁻¹) ^ r) ^ n := by
  change (((2 : ℝ)⁻¹) ^ n) ^ r = _
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity), mul_comm]

private theorem mesh_le_one (n : ℕ) : mesh n ≤ 1 := by
  change ((2 : ℝ)⁻¹) ^ n ≤ 1
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem cube_large_le (hX : ∀ t, Measurable (X t))
    (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M) (h : MomentBound P X p q M)
    {s t : Fin k → ℝ} (hs : s ∈ Cube k) (ht : t ∈ Cube k)
    (n : ℕ) (hd : dist s t ≤ 3 * mesh n) :
    P {ω | mesh n ^ (q / (2 * p)) < dist (X s ω) (X t ω)} ≤
      ENNReal.ofReal (M * 3 ^ ((k : ℝ) + q) * mesh n ^ ((k : ℝ) + q / 2)) := by
  have he : 0 ≤ (k : ℝ) + q := by positivity
  have hmesh := mesh_pos n
  refine (measure_large_le hX hp (Real.rpow_pos_of_pos hmesh _) (h s hs t ht)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    M * dist s t ^ ((k : ℝ) + q) / (mesh n ^ (q / (2 * p))) ^ p ≤
        M * (3 * mesh n) ^ ((k : ℝ) + q) / (mesh n ^ (q / (2 * p))) ^ p :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd he) hM) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hmesh.le, ← Real.rpow_mul hmesh.le,
        mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hmesh]
      have hexp : (k : ℝ) + q - q / (2 * p) * p = (k : ℝ) + q / 2 := by
        field_simp [hp.ne']
        ring
      rw [hexp, mul_assoc]

private theorem eventually_of_geometric {bad : ℕ → Set Ω} {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hbad : ∀ n, P (bad n) ≤ ENNReal.ofReal (C * mesh n ^ r)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ bad n := by
  apply ae_eventually_notMem
  have hb : ((2 : ℝ)⁻¹) ^ r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  have hsum : Summable (fun n => C * mesh n ^ r) := by
    simp_rw [mesh_rpow_eq]
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hb).mul_left _
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbad)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg hC (Real.rpow_nonneg (mesh_pos n).le _)) hsum]
  exact ENNReal.ofReal_ne_top

theorem ae_good (hX : ∀ t, Measurable (X t)) (hp : 0 < p)
    (hq : 0 < q) (hM : 0 ≤ M) (h : MomentBound P X p q M) :
    ∀ᵐ ω ∂P, ω ∈ Good X (q / (2 * p)) := by
  classical
  let bad (n : ℕ) : Set Ω := ⋃ a : Nearby k n,
    {ω | mesh n ^ (q / (2 * p)) < dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω)}
  have hbad (n : ℕ) : P (bad n) ≤
      ENNReal.ofReal (((14 : ℝ) ^ k * (M * 3 ^ ((k : ℝ) + q))) * mesh n ^ (q / 2)) := by
    let B := M * 3 ^ ((k : ℝ) + q) * mesh n ^ ((k : ℝ) + q / 2)
    have hcard : (Fintype.card (Nearby k n) : ℝ) ≤ (14 / mesh n) ^ k := by
      have hgrid : (2 : ℝ) ^ n = 1 / mesh n := by
        simp [mesh, inv_pow]
      calc
        (Fintype.card (Nearby k n) : ℝ) ≤ ((((2 : ℕ) ^ n + 1) * 7) ^ k : ℕ) := by
          exact_mod_cast card_nearby_le k n
        _ ≤ _ := by
          push_cast
          rw [hgrid]
          have hm := mesh_pos n
          apply pow_le_pow_left₀ (by positivity)
          rw [add_mul, one_mul, div_mul_eq_mul_div]
          apply (le_div_iff₀ hm).2
          rw [add_mul, div_mul_cancel₀ _ hm.ne']
          linarith only [mesh_le_one n]
    calc
      P (bad n) ≤ ∑' a : Nearby k n,
          P {ω | mesh n ^ (q / (2 * p)) < dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω)} :=
        measure_iUnion_le _
      _ ≤ ∑' _ : Nearby k n, ENNReal.ofReal B :=
        ENNReal.tsum_le_tsum fun a =>
          cube_large_le hX hp hq hM h (gridPoint_mem _) (gridPoint_mem _) n (nearby_dist a)
      _ = ENNReal.ofReal ((Fintype.card (Nearby k n) : ℝ) * B) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
      _ ≤ ENNReal.ofReal ((14 / mesh n) ^ k * B) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (by positivity) (Real.rpow_nonneg (mesh_pos n).le _)))
      _ = _ := by
        congr 1
        dsimp only [B]
        rw [Real.rpow_add (mesh_pos n), Real.rpow_natCast, div_pow]
        field_simp [ne_of_gt (pow_pos (mesh_pos n) k)]
  have hae := eventually_of_geometric (show 0 ≤ (14 : ℝ) ^ k * (M * 3 ^ ((k : ℝ) + q)) by positivity)
    (show 0 < q / 2 by positivity) hbad
  filter_upwards [hae] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  exact ⟨N, fun n hn a => le_of_not_gt fun ha => hN n hn (mem_iUnion.2 ⟨a, ha⟩)⟩

theorem ae_round_close (hX : ∀ t, Measurable (X t)) (hp : 0 < p)
    (hq : 0 < q) (hM : 0 ≤ M) (h : MomentBound P X p q M)
    (t : Fin k → ℝ) (ht : t ∈ Cube k) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, dist (X (gridPoint (roundGrid n t ht)) ω) (X t ω) ≤
      mesh n ^ (q / (2 * p)) := by
  let bad (n : ℕ) : Set Ω :=
    {ω | mesh n ^ (q / (2 * p)) < dist (X (gridPoint (roundGrid n t ht)) ω) (X t ω)}
  have hbad (n : ℕ) : P (bad n) ≤ ENNReal.ofReal
      ((M * 3 ^ ((k : ℝ) + q)) * mesh n ^ ((k : ℝ) + q / 2)) :=
    cube_large_le hX hp hq hM h (gridPoint_mem _) ht n
      ((dist_roundGrid_le n t ht).trans (by linarith only [mesh_pos n]))
  filter_upwards [eventually_of_geometric (show 0 ≤ M * 3 ^ ((k : ℝ) + q) by positivity)
    (show 0 < (k : ℝ) + q / 2 by positivity) hbad] with ω hω
  exact hω.mono fun _ hn => le_of_not_gt hn

end Phi44Eps.Proofs.Noise.Kolmogorov

end

section

/-!
# Kolmogorov–Chentsov on the closed cube

Use one measurable full-measure event on which the dyadic increments have a
summable bound. Extend by limits of rounded points on that event and use a
constant path on its complement. The pointwise moment estimate identifies
each fixed-time limit with the original process almost surely.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.Noise

open Kolmogorov

private theorem grid_step {k : ℕ} {E Ω : Type*} [MetricSpace E]
    {X : (Fin k → ℝ) → Ω → E} {r : ℝ} {ω : Ω} {N : ℕ}
    (hN : ∀ n ≥ N, ∀ a : Nearby k n,
      dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω) ≤ mesh n ^ r)
    (t : Fin k → ℝ) (ht : t ∈ Cube k) {n : ℕ} (hn : N ≤ n) :
    dist (X (gridPoint (roundGrid n t ht)) ω)
      (X (gridPoint (roundGrid (n + 1) t ht)) ω) ≤ mesh (n + 1) ^ r := by
  let a := refineGrid (roundGrid n t ht)
  let b := roundGrid (n + 1) t ht
  have hd : dist (gridPoint a) (gridPoint b) ≤ 3 * mesh (n + 1) := by
    change dist (gridPoint (refineGrid (roundGrid n t ht)))
      (gridPoint (roundGrid (n + 1) t ht)) ≤ _
    rw [gridPoint_refineGrid]
    have h₁ := dist_roundGrid_le n t ht
    have h₂ := dist_roundGrid_le (n + 1) t ht
    have h₃ := dist_triangle (gridPoint (roundGrid n t ht)) t (gridPoint b)
    rw [dist_comm t] at h₃
    rw [mesh_succ] at h₂ ⊢
    linarith only [h₁, h₂, h₃]
  have h := hN (n + 1) (by omega) ⟨(a, b), nearby_of_dist hd⟩
  change dist (X (gridPoint (refineGrid (roundGrid n t ht))) ω)
    (X (gridPoint b) ω) ≤ _ at h
  rwa [gridPoint_refineGrid] at h

private theorem path_limit {k : ℕ} {E Ω : Type*} [MetricSpace E] [CompleteSpace E]
    {X : (Fin k → ℝ) → Ω → E} {r : ℝ} (hr : 0 < r) {ω : Ω} (hω : ω ∈ Good X r) :
    ∃ f : Cube k → E, Continuous f ∧ ∀ t : Cube k,
      Tendsto (fun n => X (gridPoint (roundGrid n t.val t.property)) ω) atTop (𝓝 (f t)) := by
  classical
  obtain ⟨N, hN⟩ := hω
  let c : ℝ := ((2 : ℝ)⁻¹) ^ r
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hc₁ : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  have hsum : Summable (fun n : ℕ => c ^ n) := summable_geometric_of_lt_one hc hc₁
  let u (t : Cube k) (n : ℕ) := X (gridPoint (roundGrid n t.val t.property)) ω
  have hstep (t : Cube k) (n : ℕ) (hn : N ≤ n) :
      dist (u t n) (u t (n + 1)) ≤ c ^ (n + 1) := by
    rw [← mesh_rpow_eq]
    exact grid_step hN t.val t.property hn
  have hex (t : Cube k) : ∃ a : E, Tendsto (u t) atTop (𝓝 a) := by
    have hs : CauchySeq (fun n => u t (n + N)) :=
      cauchySeq_of_dist_le_of_summable (fun n => c ^ (n + N + 1))
        (fun n => by
          simpa only [Nat.succ_eq_add_one, Nat.add_right_comm n 1 N] using
            hstep t (n + N) (by omega))
        (hsum.comp_injective (fun m n h => by omega))
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hs
    exact ⟨a, (tendsto_add_atTop_iff_nat N).1 ha⟩
  choose f hf using hex
  refine ⟨f, ?_, hf⟩
  have htail (t : Cube k) (n : ℕ) (hn : N ≤ n) :
      dist (u t n) (f t) ≤ c ^ n * (c / (1 - c)) := by
    have hbound := dist_le_tsum_of_dist_le_of_tendsto₀
      (f := fun m => u t (m + n)) (fun m => c ^ (m + n + 1))
      (fun m => by
        simpa only [Nat.succ_eq_add_one, Nat.add_right_comm m 1 n] using
          hstep t (m + n) (by omega))
      (hsum.comp_injective (fun m l h => by omega))
      ((tendsto_add_atTop_iff_nat n).2 (hf t))
    simp only [zero_add] at hbound
    simp_rw [pow_succ, pow_add] at hbound
    calc
      _ ≤ ∑' m : ℕ, c ^ m * c ^ n * c := hbound
      _ = _ := by
        simp only [tsum_mul_right, tsum_geometric_of_lt_one hc hc₁, div_eq_mul_inv]
        ring
  apply Metric.continuous_iff.2
  intro t ε hε
  have hlim : Tendsto (fun n : ℕ => (2 * (c / (1 - c)) + 1) * c ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc₁)
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and (hlim.eventually (gt_mem_nhds hε)))
  obtain ⟨hnN, hsmall⟩ := hn n le_rfl
  refine ⟨mesh n, mesh_pos n, fun s hs => ?_⟩
  have hab : dist (gridPoint (roundGrid n s.val s.property))
      (gridPoint (roundGrid n t.val t.property)) ≤ 3 * mesh n := by
    have h₁ := dist_roundGrid_le n s.val s.property
    have h₂ := dist_roundGrid_le n t.val t.property
    have h₃ := dist_triangle (gridPoint (roundGrid n s.val s.property)) s.val
      (gridPoint (roundGrid n t.val t.property))
    have h₄ := dist_triangle s.val t.val (gridPoint (roundGrid n t.val t.property))
    rw [dist_comm t.val] at h₄
    change dist s.val t.val < mesh n at hs
    linarith only [h₁, h₂, h₃, h₄, hs]
  have hmid : dist (u s n) (u t n) ≤ c ^ n := by
    rw [← mesh_rpow_eq]
    exact hN n hnN ⟨(_, _), nearby_of_dist hab⟩
  have h₁ := htail s n hnN
  have h₂ := htail t n hnN
  have h₃ := dist_triangle (f s) (u s n) (f t)
  have h₄ := dist_triangle (u s n) (u t n) (f t)
  rw [dist_comm (f s) (u s n)] at h₃
  have hsε : 2 * (c ^ n * (c / (1 - c))) + c ^ n < ε := by
    simpa only [add_mul, one_mul, mul_assoc, mul_comm (c / (1 - c)) (c ^ n)] using hsmall
  linarith only [h₁, h₂, h₃, h₄, hmid, hsε]

/-- Every process satisfying the prescribed cube moment estimate has a
measurable modification whose paths are continuous on the cube. -/
public theorem exists_cubeContinuousModification {k : ℕ} {E Ω : Type}
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin k → ℝ) → Ω → E}
    (hX : ∀ t, Measurable (X t)) {p q M : ℝ} (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc (0 : Fin k → ℝ) 1, ∀ t ∈ Set.Icc (0 : Fin k → ℝ) 1,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((k : ℝ) + q))) :
    ∃ Y : (Fin k → ℝ) → Ω → E, (∀ t, Measurable (Y t)) ∧
      (∀ t ∈ Set.Icc (0 : Fin k → ℝ) 1, Y t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Y t ω) (Set.Icc (0 : Fin k → ℝ) 1) := by
  classical
  let r := q / (2 * p)
  have hr : 0 < r := div_pos hq (mul_pos (by norm_num) hp)
  let G := Good X r
  have hG : MeasurableSet G := measurableSet_good hX r
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_good hX hp hq hM h
  let f (ω : Ω) (hω : ω ∈ G) : Cube k → E := (path_limit hr hω).choose
  have hf (ω : Ω) (hω : ω ∈ G) := (path_limit hr hω).choose_spec
  let Y (t : Fin k → ℝ) (ω : Ω) :=
    if ht : t ∈ Cube k then
      if hω : ω ∈ G then f ω hω ⟨t, ht⟩ else X 0 ω
    else X 0 ω
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Cube k
    · let u (n : ℕ) := G.piecewise (X (gridPoint (roundGrid n t ht))) (X 0)
      apply measurable_of_tendsto_metrizable (f := u)
      · intro n
        exact (hX _).piecewise hG (hX 0)
      · apply tendsto_pi_nhds.2
        intro ω
        by_cases hω : ω ∈ G
        · simpa only [u, Y, dite_eq_left ht, dite_eq_left hω, piecewise_eq_of_mem G _ _ hω] using
            (hf ω hω).2 ⟨t, ht⟩
        · simpa only [u, Y, dite_eq_left ht, dite_eq_right hω, piecewise_eq_of_notMem G _ _ hω] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => X 0 ω) atTop (𝓝 (X 0 ω)))
    · simpa only [Y, dite_eq_right ht] using hX 0
  · intro t ht
    filter_upwards [hGae, ae_round_close hX hp hq hM h t ht] with ω hω hclose
    have hlim : Tendsto (fun n => mesh n ^ r) atTop (𝓝 0) := by
      simp_rw [mesh_rpow_eq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hr)
    have hdist : Tendsto (fun n => X (gridPoint (roundGrid n t ht)) ω) atTop (𝓝 (X t ω)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => dist_nonneg) hclose
    simpa only [Y, dite_eq_left ht, dite_eq_left hω] using tendsto_nhds_unique ((hf ω hω).2 ⟨t, ht⟩) hdist
  · intro ω
    rw [continuousOn_iff_continuous_domRestrict]
    by_cases hω : ω ∈ G
    · have heq : (Cube k).domRestrict (fun t => Y t ω) = f ω hω := by
        funext t
        simp only [domRestrict, Y, dite_eq_left t.property, dite_eq_left hω, Subtype.coe_eta]
      rw [heq]
      exact (hf ω hω).1
    · have heq : (Cube k).domRestrict (fun t => Y t ω) = fun _ => X 0 ω := by
        funext t
        simp only [domRestrict, Y, dite_eq_left t.property, dite_eq_right hω]
      rw [heq]
      exact continuous_const

end Phi44Eps.Proofs.Noise

end
