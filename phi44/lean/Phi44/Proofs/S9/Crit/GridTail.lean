module

public import Phi44.Proofs.S9.Crit.MomentumGrid
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The inverse-symbol grid tail at paper line 2894. The integer shell
count adapts the grid proof in archive/v1/Phi44/Sec06/GaussianSymbol/GridAverage.lean. -/

open Finset
open scoped Topology

namespace Phi44.Proofs

private noncomputable def gridDispersion {N : ℕ} (p : TorusSite N) : ℝ :=
  latticeSymbol (criticalCenteredMomentum p)

private theorem centered_symbol_lower {N : ℕ} [NeZero N] (p : TorusSite N) :
    (4 / Real.pi ^ 2) * ∑ i, criticalCenteredMomentum p i ^ 2 ≤ gridDispersion p := by
  rw [gridDispersion, latticeSymbol, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := criticalCenteredMomentum_mem p
  have ha : |criticalCenteredMomentum p i| ≤ Real.pi := (abs_le.mpr ⟨hp.1 i, hp.2 i⟩)
  have he := Real.cos_le_one_sub_mul_cos_sq ha
  calc
    _ = 2 * (2 / Real.pi ^ 2 * criticalCenteredMomentum p i ^ 2) := by ring
    _ ≤ _ := by linarith only [he]

private def gridCube (r : ℕ) : Finset Site := box r

private theorem mem_gridCube {r : ℕ} {u : Site} :
    u ∈ gridCube r ↔ ∀ i, (u i).natAbs ≤ r := by
  rw [gridCube, box, Fintype.mem_piFinset]
  simp only [mem_Icc, forall_and]
  constructor
  · intro h i
    have hl := h.1 i
    have hu := h.2 i
    change -(r : ℤ) ≤ u i at hl
    change u i ≤ (r : ℤ) at hu
    omega
  · intro h
    exact ⟨fun i => by have := h i; change -(r : ℤ) ≤ u i; omega,
      fun i => by have := h i; change u i ≤ (r : ℤ); omega⟩

private theorem gridCube_card (r : ℕ) : (gridCube r).card = (2 * r + 1) ^ 4 := by
  have h : (Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [gridCube, box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

private theorem gridShell_card_le (k : ℕ) :
    ((gridCube (k + 1) \ gridCube k).card : ℝ) ≤ 80 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
  have hc : gridCube k ⊆ gridCube (k + 1) := by
    intro x hx
    rw [mem_gridCube] at hx ⊢
    exact fun i => (hx i).trans k.le_succ
  rw [card_sdiff_of_subset hc, Nat.cast_sub (card_le_card hc), gridCube_card, gridCube_card]
  push_cast
  nlinarith only [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k,
    mul_nonneg (sq_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) k)]

private theorem criticalCenteredIndex_injective {n : ℕ} [NeZero n] :
    Function.Injective (fun p : TorusSite n => fun i => criticalCenteredIndex (p i)) := by
  intro p q h
  funext i
  have hh := congrArg (fun u : Site => (u i : ZMod n)) h
  simpa only [criticalCenteredIndex_cast] using hh

private theorem criticalCenteredIndex_mem_shell {n : ℕ} [NeZero n] {p : TorusSite n} (hp : p ≠ 0)
    (R : ℕ) (hR : ∀ i, (criticalCenteredIndex (p i)).natAbs ≤ R) :
    ∃ k ∈ range R, (fun i => criticalCenteredIndex (p i)) ∈ gridCube (k + 1) \ gridCube k := by
  let r := univ.sup fun i : Fin 4 => (criticalCenteredIndex (p i)).natAbs
  have hle (i : Fin 4) : (criticalCenteredIndex (p i)).natAbs ≤ r :=
    le_sup (f := fun i : Fin 4 => (criticalCenteredIndex (p i)).natAbs) (mem_univ i)
  have hrn : r ≤ R := Finset.sup_le fun i _ => hR i
  have hr : r ≠ 0 := by
    intro h
    apply hp
    funext i
    have hi := hle i
    rw [h, Nat.le_zero, Int.natAbs_eq_zero] at hi
    rw [← criticalCenteredIndex_cast (p i), hi, Int.cast_zero, Pi.zero_apply]
  refine ⟨r - 1, mem_range.mpr (by omega), mem_sdiff.mpr ⟨mem_gridCube.mpr ?_, ?_⟩⟩
  · simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)] using hle
  · intro h
    have hh : r ≤ r - 1 := Finset.sup_le fun i _ => (mem_gridCube.mp h) i
    omega

private theorem symbol_le_inv_shell {n : ℕ} [NeZero n] (p : TorusSite n) (k : ℕ)
    (h : (fun i => criticalCenteredIndex (p i)) ∈ gridCube (k + 1) \ gridCube k) :
    (gridDispersion p)⁻¹ ≤ (n : ℝ) ^ 2 / (16 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have he : ¬ ∀ i : Fin 4, (criticalCenteredIndex (p i)).natAbs ≤ k :=
    fun hk => (mem_sdiff.mp h).2 (mem_gridCube.mpr hk)
  push Not at he
  obtain ⟨i, hi⟩ := he
  have hi' : ((k + 1 : ℕ) : ℝ) ≤ ((criticalCenteredIndex (p i)).natAbs : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hi
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ha : criticalCenteredMomentum p i ^ 2 =
      (2 * Real.pi / (n : ℝ)) ^ 2 * ((criticalCenteredIndex (p i)).natAbs : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    unfold criticalCenteredMomentum
    ring
  have hb : (16 * ((k + 1 : ℕ) : ℝ) ^ 2) / (n : ℝ) ^ 2 ≤ gridDispersion p := by
    calc
      _ = (4 / Real.pi ^ 2) * ((2 * Real.pi / (n : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp [Real.pi_ne_zero, hn.ne']
        ring
      _ ≤ (4 / Real.pi ^ 2) * criticalCenteredMomentum p i ^ 2 := by
        rw [ha]
        gcongr
      _ ≤ (4 / Real.pi ^ 2) * ∑ j, criticalCenteredMomentum p j ^ 2 :=
        mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => criticalCenteredMomentum p j ^ 2) (fun _ _ =>
          sq_nonneg _) (mem_univ i)) (by positivity)
      _ ≤ _ := centered_symbol_lower p
  rw [← inv_div]
  exact inv_anti₀ (by positivity) hb

/-- The reciprocal-dispersion grid bound restricted to a cube of integer
frequency radius `R`. The bound preserves the factor `(R/n)²` needed near zero
in paper line 2894. -/
private theorem critical_inverse_symbol_cube (n R : ℕ) [NeZero n] :
    (n : ℝ)⁻¹ ^ 4 *
      (∑ p : TorusSite n, if ∀ i, (criticalCenteredIndex (p i)).natAbs ≤ R then (gridDispersion p)⁻¹ else 0)
        ≤ 5 * ((R : ℝ) / n) ^ 2 := by
  classical
  let S := fun k : ℕ => gridCube (k + 1) \ gridCube k
  let c := fun k : ℕ => (n : ℝ) ^ 2 / (16 * ((k + 1 : ℕ) : ℝ) ^ 2)
  let f := fun p : TorusSite n => fun i => criticalCenteredIndex (p i)
  let F := fun p : TorusSite n => if ∀ i, (criticalCenteredIndex (p i)).natAbs ≤ R then (gridDispersion p)⁻¹ else 0
  have hc (k : ℕ) : 0 ≤ c k := by dsimp [c]; positivity
  have hterm (p : TorusSite n) :
      F p ≤ ∑ k ∈ range R, if f p ∈ S k then c k else 0 := by
    by_cases h : ∀ i, (criticalCenteredIndex (p i)).natAbs ≤ R
    · simp only [F, h]
      by_cases hp : p = 0
      · have h0 : gridDispersion p = 0 := by subst p; simp [gridDispersion, latticeSymbol, criticalCenteredMomentum, criticalCenteredIndex]
        rw [h0, inv_zero]
        exact sum_nonneg fun k _ => by split_ifs <;> first | exact hc _ | exact le_rfl
      · obtain ⟨k, hk, hs⟩ := criticalCenteredIndex_mem_shell hp R h
        have hb := symbol_le_inv_shell p k hs
        have h := single_le_sum (f := fun k => if f p ∈ S k then c k else 0)
          (fun i _ => by split_ifs <;> first | exact hc _ | exact le_rfl) hk
        rw [ite_eq_left hs] at h
        exact hb.trans h
    · simp only [F, h, ite_false]
      exact sum_nonneg fun k _ => by split_ifs <;> first | exact hc _ | exact le_rfl
  have hcount (k : ℕ) :
      ((univ.filter fun p : TorusSite n => f p ∈ S k).card : ℝ) ≤ ((S k).card : ℝ) := by
    exact_mod_cast card_le_card_of_injOn f (fun p hp => (mem_filter.mp hp).2)
      criticalCenteredIndex_injective.injOn
  have hsum : (∑ p, F p) ≤ 5 * (n : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ p : TorusSite n, ∑ k ∈ range R, if f p ∈ S k then c k else 0 :=
        sum_le_sum fun p _ => hterm p
      _ = ∑ k ∈ range R, ((univ.filter fun p : TorusSite n => f p ∈ S k).card : ℝ) * c k := by
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range R, 5 * (n : ℝ) ^ 2 * (R : ℝ) := by
        apply sum_le_sum
        intro k hk
        have hkn : ((k + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
        calc
          _ ≤ (80 * ((k + 1 : ℕ) : ℝ) ^ 3) * c k :=
            mul_le_mul_of_nonneg_right ((hcount k).trans (gridShell_card_le k)) (by dsimp [c]; positivity)
          _ = 5 * (n : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) := by
            dsimp [c]
            have h : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [h]
            ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; ring
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp [hn]


/-- The nonzero inverse-symbol mass in a squared-radius cutoff is of order
the squared radius, uniformly in the torus side. -/
public theorem critical_inverse_symbol_small_ball (N : ℕ) [NeZero N] (δ : ℝ) (hδ : 0 ≤ δ) :
    (N : ℝ)⁻¹ ^ 4 * (∑ p : TorusSite N,
      if (∑ i, criticalCenteredMomentum p i ^ 2) ≤ δ then (latticeSymbol (criticalCenteredMomentum p))⁻¹ else 0)
      ≤ 5 * δ / (4 * Real.pi ^ 2) := by
  let R := ⌊(N : ℝ) * Real.sqrt δ / (2 * Real.pi)⌋₊
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hR (p : TorusSite N) (hp : (∑ i, criticalCenteredMomentum p i ^ 2) ≤ δ) (i : Fin 4) :
      (criticalCenteredIndex (p i)).natAbs ≤ R := by
    have hi := single_le_sum (f := fun i => criticalCenteredMomentum p i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    have h := sq_le_sq.mp (show criticalCenteredMomentum p i ^ 2 ≤ (Real.sqrt δ) ^ 2 by
      rw [Real.sq_sqrt hδ]; exact hi.trans hp)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), criticalCenteredMomentum, abs_div, abs_of_pos hN, abs_mul,
      abs_of_nonneg Real.two_pi_pos.le] at h
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (le_div_iff₀ Real.two_pi_pos).mpr (by
      have hh := (div_le_iff₀ hN).mp h
      simpa only [mul_comm] using hh)
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 4 * (∑ p : TorusSite N,
        if ∀ i, (criticalCenteredIndex (p i)).natAbs ≤ R then (gridDispersion p)⁻¹ else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro p _
      by_cases hp : (∑ i, criticalCenteredMomentum p i ^ 2) ≤ δ
      · simp only [hp, hR p hp, forall_const, ite_true]
        rfl
      · simp only [hp, ite_false]
        split_ifs
        · exact inv_nonneg.mpr ((by positivity : 0 ≤ (4 / Real.pi ^ 2) * ∑ i, criticalCenteredMomentum p i ^ 2).trans
            (centered_symbol_lower p))
        · exact le_rfl
    _ ≤ 5 * ((R : ℝ) / N) ^ 2 := critical_inverse_symbol_cube N R
    _ ≤ 5 * (Real.sqrt δ / (2 * Real.pi)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity) _ 2
      have h := Nat.floor_le (show 0 ≤ (N : ℝ) * Real.sqrt δ / (2 * Real.pi) by positivity)
      exact (div_le_iff₀ hN).mpr (by
        change (R : ℝ) ≤ _
        convert h using 1
        ring)
    _ = _ := by
      rw [div_pow, Real.sq_sqrt hδ, mul_pow]
      ring

end Phi44.Proofs
