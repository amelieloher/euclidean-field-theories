module

public import SigmaModel.Proofs.Loc.Far.Cube
public import SigmaModel.Proofs.Obs.Loads.LoadSize
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Summation of exponentially localized one-spin changes for LocDerivativeFar (L3012–L3015). -/

public section

namespace SigmaModel.LocFar

open Classical ObsLoads

private theorem latticeBoxCard {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    (x : G) (d : ℕ) : (Finset.univ.filter fun y => T.graphDist x y ≤ d).card ≤ (2 * d + 1) ^ 2 := by
  let box := Finset.Icc (fun _ : Fin 2 => -(d : ℤ)) (fun _ => (d : ℤ))
  have hs : (Finset.univ.filter fun y => T.graphDist x y ≤ d) ⊆
      box.image (fun z => x + T.proj z) := by
    intro y hy
    obtain ⟨z, hz, hn⟩ := graphDist_witness T x y
    refine Finset.mem_image.mpr ⟨z, ?_, by rw [hz]; abel⟩
    have hd : stepNorm z ≤ d := hn.le.trans (Finset.mem_filter.mp hy).2
    simp only [box, Finset.mem_Icc, Pi.le_def]
    have h (i : Fin 2) : (z i).natAbs ≤ d := by
      fin_cases i <;> simp [stepNorm] at hd ⊢ <;> omega
    exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (card_lattice_box d))

private theorem shellBudget {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (x : G) :
    ∑ y : G, ((1 : ℝ) + T.graphDist x y)⁻¹ ^ 4 ≤
      4 * ∑' k : ℕ, ((1 : ℝ) + k)⁻¹ ^ 2 := by
  let d := T.graphDist x
  let S : Finset G := Finset.univ
  let g := fun k : ℕ => ((1 : ℝ) + k)⁻¹ ^ 2
  have hg : Summable g := by
    simpa only [g, Nat.cast_add, Nat.cast_one, add_comm, inv_pow] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  rw [← Finset.sum_fiberwise_of_maps_to (g := d) (t := S.image d)
    (fun y hy => Finset.mem_image_of_mem d hy)]
  refine (Finset.sum_le_sum (g := fun k => 4 * g k) (fun k _ => ?_)).trans ?_
  · let R := S.filter fun y => d y = k
    have hcard : (R.card : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
      exact_mod_cast (Finset.card_le_card (s := R) (t := S.filter fun y => d y ≤ k)
        (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
          (Finset.mem_filter.mp hy).2.le⟩)).trans (latticeBoxCard T x k)
    have he : ∑ y ∈ R, ((1 : ℝ) + d y)⁻¹ ^ 4 = R.card * ((1 : ℝ) + k)⁻¹ ^ 4 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
    change (∑ y ∈ R, ((1 : ℝ) + d y)⁻¹ ^ 4) ≤ 4 * g k
    rw [he]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < (1 : ℝ) + k := by positivity
    have H : (2 * (k : ℝ) + 1) ^ 2 ≤ 4 * (1 + (k : ℝ)) ^ 2 := by nlinarith
    calc
      _ ≤ (4 * (1 + (k : ℝ)) ^ 2) * ((1 : ℝ) + k)⁻¹ ^ 4 :=
        mul_le_mul_of_nonneg_right (hcard.trans H) (by positivity)
      _ = _ := by dsimp [g]; field_simp
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun k _ => by dsimp [g]; positivity))
      (by norm_num)

/-- Exponential sums over tori are bounded by a fixed constant times the fourth power
of the length scale. The bound also works for a fixed exponential rate. -/
theorem exponentialSum :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
      {m a : ℝ}, 0 < m → 0 < a → ∀ x : G,
      ∑ y : G, Real.exp (-a * T.graphDist x y / m) ≤ C * Real.exp (a / m) * (m / a) ^ 4 := by
  let s := ∑' k : ℕ, ((1 : ℝ) + k)⁻¹ ^ 2
  have hs : 0 ≤ s := tsum_nonneg fun _ => by positivity
  refine ⟨96 * (1 + s), by positivity, ?_⟩
  intro G _ _ T m a hm ha x
  have hterm (y : G) :
      Real.exp (-a * T.graphDist x y / m) ≤
        (24 * Real.exp (a / m) * (m / a) ^ 4) * ((1 : ℝ) + T.graphDist x y)⁻¹ ^ 4 := by
    let d : ℝ := T.graphDist x y
    let z := a / m * (1 + d)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hpos : 0 < z := by dsimp [z]; positivity
    have h := Real.pow_div_factorial_le_exp z hpos.le 4
    norm_num [Nat.factorial] at h
    have h' : Real.exp (-z) ≤ 24 / z ^ 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos z) (by positivity)]
      convert h using 1
      field_simp
    calc
      _ = Real.exp (a / m) * Real.exp (-z) := by rw [← Real.exp_add]; congr 1; dsimp [z, d]; ring
      _ ≤ Real.exp (a / m) * (24 / z ^ 4) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by dsimp [z]; field_simp; ring
  calc
    _ ≤ ∑ y : G, (24 * Real.exp (a / m) * (m / a) ^ 4) *
        ((1 : ℝ) + T.graphDist x y)⁻¹ ^ 4 := Finset.sum_le_sum fun y _ => hterm y
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (shellBudget T x) (by positivity)).trans ?_
      nlinarith [mul_nonneg (Real.exp_pos (a / m)).le (show 0 ≤ (m / a) ^ 4 by positivity)]

/-- One-site changes of an anchored summand control its rectangle through either opposite pair
of edges. The longer anchor-to-site distance supplies decay in the separation. -/
theorem anchoredRectangle {G : Type} {V : Type*} [AddCommGroup G] (T : Periods G)
    (f : (G → V) → ℝ) (o x y : G) (q : G → V) (u v : V)
    {A m a : ℝ} (hxy : x ≠ y) (hm : 0 < m) (ha : 0 ≤ a)
    (h : ∀ z p w, |f (Function.update p z w) - f p| ≤
      A * Real.exp (-a * T.graphDist o z / m)) :
    |rectangle f q x y u v| ≤
      2 * A * Real.exp (-a * T.graphDist x y / (4 * m)) *
        Real.exp (-a * T.graphDist x o / (2 * m)) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h x q u)) (by positivity)
  have hy : |rectangle f q x y u v| ≤ 2 * A * Real.exp (-a * T.graphDist o y / m) := by
    have he : rectangle f q x y u v =
        (f (Function.update (Function.update q x u) y v) - f (Function.update q x u)) -
          (f (Function.update q y v) - f q) := by rw [rectangle_apply]; ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (h y (Function.update q x u) v) (h y q v)).trans_eq
      (by ring))
  have hx : |rectangle f q x y u v| ≤ 2 * A * Real.exp (-a * T.graphDist o x / m) := by
    have he : rectangle f q x y u v =
        (f (Function.update (Function.update q y v) x u) - f (Function.update q y v)) -
          (f (Function.update q x u) - f q) := by
      rw [rectangle_apply, Function.update_comm hxy]
      ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (h x (Function.update q y v) u) (h x q u)).trans_eq
      (by ring))
  let d : ℝ := max (T.graphDist o x : ℝ) (T.graphDist o y)
  have hd : |rectangle f q x y u v| ≤ 2 * A * Real.exp (-a * d / m) := by
    dsimp [d]
    rcases le_total (T.graphDist o x : ℝ) (T.graphDist o y) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine hd.trans ?_
  rw [mul_assoc (2 * A), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hdx : (T.graphDist x o : ℝ) ≤ d := by rw [graphDist_symm]; exact le_max_left _ _
  have hdy : (T.graphDist o y : ℝ) ≤ d := le_max_right _ _
  have htri : (T.graphDist x y : ℝ) ≤ (T.graphDist x o : ℝ) + T.graphDist o y := by
    exact_mod_cast graphDist_triangle T x o y
  have hle : (T.graphDist x y : ℝ) / 4 + (T.graphDist x o : ℝ) / 2 ≤ d := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ a / m by positivity)
  calc
    _ = -(a / m * d) := by ring
    _ ≤ -(a / m * ((T.graphDist x y : ℝ) / 4 + (T.graphDist x o : ℝ) / 2)) :=
      neg_le_neg hmul
    _ = _ := by ring

/-- Summing the anchored rectangles retains the exponential rate, with polynomial cost from
the uniform ball cardinality of the period lattice. -/
theorem anchoredSumRectangle {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {V : Type}
      (T : Periods G) (b : ℝ), 1 ≤ b → ∀ f : G → (G → V) → ℝ,
      (∀ o x p v, |f o (Function.update p x v) - f o p| ≤
        A * b * Real.exp (-a * T.graphDist o x / b)) →
      ∀ (q : G → V) (x y : G) (v z : V), x ≠ y →
        |rectangle (fun p => ∑ o, f o p) q x y v z| ≤
          C * b ^ 5 * Real.exp (-a * T.graphDist x y / (4 * b)) := by
  obtain ⟨C₀, hC₀, hexp⟩ := exponentialSum
  let C := 2 * A * C₀ * Real.exp (a / 2) * (2 / a) ^ 4
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro G _ _ V T b hb f hf q x y v z hxy
  have hpos : 0 < b := zero_lt_one.trans_le hb
  let R := Real.exp (-a * T.graphDist x y / (4 * b))
  have he : (∑ o : G, Real.exp (-a * T.graphDist x o / (2 * b))) ≤
      C₀ * Real.exp (a / 2) * ((2 / a) * b) ^ 4 := by
    have h := hexp T hpos (show 0 < a / 2 by positivity) x
    have hm : a / 2 / b ≤ a / 2 := (div_le_self (by positivity) hb)
    refine (show (∑ o : G, Real.exp (-a * T.graphDist x o / (2 * b))) ≤
      C₀ * Real.exp (a / 2 / b) * (b / (a / 2)) ^ 4 by
        convert h using 2
        congr 1
        ring).trans ?_
    rw [show b / (a / 2) = (2 / a) * b by ring]
    gcongr
  rw [rectangle_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ o, |rectangle (f o) q x y v z| := by
      simpa only [rectangle_apply] using Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ o : G, (2 * (A * b) * R) * Real.exp (-a * T.graphDist x o / (2 * b)) :=
      Finset.sum_le_sum fun o _ => anchoredRectangle T (f o) o x y q v z hxy hpos ha.le (hf o)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left he (by unfold R; positivity)).trans_eq (by
        change _ = C * b ^ 5 * R
        unfold C
        ring)

end SigmaModel.LocFar
