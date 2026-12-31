module

public import SigmaModel.Statements.Count.TerminalIntegrands
import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
import Mathlib.Analysis.Calculus.MeanValue

/-! # CountTerminalEnergy (L7104).

Absolute row sums control the kinetic powers. The displacement weights control
the polynomial series, and the common masks preserve both difference estimates.
-/

public section

namespace SigmaModel
namespace CountTerminalEnergy

private theorem summable_norm_bound {ι V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : ι → V) (C : ℝ) (h : ∀ s : Finset ι, ∑ x ∈ s, ‖f x‖ ≤ C) :
    Summable f ∧ ‖∑' x, f x‖ ≤ C := by
  have hs := summable_of_sum_le (fun x => norm_nonneg (f x)) h
  exact ⟨hs.of_norm_bounded (fun _ => le_rfl),
    (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le h)⟩

private theorem row_sum_bound {k k' : EdgeCoef} {c C : ℝ} (hc : 0 ≤ c)
    (hk : k.DistLe k' c C) (s : Finset (Site 0 0)) (μ : Fin 2) :
    ∑ y ∈ s, ∑ ν, |k (toLattice y) μ ν - k' (toLattice y) μ ν| ≤ C := by
  classical
  have hinj : Function.Injective toLattice := fun _ _ h =>
    Prod.ext (congrFun h 0) (congrFun h 1)
  calc
    _ = ∑ z ∈ s.image toLattice, ∑ ν, |k z μ ν - k' z μ ν| :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ z ∈ s.image toLattice,
        Real.exp (c * euclNorm z) * ∑ η, ∑ ν, |k z η ν - k' z η ν| := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hrow : (∑ ν, |k z μ ν - k' z μ ν|) ≤
          ∑ η, ∑ ν, |k z η ν - k' z η ν| :=
        Finset.single_le_sum (f := fun η => ∑ ν, |k z η ν - k' z η ν|)
          (fun η _ => Finset.sum_nonneg fun ν _ => abs_nonneg _) (Finset.mem_univ μ)
      exact hrow.trans (le_mul_of_one_le_left
        (Finset.sum_nonneg fun η _ => Finset.sum_nonneg fun ν _ => abs_nonneg _)
        (Real.one_le_exp (mul_nonneg hc (by unfold euclNorm; positivity))))
    _ ≤ C := hk _

private theorem root_series_bound {n : ℕ} {k k' : EdgeCoef} {c C : ℝ} (hc : 0 ≤ c)
    (hk : k.DistLe k' c C) (q : Config (Site 0 0) n) (e : Bond 0) :
    let f := fun y : Site 0 0 => ∑ ν,
      (k (toLattice y) e.2 ν - k' (toLattice y) e.2 ν) • bondDiff q (e.1 + y, ν)
    Summable f ∧ ‖∑' y, f y‖ ≤ 2 * C := by
  dsimp only
  apply summable_norm_bound
  intro s
  calc
    _ ≤ ∑ y ∈ s, ∑ ν, |k (toLattice y) e.2 ν - k' (toLattice y) e.2 ν| * 2 := by
      refine Finset.sum_le_sum fun y _ => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold bondDiff
      exact (norm_sub_le _ _).trans (by norm_num [norm_eq_of_mem_sphere])
    _ = 2 * (∑ y ∈ s, ∑ ν, |k (toLattice y) e.2 ν - k' (toLattice y) e.2 ν|) := by
      simp only [← Finset.sum_mul]
      ring
    _ ≤ 2 * C := mul_le_mul_of_nonneg_left (row_sum_bound hc hk s e.2) (by norm_num)

private theorem root_compare {n : ℕ} {ε ε' : ℕ → EdgeCoef} {i : ℕ}
    {c B t c₀ d R : ℝ} (hc : 0 ≤ c)
    (he : (ε i).DistLe 0 c B) (he' : (ε' i).DistLe 0 c B)
    (hee : (ε i).DistLe (ε' i) c t) (q : Config (Site 0 0) n) (e : Bond 0) :
    let v := (StepGeometry.ofRoots c₀ d R ε).apply i (bondDiff q) e
    let v' := (StepGeometry.ofRoots c₀ d R ε').apply i (bondDiff q) e
    ‖v‖ ≤ 2 * B ∧ ‖v'‖ ≤ 2 * B ∧ ‖v - v'‖ ≤ 2 * t := by
  let f := fun y : Site 0 0 => ∑ ν, ε i (toLattice y) e.2 ν • bondDiff q (e.1 + y, ν)
  let f' := fun y : Site 0 0 => ∑ ν, ε' i (toLattice y) e.2 ν • bondDiff q (e.1 + y, ν)
  have h : Summable f ∧ ‖∑' y, f y‖ ≤ 2 * B := by
    simpa [f] using root_series_bound hc he q e
  have h' : Summable f' ∧ ‖∑' y, f' y‖ ≤ 2 * B := by
    simpa [f'] using root_series_bound hc he' q e
  change ‖∑' y, f y‖ ≤ 2 * B ∧ ‖∑' y, f' y‖ ≤ 2 * B ∧
    ‖(∑' y, f y) - (∑' y, f' y)‖ ≤ 2 * t
  refine ⟨h.2, h'.2, ?_⟩
  rw [← h.1.tsum_sub h'.1]
  simpa only [f, f', ← Finset.sum_sub_distrib, ← sub_smul] using
    (root_series_bound hc hee q e).2

private theorem energy_nonneg {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) {c₀ d R u : ℝ} (hc₀ : 0 ≤ c₀) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (ε : ℕ → EdgeCoef) (i : ℕ) (q : Config G n) :
    0 ≤ U.energy (StepGeometry.ofRoots c₀ d R ε) i u q := by
  unfold Periods.energy
  refine Finset.sum_nonneg fun e _ => add_nonneg ?_ ?_
  · change 0 ≤ surrogate c₀ d u ‖U.diff q e‖
    unfold surrogate
    split_ifs <;> positivity
  · apply mul_nonneg _ (by positivity)
    unfold Periods.mask
    split_ifs <;> norm_num

private theorem squared_norm_difference {V : Type*} [NormedAddCommGroup V]
    (v v' : V) {B t : ℝ}
    (hv : ‖v‖ ≤ 2 * B) (hv' : ‖v'‖ ≤ 2 * B) (hvv' : ‖v - v'‖ ≤ 2 * t) :
    |‖v‖ ^ 2 / 2 - ‖v'‖ ^ 2 / 2| ≤ 4 * B * t := by
  rw [show ‖v‖ ^ 2 / 2 - ‖v'‖ ^ 2 / 2 =
    (‖v‖ - ‖v'‖) * (‖v‖ + ‖v'‖) / 2 by ring, abs_div, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := mul_le_mul ((abs_norm_sub_norm_le _ _).trans hvv')
    (show ‖v‖ + ‖v'‖ ≤ 4 * B by linarith) (by positivity : 0 ≤ ‖v‖ + ‖v'‖)
    (show 0 ≤ 2 * t from (norm_nonneg _).trans hvv')
  norm_num at *
  linarith

private theorem energy_difference {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) {ε ε' : ℕ → EdgeCoef} {i : ℕ} {c B t c₀ d R u : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (he : (ε i).DistLe 0 c B) (he' : (ε' i).DistLe 0 c B)
    (hee : (ε i).DistLe (ε' i) c t) (q : Config G n) :
    |U.energy (StepGeometry.ofRoots c₀ d R ε) i u q -
      U.energy (StepGeometry.ofRoots c₀ d R ε') i u q| ≤
      (Fintype.card (EdgeOf G) : ℝ) * (4 * B * t) := by
  unfold Periods.energy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : EdgeOf G, 4 * B * t := by
      refine Finset.sum_le_sum fun e _ => ?_
      let v := (StepGeometry.ofRoots c₀ d R ε).apply i (bondDiff (U.extend q)) (U.liftBond e)
      let v' := (StepGeometry.ofRoots c₀ d R ε').apply i (bondDiff (U.extend q)) (U.liftBond e)
      change |surrogate c₀ d u ‖U.diff q e‖ + U.mask R u q e * (‖v‖ ^ 2 / 2) -
        (surrogate c₀ d u ‖U.diff q e‖ + U.mask R u q e * (‖v'‖ ^ 2 / 2))| ≤ 4 * B * t
      rw [show surrogate c₀ d u ‖U.diff q e‖ + U.mask R u q e * (‖v‖ ^ 2 / 2) -
        (surrogate c₀ d u ‖U.diff q e‖ + U.mask R u q e * (‖v'‖ ^ 2 / 2)) =
          U.mask R u q e * (‖v‖ ^ 2 / 2 - ‖v'‖ ^ 2 / 2) by ring]
      obtain ⟨hv, hv', hvv'⟩ := root_compare (c₀ := c₀) (d := d) (R := R)
        hc he he' hee (U.extend q) (U.liftBond e)
      have hsq := squared_norm_difference v v' hv hv' hvv'
      unfold Periods.mask
      split_ifs <;> simp only [one_mul, zero_mul, abs_zero]
      · exact hsq
      · positivity
    _ = _ := by simp [nsmul_eq_mul]

open Classical LocSiteSums in
private theorem masked_polynomial_bound {n k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (r : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) (u : ℝ) :
    let W := (∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2) +
      if k = 1 then (∑ j, |dispInner (r j).1 (r j).2|) * polyWeight σ (1, 0) ^ 2 else 0
    |(if IsShort u (polyGraphOn turnCodes r o) q then polyTermOn turnCodes r o q else 0)| ≤
      2 * W := by
  classical
  dsimp only
  have hD : displacementFactor r ≤ displacementFactor r ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (displacement_one_le r) (by decide : 1 ≤ 3)
  have hW : displacementFactor r ≤ (∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2) +
      if k = 1 then (∑ j, |dispInner (r j).1 (r j).2|) * polyWeight σ (1, 0) ^ 2 else 0 :=
    (hD.trans (displacement_cubed_le r hσ)).trans (le_add_of_nonneg_right (by split <;> positivity))
  by_cases hs : IsShort u (polyGraphOn turnCodes r o) q
  · rw [ite_eq_left hs]
    exact (polyTermOn_bound turnCodes r o q).trans (mul_le_mul_of_nonneg_left hW (by norm_num))
  · rw [ite_eq_right hs, abs_zero]
    linarith [displacement_one_le r]

open Classical in
private theorem polynomial_anchor_bound {n : ℕ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C : ℝ} (ha : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (o : Site 0 0) (q : Config (Site 0 0) n) (u : ℝ) :
    let f := fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
      a p.1 p.2 r * if IsShort u (polyGraphOn turnCodes r o) q
        then polyTermOn turnCodes r o q else 0
    Summable f ∧ |∑' r, f r| ≤ 2 * C := by
  dsimp only
  rw [← Real.norm_eq_abs]
  apply summable_norm_bound
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ j, polyWeight (σ p.1 p.2) (r j).1 * polyWeight (σ p.1 p.2) (r j).2) +
      if p.2 = 1 then (∑ j, |dispInner (r j).1 (r j).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2
      else 0
  intro s
  calc
    _ ≤ ∑ r ∈ s, 2 * (|a p.1 p.2 r| * W r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (masked_polynomial_bound (ha p hp).1.le r o q u)
        (abs_nonneg _)
    _ = 2 * ∑ r ∈ s, |a p.1 p.2 r| * W r := by rw [Finset.mul_sum]
    _ ≤ 2 * C := mul_le_mul_of_nonneg_left ((ha p hp).2 s) (by norm_num)

private theorem strength_power_bound {b bmin bmax : ℝ}
    (hmin : 0 < bmin) (hb₁ : bmin ≤ b) (hb₂ : b ≤ bmax)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    |b ^ ((p.2 : ℤ) - p.1)| ≤ 1 + bmax + bmin⁻¹ := by
  have hb : 0 < b := hmin.trans_le hb₁
  have hbmax : 0 < bmax := hb.trans_le hb₂
  have hi : 0 < bmin⁻¹ := inv_pos.mpr hmin
  have hinv : b⁻¹ ≤ bmin⁻¹ := (inv_le_inv₀ hb hmin).mpr hb₁
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [abs_of_pos hb, abs_of_pos (inv_pos.mpr hb)] <;> linarith

private theorem poly_sum_bound {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C b bmin bmax : ℝ}
    (ha : CoefBound a σ C)
    (hmin : 0 < bmin) (hb₁ : bmin ≤ b) (hb₂ : b ≤ bmax)
    (u : ℝ) (q : Config G n) :
    |U.polySum turnCodes a b u q| ≤
      (polyOrders.card : ℝ) * (Fintype.card G : ℝ) * (2 * (1 + bmax + bmin⁻¹)) * C := by
  classical
  have hbmax : 0 < bmax := hmin.trans_le (hb₁.trans hb₂)
  have hP : 0 ≤ 1 + bmax + bmin⁻¹ := by positivity
  unfold Periods.polySum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ polyOrders, (1 + bmax + bmin⁻¹) * ((Fintype.card G : ℝ) * (2 * C)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [abs_mul]
      apply mul_le_mul (strength_power_bound hmin hb₁ hb₂ p hp) _ (abs_nonneg _) hP
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : G, 2 * C := Finset.sum_le_sum fun o _ =>
          (polynomial_anchor_bound ha p hp (toPlane (U.lift o)) (U.extend q) u).2
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

private theorem poly_sum_sub {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) {a a' : PolyCoef} {σ : ℕ → ℕ → ℝ} {B : ℝ}
    (ha : CoefBound a σ B) (ha' : CoefBound a' σ B) (b u : ℝ) (q : Config G n) :
    U.polySum turnCodes a b u q - U.polySum turnCodes a' b u q =
      U.polySum turnCodes (a - a') b u q := by
  classical
  unfold Periods.polySum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  have h := (polynomial_anchor_bound ha p hp (toPlane (U.lift o)) (U.extend q) u).1
  have h' := (polynomial_anchor_bound ha' p hp (toPlane (U.lift o)) (U.extend q) u).1
  rw [← h.tsum_sub h']
  congr 1
  funext r
  simp only [Pi.sub_apply, sub_mul]

private theorem exp_difference {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |Real.exp x - Real.exp y| ≤ Real.exp A * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
    (s := Set.Iic A) (fun z _ => (Real.hasDerivAt_exp z).differentiableAt)
    (fun z hz => by rw [(Real.hasDerivAt_exp z).deriv, Real.norm_eq_abs,
                        abs_of_pos (Real.exp_pos z)]
                    exact Real.exp_le_exp.mpr hz)
    (convex_Iic A) hy hx
  simpa only [Real.norm_eq_abs] using h

private theorem exponent_algebra {b bmax B t E E' A A' P D : ℝ}
    (hb : 0 ≤ b) (hb₂ : b ≤ bmax) (hE : 0 ≤ E) (hE' : 0 ≤ E')
    (hA : |A| ≤ P * B) (hA' : |A'| ≤ P * B)
    (hEE' : |E - E'| ≤ D * t) (hAA' : |A - A'| ≤ P * t) :
    -b * E - A ≤ P * B ∧ -b * E' - A' ≤ P * B ∧
      |(-b * E - A) - (-b * E' - A')| ≤ (bmax * D + P) * t := by
  refine ⟨by linarith [mul_nonneg hb hE, (abs_le.mp hA).1],
    by linarith [mul_nonneg hb hE', (abs_le.mp hA').1], ?_⟩
  rw [show (-b * E - A) - (-b * E' - A') = -(b * (E - E')) - (A - A') by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hb]
  calc
    _ ≤ bmax * (D * t) + P * t :=
      add_le_add (mul_le_mul hb₂ hEE' (abs_nonneg _) (hb.trans hb₂)) hAA'
    _ = _ := by ring

private theorem exponent_bounds {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (U : Periods G) {ε ε' : ℕ → EdgeCoef} {i : ℕ} {c B t c₀ d R u b bmin bmax : ℝ}
    {a a' : PolyCoef} {σ : ℕ → ℕ → ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (ht : 0 ≤ t) (hc₀ : 0 ≤ c₀) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hmin : 0 < bmin) (hb₁ : bmin ≤ b) (hb₂ : b ≤ bmax)
    (he : (ε i).DistLe 0 c B) (he' : (ε' i).DistLe 0 c B)
    (hee : (ε i).DistLe (ε' i) c t)
    (ha : CoefBound a σ B) (ha' : CoefBound a' σ B) (haa : CoefBound (a - a') σ t)
    (q : Config G n) :
    let P := (polyOrders.card : ℝ) * (Fintype.card G : ℝ) * (2 * (1 + bmax + bmin⁻¹))
    let J := bmax * ((Fintype.card (EdgeOf G) : ℝ) * (4 * B)) + P
    let x := -b * U.energy (StepGeometry.ofRoots c₀ d R ε) i u q - U.polySum turnCodes a b u q
    let y := -b * U.energy (StepGeometry.ofRoots c₀ d R ε') i u q - U.polySum turnCodes a' b u q
    x ≤ P * B ∧ y ≤ P * B ∧ |x - y| ≤ J * t := by
  dsimp only
  let E := U.energy (StepGeometry.ofRoots c₀ d R ε) i u q
  let E' := U.energy (StepGeometry.ofRoots c₀ d R ε') i u q
  let A := U.polySum turnCodes a b u q
  let A' := U.polySum turnCodes a' b u q
  let P := (polyOrders.card : ℝ) * (Fintype.card G : ℝ) * (2 * (1 + bmax + bmin⁻¹))
  have hb : 0 ≤ b := hmin.le.trans hb₁
  have hE : 0 ≤ E := energy_nonneg U hc₀ hd hu ε i q
  have hE' : 0 ≤ E' := energy_nonneg U hc₀ hd hu ε' i q
  have hA : |A| ≤ P * B := poly_sum_bound U ha hmin hb₁ hb₂ u q
  have hA' : |A'| ≤ P * B := poly_sum_bound U ha' hmin hb₁ hb₂ u q
  have hEE' : |E - E'| ≤ ((Fintype.card (EdgeOf G) : ℝ) * (4 * B)) * t := by
    rw [mul_assoc]
    exact energy_difference U hc hB ht he he' hee q
  have hAA' : |A - A'| ≤ P * t := by
    dsimp only [A, A']
    rw [poly_sum_sub U ha ha' b u q]
    exact poly_sum_bound U haa hmin hb₁ hb₂ u q
  exact exponent_algebra hb hb₂ hE hE' hA hA' hEE' hAA'

private theorem exp_factor_bound {x y A J t dist : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t)
    (hdist : 0 ≤ dist) (hx : x ≤ A) (hy : y ≤ A) (hxy : |x - y| ≤ J * t) :
    let K := Real.exp A * (1 + J)
    ‖(Real.exp x : ℂ)‖ ≤ K ∧ ‖(Real.exp y : ℂ)‖ ≤ K ∧
      ‖(Real.exp x : ℂ) - (Real.exp y : ℂ)‖ ≤ K * (dist + t) := by
  dsimp only
  have hK : Real.exp A ≤ Real.exp A * (1 + J) :=
    le_mul_of_one_le_right (Real.exp_pos A).le (by linarith)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x),
    abs_of_pos (Real.exp_pos y), ← Complex.ofReal_sub]
  refine ⟨(Real.exp_le_exp.mpr hx).trans hK, (Real.exp_le_exp.mpr hy).trans hK, ?_⟩
  calc
    _ ≤ Real.exp A * |x - y| := exp_difference hx hy
    _ ≤ Real.exp A * (J * t) := mul_le_mul_of_nonneg_left hxy (Real.exp_pos A).le
    _ = (Real.exp A * J) * t := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos A).le)
      (by linarith) ht (by positivity)

end CountTerminalEnergy

open CountTerminalEnergy in
theorem CountTerminalEnergy.proof : CountTerminalEnergy.Stmt := by
  intro n hn G _ _ U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hmin hmax
  let P := (polyOrders.card : ℝ) * (Fintype.card G : ℝ) * (2 * (1 + bmax + bmin⁻¹))
  let J := bmax * ((Fintype.card (EdgeOf G) : ℝ) * (4 * B)) + P
  have hbmax : 0 < bmax := hmin.trans_le hmax
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨Real.exp (P * B) * (1 + J), by positivity, ?_⟩
  intro b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' dist hfin f f' hReal q
  obtain ⟨hx, hy, hxy⟩ := exponent_bounds U (R := R) hc.le hB.le ht hc₀.le hd.le hu.le
    hmin hb₁ hb₂ he he' hee ha ha' haa q
  exact exp_factor_bound hJ ht ENNReal.toReal_nonneg hx hy hxy

end SigmaModel
