module

public import SigmaModel.Statements.Drift.Finite
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Ring

/-!
# Finite-torus energy for `DriftTorusIntegrals`

Absolute summability and regrouping of the five unmasked terms of L2181–L2186.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.DriftTorus

noncomputable section

private theorem weight_one_le {σ : ℝ} (hσ : 0 ≤ σ) (x : Site 0 0) :
    1 ≤ polyWeight σ x := by
  unfold polyWeight
  have hs := Real.sqrt_nonneg (sqNorm x)
  have ha : 1 ≤ (1 + √(sqNorm x)) ^ 3 := one_le_pow₀ (by linarith)
  have hb := Real.one_le_exp (mul_nonneg hσ hs)
  exact one_le_mul_of_one_le_of_one_le ha hb

private def affineCoef {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  if h = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0

private theorem coef_summable {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    Summable (fun r => |a p.1 p.2 r|) ∧
      Summable (fun r => |a p.1 p.2 r * affineCoef r|) := by
  obtain ⟨hσ, hb⟩ := ha p hp
  have hw (r : Fin p.2 → Site 0 0 × Site 0 0) :
      1 ≤ ∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2 := by
    exact Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (weight_one_le hσ.le _) (weight_one_le hσ.le _)
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    if p.2 = 1 then
      (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2 else 0
  have haff (r : Fin p.2 → Site 0 0 × Site 0 0) : |affineCoef r| ≤ W r := by
    by_cases h : p.2 = 1
    · simp only [affineCoef, W, h, ite_true]
      have hb' : 1 ≤ polyWeight (σ p.1 p.2) (1, 0) ^ 2 :=
        one_le_pow₀ (weight_one_le hσ.le _)
      refine (show |∑ i, dispInner (r i).1 (r i).2| ≤ ∑ i, |dispInner (r i).1 (r i).2|
        by simpa only [Real.norm_eq_abs] using
          (norm_sum_le (s := Finset.univ) (fun i => dispInner (r i).1 (r i).2))).trans ?_
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (by simpa only [h] using hb')
    · simp [affineCoef, W, h]
  have hfirst (r : Fin p.2 → Site 0 0 × Site 0 0) :
      1 ≤ (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) + W r :=
    (hw r).trans (le_add_of_nonneg_right ((abs_nonneg _).trans (haff r)))
  have hsecond (r : Fin p.2 → Site 0 0 × Site 0 0) :
      |affineCoef r| ≤
        (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) + W r :=
    (haff r).trans (le_add_of_nonneg_left (zero_le_one.trans (hw r)))
  constructor
  · refine summable_of_sum_le (c := C) (fun _ => abs_nonneg _) fun S => ?_
    refine (Finset.sum_le_sum fun r _ => ?_).trans (hb S)
    exact le_mul_of_one_le_right (abs_nonneg _) (hfirst r)
  · refine summable_of_sum_le (c := C) (fun _ => abs_nonneg _) fun S => ?_
    refine (Finset.sum_le_sum fun r _ => ?_).trans (hb S)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hsecond r) (abs_nonneg _)

private theorem tsum_finite_fibers {R I : Type} [Fintype I]
    {a : R → ℝ} (ha : Summable fun r => |a r|) (f : R → I) (v : I → ℝ) :
    Summable (fun r => a r * v (f r)) ∧
      (∑' r, a r * v (f r)) =
        ∑ i, (∑' r : {r // f r = i}, a r) * v i := by
  classical
  have hv (i : I) : |v i| ≤ ∑ j, |v j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  have hs : Summable (fun r => a r * v (f r)) :=
    (ha.mul_right (∑ i, |v i|)).of_norm_bounded fun r => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hv (f r)) (abs_nonneg _)
  refine ⟨hs, ?_⟩
  rw [← (hs.hasSum.tsum_fiberwise f).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (r : f ⁻¹' {i}) : f r = i := r.property
  simp only [h, tsum_mul_right]
  rfl

private def foldedSites {X : Type} [AddCommGroup X] (T : Periods X) (o : X)
    (g : Bool × Bool × Bool) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    Fin h → X × X :=
  fun i => (T.proj (toLattice (toPlane (T.lift o) + sqMap g (r i).1)),
    T.proj (toLattice (toPlane (T.lift o) + sqMap g (r i).2)))

private def unitGram {X : Type} [AddCommGroup X] (T : Periods X) (o : X)
    (G : X → X → ℝ) : ℝ :=
  let b := toPlane (T.lift o)
  (∑ i, (G (T.proj (toLattice (b + step 0 0 i))) (T.proj (toLattice (b + step 0 0 i))) +
    G (T.proj (toLattice (b - step 0 0 i))) (T.proj (toLattice (b - step 0 0 i))))) / 4

/-- The folded polynomial at one anchor, viewed as a function of tangent inner products. -/
def anchorPoly {X : Type} [AddCommGroup X] [Fintype X] (T : Periods X)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (p : ℕ × ℕ)
    (o : X) (G : X → X → ℝ) : ℝ :=
  (∑ g ∈ sym, ∑ v : Fin p.2 → X × X,
    (∑' r : {r // foldedSites T o g r = v}, a p.1 p.2 r) *
      ∏ i, G (v i).1 (v i).2) / sym.card -
    (∑' r, a p.1 p.2 r * affineCoef r) * unitGram T o G

theorem anchorPoly_smooth {X : Type} [AddCommGroup X] [Fintype X] (T : Periods X)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (p : ℕ × ℕ)
    (o : X) {k : WithTop ℕ∞} : ContDiff ℝ k (anchorPoly T sym a p o) := by
  unfold anchorPoly unitGram
  fun_prop

theorem anchorPoly_smul {X : Type} [AddCommGroup X] [Fintype X] (T : Periods X)
    (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) (p : ℕ × ℕ)
    (o : X) (w : ℝ) (G : X → X → ℝ) :
    anchorPoly T sym a p o (fun x y => w * G x y) = w ^ p.2 * anchorPoly T sym a p o G := by
  classical
  have hu : unitGram T o (fun x y => w * G x y) = w * unitGram T o G := by
    simp only [unitGram, ← mul_add, ← Finset.mul_sum, mul_div_assoc]
  have hp (v : Fin p.2 → X × X) :
      (∏ i, w * G (v i).1 (v i).2) = w ^ p.2 * ∏ i, G (v i).1 (v i).2 := by
    rw [Finset.prod_mul_distrib]
    simp
  have hc : (∑' r, a p.1 p.2 r * affineCoef r) * (w * unitGram T o G) =
      w ^ p.2 * ((∑' r, a p.1 p.2 r * affineCoef r) * unitGram T o G) := by
    by_cases h : p.2 = 1 <;> simp [affineCoef, h, mul_left_comm]
  have hf (g : Bool × Bool × Bool) (v : Fin p.2 → X × X) :
      (∑' r : {r // foldedSites T o g r = v}, a p.1 p.2 r) *
        (w ^ p.2 * ∏ i, G (v i).1 (v i).2) =
      w ^ p.2 * ((∑' r : {r // foldedSites T o g r = v}, a p.1 p.2 r) *
        ∏ i, G (v i).1 (v i).2) := by ring
  simp only [anchorPoly, hp, hu, hc, hf, ← Finset.mul_sum, mul_div_assoc, mul_sub]

@[expose] def spinGram {n : ℕ} {X : Type} (q : Config X n) (x y : X) : ℝ :=
  inner ℝ (q x : Amb n) (q y : Amb n)

/-- The Gram matrix of projected spins, divided by the scale of the Gram perturbation. -/
@[expose] def scaledTangentGram {X : Type} (o : X) (w : ℝ) (M : X → X → ℝ) (x y : X) : ℝ :=
  M x y - M o x - M o y - w * M o x * M o y

private theorem tangent_inner_eq {X : Type} {n : ℕ} (q : Config X n) (o x y : X) :
    inner ℝ (tang (q o : Amb n) (q x : Amb n)) (tang (q o : Amb n) (q y : Amb n)) =
      spinGram q x y - spinGram q o x * spinGram q o y := by
  have hn : ‖(q o : Amb n)‖ = 1 := by
    simp
  simp only [tang, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, spinGram]
  rw [real_inner_comm (q x : Amb n) (q o : Amb n)]
  ring

private theorem polyTermOn_gram {X : Type} [AddCommGroup X] {n h : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (o : X)
    (q : Config X n) (r : Fin h → Site 0 0 × Site 0 0) :
    let D := fun x y => spinGram q x y - spinGram q o x * spinGram q o y
    polyTermOn sym r (toPlane (T.lift o)) (T.extend q) =
      (∑ g ∈ sym, ∏ i, D (foldedSites T o g r i).1 (foldedSites T o g r i).2) /
        sym.card - affineCoef r * unitGram T o D := by
  have ho : T.proj (toLattice (toPlane (T.lift o))) = o := by
    rw [LocSiteSums.toLattice_toPlane, T.proj_lift]
  have hd (b c : Site 0 0) :
      inner ℝ (tangAt (T.extend q) (toPlane (T.lift o)) b)
        (tangAt (T.extend q) (toPlane (T.lift o)) c) =
      spinGram q (T.proj (toLattice b)) (T.proj (toLattice c)) -
        spinGram q o (T.proj (toLattice b)) * spinGram q o (T.proj (toLattice c)) := by
    simp only [tangAt, Periods.extend, ho, tangent_inner_eq]
  have hu : unitSquare (T.extend q) (toPlane (T.lift o)) =
      unitGram T o (fun x y => spinGram q x y - spinGram q o x * spinGram q o y) := by
    simp only [unitSquare, unitGram, ← real_inner_self_eq_norm_sq, hd]
  simp only [polyTermOn, hu, hd, foldedSites, affineCoef]
  split_ifs <;> simp

private theorem anchorPoly_eq_tsum {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (o : X) (q : Config X n) :
    let D := fun x y => spinGram q x y - spinGram q o x * spinGram q o y
    (∑' r, a p.1 p.2 r * polyTermOn sym r (toPlane (T.lift o)) (T.extend q)) =
      anchorPoly T sym a p o D := by
  classical
  intro D
  obtain ⟨habs, haff⟩ := coef_summable ha p hp
  let v (z : Fin p.2 → X × X) := ∏ i, D (z i).1 (z i).2
  have hfold (g : Bool × Bool × Bool) := tsum_finite_fibers habs (foldedSites T o g) v
  have hs : Summable (fun r =>
      (∑ g ∈ sym, a p.1 p.2 r * v (foldedSites T o g r)) / (sym.card : ℝ)) :=
    (summable_sum (s := sym) fun g _ => (hfold g).1).div_const _
  have hsub : Summable (fun r => (a p.1 p.2 r * affineCoef r) * unitGram T o D) :=
    (haff.of_abs).mul_right _
  simp only [polyTermOn_gram, mul_sub, ← mul_div_assoc, Finset.mul_sum, ← mul_assoc]
  change (∑' r, ((∑ g ∈ sym, a p.1 p.2 r * v (foldedSites T o g r)) / (sym.card : ℝ) -
    (a p.1 p.2 r * affineCoef r) * unitGram T o D)) = _
  rw [hs.tsum_sub hsub, tsum_div_const, tsum_mul_right,
    Summable.tsum_finsetSum (fun g _ => (hfold g).1)]
  unfold anchorPoly
  congr 2
  exact Finset.sum_congr rfl fun g _ => (hfold g).2

/-- The finite-torus expression for the formal energy in terms of its Gram matrix. -/
theorem energy_eq_gram {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (q : Config X n) (t : ℝ) :
    driftFormalEnergy T sym κ a q t =
      (∑ x, ∑ y, foldKernel T.lift T.proj (convKer κ) x y * spinGram q x y) / 2 +
      ∑ p ∈ polyOrders, t ^ (1 + p.1 - p.2) * ∑ o : X,
        anchorPoly T sym a p o
          (fun x y => spinGram q x y - spinGram q o x * spinGram q o y) := by
  unfold driftFormalEnergy
  dsimp only
  apply congrArg ((∑ x, ∑ y, foldKernel T.lift T.proj (convKer κ) x y *
    spinGram q x y) / 2 + ·)
  exact Finset.sum_congr rfl fun p hp => congrArg (t ^ (1 + p.1 - p.2) * ·)
    (Finset.sum_congr rfl fun o _ => anchorPoly_eq_tsum T sym a ha p hp o q)

theorem continuous_energy {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (t : ℝ) : Continuous (fun q : Config X n => driftFormalEnergy T sym κ a q t) := by
  simp_rw [energy_eq_gram T sym κ a ha]
  have hGram (o : X) : Continuous (fun q : Config X n => fun x y =>
      spinGram q x y - spinGram q o x * spinGram q o y) := by
    unfold spinGram
    fun_prop
  have hP (p : ℕ × ℕ) (o : X) : Continuous (fun q : Config X n => anchorPoly T sym a p o
      (fun x y => spinGram q x y - spinGram q o x * spinGram q o y)) :=
    (anchorPoly_smooth T sym a p o (k := 0)).continuous.comp (hGram o)
  apply Continuous.add
  · unfold spinGram
    fun_prop
  · exact continuous_finsetSum _ (fun p _ =>
      continuous_const.mul (continuous_finsetSum _ (fun o _ => hP p o)))

theorem energy_rotate {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config X n) (t : ℝ) :
    driftFormalEnergy T sym κ a (rotConfig g q) t = driftFormalEnergy T sym κ a q t := by
  simp only [energy_eq_gram T sym κ a ha, spinGram, rotConfig, rotSpin, g.inner_map_map]

/-- The linear kinetic expression on a Gram matrix. -/
@[expose] def kineticGram {X : Type} [Fintype X] (K M : X → X → ℝ) : ℝ :=
  (∑ x, ∑ y, K x y * M x y) / 2

theorem kineticGram_smooth {X : Type} [Fintype X] (K : X → X → ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (kineticGram K) := by
  unfold kineticGram
  fun_prop

theorem kineticGram_shift {X : Type} [Fintype X] {n : ℕ} (K : X → X → ℝ)
    (hrow : ∀ x, ∑ y, K x y = 0) (hcol : ∀ y, ∑ x, K x y = 0)
    (u : X → Amb n) (e : Amb n) :
    kineticGram K (fun x y => inner ℝ (u x - e) (u y - e)) =
      kineticGram K (fun x y => inner ℝ (u x) (u y)) := by
  unfold kineticGram
  simp only [inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  have hr (f : X → ℝ) : (∑ x, ∑ y, K x y * f x) = 0 := by
    simp only [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have hc (f : X → ℝ) : (∑ x, ∑ y, K x y * f y) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  rw [hr, hc, hr]
  simp

theorem energy_eq_scaled {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (q : Config X n) (t w : ℝ) (M : X → X → ℝ)
    (hg : ∀ x y, spinGram q x y = 1 + w * M x y) :
    let K := foldKernel T.lift T.proj (convKer κ)
    driftFormalEnergy T sym κ a q t =
      kineticGram K (spinGram q) +
      ∑ p ∈ polyOrders, (t ^ (1 + p.1 - p.2) * w ^ p.2) *
        ∑ o : X, anchorPoly T sym a p o (scaledTangentGram o w M) := by
  intro K
  rw [energy_eq_gram T sym κ a ha]
  change kineticGram K (spinGram q) + _ = _
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have h (o : X) : (fun x y => spinGram q x y - spinGram q o x * spinGram q o y) =
      (fun x y => w * scaledTangentGram o w M x y) := by
    funext x y
    rw [hg, hg, hg, scaledTangentGram]
    ring
  simp_rw [h, anchorPoly_smul, ← Finset.mul_sum, mul_assoc]

theorem kineticGram_scaled {X : Type} [Fintype X] (K : X → X → ℝ)
    (hrow : ∀ x, ∑ y, K x y = 0) (w : ℝ) (M : X → X → ℝ) :
    kineticGram K (fun x y => 1 + w * M x y) = w * kineticGram K M := by
  unfold kineticGram
  simp only [mul_add, mul_one, Finset.sum_add_distrib, hrow, zero_add]
  simp only [mul_left_comm (K _ _) w, ← Finset.mul_sum, mul_div_assoc]

/-- Continuous ambient extension of the formal energy on the product of spheres. -/
def ambientEnergy {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ)
    (a : PolyCoef) (t : ℝ) (q : X → Amb n) : ℝ :=
  kineticGram (foldKernel T.lift T.proj (convKer κ)) (fun x y => inner ℝ (q x) (q y)) +
    ∑ p ∈ polyOrders, t ^ (1 + p.1 - p.2) * ∑ o : X,
      anchorPoly T sym a p o (fun x y => inner ℝ (q x) (q y) -
        inner ℝ (q o) (q x) * inner ℝ (q o) (q y))

theorem ambientEnergy_eq {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (q : Config X n) (t : ℝ) :
    ambientEnergy T sym κ a t (fun x => (q x : Amb n)) = driftFormalEnergy T sym κ a q t := by
  rw [energy_eq_gram T sym κ a ha]
  rfl

theorem continuous_ambientEnergy {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ)
    (a : PolyCoef) (t : ℝ) : Continuous (ambientEnergy (n := n) T sym κ a t) := by
  have h (p : ℕ × ℕ) (o : X) : Continuous (fun q : X → Amb n =>
      anchorPoly T sym a p o (fun x y => inner ℝ (q x) (q y) -
        inner ℝ (q o) (q x) * inner ℝ (q o) (q y))) :=
    (anchorPoly_smooth T sym a p o (k := 0)).continuous.comp (by fun_prop)
  unfold ambientEnergy
  exact ((kineticGram_smooth _ (k := 0)).continuous.comp (by fun_prop)).add
    (continuous_finsetSum _ (fun p _ =>
      continuous_const.mul (continuous_finsetSum _ (fun o _ => h p o))))

end

end SigmaModel.DriftTorus
