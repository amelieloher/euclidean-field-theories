module

public import SigmaModel.Proofs.Drift.Finite.PartitionJets
public import SigmaModel.Proofs.Drift.Finite.PartitionWeights

/-! # Uniform energy and surface jets for DriftPartitionCoeffBounds, L2467–L2470 -/

public section

open Finset

namespace SigmaModel.DriftFinite

noncomputable section

private abbrev Symmetry := Bool × Bool × Bool

@[expose] def shiftedSite {V : Type} [AddCommGroup V] (T : Periods V) (o : V)
    (x : Site 0 0) : V :=
  T.proj (toLattice (toPlane (T.lift o) + x))

@[expose] def foldedPairs {V : Type} [AddCommGroup V] (T : Periods V) (o : V)
    (g : Bool × Bool × Bool) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    Fin h → V × V :=
  fun i => (shiftedSite T o (sqMap g (r i).1), shiftedSite T o (sqMap g (r i).2))

@[expose] def pairWeights {V : Type} [AddCommGroup V] (T : Periods V) (a : PolyCoef)
    (p : ℕ × ℕ) (o : V) (g : Bool × Bool × Bool) (l : Fin p.2 → V × V) : ℝ :=
  ∑' r : {r // foldedPairs T o g r = l}, a p.1 p.2 r

private theorem pairWeights_bound {V : Type} [AddCommGroup V] [Fintype V] (T : Periods V)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : V) (g : Symmetry) :
    (∑ l, |pairWeights T a p o g l|) ≤ K :=
  fold_norm_bound (unweighted_poly_sums ha p hp) (foldedPairs T o g)

@[expose] def chartPairPower {n : ℕ} {V : Type} (v : V → Amb n) (o : V)
    (j : ℕ) {h : ℕ} (l : Fin h → V × V) (t : ℝ) : ℝ :=
  t ^ j * tangentProduct (v o, fun i => (v (l i).1, v (l i).2)) t

private theorem chartPairPower_smooth {n : ℕ} {V : Type} (v : V → Amb n) (o : V)
    (j : ℕ) {h : ℕ} (l : Fin h → V × V) {k : ℕ∞} :
    ContDiff ℝ k (chartPairPower v o j l) :=
  tangentProduct_path_smooth j _

@[expose] def chartAnchorAverage {V : Type} [AddCommGroup V] [Fintype V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (p : ℕ × ℕ) (o : V) (v : V → Amb n) (t : ℝ) : ℝ :=
  (∑ g : Bool × Bool × Bool, ∑ l, pairWeights T a p o g l * chartPairPower v o p.1 l t) / 8

private theorem anchorAverage_smooth {V : Type} [AddCommGroup V] [Fintype V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (p : ℕ × ℕ) (o : V) (v : V → Amb n) {k : ℕ∞} :
    ContDiff ℝ k (chartAnchorAverage T a p o v) := by
  unfold chartAnchorAverage
  apply ContDiff.div_const
  exact ContDiff.sum fun g _ => ContDiff.sum fun l _ =>
    contDiff_const.mul (chartPairPower_smooth v o _ l)

private theorem orders_bounds {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    p.1 ≤ 2 ∧ p.2 ≤ 3 := by
  rcases p with ⟨j,h⟩
  simp [polyOrders, Prod.mk.injEq] at hp
  omega

private theorem anchorAverage_bound {V : Type} [AddCommGroup V] [Fintype V] {n : ℕ}
    (T : Periods V) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : V) (v : V → Amb n) (k : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (hjet : ∀ l : Fin p.2 → V × V, |iteratedDeriv k (chartPairPower v o p.1 l) 0| ≤ B) :
    |iteratedDeriv k (chartAnchorAverage T a p o v) 0| ≤ K * B := by
  unfold chartAnchorAverage
  rw [iteratedDeriv_div_const, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).2
  have hg (g : Symmetry) :
      |iteratedDeriv k (fun t => ∑ l, pairWeights T a p o g l * chartPairPower v o p.1 l t) 0|
        ≤ K * B := by
    refine (abs_iteratedDeriv_sum_le univ _ _ (fun l _ =>
      contDiff_const.mul (chartPairPower_smooth v o p.1 l)) _ (fun l _ =>
        abs_iteratedDeriv_const_mul_le k _ _ (chartPairPower_smooth v o p.1 l) (hjet l))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (pairWeights_bound T ha p hp o g) hB
  refine (abs_iteratedDeriv_sum_le univ _ _ (fun g _ =>
    ContDiff.sum fun l _ => contDiff_const.mul (chartPairPower_smooth v o p.1 l)) _
      (fun g _ => hg g)).trans_eq ?_
  simp [Symmetry, mul_comm]

@[expose] def affineWeight (a : PolyCoef) (p : ℕ × ℕ) : ℝ :=
  ∑' r, a p.1 p.2 r * (if p.2 = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0)

private theorem affineWeight_bound {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) (hK : 0 ≤ K) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    |affineWeight a p| ≤ K := by
  unfold affineWeight
  by_cases h : p.2 = 1
  · simpa only [ite_eq_left h] using (absolute_affine_sum_bound ha p hp h).2
  · simpa [h] using hK

@[expose] def chartUnit {V : Type} [AddCommGroup V] {n : ℕ}
    (T : Periods V) (j : ℕ) (o : V) (v : V → Amb n) (t : ℝ) : ℝ :=
  (∑ i : Fin 2, (chartPairPower v o j (fun _ : Fin 1 =>
      (shiftedSite T o (step 0 0 i), shiftedSite T o (step 0 0 i))) t +
    chartPairPower v o j (fun _ : Fin 1 =>
      (shiftedSite T o (-step 0 0 i), shiftedSite T o (-step 0 0 i))) t)) / 4

private theorem chartUnit_smooth {V : Type} [AddCommGroup V] {n : ℕ} (T : Periods V)
    (j : ℕ) (o : V) (v : V → Amb n) {k : ℕ∞} :
    ContDiff ℝ k (chartUnit T j o v) := by
  unfold chartUnit
  apply ContDiff.div_const
  exact ContDiff.sum fun _ _ =>
    (chartPairPower_smooth v o j _).add (chartPairPower_smooth v o j _)

private theorem chartUnit_bound {V : Type} [AddCommGroup V] {n : ℕ}
    (T : Periods V) (j k : ℕ) (o : V) (v : V → Amb n) (B : ℝ)
    (hjet : ∀ l : Fin 1 → V × V, |iteratedDeriv k (chartPairPower v o j l) 0| ≤ B) :
    |iteratedDeriv k (chartUnit T j o v) 0| ≤ B := by
  unfold chartUnit
  rw [iteratedDeriv_div_const, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  have hd (l₁ l₂ : Fin 1 → V × V) :
      |iteratedDeriv k (fun t => chartPairPower v o j l₁ t + chartPairPower v o j l₂ t) 0| ≤
        B + B := by
    rw [iteratedDeriv_fun_add (chartPairPower_smooth v o j l₁).contDiffAt
      (chartPairPower_smooth v o j l₂).contDiffAt]
    exact (abs_add_le _ _).trans (add_le_add (hjet l₁) (hjet l₂))
  refine (abs_iteratedDeriv_sum_le univ _ _ (fun i _ =>
    (chartPairPower_smooth v o j _).add (chartPairPower_smooth v o j _)) _
      (fun i _ => hd _ _)).trans_eq ?_
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

@[expose] def chartAnchor {V : Type} [AddCommGroup V] [Fintype V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (p : ℕ × ℕ) (o : V) (v : V → Amb n) (t : ℝ) : ℝ :=
  chartAnchorAverage T a p o v t - affineWeight a p * chartUnit T p.1 o v t

private theorem chartAnchor_smooth {V : Type} [AddCommGroup V] [Fintype V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (p : ℕ × ℕ) (o : V) (v : V → Amb n) {k : ℕ∞} :
    ContDiff ℝ k (chartAnchor T a p o v) :=
  (anchorAverage_smooth T a p o v).sub (contDiff_const.mul (chartUnit_smooth T p.1 o v))

private theorem chartAnchor_bound {V : Type} [AddCommGroup V] [Fintype V] {n : ℕ}
    (T : Periods V) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (hK : 0 ≤ K) (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : V)
    (v : V → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) (k : ℕ) (hk : k ≤ 2) (B : ℝ) (hB : 0 ≤ B)
    (hjet : ∀ (h j k : ℕ), h ≤ 3 → j ≤ 2 → k ≤ 2 →
      ∀ (u : Amb n) (w : Fin h → Amb n × Amb n), ‖u‖ ≤ 1 →
        (∀ i, ‖(w i).1‖ ≤ 1 ∧ ‖(w i).2‖ ≤ 1) →
      |iteratedDeriv k (fun t => t ^ j * tangentProduct (u,w) t) 0| ≤ B) :
    |iteratedDeriv k (chartAnchor T a p o v) 0| ≤ K * B + K * B := by
  have hj (h : ℕ) (hh : h ≤ 3) (l : Fin h → V × V) :
      |iteratedDeriv k (chartPairPower v o p.1 l) 0| ≤ B :=
    hjet h p.1 k hh (orders_bounds hp).1 hk _ _ (hv o) (fun i => ⟨hv _, hv _⟩)
  unfold chartAnchor
  rw [iteratedDeriv_fun_sub (anchorAverage_smooth T a p o v).contDiffAt
    (contDiff_const.mul (chartUnit_smooth T p.1 o v)).contDiffAt]
  have hs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le x y
  refine (hs _ _).trans (add_le_add
    (anchorAverage_bound T ha p hp o v k B hB (hj _ (orders_bounds hp).2)) ?_)
  have he := abs_iteratedDeriv_const_mul_le k (affineWeight a p) _
    (chartUnit_smooth T p.1 o v) (chartUnit_bound T p.1 k o v B (hj 1 (by decide)))
  exact he.trans (mul_le_mul_of_nonneg_right (affineWeight_bound ha hK p hp) hB)

@[expose] def chartKinetic {V : Type} [Fintype V] {n : ℕ} (K : Matrix V V ℝ)
    (v : V → Amb n) (t : ℝ) : ℝ :=
  (∑ x, ∑ y, K x y * scaledChord (v x) (v y) t) / 2

private theorem chartKinetic_smooth {V : Type} [Fintype V] {n : ℕ} (K : Matrix V V ℝ)
    (v : V → Amb n) {k : ℕ∞} : ContDiff ℝ k (chartKinetic K v) := by
  unfold chartKinetic
  exact (ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
    contDiff_const.mul (chord_path_smooth (v x) (v y))).div_const 2

private theorem chartKinetic_bound {V : Type} [Fintype V] {n : ℕ} (K : Matrix V V ℝ)
    (v : V → Amb n) (k : ℕ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : ∀ x, ∑ y, |K x y| ≤ D)
    (hjet : ∀ x y, |iteratedDeriv k (scaledChord (v x) (v y)) 0| ≤ C) :
    |iteratedDeriv k (chartKinetic K v) 0| ≤ (Fintype.card V : ℝ) * (D * C) := by
  unfold chartKinetic
  rw [iteratedDeriv_div_const, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hd (x : V) :
      |iteratedDeriv k (fun t => ∑ y, K x y * scaledChord (v x) (v y) t) 0| ≤ D * C := by
    refine (abs_iteratedDeriv_sum_le univ _ _ (fun y _ =>
      contDiff_const.mul (chord_path_smooth (v x) (v y))) _
      (fun y _ => abs_iteratedDeriv_const_mul_le k _ _ (chord_path_smooth _ _) (hjet x y))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hK x) hC
  refine (div_le_div_of_nonneg_right (abs_iteratedDeriv_sum_le univ _ _ (fun x _ =>
      ContDiff.sum fun y _ => contDiff_const.mul (chord_path_smooth (v x) (v y)))
        _ (fun x _ => hd x)) (by norm_num)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact div_le_self (by positivity) (by norm_num)

@[expose] def chartPolynomial {V : Type} [Fintype V] [AddCommGroup V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (v : V → Amb n) (b t : ℝ) : ℝ :=
  ∑ p ∈ polyOrders, b ^ (1 + p.1 - p.2) * ∑ x, chartAnchor T a p x v t

private theorem chartPolynomial_smooth {V : Type} [Fintype V] [AddCommGroup V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (v : V → Amb n) (b : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (chartPolynomial T a v b) := by
  unfold chartPolynomial
  exact ContDiff.sum fun p _ => contDiff_const.mul
    (ContDiff.sum fun x _ => chartAnchor_smooth T a p x v)

private theorem chartPolynomial_bound {V : Type} [Fintype V] [AddCommGroup V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (v : V → Amb n) (b : ℝ) (hb : |b| ≤ 1) (k : ℕ)
    {D : ℝ} (hD : 0 ≤ D)
    (hjet : ∀ p ∈ polyOrders, ∀ x, |iteratedDeriv k (chartAnchor T a p x v) 0| ≤ D) :
    |iteratedDeriv k (chartPolynomial T a v b) 0| ≤ (Fintype.card V : ℝ) * (5 * D) := by
  unfold chartPolynomial
  have hd (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      |iteratedDeriv k (fun t => b ^ (1 + p.1 - p.2) * ∑ x, chartAnchor T a p x v t) 0| ≤
        (Fintype.card V : ℝ) * D := by
    have hs := abs_iteratedDeriv_sum_le univ _ _ (fun x _ => chartAnchor_smooth T a p x v)
      (fun _ => D) (fun x _ => hjet p hp x)
    rw [sum_const, card_univ, nsmul_eq_mul] at hs
    have hc : |b ^ (1 + p.1 - p.2)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hb
    exact (abs_iteratedDeriv_const_mul_le k _ _
      (ContDiff.sum fun x _ => chartAnchor_smooth T a p x v) hs).trans
        (mul_le_of_le_one_left (by positivity) hc)
  refine (abs_iteratedDeriv_sum_le polyOrders _ _ (fun p _ =>
    contDiff_const.mul (ContDiff.sum fun x _ => chartAnchor_smooth T a p x v))
      _ hd).trans_eq ?_
  rw [sum_const, show polyOrders.card = 5 by decide, nsmul_eq_mul]
  push_cast
  ring

@[expose] def chartArea {I : Type} [Fintype I] {n : ℕ} (u : I → Amb n) (t : ℝ) : ℝ :=
  -(∑ i, areaLog (t * ‖u i‖ ^ 2)) / 2

private theorem chartArea_smooth {I : Type} [Fintype I] {n : ℕ} (u : I → Amb n) {k : ℕ∞} :
    ContDiff ℝ k (chartArea u) := by
  unfold chartArea
  exact (ContDiff.sum fun i _ => area_path_smooth (u i)).neg.div_const 2

private theorem chartArea_bound {I : Type} [Fintype I] {n : ℕ} (u : I → Amb n) (k : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hjet : ∀ i, |iteratedDeriv k (fun t => areaLog (t * ‖u i‖^2)) 0| ≤ C) :
    |iteratedDeriv k (chartArea u) 0| ≤ (Fintype.card I : ℝ) * C := by
  unfold chartArea
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_neg, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := abs_iteratedDeriv_sum_le univ _ _ (fun i _ => area_path_smooth (u i)) _
    (fun i _ => hjet i)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  exact (div_le_div_of_nonneg_right h (by norm_num)).trans
    (div_le_self (by positivity) (by norm_num))

@[expose] def chartPhase {V I : Type} [Fintype V] [Fintype I] [AddCommGroup V] {n : ℕ}
    (T : Periods V) (K : Matrix V V ℝ) (a : PolyCoef)
    (v : V → Amb n) (u : I → Amb n) (b t : ℝ) : ℝ :=
  -chartKinetic K v t - chartPolynomial T a v b t + b * chartArea u t

theorem chartPhase_jets (n : ℕ) (D K₀ : ℝ) (hD : 0 ≤ D) (hK₀ : 0 ≤ K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V I : Type} [Fintype V] [Fintype I] [AddCommGroup V],
      Fintype.card I ≤ Fintype.card V → ∀ (T : Periods V) (K : Matrix V V ℝ),
      (∀ x, ∑ y, |K x y| ≤ D) →
      ∀ (v : V → Amb n) (u : I → Amb n), (∀ x, ‖v x‖ ≤ 1) → (∀ i, ‖u i‖ ≤ 1) →
      ∀ (b : ℝ), |b| ≤ 1 → ∀ (a : PolyCoef) (σ : ℕ → ℕ → ℝ), CoefBound a σ K₀ →
      ∀ (k : ℕ), k ≤ 2 →
      |iteratedDeriv k (chartPhase T K a v u b) 0| ≤ C * (Fintype.card V : ℝ) := by
  obtain ⟨C₁, hC₁, hc⟩ := chord_jets n
  obtain ⟨C₂, hC₂, ht⟩ := tangent_product_jets n
  obtain ⟨C₃, hC₃, hj⟩ := area_jets n
  let C := D * C₁ + 5 * (K₀ * C₂ + K₀ * C₂) + C₃ + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro V I _ _ _ hcard T K hK v u hv hu b hb a σ ha k hk
  have h₁ := chartKinetic_bound K v k C₁ D hC₁ hD hK (fun x y => hc k hk _ _ (hv x) (hv y))
  have h₂ := chartPolynomial_bound T a v b hb k (by positivity)
    (fun p hp x => chartAnchor_bound T ha hK₀ p hp x v hv k hk C₂ hC₂ ht)
  have h₃ := chartArea_bound u k hC₃ (fun i => hj k hk (u i) (hu i))
  have h₃' := (abs_iteratedDeriv_const_mul_le k b _ (chartArea_smooth u) h₃).trans
    (mul_le_of_le_one_left (by positivity) hb)
  have hc' : (Fintype.card I : ℝ) * C₃ ≤ (Fintype.card V : ℝ) * C₃ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC₃
  have hsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le x y
  unfold chartPhase
  rw [iteratedDeriv_fun_add ((chartKinetic_smooth K v).neg.sub
    (chartPolynomial_smooth T a v b)).contDiffAt
      (contDiff_const.mul (chartArea_smooth u)).contDiffAt,
    iteratedDeriv_fun_sub (chartKinetic_smooth K v).neg.contDiffAt
      (chartPolynomial_smooth T a v b).contDiffAt, iteratedDeriv_fun_neg]
  have h₁' : |-iteratedDeriv k (chartKinetic K v) 0| ≤ (Fintype.card V : ℝ) * (D * C₁) := by
    simpa only [abs_neg] using h₁
  refine (abs_add_le _ _).trans (add_le_add
    ((hsub _ _).trans (add_le_add h₁' h₂)) (h₃'.trans hc')) |>.trans ?_
  dsimp [C]
  nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

end
end SigmaModel.DriftFinite
