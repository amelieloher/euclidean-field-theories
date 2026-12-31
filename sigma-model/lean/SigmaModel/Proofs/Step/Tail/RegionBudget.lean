module

public import SigmaModel.Proofs.Step.OrbitDomination.Chart
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load
public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry
public import SigmaModel.Proofs.Exp.IntegralBase.SizeBounds

/-! The support and the Gaussian region of an old smooth term have polynomial
diameter and cardinality bounds (L1818–L1823). -/

public section

namespace SigmaModel.StepTail

open OrbitDomination

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G)

private theorem placeOf_eq (hx : x ∈ Q) :
    X.placeOf x Q = blocksOf X.g X.T X.T' Q := by
  classical
  unfold StepOn.placeOf
  exact Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hx)

/-- Every block of the transferred region is within a polynomial old-load distance. -/
theorem region_radius : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M → x ∈ Q →
      ∀ Y ∈ X.regionOf x Q,
        (X.T'.graphDist (X.T.blockOf X.g X.T' x) Y : ℝ) ≤
          C * X.M * (1 + (X.T.load X.M Q : ℝ)) := by
  obtain ⟨C, hC, hload⟩ := LoadSize.proof
  refine ⟨50 + 4 * C, by linarith, ?_⟩
  intro 𝕜 G G' _ _ _ n X x Q hg hc hM hx Y hY
  classical
  obtain ⟨Z, hZ, hd⟩ := ExpPolynomialTerms.mem_wide_distance (g := X.g) (T' := X.T') hY
  rw [placeOf_eq X x Q hx, blocksOf] at hZ
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hZ
  have hxy := ExpPolynomialTerms.block_dist_le X.T hg hc x y
  have hL := (hload G X.T X.M Q hM).2.2.2.2 x hx y hy
  let H := 1 + (X.T.load X.M Q : ℝ)
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hM' : (1 : ℝ) ≤ X.M := by exact_mod_cast hM
  have hH : 1 ≤ H := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hdiv := div_le_self (Nat.cast_nonneg (α := ℝ) (X.T.graphDist x y)) hside
  have hdivM := div_le_self (show 0 ≤ 20 * (X.M : ℝ) by positivity) hside
  have htri : (X.T'.graphDist (X.T.blockOf X.g X.T' x) Y : ℝ) ≤
      (X.T'.graphDist (X.T.blockOf X.g X.T' x) (X.T.blockOf X.g X.T' y) : ℝ) +
      (X.T'.graphDist (X.T.blockOf X.g X.T' y) Y : ℝ) := by
    exact_mod_cast ObsLoads.graphDist_triangle X.T' _ _ _
  change (X.T'.graphDist (X.T.blockOf X.g X.T' x) Y : ℝ) ≤ (50 + 4 * C) * X.M * H
  have hMH : (X.M : ℝ) ≤ X.M * H :=
    le_mul_of_one_le_right (by positivity) hH
  have hMH' : (1 : ℝ) ≤ X.M * H := hM'.trans hMH
  dsimp only [H] at hMH hMH' ⊢
  nlinarith only [htri, hxy, hd, hdiv, hdivM, hL, hMH, hMH',
    mul_nonneg hC.le (show 0 ≤ (X.M : ℝ) by positivity)]

/-- The chart readout contains the endpoints of every old graph bond. -/
theorem graph_angle_sites (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {E : Finset (EdgeOf G)} (hE : X.T.sites E ⊆ Q) :
    X.T.sites E ⊆ angleSites X x Q := by
  classical
  intro y hy
  apply free_mem_angle X x Q (hE hy)
  have hY : X.T.blockOf X.g X.T' y ∈ X.placeOf x Q :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hE hy))
  have hw : X.T.blockOf X.g X.T' y ∈ X.regionOf x Q := by
    apply ExpPolynomialTerms.mem_wide_of_graphDist hY
    simp only [ObsLoads.graphDist_self, Nat.cast_zero]
    positivity
  simp only [StepOn.free, Finset.mem_filter, near_empty X, not_false_eq_true, and_true]
  exact (Tools.step_mem_sites_iff X hg hc _ _).mpr hw

/-- Each attachment site's prediction window lies in the tested output region. -/
theorem angle_window (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hside : (X.g.side : ℝ) ≤ X.M) (y : angleSites X x Q) :
    wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' y} ⊆ X.regionOf x Q := by
  classical
  let Y := X.T.blockOf X.g X.T' y
  have hY : Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q) :=
    (Finset.mem_filter.mp y.property).2
  intro U hU
  obtain ⟨Z, hZ, hZY⟩ := (Tools.wide_mem_iff hg hc _ _ _ _).mp hY
  obtain ⟨Y', hY', hYU⟩ := (Tools.wide_mem_iff hg hc _ _ _ _).mp hU
  rw [Finset.mem_singleton.mp hY'] at hYU
  apply (Tools.wide_mem_iff hg hc _ _ _ _).mpr
  refine ⟨Z, hZ, ?_⟩
  have hh := Tools.placeDist_triangle X.T (X.g.blockPlace (X.T'.lift Z))
    (X.g.blockPlace (X.T'.lift Y)) (X.g.blockPlace (X.T'.lift U))
  linarith

/-- A finite region with all its blocks at distance at most D from an anchor lies
in a graph ball of quadratic size. -/
private theorem region_card {G : Type} [AddCommGroup G] (T : Periods G) (P : Finset G)
    (o : G) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ y ∈ P, (T.graphDist o y : ℝ) ≤ D) :
    (P.card : ℝ) ≤ (2 * D + 3) ^ 2 := by
  let R := ⌈D⌉₊
  have hs : P ⊆ ResidualWalks.graphBall T R o := by
    intro y hy
    apply (ResidualWalks.graphBall_mem T).mpr
    exact_mod_cast (h y hy).trans (Nat.le_ceil D)
  have hc := (Finset.card_le_card hs).trans (ResidualWalks.graphBall_card T R o)
  calc
    _ ≤ (2 * (R : ℝ) + 1) ^ 2 := by exact_mod_cast hc
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [R]
      linarith [Nat.ceil_lt_add_one hD]

/-- Number of cutoffs and number of scalar Gaussian variables in the common region. -/
theorem region_counts (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G)),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M → X.g.side ≤ X.M →
      1 ≤ X.big → (X.M : ℝ) ≤ X.big → x ∈ Q → X.T.sites E ⊆ Q →
      let H := 1 + (X.T.load X.M Q : ℝ)
      1 + ((angleSites X x Q).card : ℝ) + E.card ≤ C * X.big ^ 4 * H ^ 2 ∧
      1 + (Fintype.card (X.free (X.regionOf x Q) ∅ × Fin n) : ℝ) ≤
        C * X.big ^ 4 * H ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hdiam⟩ := region_radius
  obtain ⟨C₂, hC₂, hload⟩ := LoadSize.proof
  let D := (2 * C₁ + 3) ^ 2 * 21 ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 1 + D * ((n : ℝ) + 1) + 2 * C₂
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [mul_nonneg hD (show 0 ≤ (n : ℝ) + 1 by positivity)]
  refine ⟨C, hC, ?_⟩
  intro 𝕜 G G' _ _ _ X x Q E hg hc hM hside hbig hMbig hx hE H
  have hH : 1 ≤ H := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hM' : (1 : ℝ) ≤ X.M := by exact_mod_cast hM
  have hMH : 1 ≤ (X.M : ℝ) * H := one_le_mul_of_one_le_of_one_le hM' hH
  have hp := region_card X.T' (X.regionOf x Q) (X.T.blockOf X.g X.T' x)
    (C₁ * X.M * H) (by positivity) (hdiam X x Q hg hc hM hx)
  have hp' : ((X.regionOf x Q).card : ℝ) ≤ (2 * C₁ + 3) ^ 2 * (X.M : ℝ) ^ 2 * H ^ 2 := by
    refine hp.trans ?_
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hMH]
  have hblock : (X.g.block.card : ℝ) ≤ 21 ^ 2 * (X.M : ℝ) ^ 2 := by
    have h := IntegralBase.block_card_bound X hg X.g.side (Or.inl rfl)
    have h' : (X.g.block.card : ℝ) ≤ (20 * (X.g.side : ℝ) + 1) ^ 2 := by exact_mod_cast h
    refine h'.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith [show (X.g.side : ℝ) ≤ X.M by exact_mod_cast hside]
  let B := X.big ^ 4 * H ^ 2
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbig) (one_le_pow₀ hH)
  have hfree : ((X.free (X.regionOf x Q) ∅).card : ℝ) ≤ D * B := by
    have h := IntegralBase.free_card_bound X (X.regionOf x Q) ∅
    refine (Nat.cast_le.mpr h : ((X.free (X.regionOf x Q) ∅).card : ℝ) ≤ _).trans ?_
    push_cast
    calc
      _ ≤ ((2 * C₁ + 3) ^ 2 * (X.M : ℝ) ^ 2 * H ^ 2) * (21 ^ 2 * (X.M : ℝ) ^ 2) :=
        mul_le_mul hp' hblock (by positivity) (by positivity)
      _ = D * (X.M : ℝ) ^ 4 * H ^ 2 := by dsimp [D]; ring
      _ ≤ _ := by
        dsimp [B]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hMbig 4) hD) (by positivity)
  have hangle : ((angleSites X x Q).card : ℝ) ≤ D * B :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hfree
  have hEcard : (E.card : ℝ) ≤ 2 * (Q.card : ℝ) := by
    have hs : E ⊆ Q ×ˢ Finset.univ := by
      intro e he
      exact Finset.mem_product.mpr
        ⟨hE (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)), Finset.mem_univ _⟩
    have hh := Finset.card_le_card hs
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hh
    exact_mod_cast (by omega : E.card ≤ 2 * Q.card)
  have hQ := (hload G X.T X.M Q hM).2.2.2.1
  have hload' : (X.T.load X.M Q : ℝ) ≤ H ^ 2 := by
    dsimp [H]
    nlinarith [Nat.cast_nonneg (α := ℝ) (X.T.load X.M Q)]
  have hE' : (E.card : ℝ) ≤ 2 * C₂ * B := by
    refine (hEcard.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))).trans ?_
    have hm2 : (X.M : ℝ) ^ 2 ≤ X.big ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hMbig _).trans (pow_le_pow_right₀ hbig (by omega))
    dsimp [B]
    calc
      _ = 2 * C₂ * (X.M : ℝ) ^ 2 * X.T.load X.M Q := by ring
      _ ≤ _ := by
        rw [mul_assoc (2 * C₂)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hm2 hload'
          (Nat.cast_nonneg _) (by positivity)) (by positivity)
  have hdim : (Fintype.card (X.free (X.regionOf x Q) ∅ × Fin n) : ℝ) ≤ n * (D * B) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hfree (Nat.cast_nonneg _)
  simp only [show C * X.big ^ 4 * H ^ 2 = C * B by dsimp [B]; ring]
  constructor <;> dsimp only [C]
  · nlinarith only [hB, hangle, hE', mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (mul_nonneg hD (zero_le_one.trans hB))]
  · nlinarith only [hB, hdim, mul_nonneg hD (zero_le_one.trans hB),
      mul_nonneg hC₂.le (zero_le_one.trans hB)]

end SigmaModel.StepTail
