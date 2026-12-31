module

public import SigmaModel.Statements.Step.Poly

/-!
# Weighted coefficient families for the formal step
L1943, L1962, L1970–L1986. The norm of a collected coefficient family is controlled
by the coefficient norm of the series, including the affine compensation.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

theorem weight_nonneg (σ : ℝ) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    0 ≤ pairWeight σ r := by
  have hw : ∀ r, 0 ≤ polyWeight σ r := fun r => by unfold polyWeight; positivity
  unfold pairWeight
  refine add_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (hw _) (hw _)) ?_
  split_ifs <;> positivity

theorem bound_nonneg {σ N : ℝ} {h : ℕ} {a : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (ha : FamilyLe σ N a) : 0 ≤ N := by
  simpa using ha ∅

theorem bound_zero (σ : ℝ) (h : ℕ) : FamilyLe σ 0
    (0 : (Fin h → Site 0 0 × Site 0 0) → ℝ) := by
  intro S
  simp

theorem bound_mono {σ N M : ℝ} {h : ℕ} {a : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (ha : FamilyLe σ N a) (hNM : N ≤ M) : FamilyLe σ M a :=
  fun S => (ha S).trans hNM

theorem bound_add {σ N M : ℝ} {h : ℕ}
    {a b : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (ha : FamilyLe σ N a) (hb : FamilyLe σ M b) :
    FamilyLe σ (N + M) (a + b) := by
  intro S
  calc
    _ ≤ ∑ r ∈ S, (|a r| + |b r|) * pairWeight σ r := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (weight_nonneg _ _)
    _ ≤ N + M := by
      simpa only [add_mul, Finset.sum_add_distrib] using add_le_add (ha S) (hb S)

theorem bound_neg {σ N : ℝ} {h : ℕ} {a : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (ha : FamilyLe σ N a) : FamilyLe σ N (-a) := fun S => by
  simpa only [Pi.neg_apply, abs_neg] using ha S

theorem bound_sub {σ N M : ℝ} {h : ℕ}
    {a b : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (ha : FamilyLe σ N a) (hb : FamilyLe σ M b) :
    FamilyLe σ (N + M) (a - b) := by
  rw [sub_eq_add_neg]
  exact bound_add ha (bound_neg hb)

/-! ### Collecting the coefficients of one degree -/

/-- The weight of a monomial in the scalar-product alphabet. -/
noncomputable def monomialWeight (ω : Leg Lattice Lattice → ℝ)
    (m : Sym2 (Leg Lattice Lattice) →₀ ℕ) : ℝ :=
  m.prod fun s k => letterWeight ω s ^ k

theorem monomialWeight_add (ω : Leg Lattice Lattice → ℝ)
    (m m' : Sym2 (Leg Lattice Lattice) →₀ ℕ) :
    monomialWeight ω (m + m') = monomialWeight ω m * monomialWeight ω m' := by
  unfold monomialWeight
  exact Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add ..)

theorem monomialWeight_nonneg (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 ≤ ω a)
    (m : Sym2 (Leg Lattice Lattice) →₀ ℕ) : 0 ≤ monomialWeight ω m := by
  unfold monomialWeight Finsupp.prod
  apply Finset.prod_nonneg
  intro s _
  induction s using Sym2.ind with
  | _ a b => exact pow_nonneg (mul_nonneg (hω a) (hω b)) _

theorem monomialWeight_pairs (ω : Leg Lattice Lattice → ℝ) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) :
    monomialWeight ω (pairMonomial r) = ∏ i,
      ω (.out (toLattice (r i).1)) * ω (.out (toLattice (r i).2)) := by
  unfold pairMonomial
  have key (s : Finset (Fin h)) :
      monomialWeight ω (∑ i ∈ s,
        Finsupp.single (s(.out (toLattice (r i).1), .out (toLattice (r i).2))) 1) =
        ∏ i ∈ s, ω (.out (toLattice (r i).1)) * ω (.out (toLattice (r i).2)) := by
    induction s using Finset.induction_on with
    | empty => simp [monomialWeight]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, monomialWeight_add, ih]
      simp [monomialWeight, Finsupp.prod_single_index, letterWeight]
  exact key Finset.univ

/-- Passing to lists of ordered pairs preserves a coefficient bound, up to the
factor in the comparison of the two weights. -/
theorem family_of_norm {σ N K : ℝ} {h : ℕ} {F : Gram Lattice Lattice}
    {ω : Leg Lattice Lattice → ℝ} (hK : 0 ≤ K) (hF : F.NormLe ω N)
    (hw : ∀ r : Fin h → Site 0 0 × Site 0 0,
      pairWeight σ r ≤ K * monomialWeight ω (pairMonomial r)) :
    FamilyLe σ (K * N) (coefFamily h F) := by
  intro S
  let T := S.image pairMonomial
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := T) (g := pairMonomial) (fun r hr => Finset.mem_image_of_mem _ hr)]
  have fiber (m : Sym2 (Leg Lattice Lattice) →₀ ℕ) :
      ∑ r ∈ S with pairMonomial r = m, |coefFamily h F r| * pairWeight σ r ≤
        K * (|MvPowerSeries.coeff m F| * monomialWeight ω m) := by
    let E := {r : Fin h → Site 0 0 × Site 0 0 | pairMonomial r = m}
    let k := E.ncard
    have hu : ∀ r ∈ S.filter (fun r => pairMonomial r = m),
        |coefFamily h F r| * pairWeight σ r ≤
          |MvPowerSeries.coeff m F| / k * (K * monomialWeight ω m) := by
      intro r hr
      have hrm := (Finset.mem_filter.mp hr).2
      rw [coefFamily, hrm, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg k))
      simpa only [hrm] using hw r
    have hsum := Finset.sum_le_card_nsmul _ _ _ hu
    simp only [nsmul_eq_mul] at hsum
    by_cases hk : k = 0
    · rw [hk, Nat.cast_zero, div_zero, zero_mul, mul_zero] at hsum
      exact hsum.trans (mul_nonneg hK (mul_nonneg (abs_nonneg _)
        (monomialWeight_nonneg _ hF.1 _)))
    · have hsub : (↑(S.filter (fun r => pairMonomial r = m)) : Set _) ⊆ E :=
        fun r hr => (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      have hcard := Set.ncard_le_ncard hsub (Set.finite_of_ncard_ne_zero hk)
      rw [Set.ncard_coe_finset] at hcard
      refine hsum.trans ?_
      have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      calc
        _ ≤ (k : ℝ) * (|MvPowerSeries.coeff m F| / k *
            (K * monomialWeight ω m)) := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
            (mul_nonneg (div_nonneg (abs_nonneg _) hk'.le)
              (mul_nonneg hK (monomialWeight_nonneg _ hF.1 _)))
        _ = _ := by field_simp
  refine (Finset.sum_le_sum fun m _ => fiber m).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hF.2 T) hK

theorem coefFamily_sub (h : ℕ) (F H : Gram Lattice Lattice) :
    coefFamily h (F - H) = coefFamily h F - coefFamily h H := by
  funext r
  simp [coefFamily, sub_div]

theorem coefFamily_add (h : ℕ) (F H : Gram Lattice Lattice) :
    coefFamily h (F + H) = coefFamily h F + coefFamily h H := by
  funext r
  simp [coefFamily, add_div]

theorem coefFamily_smul (h : ℕ) (b : ℝ) (F : Gram Lattice Lattice) :
    coefFamily h (b • F) = b • coefFamily h F := by
  funext r
  simp [coefFamily, mul_div_assoc]

theorem polyWeight_ge_one {σ : ℝ} (hσ : 0 ≤ σ) (r : Site 0 0) :
    1 ≤ polyWeight σ r := by
  unfold polyWeight
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm r)]))
    (Real.one_le_exp (by positivity))

theorem affineWeight_le {σ : ℝ} (hσ : 0 ≤ σ) (r : Fin 1 → Site 0 0 × Site 0 0) :
    |dispInner (r 0).1 (r 0).2| ≤ pairWeight σ r := by
  unfold pairWeight
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, ite_true]
  refine le_add_of_nonneg_of_le (mul_nonneg (by unfold polyWeight; positivity)
    (by unfold polyWeight; positivity)) ?_
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (polyWeight_ge_one hσ _))

theorem affine_abs_summable {σ N : ℝ} {F : Gram Lattice Lattice}
    (hσ : 0 ≤ σ) (hF : FamilyLe σ N (coefFamily 1 F)) :
    Summable (fun r : Fin 1 → Site 0 0 × Site 0 0 =>
      |coefFamily 1 F r * dispInner (r 0).1 (r 0).2|) := by
  refine summable_of_sum_le (c := N) (fun _ => abs_nonneg _) (fun S => ?_)
  refine (Finset.sum_le_sum fun r _ => ?_).trans (hF S)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (affineWeight_le hσ r) (abs_nonneg _)

theorem affine_bound {σ N : ℝ} {F : Gram Lattice Lattice}
    (hσ : 0 ≤ σ) (hF : FamilyLe σ N (coefFamily 1 F)) : |affineCoef F| ≤ N := by
  have hs := affine_abs_summable hσ hF
  refine (norm_tsum_le_tsum_norm (f := fun r : Fin 1 → Site 0 0 × Site 0 0 =>
    coefFamily 1 F r * dispInner (r 0).1 (r 0).2) (by
      simpa only [Real.norm_eq_abs] using hs)).trans ?_
  simp only [Real.norm_eq_abs]
  apply hs.tsum_le_of_sum_le
  intro S
  refine (Finset.sum_le_sum fun r _ => ?_).trans (hF S)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (affineWeight_le hσ r) (abs_nonneg _)

theorem affine_sub {σ N M : ℝ} {F H : Gram Lattice Lattice}
    (hσ : 0 ≤ σ) (hF : FamilyLe σ N (coefFamily 1 F))
    (hH : FamilyLe σ M (coefFamily 1 H)) :
    affineCoef (F - H) = affineCoef F - affineCoef H := by
  have h1 := (affine_abs_summable hσ hF).of_abs
  have h2 := (affine_abs_summable hσ hH).of_abs
  unfold affineCoef
  simp only [coefFamily_sub, Pi.sub_apply, sub_mul, h1.tsum_sub h2]

theorem polyWeight_exp_le {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ ≤ ρ / 2) (r : Site 0 0) :
    polyWeight σ r ≤ (1 + 6 / ρ)^3 * Real.exp (ρ * Real.sqrt (sqNorm r)) := by
  let x := Real.sqrt (sqNorm r)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have h1 : 1 + x ≤ (1 + 6 / ρ) * (1 + ρ / 6 * x) := by
    have h6 : 0 ≤ 6 / ρ := by positivity
    have hc : (6 / ρ) * (ρ / 6) = 1 := by field_simp
    calc
      _ ≤ 1 + x + 6 / ρ + ρ / 6 * x := by linarith [mul_nonneg (by positivity : 0 ≤ ρ / 6) hx]
      _ = _ := by rw [mul_add, mul_one, add_mul, one_mul, ← mul_assoc, hc]; ring
  have h2 : 1 + x ≤ (1 + 6 / ρ) * Real.exp (ρ / 6 * x) :=
    h1.trans (mul_le_mul_of_nonneg_left (by
      linarith [Real.add_one_le_exp (ρ / 6 * x)]) (by positivity))
  unfold polyWeight
  change (1 + x) ^ 3 * Real.exp (σ * x) ≤ _
  calc
    _ ≤ ((1 + 6 / ρ) * Real.exp (ρ / 6 * x)) ^ 3 * Real.exp (σ * x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
    _ = (1 + 6 / ρ)^3 * Real.exp ((ρ / 2 + σ) * x) := by
      rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx)

private theorem disp_inner_bound (a b : Site 0 0) :
    |dispInner a b| ≤ 2 * (1 + √(sqNorm a)) * (1 + √(sqNorm b)) := by
  have hc (v : Site 0 0) :
      |(coordInt v.1 : ℝ)| ≤ √(sqNorm v) ∧ |(coordInt v.2 : ℝ)| ≤ √(sqNorm v) := by
    change _ ≤ √((coordInt v.1 : ℝ)^2 + (coordInt v.2 : ℝ)^2) ∧ _
    exact ⟨Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
      Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))⟩
  unfold dispInner
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (hc a).1 (hc b).1 (abs_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := mul_le_mul (hc a).2 (hc b).2 (abs_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg (sqNorm a), Real.sqrt_nonneg (sqNorm b)]

theorem disp_inner_le_weights {σ : ℝ} (hσ : 0 ≤ σ) (r s : Site 0 0) :
    |dispInner r s| ≤ 2 * (polyWeight σ r * polyWeight σ s) := by
  have hw (r : Site 0 0) : 1 + √(sqNorm r) ≤ polyWeight σ r := by
    unfold polyWeight
    have h : 1 ≤ 1 + √(sqNorm r) := by linarith [Real.sqrt_nonneg (sqNorm r)]
    calc
      _ ≤ (1 + √(sqNorm r))^3 := by nlinarith [sq_nonneg (√(sqNorm r))]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  exact (disp_inner_bound r s).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hw r) (hw s) (by positivity) (by unfold polyWeight; positivity)) (by norm_num))

theorem pairWeight_le_product {σ : ℝ} (hσ : 0 ≤ σ) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) :
    pairWeight σ r ≤ (1 + 2 * polyWeight σ (1, 0)^2) *
      ∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2 := by
  by_cases hh : h = 1
  · subst h
    simp only [pairWeight, Fin.sum_univ_one, Fin.prod_univ_one, ite_true]
    have hb := disp_inner_le_weights hσ (r 0).1 (r 0).2
    have h := mul_le_mul_of_nonneg_right hb (sq_nonneg (polyWeight σ (1, 0)))
    linarith
  · simp only [pairWeight, ite_eq_right hh, add_zero]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => mul_nonneg
      (by unfold polyWeight; positivity) (by unfold polyWeight; positivity))
      (by linarith [sq_nonneg (polyWeight σ (1, 0))])

private theorem plane_dist (x y : Lattice) : Periods.plane.dist x y = euclNorm (y - x) := by
  have hz : ∀ z : {z : Lattice // Periods.plane.proj z = y - x},
      euclNorm z = euclNorm (y - x) := fun z => congrArg euclNorm z.2
  have : Nonempty {z : Lattice // Periods.plane.proj z = y - x} := ⟨⟨y - x, rfl⟩⟩
  rw [Periods.dist, iInf_congr hz, ciInf_const]

/-- A strictly smaller output rate absorbs the polynomial part of the displacement weight. -/
theorem family_of_anchor_norm {g : StepGrid} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hσρ : σ ≤ ρ / 2) {h : ℕ} {N : ℝ} {F : Gram Lattice Lattice}
    (hF : F.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) N) :
    FamilyLe σ ((1 + 2 * polyWeight σ (1, 0)^2) * ((1 + 6 / ρ)^3)^ (2*h) * N)
      (coefFamily h F) := by
  let ω := anchorWeight g Periods.plane Periods.plane ρ 0
  let K := (1 + 6 / ρ)^3
  have hw (r : Site 0 0) : polyWeight σ r ≤ K * ω (.out (toLattice r)) := by
    change _ ≤ K * Real.exp (ρ * Periods.plane.dist 0 (toLattice r))
    rw [plane_dist, sub_zero]
    exact polyWeight_exp_le hρ hσρ r
  apply family_of_norm (by positivity) hF
  intro r
  rw [monomialWeight_pairs]
  refine (pairWeight_le_product hσ r).trans ?_
  have hprod : (∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2) ≤
      ∏ i, (K * ω (.out (toLattice (r i).1))) *
        (K * ω (.out (toLattice (r i).2))) := by
    apply Finset.prod_le_prod₀
    · intro i _
      unfold polyWeight
      positivity
    · intro i _
      exact mul_le_mul (hw _) (hw _) (by unfold polyWeight; positivity)
        (mul_nonneg (by positivity) (hF.1 _))
  refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq ?_
  simp only [mul_mul_mul_comm K _ K _, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  change _ = (1 + 2 * polyWeight σ (1, 0)^2) * K^(2*h) * _
  rw [show 2*h = h + h by omega, pow_add]
  simp only [mul_assoc, ω]

/-! ### The coefficient norm of sums and products -/

theorem norm_mono {ω : Leg Lattice Lattice → ℝ} {N M : ℝ} {F : Gram Lattice Lattice}
    (hF : F.NormLe ω N) (hNM : N ≤ M) : F.NormLe ω M :=
  ⟨hF.1, fun S => (hF.2 S).trans hNM⟩

theorem norm_nonneg {ω : Leg Lattice Lattice → ℝ} {N : ℝ} {F : Gram Lattice Lattice}
    (hF : F.NormLe ω N) : 0 ≤ N := by
  simpa using hF.2 ∅

theorem norm_smul {ω : Leg Lattice Lattice → ℝ} {N : ℝ} {F : Gram Lattice Lattice}
    (hF : F.NormLe ω N) (b : ℝ) : (b • F).NormLe ω (|b| * N) := by
  refine ⟨hF.1, fun S => ?_⟩
  simp only [map_smul, smul_eq_mul, abs_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hF.2 S) (abs_nonneg _)

theorem norm_add {ω : Leg Lattice Lattice → ℝ} {N M : ℝ} {F H : Gram Lattice Lattice}
    (hF : F.NormLe ω N) (hH : H.NormLe ω M) : (F + H).NormLe ω (N + M) := by
  refine ⟨hF.1, fun S => ?_⟩
  change ∑ m ∈ S, |MvPowerSeries.coeff m (F + H)| * monomialWeight ω m ≤ N + M
  calc
    _ ≤ ∑ m ∈ S, (|MvPowerSeries.coeff m F| + |MvPowerSeries.coeff m H|) *
        monomialWeight ω m := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [map_add]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (monomialWeight_nonneg _ hF.1 _)
    _ ≤ _ := by
      simp only [add_mul, Finset.sum_add_distrib]
      exact add_le_add (hF.2 S) (hH.2 S)

theorem norm_sub {ω : Leg Lattice Lattice → ℝ} {N M : ℝ} {F H : Gram Lattice Lattice}
    (hF : F.NormLe ω N) (hH : H.NormLe ω M) : (F - H).NormLe ω (N + M) := by
  have hneg : (-H).NormLe ω M := by
    refine ⟨hH.1, fun S => ?_⟩
    simpa only [map_neg, abs_neg] using hH.2 S
  rw [sub_eq_add_neg]
  exact norm_add hF hneg

theorem norm_zero {ω : Leg Lattice Lattice → ℝ} (hω : ∀ a, 0 ≤ ω a) :
    (0 : Gram Lattice Lattice).NormLe ω 0 := by
  exact ⟨hω, by simp⟩

theorem norm_gramSum {ι : Type} {ω : Leg Lattice Lattice → ℝ} (hω : ∀ a, 0 < ω a)
    {F : ι → Gram Lattice Lattice} {M : ι → ℝ} {N : ℝ}
    (hF : ∀ i, (F i).NormLe ω (M i)) (hM : Summable M) (hMN : ∑' i, M i ≤ N) :
    (gramSum F).NormLe ω N := by
  have hw (m : Sym2 (Leg Lattice Lattice) →₀ ℕ) : 0 < monomialWeight ω m := by
    unfold monomialWeight Finsupp.prod
    apply Finset.prod_pos
    intro s _
    induction s using Sym2.ind with
    | _ a b => exact pow_pos (mul_pos (hω a) (hω b)) _
  have hs (m : Sym2 (Leg Lattice Lattice) →₀ ℕ) :
      Summable fun i => |MvPowerSeries.coeff m (F i)| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (hM.div_const (monomialWeight ω m))
    intro i
    apply (le_div_iff₀ (hw m)).mpr
    simpa only [Finset.sum_singleton, monomialWeight] using (hF i).2 {m}
  refine ⟨fun a => (hω a).le, fun S => ?_⟩
  change ∑ m ∈ S, |∑' i, MvPowerSeries.coeff m (F i)| * monomialWeight ω m ≤ N
  calc
    _ ≤ ∑ m ∈ S, (∑' i, |MvPowerSeries.coeff m (F i)|) * monomialWeight ω m := by
      refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (hw m).le
      exact norm_tsum_le_tsum_norm (f := fun i => MvPowerSeries.coeff m (F i)) (by
        simpa only [Real.norm_eq_abs] using hs m)
    _ = ∑' i, ∑ m ∈ S, |MvPowerSeries.coeff m (F i)| * monomialWeight ω m := by
      simp only [← tsum_mul_right]
      rw [Summable.tsum_finsetSum]
      exact fun m _ => (hs m).mul_right _
    _ ≤ N := by
      refine (Summable.tsum_le_tsum (fun i => (hF i).2 S) ?_ hM).trans hMN
      exact Summable.of_nonneg_of_le
        (fun i => Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hw m).le)
        (fun i => (hF i).2 S) hM

theorem norm_mul {ω : Leg Lattice Lattice → ℝ} {N M : ℝ} {F G : Gram Lattice Lattice}
    (hF : F.NormLe ω N) (hG : G.NormLe ω M) : (F * G).NormLe ω (N * M) := by
  refine ⟨hF.1, fun S => ?_⟩
  let u := fun m => |MvPowerSeries.coeff m F| * monomialWeight ω m
  let v := fun m => |MvPowerSeries.coeff m G| * monomialWeight ω m
  let A := S.biUnion Finset.antidiagonal
  let P := A.image Prod.fst
  let Q := A.image Prod.snd
  have hu m : 0 ≤ u m := mul_nonneg (abs_nonneg _) (monomialWeight_nonneg _ hF.1 _)
  have hv m : 0 ≤ v m := mul_nonneg (abs_nonneg _) (monomialWeight_nonneg _ hF.1 _)
  have hterm m : |MvPowerSeries.coeff m (F * G)| * monomialWeight ω m ≤
      ∑ p ∈ Finset.antidiagonal m, u p.1 * v p.2 := by
    rw [MvPowerSeries.coeff_mul]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..)
      (monomialWeight_nonneg _ hF.1 _)).trans_eq ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have h : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rw [← h, monomialWeight_add, abs_mul]
    dsimp [u,v]
    ring
  change ∑ m ∈ S, |MvPowerSeries.coeff m (F*G)| * monomialWeight ω m ≤ _
  calc
    _ ≤ ∑ m ∈ S, ∑ p ∈ Finset.antidiagonal m, u p.1 * v p.2 :=
      Finset.sum_le_sum fun m _ => hterm m
    _ = ∑ p ∈ A, u p.1 * v p.2 := by
      symm
      apply Finset.sum_biUnion
      intro x _ y _ hxy
      apply Finset.disjoint_left.mpr
      intro p hx hy
      exact hxy ((Finset.mem_antidiagonal.mp hx).symm.trans (Finset.mem_antidiagonal.mp hy))
    _ ≤ ∑ p ∈ P ×ˢ Q, u p.1 * v p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
      · exact fun p _ _ => mul_nonneg (hu _) (hv _)
    _ = (∑ p ∈ P, u p) * ∑ q ∈ Q, v q := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul (hF.2 P) (hG.2 Q) (Finset.sum_nonneg fun p _ => hv p)
      (norm_nonneg hF)

theorem norm_sum {ι : Type*} {ω : Leg Lattice Lattice → ℝ} {F : ι → Gram Lattice Lattice}
    {B : ι → ℝ} (hω : ∀ a, 0 ≤ ω a) (S : Finset ι)
    (hF : ∀ i ∈ S, (F i).NormLe ω (B i)) :
    (∑ i ∈ S, F i).NormLe ω (∑ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simpa using norm_zero hω
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact norm_add (hF i (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem norm_one {ω : Leg Lattice Lattice → ℝ} (hω : ∀ a, 0 ≤ ω a) :
    (1 : Gram Lattice Lattice).NormLe ω 1 := by
  refine ⟨hω, fun S => ?_⟩
  change ∑ m ∈ S, |MvPowerSeries.coeff m 1| * monomialWeight ω m ≤ _
  simp only [MvPowerSeries.coeff_one]
  simp only [apply_ite abs, abs_one, abs_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp [monomialWeight]

theorem norm_prod {ι : Type*} {ω : Leg Lattice Lattice → ℝ} {F : ι → Gram Lattice Lattice}
    {B : ι → ℝ} (hω : ∀ a, 0 ≤ ω a) (S : Finset ι)
    (hF : ∀ i ∈ S, (F i).NormLe ω (B i)) :
    (∏ i ∈ S, F i).NormLe ω (∏ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simpa using norm_one hω
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact norm_mul (hF i (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem norm_out_letter {ω : Leg Lattice Lattice → ℝ} (hω : ∀ a, 0 ≤ ω a)
    (y z : Lattice) :
    (letter (.out y) (.out z) : Gram Lattice Lattice).NormLe ω (ω (.out y) * ω (.out z)) := by
  refine ⟨hω, fun S => ?_⟩
  simp only [letter, letterPoly, MvPolynomial.coe_X]
  change ∑ m ∈ S, |MvPowerSeries.coeff m (MvPowerSeries.X s(.out y, .out z))| *
    monomialWeight ω m ≤ _
  simp only [MvPowerSeries.coeff_X, apply_ite abs, abs_one, abs_zero, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_ite_eq']
  split_ifs
  · simp [monomialWeight, Finsupp.prod_single_index, letterWeight]
  · exact mul_nonneg (hω _) (hω _)

theorem norm_family_abs {ι : Type} {ω : Leg Lattice Lattice → ℝ} (hω : ∀ a, 0 < ω a)
    {F : ι → Gram Lattice Lattice} {M : ι → ℝ}
    (hF : ∀ i, (F i).NormLe ω (M i)) (hM : Summable M) : Gram.SummableFamily F := by
  intro m
  have hw : 0 < monomialWeight ω m := by
    unfold monomialWeight Finsupp.prod
    apply Finset.prod_pos
    intro s _
    induction s using Sym2.ind with
    | _ a b => exact pow_pos (mul_pos (hω a) (hω b)) _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (hM.div_const (monomialWeight ω m))
  intro i
  apply (le_div_iff₀ hw).mpr
  simpa only [Finset.sum_singleton, monomialWeight] using (hF i).2 {m}

end SigmaModel.FormalContraction
