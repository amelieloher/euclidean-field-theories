module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Kinetic
public import SigmaModel.Proofs.Drift.TorusIntegrals.Energy
public import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff
public import Mathlib.Tactic.Linarith

/-!
# Coercivity near alignment for `DriftTorusIntegrals`

The folded kinetic form dominates the higher-degree terms at L2199.
-/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftTorus

noncomputable section

variable {s : ℕ} [NeZero s] {n : ℕ}

private theorem spinGram_sub_one {X : Type} (q : Config X n) (x y : X) :
    spinGram q x y - 1 = -‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real]
  have hx : ‖(q x : Amb n)‖ = 1 := by simp
  have hy : ‖(q y : Amb n)‖ = 1 := by simp
  rw [hx, hy, spinGram]
  ring

private theorem gram_sub_bound {X : Type} [Fintype X] (o : X) (q : Config X n) (x y : X) :
    |spinGram q x y - 1| ≤ 2 * pinnedSq o (fun x => (q x : Amb n)) := by
  have h := norm_sub_le ((q x : Amb n) - q o) ((q y : Amb n) - q o)
  rw [sub_sub_sub_cancel_right] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hx := chord_sq_le_pinned o (fun x => (q x : Amb n)) x
  have hy := chord_sq_le_pinned o (fun x => (q x : Amb n)) y
  rw [spinGram_sub_one, abs_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))]
  nlinarith only [hsq, hx, hy, sq_nonneg (‖(q x : Amb n) - q o‖ - ‖(q y : Amb n) - q o‖)]

private theorem normalized_gram_exists {X : Type} [Fintype X] (o : X) (q : Config X n) :
    let D := pinnedSq o (fun x => (q x : Amb n))
    ∃ M : X → X → ℝ, (∀ x y, |M x y| ≤ 2) ∧ (∀ x y, spinGram q x y = 1 + D * M x y) := by
  intro D
  have hD := pinnedSq_nonneg o (fun x => (q x : Amb n))
  let M (x y : X) := (spinGram q x y - 1) / D
  have hM (x y : X) : |M x y| ≤ 2 := by
    by_cases h : D = 0
    · simp [M, h]
    · dsimp only [M]
      rw [abs_div, abs_of_nonneg hD, div_le_iff₀ (lt_of_le_of_ne hD (Ne.symm h))]
      exact gram_sub_bound o q x y
  have hg (x y : X) : spinGram q x y = 1 + D * M x y := by
    by_cases h : D = 0
    · have hx := gram_sub_bound o q x y
      change |spinGram q x y - 1| ≤ 2 * D at hx
      rw [h, mul_zero, abs_nonpos_iff] at hx
      rw [h, zero_mul, add_zero]
      linarith
    · dsimp [M]
      field_simp [h]
      ring
  exact ⟨M, hM, hg⟩

private theorem scaled_poly_compact_bound {X : Type} [AddCommGroup X] [Fintype X]
    (T : Periods X) (a : PolyCoef) (p : ℕ × ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℝ) (M : X → X → ℝ), w ∈ Set.Icc 0 b →
      (∀ x y, |M x y| ≤ 2) →
      |∑ o : X, anchorPoly T univ a p o (scaledTangentGram o w M)| ≤ C := by
  let S : Set (X → X → ℝ) := Set.univ.pi (fun _ => Set.univ.pi fun _ => Set.Icc (-2) 2)
  have hs : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let f (z : ℝ × (X → X → ℝ)) :=
    ∑ o : X, anchorPoly T univ a p o (scaledTangentGram o z.1 z.2)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro o _
    exact (anchorPoly_smooth T univ a p o (k := 0)).continuous.comp
      (by unfold scaledTangentGram; fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w M hw hM => ?_⟩
  have hm : M ∈ S := by
    intro x _ y _
    exact abs_le.mp (hM x y)
  exact (hC (w,M) ⟨hw,hm⟩).trans (le_max_left _ _)

theorem energy_pinned_zero_coercive {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (o : Site s s) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ q : Config (Site s s) n,
      pinnedSq o (fun x => (q x : Amb n)) < δ →
      c * pinnedSq o (fun x => (q x : Amb n)) ≤
        driftFormalEnergy (Periods.square s s) univ κ a q 0 := by
  classical
  let T := Periods.square s s
  let K := kinetic s κ
  obtain ⟨γ, hγ, hKin⟩ := kinetic_coercive hκ o
  obtain ⟨C₂, hC₂, h₂⟩ := scaled_poly_compact_bound T a (1,2) 1
  obtain ⟨C₃, hC₃, h₃⟩ := scaled_poly_compact_bound T a (2,3) 1
  let δ := min 1 (γ / (2 * (C₂ + C₃ + 1)))
  have hden : 0 < 2 * (C₂ + C₃ + 1) := by positivity
  refine ⟨γ/2, δ, half_pos hγ, lt_min one_pos (div_pos hγ hden), fun q hq => ?_⟩
  let D := pinnedSq o (fun x => (q x : Amb n))
  have hD := pinnedSq_nonneg o (fun x => (q x : Amb n))
  have hD₁ : D ≤ 1 := hq.le.trans (min_le_left _ _)
  have hD₂ : D * (2 * (C₂ + C₃ + 1)) ≤ γ :=
    (le_div_iff₀ hden).mp (hq.le.trans (min_le_right _ _))
  obtain ⟨M, hM, hg⟩ := normalized_gram_exists o q
  have hK : γ * D ≤ kineticGram K (spinGram q) := by
    have hK' := hKin n (fun x => (q x : Amb n) - q o) (sub_self _)
    have he := kineticGram_shift K (kinetic_row_zero hκ) (kinetic_col_zero hκ)
      (fun x => (q x : Amb n)) (q o : Amb n)
    change γ * D ≤ kineticGram K (fun x y =>
      inner ℝ ((q x : Amb n) - q o) ((q y : Amb n) - q o)) at hK'
    exact hK'.trans_eq he
  have h₂' := (abs_le.mp (h₂ D M ⟨hD,hD₁⟩ hM)).1
  have h₃' := (abs_le.mp (h₃ D M ⟨hD,hD₁⟩ hM)).1
  rw [energy_eq_scaled T univ κ a ha q 0 D M hg]
  change γ / 2 * D ≤ kineticGram K (spinGram q) + _
  have hsmall : D ^ 3 ≤ D ^ 2 := pow_le_pow_of_le_one hD hD₁ (by decide)
  have hC : C₂ * D^2 + C₃ * D^3 ≤ γ / 2 * D := by
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hC₃,
      mul_le_mul_of_nonneg_right hD₂ hD, sq_nonneg D]
  simp [polyOrders]
  nlinarith only [hK, hC, mul_le_mul_of_nonneg_left h₂' (sq_nonneg D),
    mul_le_mul_of_nonneg_left h₃' (pow_nonneg hD 3)]

theorem energy_time_bound (κ : Lattice → ℝ) (a : PolyCoef)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (o : Site s s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Config (Site s s) n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |driftFormalEnergy (Periods.square s s) univ κ a q t -
        driftFormalEnergy (Periods.square s s) univ κ a q 0| ≤
          B * t * pinnedSq o (fun x => (q x : Amb n)) := by
  classical
  let T := Periods.square s s
  let b := 1 + 4 * (Fintype.card (Site s s) : ℝ)
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  choose A hA hB using fun p => scaled_poly_compact_bound T a p b
  let B := ∑ p ∈ polyOrders, A p * b^(p.2-1)
  have hBp : 0 ≤ B := Finset.sum_nonneg fun p _ => by positivity [hA p, zero_le_one.trans hb]
  refine ⟨B, hBp, fun q t ht => ?_⟩
  let D := pinnedSq o (fun x => (q x : Amb n))
  have hD : 0 ≤ D := pinnedSq_nonneg _ _
  have hDb : D ≤ b := by
    have h (x : Site s s) : ‖(q x : Amb n) - q o‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by simp; norm_num)
    have h' : D ≤ ∑ _ : Site s s, 4 :=
      Finset.sum_le_sum fun x _ => by
        exact (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans_eq (by norm_num)
    exact h'.trans (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, b]; linarith)
  obtain ⟨M, hM, hg⟩ := normalized_gram_exists o q
  rw [energy_eq_scaled T univ κ a ha q t D M hg, energy_eq_scaled T univ κ a ha q 0 D M hg]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  change _ ≤ B * t * D
  unfold B
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  let j := 1 + p.1 - p.2
  let Q := ∑ o : Site s s, anchorPoly T univ a p o (scaledTangentGram o D M)
  change |(t^j * D^p.2) * Q - (0^j * D^p.2) * Q| ≤ A p * b^(p.2-1) * t * D
  have he : (t^j * D^p.2) * Q - (0^j * D^p.2) * Q =
      (t^j - 0^j) * D^p.2 * Q := by ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hD _)]
  have hj : |t^j - 0^j| ≤ t := by
    cases j with
    | zero => simpa using ht.1
    | succ j =>
      rw [zero_pow (by omega), sub_zero, abs_of_nonneg (pow_nonneg ht.1 _)]
      exact (pow_le_pow_of_le_one ht.1 ht.2 (show 1 ≤ j+1 by omega)).trans_eq (pow_one t)
  have hk : 0 < p.2 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpow : D^p.2 ≤ D * b^(p.2-1) := by
    calc
      D^p.2 = D * D^(p.2-1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hDb _) hD
  have hn : 0 ≤ t * (D * b ^ (p.2 - 1)) :=
    mul_nonneg ht.1 (mul_nonneg hD (pow_nonneg (zero_le_one.trans hb) _))
  exact (mul_le_mul (mul_le_mul hj hpow (pow_nonneg hD _) ht.1)
    (hB p D M ⟨hD,hDb⟩ hM) (abs_nonneg _) hn).trans_eq (by ring)

end

end SigmaModel.DriftTorus
