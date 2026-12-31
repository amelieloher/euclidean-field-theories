module

public import SigmaModel.Proofs.Compact.Transfer.Prediction
public import SigmaModel.Proofs.Compact.Transfer.GridGeometry

/-! Uniform weighted centre bounds before localization, P2:L1122–1129, L1475. -/

public section

namespace SigmaModel.CompactTransfer

open Compact Bg.PathGeometry

theorem mass_shift {R n : ℕ} [NeZero R] {c : ℝ} (hc : 0 < c)
    (V : Config (Site R R) n) {z w : Site R R} (hzw : siteDist z w ≤ 1) :
    edgeMass c V w ≤ Real.exp c * edgeMass c V z := by
  unfold edgeMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have h₁ := dist_triangle z w e.1
  have h₂ := dist_triangle z w e.tip
  have h : bondDistance z e ≤ bondDistance w e + 1 := by
    unfold bondDistance
    omega
  have h' : (bondDistance z e : ℝ) ≤ bondDistance w e + 1 := by exact_mod_cast h
  nlinarith

theorem mass_chart {R n : ℕ} [NeZero R] (c B τ : ℝ) (hτ : 0 < τ)
    (hB : ∀ x : Site R R, ∑ e : Bond R, Real.exp (-c * bondDistance x e) ≤ B)
    (V : Config (Site R R) n) (hV : V ∈ chart (4 * τ)) (z : Site R R) :
    edgeMass c V z ≤ 4 * τ * B := by
  unfold edgeMass
  calc
    _ ≤ ∑ e : Bond R, Real.exp (-c * bondDistance z e) * (4 * τ) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hV e).le (by positivity)
    _ = 4 * τ * ∑ e : Bond R, Real.exp (-c * bondDistance z e) := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB z) (by positivity)

/-- Centre bounds with a constant uniform in L in the prediction-gradient term. -/
theorem centre_bounds {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ D η : ℝ, 0 < D → 0 < η →
    ∃ B τ₀ : ℝ, 0 < B ∧ 0 < τ₀ ∧
    ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ), g.Legal →
      g.PredictionBound φ K c C → (∀ x, ∑ Y, g.P φ K x Y = 1) →
    ∀ (n : ℕ) (τ : ℝ), 0 < τ → τ ≤ τ₀ →
    ∀ S : Config g.Y n → Config g.X n,
      (∀ V ∈ chart (4 * τ), ∀ x,
        ‖(S V x : Amb n) - g.T φ K V x‖ ≤
          D * (τ ^ 2 * g.majorant η V x + g.majorant η V x ^ 2)) →
    ∀ V ∈ chart (4 * τ),
      (∀ x, ‖(S V x : Amb n) - V (g.index x)‖ ≤
        B * edgeMass (min (c / 2) η) V (g.index x)) ∧
      ∀ e : Bond g.fine, chord (S V) e ≤
        A * (g.L : ℝ)⁻¹ * edgeMass (c / 2) V (g.index e.1) +
          B * τ * edgeMass η V (g.index e.1) := by
  obtain ⟨A, hA, hpred⟩ := prediction_weighted hc hC
  obtain ⟨M, hM, hmass⟩ := bond_exp_mass (half_pos hc)
  refine ⟨4 * A, by positivity, ?_⟩
  intro D η hD hη
  obtain ⟨N, hN, hn⟩ := bond_exp_mass hη
  let E := D * (1 + 4 * N)
  let B := 4 * A + E * (1 + Real.exp η)
  let τ₀ := min 1 (1 / (16 * A * M))
  refine ⟨B, τ₀, by positivity, by positivity, ?_⟩
  intro g φ K hg hP hs n τ hτ hsmall S hS V hV
  have hτ1 : τ ≤ 1 := hsmall.trans (min_le_left _ _)
  have hsmall' : A * (4 * τ * M) ≤ 1 / 4 := by
    have hh := hsmall.trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 16 * A * M by positivity)).mp hh
    nlinarith
  have hP' := hpred g φ K hP hs n V
  have hnorm (x : g.X) : 1 / 2 < ‖g.predict φ K V x‖ := by
    have hd := (hP' x 0).1
    have hm := mass_chart (c / 2) M τ hτ (hmass g.coarse) V hV (g.index x)
    have hmul := mul_le_mul_of_nonneg_left hm hA.le
    have h := norm_sub_norm_le (V (g.index x) : Amb n) (g.predict φ K V x)
    rw [show ‖(V (g.index x) : Amb n)‖ = 1 by simp, norm_sub_rev] at h
    linarith
  have herr (x : g.X) : ‖(S V x : Amb n) - g.T φ K V x‖ ≤
      E * τ * edgeMass η V (g.index x) := by
    have h := hS V hV x
    change ‖(S V x : Amb n) - g.T φ K V x‖ ≤
      D * (τ ^ 2 * edgeMass η V (g.index x) + edgeMass η V (g.index x) ^ 2) at h
    refine h.trans ?_
    have hm := mass_chart η N τ hτ (hn g.coarse) V hV (g.index x)
    have hp := edgeMass_nonneg η V (g.index x)
    have ht := mul_le_mul_of_nonneg_right hτ1 hτ.le
    have ht' := mul_le_mul_of_nonneg_right ht hp
    have hh := mul_le_mul_of_nonneg_right hm hp
    dsimp [E]
    calc
      _ ≤ D * ((1 + 4 * N) * τ * edgeMass η V (g.index x)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hD.le
      _ = _ := by ring
  constructor
  · intro x
    have hh := normalize_distance (g.predict φ K V x) (V (g.index x) : Amb n)
      (hnorm x) (by simp)
    have ht : ‖g.T φ K V x - (V (g.index x) : Amb n)‖ ≤
        4 * A * edgeMass (c / 2) V (g.index x) := by
      simp only [Grid.T, hat, show ‖(V (g.index x) : Amb n)‖ = 1 by simp,
        inv_one, one_smul] at hh ⊢
      linarith [(hP' x 0).1]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g.T φ K V x) _).trans ?_
    have h₁ := herr x
    have hm₁ := edgeMass_mono (min_le_left (c / 2) η) V (g.index x)
    have hm₂ := edgeMass_mono (min_le_right (c / 2) η) V (g.index x)
    have h₂ := mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ 4 * A by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ E * τ by positivity)
    have h₄ : E * τ ≤ E * (1 + Real.exp η) := by
      dsimp [E]
      gcongr
      linarith [Real.exp_pos η]
    have h₅ := mul_le_mul_of_nonneg_right h₄ (edgeMass_nonneg (min (c / 2) η) V (g.index x))
    dsimp [B]
    linarith
  · intro e
    let x := e.1
    let y := e.tip
    have hstep : siteDist (g.index x) (g.index y) ≤ 1 := index_step g hg e.1 e.2
    have hh := normalize_distance (g.predict φ K V x) (g.predict φ K V y)
      (hnorm x) (by linarith [hnorm y])
    have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
    have ht : ‖g.T φ K V x - g.T φ K V y‖ ≤
        4 * A * (g.L : ℝ)⁻¹ * edgeMass (c / 2) V (g.index x) := by
      have h := (hP' x e.2).2
      change (g.L : ℝ) * ‖g.predict φ K V y - g.predict φ K V x‖ ≤ _ at h
      rw [norm_sub_rev] at h
      have h' : ‖g.predict φ K V x - g.predict φ K V y‖ ≤
          A * edgeMass (c / 2) V (g.index x) / g.L :=
        (le_div_iff₀ hL).mpr (by rwa [mul_comm])
      change ‖g.T φ K V x - g.T φ K V y‖ ≤ _
      unfold Grid.T hat
      refine hh.trans ?_
      calc
        _ ≤ 4 * (A * edgeMass (c / 2) V (g.index x) / g.L) :=
          mul_le_mul_of_nonneg_left h' (by norm_num)
        _ = _ := by ring
    have hshift := mass_shift hη V hstep
    have h₁ := herr x
    have h₂ := herr y
    have h₃ := mul_le_mul_of_nonneg_left hshift (show 0 ≤ E * τ by positivity)
    have h₄ : E * τ * (1 + Real.exp η) ≤ B * τ := by
      dsimp [B]
      nlinarith [show 0 ≤ 4 * A * τ by positivity]
    have h₅ := mul_le_mul_of_nonneg_right h₄ (edgeMass_nonneg η V (g.index x))
    change ‖(S V x : Amb n) - S V y‖ ≤ _
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (S V x : Amb n)
      (g.T φ K V x) (S V y : Amb n)
    have htriangle' := norm_sub_le_norm_sub_add_norm_sub (g.T φ K V x)
      (g.T φ K V y) (S V y : Amb n)
    rw [norm_sub_rev (g.T φ K V y)] at htriangle'
    linarith

end SigmaModel.CompactTransfer

