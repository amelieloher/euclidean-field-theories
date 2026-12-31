module

public import SigmaModel.Proofs.Compact.Margins.EnergyTransfer

/-! Test margins, P2:L1156–1164. -/

public section

namespace SigmaModel
open Compact CompactMargins

private theorem residual_bond_sum {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (C : ℝ)
    (q S : Config g.X n) {σ : ℝ} (hσ : 0 ≤ σ)
    (hres : ∀ x, residualChord q S x ≤ 2 * σ) (j : Bond g.fine) :
    ∑ x, g.bCoeff φ C (.inl j) x * residualChord q S x ≤ 4 * σ := by
  classical
  calc
    _ ≤ ∑ x : g.X, ((if x = j.1 then 2 * σ else 0) +
        (if x = j.tip then 2 * σ else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      simp only [Grid.bCoeff]
      by_cases h₁ : x = j.1
      · rw [ite_eq_left (Or.inl h₁), ite_eq_left h₁, one_mul]
        have h₀ : 0 ≤ (if x = j.tip then 2 * σ else 0) := by split <;> positivity
        linarith [hres x]
      · by_cases h₂ : x = j.tip
        · rw [ite_eq_left (Or.inr h₂), ite_eq_right h₁, ite_eq_left h₂, one_mul, zero_add]
          exact hres x
        · rw [ite_eq_right (not_or.mpr ⟨h₁, h₂⟩), ite_eq_right h₁, ite_eq_right h₂]
          norm_num
    _ = _ := by simp [Finset.sum_add_distrib]; ring

private theorem coeff_nonneg {g : Grid} {C₁ c₁ C₂ c₂ τ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hτ : 0 < τ)
    (M : ℕ) (j : Bond g.fine) (e : Bond g.coarse) :
    0 ≤ g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl j) e := by
  simp only [Grid.aCoeff]
  split <;> positivity

private theorem chord_read {g : Grid} {n : ℕ} (φ : ℝ → ℝ)
    {C₁ c₁ C₂ c₂ τ σ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hτ : 0 < τ) (hσ : 0 < σ)
    (M : ℕ) (V : Config g.Y n) (q S : Config g.X n)
    (hres : ∀ x, residualChord q S x ≤ 2 * σ)
    (h : ∀ j : Bond g.fine, chord q j ≤
      (∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl j) e * chord V e) +
        ∑ x, g.bCoeff φ C₂ (.inl j) x * residualChord q S x) (j : Bond g.fine) :
    chord q j ≤
      (C₁ * (g.L : ℝ) ^ (-9 / 10 : ℝ)) *
        (∑ e : Bond g.coarse, Real.exp (-c₁ * g.inputDistance (.inl j) e) * chord V e) +
      (C₂ * τ) *
        (∑ e : Bond g.coarse, Real.exp (-c₂ * g.inputDistance (.inl j) e) * chord V e) +
      4 * σ := by
  have ha : ∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl j) e * chord V e ≤
      (C₁ * (g.L : ℝ) ^ (-9 / 10 : ℝ)) *
        (∑ e : Bond g.coarse, Real.exp (-c₁ * g.inputDistance (.inl j) e) * chord V e) +
      (C₂ * τ) *
        (∑ e : Bond g.coarse, Real.exp (-c₂ * g.inputDistance (.inl j) e) * chord V e) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [Grid.aCoeff]
    split
    · exact le_rfl
    · positivity
  linarith [h j, residual_bond_sum φ C₂ q S hσ.le hres j]

private theorem fine_chart {g : Grid} {n : ℕ} (φ : ℝ → ℝ)
    {C₁ c₁ C₂ c₂ τ σ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hτ : 0 < τ) (hσ : 0 < σ)
    (hsmall : 4 * σ < τ / 8) (M : ℕ) (V : Config g.Y n) (q S : Config g.X n)
    (hV : V ∈ chart τ) (hres : ∀ x, residualChord q S x ≤ 2 * σ)
    (hrow : ∀ j : Bond g.fine, ∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl j) e < 1 / 8)
    (h : ∀ j : Bond g.fine, chord q j ≤
      (∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl j) e * chord V e) +
        ∑ x, g.bCoeff φ C₂ (.inl j) x * residualChord q S x) :
    q ∈ chart (τ / 4) := by
  intro j
  have h₁ : ∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl j) e * chord V e ≤
      (∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl j) e) * τ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (hV e).le (coeff_nonneg hC₁ hC₂ hτ M j e)
  have h₂ := mul_lt_mul_of_pos_right (hrow j) hτ
  linarith [h j, residual_bond_sum φ C₂ q S hσ.le hres j]

private theorem noise_bound {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {n : ℕ}
    {C₁ c₁ C₂ c₂ τ σ u : ℝ}
    (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hu : 0 ≤ u)
    (M : ℕ) (V : Config g.Y n) (q S : Config g.X n)
    (hc : ∀ e, chord V e ≤ u) (hres : ∀ x, residualChord q S x ≤ 2 * σ)
    (h : ∀ Y : g.Y, g.noiseChord φ q V Y ≤
      (∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inr Y) e * chord V e) +
        ∑ x, g.bCoeff φ C₂ (.inr Y) x * residualChord q S x) (Y : g.Y) :
    g.noiseChord φ q V Y ≤ C₂ * (4 * expMass c₂) * u + 2 * C₂ * σ := by
  have ha : ∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inr Y) e * chord V e ≤
      C₂ * (4 * expMass c₂) * u := by
    calc
      _ ≤ ∑ e : Bond g.coarse, C₂ * Real.exp (-c₂ * bondDistance Y e) * u := by
        apply Finset.sum_le_sum
        intro e _
        simp only [Grid.aCoeff]
        split
        · change C₂ * Real.exp (-c₂ * bondDistance Y e) * chord V e ≤ _
          exact mul_le_mul_of_nonneg_left (hc e) (by positivity)
        · rw [zero_mul]
          positivity
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        gcongr
        exact bond_exp_sum hc₂ Y
  have hb : ∑ x, g.bCoeff φ C₂ (.inr Y) x * residualChord q S x ≤ 2 * C₂ * σ := by
    calc
      _ ≤ ∑ x, C₂ * g.Q φ Y x * (2 * σ) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (hres x) (mul_nonneg hC₂.le (Q_nonneg g hφ Y x))
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, Q_sum g hg hL hφ, mul_one]; ring
  linarith [h Y]

private theorem scale_power {L : ℝ} (hL : 0 < L) :
    (L ^ (-9 / 10 : ℝ)) ^ p * L ^ 2 = L ^ (-1 / 4 : ℝ) := by
  rw [← Real.rpow_mul hL.le, ← Real.rpow_natCast, ← Real.rpow_add hL]
  congr 1
  norm_num [p]

theorem CompactTestMargins.proof : CompactTestMargins.Stmt := by
  intro n _ φ hφ C₁ c₁ hC₁ hc₁
  let B₁ := energyFactor c₁ * C₁ ^ p
  have hB₁ : 0 < B₁ := mul_pos (energyFactor_pos hc₁) (Real.rpow_pos_of_pos hC₁ _)
  refine ⟨B₁, hB₁, ?_⟩
  intro L hL C₂ c₂ hC₂ hc₂
  let B := energyFactor c₂ * C₂ ^ p * (L : ℝ) ^ 2
  let B₂ := B + C₂ * (4 * expMass c₂) + 2 * C₂
  let B₃ := (3 : ℝ) ^ (p - 1) * 64 * (4 : ℝ) ^ p
  have hB : 0 < B := by
    dsimp [B]
    have := energyFactor_pos hc₂
    have : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    positivity
  have hmass := expMass_pos hc₂
  have hB₂ : 0 < B₂ := by dsimp [B₂]; positivity
  have hB₃ : 0 < B₃ := by dsimp [B₃]; positivity
  refine ⟨B₂, B₃, hB₂, hB₃, ?_⟩
  intro d hd hrate hcoef hresSmall hnoiseSmall _ hσSmall g M hg hLg hrow V hV q S _ hres hch hnoise
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hrate0 : 0 < d.rate := hd.2.2.2.2.2.2.2.2.1
  have hrate1 : d.rate < 1 := hd.2.2.2.2.2.2.2.2.2.1
  have hσ : 0 < d.σ := hd.2.2.2.2.2.2.2.2.2.2.1
  have hcr₁ : d.rate < c₁ / 2 :=
    hrate.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hcr₂ : d.rate < c₂ / 2 :=
    hrate.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hLg' : 10 ≤ g.L := hLg ▸ hL
  have hLpos : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by omega)
  have henergy (x : g.X) : weightedEnergy d.rate q x ≤
      (B₁ * (L : ℝ) ^ (-1 / 4 : ℝ) + B₂ * d.τ ^ p) *
        weightedEnergy d.rate V (g.index x) + B₃ * d.rate⁻¹ ^ 2 * d.σ ^ p := by
    have hh := energy_of_two_reads g hg q V hc₁ hc₂ hrate0 hrate1 hcr₁ hcr₂
      (a := C₁ * (g.L : ℝ) ^ (-9 / 10 : ℝ)) (b := C₂ * d.τ) (r := 4 * d.σ)
      (by positivity) (by positivity) (by positivity)
      (chord_read φ hC₁ hC₂ hτ hσ M V q S hres hch) x
    have he₁ : energyFactor c₁ * (C₁ * (g.L : ℝ) ^ (-9 / 10 : ℝ)) ^ p *
        (g.L : ℝ) ^ 2 = B₁ * (L : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hLpos.le _)]
      dsimp [B₁]
      rw [mul_assoc (energyFactor c₁), mul_assoc, ← mul_assoc (energyFactor c₁)]
      rw [mul_assoc, scale_power hLpos, hLg]
      ring
    have he₂ : energyFactor c₂ * (C₂ * d.τ) ^ p * (g.L : ℝ) ^ 2 =
        B * d.τ ^ p := by rw [Real.mul_rpow hC₂.le hτ.le, hLg]; dsimp [B]; ring
    have he₃ : (3 : ℝ) ^ (p - 1) * 64 * d.rate⁻¹ ^ 2 * (4 * d.σ) ^ p =
        B₃ * d.rate⁻¹ ^ 2 * d.σ ^ p := by
      rw [Real.mul_rpow (by norm_num) hσ.le]; dsimp [B₃]; ring
    rw [he₁, he₂, he₃] at hh
    refine hh.trans ?_
    have hBB : B ≤ B₂ := by
      dsimp [B₂]
      have : 0 ≤ C₂ * (4 * expMass c₂) := by positivity
      linarith
    have hE : 0 ≤ weightedEnergy d.rate V (g.index x) :=
      Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    gcongr
  refine ⟨fine_chart φ hC₁ hC₂ hτ hσ hσSmall M V q S hV hres hrow hch, henergy, ?_⟩
  intro hEV
  have hcoeff0 : 0 ≤ B₁ * (L : ℝ) ^ (-1 / 4 : ℝ) + B₂ * d.τ ^ p := by positivity
  constructor
  · have hbound (x : g.X) : weightedEnergy d.rate q x < d.T / 2 := by
      have hE := (energy_le_Ecut V d.rate (g.index x)).trans hEV
      have hmul := mul_le_mul_of_nonneg_left hE hcoeff0
      have hmul' := mul_lt_mul_of_pos_right hcoef (show 0 < 8 * d.T by positivity)
      linarith [henergy x]
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := weightedEnergy d.rate q)
    unfold Ecut
    rw [← hx]
    exact hbound x
  · intro Y
    let u := (8 * d.T) ^ (1 / p)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hc := chord_le_of_Ecut V d.rate hEV
    have hN := noise_bound hg hLg' hφ hC₂ hc₂ hu M V q S hc hres hnoise Y
    have hB₂a : C₂ * (4 * expMass c₂) ≤ B₂ := by dsimp [B₂]; linarith
    have hB₂b : 2 * C₂ ≤ B₂ := by
      dsimp [B₂]
      have : 0 ≤ C₂ * (4 * expMass c₂) := by positivity
      linarith
    have ha := mul_le_mul_of_nonneg_right hB₂a hu
    have hb := mul_le_mul_of_nonneg_right hB₂b hσ.le
    change B₂ * (u + d.σ) < d.ν₀ / 2 at hnoiseSmall
    linarith

end SigmaModel
