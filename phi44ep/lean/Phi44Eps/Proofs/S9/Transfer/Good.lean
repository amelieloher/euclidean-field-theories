module

public import Phi44Eps.Proofs.S9.Transfer.Partial
import Phi44Eps.Proofs.S9.Transfer.Average
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Families of functions of polynomial growth

`Good D F`: the family `F_r(z)`, `r ∈ D`, is continuous in `(r,z)` and has polynomial growth in `z`, uniformly in `r`. For a function with two generations of good partial derivatives the hypotheses of Itô's formula on the derivatives in `z` hold (`Good.derivatives`).
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

variable {X : Type*} [Fintype X] {D : Set ℝ}

/-- Polynomial growth, uniformly in the parameter. -/
@[expose] def PolyBound (D : Set ℝ) (F : ℝ → (X → ℝ) → ℝ) : Prop := ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ r ∈ D, ∀ z, |F r z| ≤ C * (1 + ‖z‖) ^ p

structure Good (D : Set ℝ) (F : ℝ → (X → ℝ) → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry F) (D ×ˢ Set.univ)
  bound : PolyBound D F

theorem polyBound_common {J : Type*} [Finite J] {F : J → ℝ → (X → ℝ) → ℝ} (h : ∀ j, PolyBound D (F j)) : ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ j, ∀ r ∈ D, ∀ z, |F j r z| ≤ C * (1 + ‖z‖) ^ p := by
  have := Fintype.ofFinite J
  choose C p hC h using h
  refine ⟨∑ j, C j, ∑ j, p j, Finset.sum_nonneg fun j _ => hC j, fun j r hr z => (h j r hr z).trans ?_⟩
  have h1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  exact mul_le_mul (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ j)) (pow_le_pow_right₀ h1 (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j))) (by positivity) (Finset.sum_nonneg fun j _ => hC j)

theorem PolyBound.sum {J : Type*} [Fintype J] {F : J → ℝ → (X → ℝ) → ℝ} (h : ∀ j, PolyBound D (F j)) : PolyBound D fun r z => ∑ j, F j r z := by
  obtain ⟨C, p, hC, h⟩ := polyBound_common h
  refine ⟨Fintype.card J * C, p, by positivity, fun r hr z => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h j r hr z).trans_eq ?_)⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem Good.sum {J : Type*} [Fintype J] {F : J → ℝ → (X → ℝ) → ℝ} (h : ∀ j, Good D (F j)) : Good D fun r z => ∑ j, F j r z :=
  ⟨continuousOn_finsetSum _ fun j _ => (h j).cont, .sum fun j => (h j).bound⟩

theorem Good.zero : Good D fun _ (_ : X → ℝ) => (0 : ℝ) := ⟨continuousOn_const, 0, 0, le_rfl, fun _ _ _ => by simp⟩

theorem Good.ite {c : Prop} [Decidable c] {F : ℝ → (X → ℝ) → ℝ} (h : c → Good D F) : Good D fun r z => if c then F r z else 0 := by
  by_cases hc : c
  · simpa [hc] using h hc
  · simpa [hc] using Good.zero

variable [DecidableEq X]

/-- Bounded partial derivatives and continuity in `r` give joint continuity. -/
theorem good_of_partials {F : ℝ → (X → ℝ) → ℝ} {F₁ : X → ℝ → (X → ℝ) → ℝ} (hc : ∀ z, ContinuousOn (fun r => F r z) D) (hd : ∀ r ∈ D, HasPartials (F r) fun p => F₁ p r) (h0 : PolyBound D F) (h1 : ∀ p, PolyBound D (F₁ p)) :
    Good D F := by
  refine ⟨continuousOn_of_lipschitz hc fun z => ?_, h0⟩
  obtain ⟨C, q, hC, h⟩ := polyBound_common h1
  refine ⟨C * (2 + ‖z‖) ^ q * Fintype.card X, 1, one_pos, fun r hr y hy => ?_⟩
  refine (hd r hr).lipschitz (ρ := 1) (fun y hy p => (h p r hr y).trans ?_) (by positivity) hy
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) hC
  have := norm_le_norm_add_norm_sub' y z
  linarith

omit [Fintype X] in
theorem HasPartials.sum {J : Type*} [Fintype J] {F : J → (X → ℝ) → ℝ} {G : J → X → (X → ℝ) → ℝ} (h : ∀ j, HasPartials (F j) (G j)) : HasPartials (fun z => ∑ j, F j z) fun p z => ∑ j, G j p z := by
  intro z p
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h j z p

omit [Fintype X] in
theorem HasPartials.ite {c : Prop} [Decidable c] {F : (X → ℝ) → ℝ} {G : X → (X → ℝ) → ℝ} (h : c → HasPartials F G) : HasPartials (fun z => if c then F z else 0) fun p z => if c then G p z else 0 := by
  by_cases hc : c
  · simpa [hc] using h hc
  · simp only [ite_eq_right hc]
    exact fun z p => hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- The hypotheses of Itô's formula on the derivatives in `z`. -/
theorem Good.derivatives {F : ℝ → (X → ℝ) → ℝ} {F₁ : X → ℝ → (X → ℝ) → ℝ} {F₂ : X → X → ℝ → (X → ℝ) → ℝ} (g1 : ∀ p, Good D (F₁ p)) (g2 : ∀ p q, Good D (F₂ p q))
    (hd1 : ∀ r ∈ D, HasPartials (F r) fun p => F₁ p r) (hd2 : ∀ p, ∀ r ∈ D, HasPartials (F₁ p r) fun q => F₂ p q r) :
    ∃ (G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ) (G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ), (∀ r z u, G₁ r z u = ∑ p, u p * F₁ p r z) ∧ (∀ r z p q, G₂ r z (Pi.single q 1) (Pi.single p 1) = F₂ p q r z) ∧
      (∀ r ∈ D, ∀ z, HasFDerivAt (F r) (G₁ r z) z) ∧ (∀ r ∈ D, ∀ z, HasFDerivAt (G₁ r) (G₂ r z) z) ∧ ContinuousOn (Function.uncurry G₁) (D ×ˢ Set.univ) ∧ ContinuousOn (Function.uncurry G₂) (D ×ˢ Set.univ) ∧
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ r ∈ D, ∀ z, ‖G₁ r z‖ ≤ C * (1 + ‖z‖) ^ k ∧ ‖G₂ r z‖ ≤ C * (1 + ‖z‖) ^ k := by
  have hslice {F : ℝ → (X → ℝ) → ℝ} (h : Good D F) (r : ℝ) (hr : r ∈ D) (z : X → ℝ) : ContinuousAt (F r) z := by
    have h1 : Continuous (F r) := h.cont.comp_continuous (f := fun z => (r, z)) (by fun_prop) fun z => ⟨hr, Set.mem_univ _⟩
    exact h1.continuousAt
  let G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ := fun r z => ofPartials fun p => F₁ p r z
  let G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ := fun r z => ofPartials fun q => ofPartials fun p => F₂ p q r z
  have hs (c : X → ℝ) (q : X) : ofPartials c (Pi.single q 1) = c q := by simp [ofPartials_apply, Pi.single_apply]
  have hs' (c : X → (X → ℝ) →L[ℝ] ℝ) (q : X) : ofPartials c (Pi.single q 1) = c q := by simp [ofPartials_apply, Pi.single_apply]
  obtain ⟨C₁, k₁, hC₁, h1⟩ := polyBound_common fun p => (g1 p).bound
  obtain ⟨C₂, k₂, hC₂, h2⟩ := polyBound_common fun p : X × X => (g2 p.1 p.2).bound
  refine ⟨G₁, G₂, fun r z u => by simp [G₁, ofPartials_apply], fun r z p q => by simp only [G₂, hs', hs], fun r hr z => (hd1 r hr).hasFDerivAt fun p => hslice (g1 p) r hr z, fun r hr z => ?_, ?_, ?_,
    Fintype.card X * C₁ + Fintype.card X * (Fintype.card X * C₂), k₁ + k₂, by positivity, fun r hr z => ?_⟩
  · obtain ⟨E, hE, hD⟩ := hasFDerivAt_ofPartials (F := fun p => F₁ p r) (F' := fun p z => ofPartials fun q => F₂ p q r z) (z := z) fun p => (hd2 p r hr).hasFDerivAt fun q => hslice (g2 p q) r hr z
    simp only [hs] at hE
    rw [hE] at hD
    exact hD
  · exact continuous_ofPartials.comp_continuousOn (continuousOn_pi.2 fun p => (g1 p).cont)
  · refine continuous_ofPartials.comp_continuousOn (continuousOn_pi.2 fun q => ?_)
    exact continuous_ofPartials.comp_continuousOn (continuousOn_pi.2 fun p => (g2 p q).cont)
  · have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have b1 : ‖G₁ r z‖ ≤ Fintype.card X * (C₁ * (1 + ‖z‖) ^ k₁) := norm_ofPartials_le (by positivity) fun p => h1 p r hr z
    have b2 : ‖G₂ r z‖ ≤ Fintype.card X * (Fintype.card X * (C₂ * (1 + ‖z‖) ^ k₂)) := norm_ofPartials_le (by positivity) fun q => norm_ofPartials_le (by positivity) fun p => h2 (p, q) r hr z
    have p1 : (1 + ‖z‖) ^ k₁ ≤ (1 + ‖z‖) ^ (k₁ + k₂) := pow_le_pow_right₀ hz (Nat.le_add_right _ _)
    have p2 : (1 + ‖z‖) ^ k₂ ≤ (1 + ‖z‖) ^ (k₁ + k₂) := pow_le_pow_right₀ hz (Nat.le_add_left _ _)
    constructor
    · refine b1.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul (le_add_of_nonneg_right (by positivity)) p1 (by positivity) (by positivity)
    · refine b2.trans ?_
      rw [← mul_assoc, ← mul_assoc, mul_assoc (Fintype.card X : ℝ)]
      exact mul_le_mul (le_add_of_nonneg_left (by positivity)) p2 (by positivity) (by positivity)

end Phi44Eps.Proofs.Transfer
