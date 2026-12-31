module

public import SigmaModel.Statements.Moves.Reflection
public import SigmaModel.Proofs.Moves.ReflectedMagnitude.Bounds

/-!
# CompactReflectedMagnitude (P2:L1212–1224)

The signed rectangle is contracted toward its held first coordinate. Along
each step the agreement estimate controls the exterior of the second interval.
The one-coordinate terms obey the stripe-volume bound used for centering.
-/

public section

namespace SigmaModel

open Compact

namespace CompactReflectedMagnitude

noncomputable section

variable {R n : ℕ} [NeZero R] {τ C c : ℝ}

private theorem reflectionTerm_eq (d : ClampData R n τ C c) (S : Finset (Fin 2))
    (h₁ : d.b₁ = decide (0 ∈ S)) (h₂ : d.b₂ = decide (1 ∈ S)) (α : ℝ) :
    reflectionTerm d.G d.q d.a d.m (1 - α) S =
      (d.G (d.field d.m d.m) - d.G (d.field d.m 0) -
        (d.G (d.field 0 d.m) - d.G (d.field 0 0))) +
      α * ((d.G (d.field d.m 0) - d.G (d.field 0 0)) +
        (d.G (d.field 0 d.m) - d.G (d.field 0 0))) := by
  unfold ClampData.field clampedField
  simp only [reflectionTerm, clampAxis_full, clampAxis_zero, h₁, h₂]
  ring

private theorem term_bound (d : ClampData R n τ C c) (S : Finset (Fin 2))
    (h₁ : d.b₁ = decide (0 ∈ S)) (h₂ : d.b₂ = decide (1 ∈ S))
    {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) (hα' : α ≤ (2 * d.m + 1 : ℝ) / R)
    (hmass : ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-c * siteDist x y) ≤ M) :
    |reflectionTerm d.G d.q d.a d.m (1 - α) S| ≤
      (36 * C * (Real.exp c * M + 2)) * (d.m : ℝ)^3 := by
  have hC := d.hC
  have hR : 0 < (R : ℝ) := by
    exact_mod_cast (NeZero.pos R)
  have hαR : α * R ≤ (2 * d.m + 1 : ℝ) := (le_div_iff₀ hR).mp hα'
  have hm : (2 : ℝ) ≤ d.m := by exact_mod_cast d.hm
  have hm3 : (2 * d.m + 1 : ℝ) ≤ 3 * d.m := by linarith
  rw [reflectionTerm_eq d S h₁ h₂ α]
  calc
    _ ≤ (d.m : ℝ) * (4 * C * ((2 * d.m + 1 : ℝ)^2 * Real.exp c * M)) +
        α * (2 * ((d.m : ℝ) * (4 * C * ((2 * d.m + 1 : ℝ) * R)))) := by
      refine (abs_add_le _ _).trans (add_le_add (d.mixed_bound hM hmass) ?_)
      rw [abs_mul, abs_of_nonneg hα, two_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add d.left_bound d.right_bound)) hα
    _ = 4 * C * d.m * (2 * d.m + 1 : ℝ)^2 * (Real.exp c * M) +
        8 * C * d.m * (2 * d.m + 1 : ℝ) * (α * R) := by ring
    _ ≤ 4 * C * d.m * (2 * d.m + 1 : ℝ)^2 * (Real.exp c * M) +
        8 * C * d.m * (2 * d.m + 1 : ℝ) * (2 * d.m + 1 : ℝ) := by
      gcongr
    _ = 4 * C * d.m * (2 * d.m + 1 : ℝ)^2 * (Real.exp c * M + 2) := by ring
    _ ≤ 4 * C * d.m * (3 * d.m : ℝ)^2 * (Real.exp c * M + 2) := by
      gcongr
    _ = _ := by ring

omit [NeZero R] in
private theorem signed_sum_bound {G : Config (Site R R) n → ℝ}
    {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {t B : ℝ}
    (hterm : ∀ S, |reflectionTerm G q a m t S| ≤ B) :
    |reflectedEnergy G q a m t| ≤ 4 * B := by
  classical
  unfold reflectedEnergy
  calc
    _ ≤ ∑ S : Finset (Fin 2), |(-(1 / 2 : ℝ)) ^ S.card * reflectionTerm G q a m t S| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset (Fin 2), B := by
      apply Finset.sum_le_sum
      intro S _
      rw [abs_mul, abs_pow]
      have h : |-(1 / 2 : ℝ)| ^ S.card ≤ 1 := pow_le_one₀ (abs_nonneg _) (by norm_num)
      simpa using mul_le_mul h (hterm S) (abs_nonneg _) zero_le_one
    _ = _ := by simp [Fintype.card_finset]

end

end CompactReflectedMagnitude

open CompactReflectedMagnitude in
theorem CompactReflectedMagnitude.proof : CompactReflectedMagnitude.Stmt := by
  intro n _ C c hC hc
  obtain ⟨M, hM, hmass⟩ := CompactQuartic.exp_mass hc
  refine ⟨4 * (36 * C * (Real.exp c * M + 2)), by positivity, ?_⟩
  intro R m _ hm hR τ hτ hτ' G hG a q hq
  have hbound (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ (2 * m + 1 : ℝ) / R) :
      |reflectedEnergy G q a m (1 - α)| ≤
        4 * (36 * C * (Real.exp c * M + 2)) * (m : ℝ)^3 := by
    have hb := signed_sum_bound (G := G) (q := q) (a := a) (m := m) (t := 1 - α)
      (B := (36 * C * (Real.exp c * M + 2)) * (m : ℝ)^3) ?_
    · exact hb.trans_eq (by ring)
    · intro S
      let d : ClampData R n τ C c :=
        ⟨m, hR, hm, hτ, hτ', hC, hc, G, hG, a, q, hq, decide (0 ∈ S), decide (1 ∈ S)⟩
      exact term_bound d S rfl rfl hM hα hα' hmass
  constructor
  · simpa using hbound 0 le_rfl (by positivity)
  · exact hbound ((2 * m + 1 : ℝ) / R) (by positivity) le_rfl

end SigmaModel

