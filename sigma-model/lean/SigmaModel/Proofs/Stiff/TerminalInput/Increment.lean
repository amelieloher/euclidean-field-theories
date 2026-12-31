module

public import SigmaModel.Defs.Compact.Energy
import SigmaModel.Proofs.Moves.PenaltyJets.Increment
import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Terminal energy increments (P2:L2459–2463)

On the same grid the penalty cancels as soon as the margin reaches one.
At margin zero, the number of bonds meeting the changed sites bounds its cost.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.TerminalHistoryInput

variable {R n : ℕ} [NeZero R]

private def identityMatch (A : Finset (Site R R)) (s : ℕ) : Match A A s where
  equiv := Equiv.refl _
  changed _ := Iff.rfl
  adjacency _ _ := Iff.rfl
  sign _ := 1
  shift _ := 0
  sign_ok _ := Or.inl rfl
  sameGrid := true
  same_side _ := rfl
  cross h := by cases h
  coordinate _ _ := by simp
  margin _ _ _ h := by simp at h
  target_margin _ _ _ _ h := by simp at h

/-- Restrict a same-grid matched increment to the identity map of a neighbourhood. -/
theorem incrementMatch_identity {τ C a : ℝ} {s₀ : ℕ}
    {U U' : Config (Site R R) n → ℝ} (h : IncrementMatch true τ C a s₀ U U')
    (A : Finset (Site R R)) {s : ℕ} (hs : s₀ ≤ s)
    {q₀ q₁ v₀ v₁ : Config (Site R R) n}
    (hq₀ : q₀ ∈ chart τ) (hq₁ : q₁ ∈ chart τ) (hv₀ : v₀ ∈ chart τ) (hv₁ : v₁ ∈ chart τ)
    (hq : ∀ x ∉ A, q₀ x = q₁ x) (hv : ∀ x ∉ A, v₀ x = v₁ x)
    (h₀ : ∀ x ∈ neighbourhood A s, q₀ x = v₀ x)
    (h₁ : ∀ x ∈ neighbourhood A s, q₁ x = v₁ x) :
    |(U q₁ - U q₀) - (U' v₁ - U' v₀)| ≤ C * A.card * Real.exp (-a * s) :=
  h A A s hs (identityMatch A s) rfl q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hq hv
    (fun x => h₀ x x.2) (fun x => h₁ x x.2)

private theorem card_incident_le (A : Finset (Site R R)) :
    (Finset.univ.filter fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A).card ≤ 4 * A.card := by
  classical
  let S (x : Site R R) := Finset.univ.filter fun e : Bond R => e.1 = x ∨ e.tip = x
  have h : (Finset.univ.filter fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A) = A.biUnion S := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
    constructor
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · rintro ⟨x, hx, h | h⟩
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
  rw [h]
  calc
    _ ≤ ∑ x ∈ A, (S x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ A, 4 := Finset.sum_le_sum fun x _ => CompactPenaltyRegularity.card_bonds_at_le x
    _ = 4 * A.card := by simp [Nat.mul_comm]

/-- A change supported on `A` alters a sum of bounded chord functions by at most
twice their bound per incident bond. -/
theorem abs_bondSum_increment_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {A : Finset (Site R R)} {q₀ q₁ : Config (Site R R) n}
    (hq : ∀ x ∉ A, q₀ x = q₁ x)
    (hf : ∀ e : Bond R, |f (chord q₀ e)| ≤ M ∧ |f (chord q₁ e)| ≤ M) :
    |(∑ e : Bond R, f (chord q₁ e)) - ∑ e : Bond R, f (chord q₀ e)| ≤ 8 * M * A.card := by
  let S := Finset.univ.filter fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.filter_subset _ _)
    (s₁ := S) (f := fun e => f (chord q₁ e) - f (chord q₀ e))]
  · calc
      _ ≤ ∑ e ∈ S, |f (chord q₁ e) - f (chord q₀ e)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ S.card • (2 * M) :=
        Finset.sum_le_card_nsmul _ _ _ fun e _ =>
          (abs_sub _ _).trans (((add_le_add (hf e).2 (hf e).1)).trans_eq (by ring))
      _ ≤ 8 * M * A.card := by
        rw [nsmul_eq_mul]
        have hcard : (S.card : ℝ) ≤ 4 * A.card := by exact_mod_cast card_incident_le A
        calc
          _ ≤ (4 * (A.card : ℝ)) * (2 * M) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  · intro e _ he
    have ho : e.1 ∉ A ∧ e.tip ∉ A := by simpa [S] using he
    simp only [chord, hq _ ho.1, hq _ ho.2, sub_self]

/-- The same-grid penalty increment estimate holds down to margin zero. -/
theorem penaltyIncrementEstimate (t : Tests) (hζ : 0 ≤ t.ζ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      ∀ (A : Finset (Site R R)) (s : ℕ) (q₀ q₁ v₀ v₁ : Config (Site R R) n),
      (∀ x ∉ A, q₀ x = q₁ x) → (∀ x ∉ A, v₀ x = v₁ x) →
      (∀ x ∈ neighbourhood A s, q₀ x = v₀ x) → (∀ x ∈ neighbourhood A s, q₁ x = v₁ x) →
      |(t.V q₁ - t.V q₀) - (t.V v₁ - t.V v₀)| ≤ C * A.card * Real.exp (-a * s) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 2) (penalty_smooth t t.δ).continuous.continuousOn
  have hM₀ : 0 ≤ |M| := abs_nonneg _
  refine ⟨16 * t.ζ * |M|, by positivity, fun R _ hR A s q₀ q₁ v₀ v₁ hq hv h₀ h₁ => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hf (q : Config (Site R R) n) (e : Bond R) : |t.B t.δ (chord q e)| ≤ |M| := by
      rw [← Real.norm_eq_abs]
      refine (hM _ ⟨norm_nonneg _, ?_⟩).trans (le_abs_self _)
      exact (norm_sub_le _ _).trans (by norm_num)
    have hb (q q' : Config (Site R R) n) (h : ∀ x ∉ A, q x = q' x) :
        |t.V q' - t.V q| ≤ t.ζ * (8 * |M| * A.card) := by
      simp only [Tests.V, ← mul_sub, abs_mul, abs_of_nonneg hζ]
      exact mul_le_mul_of_nonneg_left
        (abs_bondSum_increment_le hM₀ h fun e => ⟨hf q e, hf q' e⟩) hζ
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact (abs_sub _ _).trans ((add_le_add (hb q₀ q₁ hq) (hb v₀ v₁ hv)).trans_eq (by ring))
  · have he := CompactPenaltyRegularity.bond_increment_eq hR (t.B t.δ) hs
      (identityMatch A s) hq hv (fun x => h₀ x x.2) (fun x => h₁ x x.2)
    simp only [Tests.V, ← mul_sub, ← Finset.sum_sub_distrib, he, sub_self, abs_zero]
    positivity

end SigmaModel.TerminalHistoryInput
