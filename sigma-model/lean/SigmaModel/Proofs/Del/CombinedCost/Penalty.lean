module

public import SigmaModel.Defs.Compact.Allocation
public import SigmaModel.Defs.Hist.Observation

/-!
# Why `DelCombinedCost.Stmt` asks for positive reserved penalties (x.del.combined, P2:L3735–3739)

The paper deduces `e.del.sum` from the input marginal of `p.cpt.omit` (P2:L3735). The domination of
the omitted laws comes from the reserved bond penalties `exp (-b ζ B_δ(chord V e) / 4)`, so it needs
`0 < B_δ` from the chord `ε` on, and a strength `b` large depending on the tests (P2:L984–997).

So `DelCombinedCost.Stmt` fixes the tests before `b₀` and assumes `0 < B_δ` from `ε` on:
`GradObservationInput` asks nothing of the tests beyond `CutoffGuards`, and the theorem below shows
that the guards allow the mollifier scale `δ` to be so large that every penalty vanishes on all
chords of unit spins. Then the reserved passes are identically one and give no gain.
-/

public section

namespace SigmaModel.DelCombinedCost

open Compact Hist

/-- The penalty vanishes below the mollifier scale. -/
theorem penalty_eq_zero (d : Tests) {s v : ℝ} (hs : 0 < s) (hv : v ^ 2 / 2 ≤ s) : d.B s v = 0 := by
  unfold Tests.B penalty
  have h0 : 0 ≤ v ^ 2 / 2 := by positivity
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro w hw
  rw [Set.uIcc_of_le h0] at hw
  have h1 : (∫ u in (0 : ℝ)..w / s, (1 - d.penProfile.f u) / u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro u hu
    rw [Set.uIcc_of_le (div_nonneg hw.1 hs.le)] at hu
    have hu1 : u ≤ 1 := hu.2.trans ((div_le_one hs).2 (hw.2.trans hv))
    simp [d.penProfile.one u hu1]
  simp [growth, h1]

/-- Raising `δ` keeps the cutoff guards and removes all three penalties on chords of length at
most two. In particular the positivity of `B_δ` from `ε` on, which `CompactReservedBonds` and the
paper's gain `exp (-c b |D|)` need, does not follow from the guards. -/
theorem exists_guards_without_penalty {R n : ℕ} [NeZero R] (d : Tests)
    (hd : CutoffGuards (R := R) (n := n) d) (hε : d.ε ≤ 2) :
    ∃ d' : Tests, CutoffGuards (R := R) (n := n) d' ∧ d'.T = d.T ∧ d'.τ = d.τ ∧ d'.ζ = d.ζ ∧
      (∀ v : ℝ, 0 ≤ v → v ≤ 2 →
        d'.B d'.δ v = 0 ∧ d'.B (d'.kpen * d'.δ) v = 0 ∧ d'.B (d'.h * d'.δ) v = 0) ∧
      ¬ (∀ s ≥ d'.ε, 0 < d'.B d'.δ s) := by
  obtain ⟨hv, hT, hE⟩ := hd
  obtain ⟨hh, hk, hζ, hζ1, hτ, hτ1, hν, hT0, hr, hr1, hσ, hε0, hm, -, hw⟩ := hv
  set δ' : ℝ := 2 + 2 / d.kpen + 2 / d.h with hδ'
  have hk2 : 0 < 2 / d.kpen := div_pos two_pos hk
  have hh2 : 0 < 2 / d.h := div_pos two_pos hh
  have hpos : 0 < δ' := by positivity
  have h2δ : 2 ≤ δ' := by linarith
  have h2k : 2 ≤ d.kpen * δ' := by
    have : d.kpen * (2 / d.kpen) = 2 := by field_simp
    nlinarith [mul_pos hk hh2]
  have h2h : 2 ≤ d.h * δ' := by
    have : d.h * (2 / d.h) = 2 := by field_simp
    nlinarith [mul_pos hh hk2]
  set d' : Tests := { d with δ := δ' } with hd'
  have hz : ∀ v : ℝ, 0 ≤ v → v ≤ 2 →
      d'.B d'.δ v = 0 ∧ d'.B (d'.kpen * d'.δ) v = 0 ∧ d'.B (d'.h * d'.δ) v = 0 := by
    intro v h0 h2
    have hsq : v ^ 2 / 2 ≤ 2 := by nlinarith
    exact ⟨penalty_eq_zero d' hpos (hsq.trans h2δ),
      penalty_eq_zero d' (mul_pos hk hpos) (hsq.trans h2k),
      penalty_eq_zero d' (mul_pos hh hpos) (hsq.trans h2h)⟩
  refine ⟨d', ⟨⟨hh, hk, hζ, hζ1, hτ, hτ1, hν, hT0, hr, hr1, hσ, hε0, hm, hpos, hw⟩, hT, hE⟩,
    rfl, rfl, rfl, hz, fun h => ?_⟩
  have h1 := h d.ε (le_refl d.ε)
  rw [(hz d.ε hε0.le hε).1] at h1
  exact lt_irrefl _ h1

/-- With such tests the reserved coarse bond pass is identically one, at every strength. -/
theorem reserved_pass_eq_one {g : Grid} {n : ℕ} (A : Allocation g) (φ : ℝ → ℝ) (d : Tests)
    (b θ : ℝ) (q : Config g.X n) (V : Config g.Y n) (S : Config g.X n) (e : Bond g.coarse)
    (hB : ∀ v : ℝ, 0 ≤ v → v ≤ 2 → d.B d.δ v = 0) :
    A.pass φ d b θ q V S (.inr (.inl (.inl e))) = 1 := by
  have h : d.B d.δ (chord V e) = 0 := by
    refine hB _ (norm_nonneg _) ((norm_sub_le _ _).trans ?_)
    simp only [norm_eq_of_mem_sphere]
    norm_num
  change Real.exp (-b * d.ζ * d.B d.δ (chord V e) / 4) = 1
  rw [h]
  simp

end SigmaModel.DelCombinedCost
