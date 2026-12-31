module

public import SigmaModel.Statements.Moves.Reflection
public import SigmaModel.Proofs.Moves.RemainderAgreement.Tests
public import SigmaModel.Proofs.Moves.RemainderAgreement.Pairs

/-! CompactRemainderAgreement (P2:L1186).
Read off the matched Hessian entries by constant-field tests, and use
the exponential matrix tail to transfer increment agreement to the remainder. -/

public section

namespace SigmaModel

open Compact CompactQuartic CompactRemainder

theorem CompactRemainderAgreement.proof : CompactRemainderAgreement.Stmt := by
  intro n hn C c Cstar csp agr hC hc hCstar hcsp hagr
  obtain ⟨B, a, hB, ha, hregF⟩ := remainder_regular n hC hc hCstar hcsp
  obtain ⟨J, hJ, hjets⟩ := quartic_global n hn hB ha
  obtain ⟨M, hM, hmass⟩ := exp_square_mass hcsp
  let P := 128 * C + 12 * J
  let η := min (agr / 4) csp
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hη : 0 < η := lt_min (by positivity) hcsp
  refine ⟨C + (P + 4 * Cstar) * M, η, by positivity, hη, ?_⟩
  intro R s₀ _ _ τ hτ hτ₁ U K hU hhess hK hinc
  have hF := hregF R τ U K hU hK
  have hflat := remainder_aligned_flat hU hhess hτ
  have hjet (q : Config (Site R R) n) (hq : q ∈ chart τ) (u : ℝ)
      (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hchord : ∀ e, chord q e ≤ u)
      (x : Site R R) (v : Amb n) (hv : ‖v‖ ≤ 1) :
      |jet (remainder K U) q ![x] ![v]| ≤ J * u ^ 3 := by
    have h := hjets R τ (remainder K U) hF hflat q hq u hu hu₁ hchord 1
      (by decide) (by decide) ![x] ![v] (fun j => by fin_cases j; exact hv)
    have he : Real.exp (-(a / 8) * (diameter ![x] : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    exact h.trans (mul_le_of_le_one_right (by positivity) he)
  intro A A' s hs m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hq hv hm₀ hm₁
  have hs₀ : s₀ ≤ s := by omega
  have hcoeff (x : Site R R) (hx : x ∈ A) (y : Site R R) (hy : y ≠ x) :
      |symCoeff K x y - symCoeff K (matchEquiv m x) (matchEquiv m y)| * τ ^ 2 ≤
        P * Real.exp (-2 * (agr / 4) * s) := by
    have h := coefficient_agreement U K hn hτ hτ₁ hJ.le hagr hU.1 hinc hs₀
      m hm hjet hx (Ne.symm hy)
    simpa only [P, show -2 * (agr / 4) = -(agr / 2) by ring] using h
  have hQ := quadratic_agreement m hm hτ hτ₁ hP hCstar.le hη.le
    (min_le_right _ _) (min_le_left _ _) hK hq₀ hq₁ hm₀ hm₁ hq hv hcoeff (hmass R)
  have hI := hinc A A' s hs₀ m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hq hv hm₀ hm₁
  have hI' : |(U q₁ - U q₀) - (U v₁ - U v₀)| ≤ C * A.card * Real.exp (-η * s) := by
    refine hI.trans ?_
    gcongr
    have h := min_le_left (agr / 4) csp
    dsimp [η] at *
    linarith
  unfold remainder
  rw [show (U q₁ - spinQuadratic K q₁ - (U q₀ - spinQuadratic K q₀)) -
      (U v₁ - spinQuadratic K v₁ - (U v₀ - spinQuadratic K v₀)) =
      ((U q₁ - U q₀) - (U v₁ - U v₀)) -
        ((spinQuadratic K q₁ - spinQuadratic K q₀) -
          (spinQuadratic K v₁ - spinQuadratic K v₀)) by ring]
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero, zero_sub, abs_neg]
  exact (add_le_add hI' hQ).trans_eq (by ring)

end SigmaModel
