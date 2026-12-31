module
public import SigmaModel.Statements.Compact.Laws
import SigmaModel.Proofs.Excess.Slope.Grid

/-! CompactScheduleLegal (P2:L874–887): the terminal side is bounded below
by choosing H before β, and all earlier sides dominate the terminal side. -/

public section

namespace SigmaModel
open Compact Filter

private theorem side_div (L R i : ℕ) :
    side L R (i + 1) = side L R i / L := by
  simp only [side, pow_succ, Nat.div_div_eq_div_mul]

private theorem side_mono (L R : ℕ) :
    Antitone (side L R) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [side_div]
  exact Nat.div_le_self _ _

private theorem schedule_top_bound {n L : ℕ} (hL : 2 ≤ L) {H β D₀ : ℝ}
    (hx : 0 ≤ logLength n β - logLength n H - D₀) :
    ((L ^ top n L H β D₀ : ℕ) : ℝ) ≤
      Real.exp (logLength n β - logLength n H - D₀) := by
  have hl : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hp : (0 : ℝ) < L := by linarith
  have hlog := Real.log_pos hl
  have hf := Nat.floor_le (div_nonneg hx hlog.le)
  have he := (le_div_iff₀ hlog).1 hf
  push_cast
  rw [← Real.exp_log hp, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr he

private theorem terminal_lower {n L R K : ℕ} {H β D₀ a : ℝ}
    (hL : 2 ≤ L) (ha : 0 < a) (hR : a * rBeta n β ≤ R)
    (hx : 0 ≤ logLength n β - logLength n H - D₀)
    (hH : (K : ℝ) ≤ a * Real.exp (logLength n H + D₀)) :
    K ≤ side L R (top n L H β D₀) := by
  have hl : 0 < L := by omega
  apply (Nat.le_div_iff_mul_le (pow_pos hl _)).2
  have hb := schedule_top_bound hL hx
  have hmul := mul_le_mul hH hb (by positivity) (by positivity :
    0 ≤ a * Real.exp (logLength n H + D₀))
  rw [mul_assoc, ← Real.exp_add] at hmul
  rw [show logLength n H + D₀ + (logLength n β - logLength n H - D₀) =
    logLength n β by ring] at hmul
  exact_mod_cast hmul.trans hR

private theorem reference_lower {mesh R J L : ℕ} (hm : 0 < mesh) :
    side L R J ≤ referenceTerminal mesh R J L := by
  unfold referenceTerminal
  have h := Nat.mod_lt (4 * (side L R J + 1) + mesh - 1) hm
  have he := Nat.div_add_mod (4 * (side L R J + 1) + mesh - 1) mesh
  omega

theorem CompactScheduleLegal.proof : CompactScheduleLegal.Stmt := by
  intro n L hn hL hdy a D₀ mesh sideMin ha hD hm
  let K := max (max 3 L) sideMin
  have ht : Tendsto (fun H => a * Real.exp (logLength n H + D₀)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop.comp (tendsto_logLength hn)).const_mul_atTop ha)
    exact Filter.Eventually.of_forall fun H =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (K : ℝ))
  refine ⟨max 1 H₁, le_max_left _ _, fun H hH => ?_⟩
  have hH0 : 1 ≤ H := (le_max_left _ _).trans hH
  have hHK : (K : ℝ) ≤ a * Real.exp (logLength n H + D₀) :=
    hH₁ H ((le_max_right _ _).trans hH)
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.1
    ((tendsto_logLength hn).eventually_ge_atTop (logLength n H + D₀))
  refine ⟨max H β₁, le_max_left _ _, fun β hβ R hR => ?_⟩
  have hx : 0 ≤ logLength n β - logLength n H - D₀ := by
    linarith [hβ₁ β ((le_max_right _ _).trans hβ)]
  let s : Schedule := ⟨n, L, H, β, D₀, R, mesh⟩
  have hK : K ≤ side L R s.J := terminal_lower hL ha hR hx hHK
  have hl : 0 < L := by omega
  have hs (ref : Bool) (i : ℕ) (hi : i ≤ s.J) : K ≤ s.sideAt ref i := by
    cases ref
    · exact hK.trans (side_mono L R hi)
    · change K ≤ referenceTerminal mesh R s.J L * L ^ (s.J - i)
      exact (hK.trans (reference_lower hm)).trans (Nat.le_mul_of_pos_right _ (pow_pos hl _))
  have haLegal (i : ℕ) (hi : i < s.J) :
      side L R i - L * side L R (i + 1) ≤ side L R (i + 1) := by
    have hk := hs false (i + 1) hi
    change K ≤ side L R (i + 1) at hk
    have he := Nat.div_add_mod (side L R i) L
    have hr := Nat.mod_lt (side L R i) hl
    rw [← side_div] at he
    dsimp [K] at hk
    omega
  have hv : s.Valid := by
    refine ⟨hn, hL, hdy, hm, hH0, (le_max_left _ _).trans hβ, hD, hx, ?_, ?_⟩
    · intro ref i hi
      have := hs ref i hi
      dsimp [K] at this
      omega
    · exact haLegal
  refine ⟨hv, ?_, ?_⟩
  · intro ref i hi
    exact (le_max_right _ _).trans (hs ref i hi)
  · intro ref i
    have hi : (i : ℕ) < s.J := i.isLt
    have h3 : 3 ≤ s.sideAt ref (i + 1) := hv.2.2.2.2.2.2.2.2.1 ref _ i.isLt
    cases ref
    · change 3 ≤ side L R (i + 1) ∧ 2 ≤ L ∧
        L * side L R (i + 1) ≤ side L R i ∧
        side L R i - L * side L R (i + 1) < L ∧
        side L R i - L * side L R (i + 1) ≤ side L R (i + 1)
      have he := Nat.div_add_mod (side L R i) L
      have hr := Nat.mod_lt (side L R i) hl
      rw [← side_div] at he
      exact ⟨h3, hL, by omega, by omega, haLegal i i.isLt⟩
    · let m := referenceTerminal mesh R s.J L
      have he : referenceSide L m s.J i =
          L * referenceSide L m s.J (i + 1) := by
        unfold referenceSide
        rw [show s.J - (i : ℕ) = s.J - (i + 1) + 1 by omega, pow_succ]
        ring
      change 3 ≤ referenceSide L m s.J (i + 1) ∧ 2 ≤ L ∧
        L * referenceSide L m s.J (i + 1) ≤ referenceSide L m s.J i ∧
        referenceSide L m s.J i - L * referenceSide L m s.J (i + 1) < L ∧
        referenceSide L m s.J i - L * referenceSide L m s.J (i + 1) ≤
          referenceSide L m s.J (i + 1)
      rw [he, Nat.sub_self]
      exact ⟨h3, hL, le_rfl, hl, Nat.zero_le _⟩

end SigmaModel
