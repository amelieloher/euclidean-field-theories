module

public import SigmaModel.Defs.Tilt.Reference
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The order of constants of p.cal, P2:L980–988, for the assemblies of Section 10
`Tilt.ForLargeRules` is closed under conjunction and under consequences for valid rules.
-/

@[expose] public section

namespace SigmaModel.Tilt

open Filter SigmaModel.Compact

/-- Large `β` makes the number of levels large. -/
theorem large_depth (n L : ℕ) (H D₀ : ℝ) (j : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, j ≤ top n L H β D₀ := by
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hn2 : (0:ℝ) < (n:ℝ)-2 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht : Tendsto (fun β : ℝ => logLength n β) atTop atTop := by
    have hev : ∀ᶠ β : ℝ in atTop, β / ((n:ℝ)-2) ≤ logLength n β := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
      unfold logLength
      apply div_le_div_of_nonneg_right _ hn2.le
      have := Real.log_le_sub_one_of_pos hβ
      have := Real.pi_gt_three
      nlinarith
    exact tendsto_atTop_mono' _ hev (tendsto_id.atTop_div_const hn2)
  obtain ⟨β₀, h⟩ := eventually_atTop.mp
    (ht.eventually_ge_atTop (j*Real.log L + logLength n H + D₀))
  refine ⟨β₀, fun β hβ => ?_⟩
  unfold top
  apply Nat.le_floor
  rw [le_div_iff₀ hlog]
  have := h β hβ
  linarith

variable {P Q : Cal.Rules → Prop}

/-- A valid rule set carries the free tower. -/
theorem freeInput_of_valid {r : Cal.Rules} (hv : r.Valid) : FreeInput r := by
  unfold Cal.Rules.Valid at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, h0, hF, hC, _⟩ := hv
  exact ⟨h0, hF, hC⟩

/-- `Cal.ForLargeRules` passes to consequences. -/
theorem calRules_mono (h : ∀ r : Cal.Rules, r.Valid → P r → Q r)
    (hp : Cal.ForLargeRules P) : Cal.ForLargeRules Q := by
  intro k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨L₀, hL₀, hp⟩ := hp k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨L₀, hL₀, fun L hL hd core hk hcL hN kpen ζ a1 a2 a3 a4 => ?_⟩
  obtain ⟨τ₀, hτ₀, hp⟩ := hp L hL hd core hk hcL hN kpen ζ a1 a2 a3 a4
  refine ⟨τ₀, hτ₀, fun τ hτ ht => ?_⟩
  obtain ⟨σ₀, hσ₀, hp⟩ := hp τ hτ ht
  exact ⟨σ₀, hσ₀, fun r hr hv b c d e f g g' => h r hv (hp r hr hv b c d e f g g')⟩

/-- Two requirements of `Cal.ForLargeRules` hold together. -/
theorem calRules_and (hp : Cal.ForLargeRules P) (hq : Cal.ForLargeRules Q) :
    Cal.ForLargeRules fun r => P r ∧ Q r := by
  intro k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨Lp, hLp, hp⟩ := hp k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨Lq, -, hq⟩ := hq k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨max Lp Lq, hLp.trans (le_max_left _ _),
    fun L hL hd core hk hcL hN kpen ζ a1 a2 a3 a4 => ?_⟩
  obtain ⟨τp, b1, hp⟩ := hp L ((le_max_left _ _).trans hL) hd core hk hcL hN kpen ζ a1 a2 a3 a4
  obtain ⟨τq, b2, hq⟩ := hq L ((le_max_right _ _).trans hL) hd core hk hcL hN kpen ζ a1 a2 a3 a4
  refine ⟨min τp τq, lt_min b1 b2, fun τ hτ ht => ?_⟩
  obtain ⟨σp, c1, hp⟩ := hp τ hτ (ht.trans (min_le_left _ _))
  obtain ⟨σq, c2, hq⟩ := hq τ hτ (ht.trans (min_le_right _ _))
  exact ⟨min σp σq, lt_min c1 c2, fun r hr hv b c d e f g g' =>
    ⟨hp r hr hv b c d e (f.trans (min_le_left _ _)) g g',
      hq r hr hv b c d e (f.trans (min_le_right _ _)) g g'⟩⟩

theorem forLargeRules_mono (h : ∀ r : Cal.Rules, r.Valid → P r → Q r)
    (hp : Tilt.ForLargeRules P) : Tilt.ForLargeRules Q :=
  calRules_mono (fun r hv hp hf => h r hv (hp hf)) hp

theorem forLargeRules_and (hp : Tilt.ForLargeRules P) (hq : Tilt.ForLargeRules Q) :
    Tilt.ForLargeRules fun r => P r ∧ Q r :=
  calRules_mono (fun _ _ h hf => ⟨h.1 hf, h.2 hf⟩) (calRules_and hp hq)

end SigmaModel.Tilt
