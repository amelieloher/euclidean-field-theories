module

public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure

/-! Integer rectangle comparison (L2771–L2779, L6206, L7316). -/

public section

namespace SigmaModel.CountWindow

/-- The excess per site decreases when either legal integer side increases. -/
theorem normalized_excess_le {n s u t w : ℕ}
    [NeZero s] [NeZero u] [NeZero t] [NeZero w] {β p : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hp : IsPressure n β p)
    (hs : 3 ≤ s) (hu : 3 ≤ u) (hst : s ≤ t) (huw : u ≤ w) :
    excess n β p t w / ((t : ℝ) * w) ≤ excess n β p s u / ((s : ℝ) * u) := by
  have hw := hu.trans huw
  have ht := hs.trans hst
  let f (k : ℕ) := excess n β p (k + 3) w / (((k + 3 : ℕ) : ℝ) * w)
  have hf : Antitone f := antitone_nat_of_succ_le fun k =>
    (LocRectanglePressure.proof n hn β p hβ hp (k + 3) w (by omega) hw).2.2.2.1
  let g (k : ℕ) := excess n β p s (k + 3) / ((s : ℝ) * (k + 3 : ℕ))
  have hg : Antitone g := antitone_nat_of_succ_le fun k =>
    (LocRectanglePressure.proof n hn β p hβ hp s (k + 3) hs (by omega)).2.2.2.2
  have h₁ := hf (Nat.sub_le_sub_right hst 3)
  have h₂ := hg (Nat.sub_le_sub_right huw 3)
  simp only [f, Nat.sub_add_cancel hs, Nat.sub_add_cancel ht] at h₁
  simp only [g, Nat.sub_add_cancel hu, Nat.sub_add_cancel hw] at h₂
  exact h₁.trans h₂

/-- The area comparison obtained from the normalized integer rectangle inequality. -/
theorem excess_le {n s u t w : ℕ}
    [NeZero s] [NeZero u] [NeZero t] [NeZero w] {β p : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hp : IsPressure n β p)
    (hs : 3 ≤ s) (hu : 3 ≤ u) (hst : s ≤ t) (huw : u ≤ w) :
    excess n β p t w ≤ ((t : ℝ) * w / ((s : ℝ) * u)) * excess n β p s u := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hw : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have harea := mul_pos ht hw
  calc
    excess n β p t w ≤ excess n β p s u / ((s : ℝ) * u) * ((t : ℝ) * w) :=
      (div_le_iff₀ harea).mp (normalized_excess_le hn hβ hp hs hu hst huw)
    _ = _ := by ring

end SigmaModel.CountWindow
