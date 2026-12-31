module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Units of length and time, remaining stiffness and the grid (paper, L251–L273)

`B(r) = Φ⁻¹(Φ(β) - log r)` on the increasing branch (e.scales) is written as a relation
`IsRemaining n β r B`. No inverse is chosen: a statement about `B(r)` is made for every `B` in this
relation. `isRemaining_unique` and `exists_isRemaining` show that there is exactly one such `B` as long
as `β ≥ 1/2π` and `log r ≤ Φ(β) - Φ(1/2π)`, so no statement is vacuous and none depends on a convention where the
inverse does not exist.
-/

@[expose] public section

open Real

namespace SigmaModel

/-- `Φ(b) = (2πb - log b)/(n-2)` (e.units), L252. -/
noncomputable def logLength (n : ℕ) (b : ℝ) : ℝ := (2 * π * b - log b) / ((n : ℝ) - 2)

/-- The unit of length `r_β = e^{Φ(β)}` (e.units). -/
noncomputable def rBeta (n : ℕ) (β : ℝ) : ℝ := exp (logLength n β)

/-- The unit of time `T_β = r_β²/β` (e.units). -/
noncomputable def tBeta (n : ℕ) (β : ℝ) : ℝ := rBeta n β ^ 2 / β

/-- `B = B(r)` of (e.scales), L256–L260: `r ≥ 1` and `Φ(B) = Φ(β) - log r` on the increasing branch `B ≥ 1/(2π)`. The
condition `β ≥ 1/(2π)` puts `β = B(1)` on the same branch. Without it `Φ(β)` is also large for `β` near
zero, and a statement "for `B(r)` large" would speak about high temperature. -/
def IsRemaining (n : ℕ) (β r B : ℝ) : Prop :=
  1 ≤ r ∧ (2 * π)⁻¹ ≤ β ∧ (2 * π)⁻¹ ≤ B ∧ logLength n B = logLength n β - log r

/-- `θ = (B/β)^κ`, `κ = 1/(n-2)` (e.scales). -/
noncomputable def mobilityScale (n : ℕ) (β B : ℝ) : ℝ := (B / β) ^ (((n : ℝ) - 2)⁻¹)

/-- The last grid level `N` of (e.grid), L264. Used for `β ≥ H` only. -/
noncomputable def gridTop (n L : ℕ) (H β : ℝ) : ℕ :=
  ⌊(logLength n β - logLength n H) / log L⌋₊

/-- `L` is a power of two (L262). -/
def IsDyadic (L : ℕ) : Prop := ∃ k : ℕ, L = 2 ^ k

/-- A full weak period (L271): a side `R ≥ 3` (L200) which is a multiple of `m_* ℓ_N`, `m_* ≥ 1`. -/
def IsFullWeakPeriod (n L mStar : ℕ) (H β : ℝ) (R : ℕ) : Prop :=
  3 ≤ R ∧ 1 ≤ mStar ∧ mStar * L ^ gridTop n L H β ∣ R

theorem logLength_strictMonoOn {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (logLength n) (Set.Ici (2 * π)⁻¹) := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hπ : 0 < 2 * π := by positivity
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hπ) hx
  have hy0 : 0 < y := hx0.trans hxy
  have hlog : log y - log x < 2 * π * (y - x) := by
    have h1 : log (y / x) < y / x - 1 :=
      log_lt_sub_one_of_pos (div_pos hy0 hx0) (by rw [ne_eq, div_eq_one_iff_eq hx0.ne']; exact hxy.ne')
    rw [log_div hy0.ne' hx0.ne'] at h1
    have h2 : y / x - 1 = x⁻¹ * (y - x) := by field_simp
    have h3 : x⁻¹ ≤ 2 * π := by
      have := inv_anti₀ (inv_pos.mpr hπ) (Set.mem_Ici.mp hx)
      simpa using this
    nlinarith [mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hxy.le)]
  unfold logLength
  exact div_lt_div_of_pos_right (by nlinarith) hn'

/-- There is at most one `B(r)`. -/
theorem isRemaining_unique {n : ℕ} (hn : 3 ≤ n) {β r B B' : ℝ} (h : IsRemaining n β r B)
    (h' : IsRemaining n β r B') : B = B' :=
  (logLength_strictMonoOn hn).injOn h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)

/-- `B(r)` exists whenever `Φ(β) - log r` is at least the minimum `Φ(1/2π)` of the increasing branch. -/
theorem exists_isRemaining {n : ℕ} (hn : 3 ≤ n) {β r : ℝ} (hr : 1 ≤ r) (hβ : (2 * π)⁻¹ ≤ β)
    (h : logLength n (2 * π)⁻¹ ≤ logLength n β - log r) : ∃ B, IsRemaining n β r B := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hπ : 0 < 2 * π := by positivity
  set y := logLength n β - log r with hy
  have hπ3 : 3 < π := pi_gt_three
  set b : ℝ := max (2 * π)⁻¹ (((n : ℝ) - 2) * y) with hb
  have hb0 : 0 < b := lt_of_lt_of_le (inv_pos.mpr hπ) (le_max_left _ _)
  have hup : y ≤ logLength n b := by
    unfold logLength
    rw [le_div_iff₀ hn']
    have h1 : log b ≤ b - 1 := log_le_sub_one_of_pos hb0
    have h2 : ((n : ℝ) - 2) * y ≤ b := le_max_right _ _
    nlinarith
  have hcont : ContinuousOn (logLength n) (Set.Icc (2 * π)⁻¹ b) := by
    unfold logLength
    refine ContinuousOn.div_const (ContinuousOn.sub (by fun_prop) ?_) _
    exact continuousOn_log.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hπ) hx.1)
  obtain ⟨B, hB, hBy⟩ := intermediate_value_Icc (le_max_left _ _) hcont ⟨h, hup⟩
  exact ⟨B, hr, hβ, hB.1, hBy⟩

/-- At `r = 1` the remaining stiffness is `β`. -/
theorem isRemaining_one {n : ℕ} {β : ℝ} (hβ : (2 * π)⁻¹ ≤ β) : IsRemaining n β 1 β :=
  ⟨le_rfl, hβ, hβ, by simp⟩

/-- The stiffness decreases with the length: `B(r) ≤ β` for `r ≥ 1`. -/
theorem IsRemaining.le {n : ℕ} (hn : 3 ≤ n) {β r B : ℝ} (h : IsRemaining n β r B) : B ≤ β :=
  ((logLength_strictMonoOn hn).le_iff_le h.2.2.1 h.2.1).mp (by rw [h.2.2.2]; linarith [log_nonneg h.1])

/-- `γ = (n-2) log L / (2π)` (L347). -/
noncomputable def stiffGamma (n L : ℕ) : ℝ := ((n : ℝ) - 2) * log L / (2 * π)

/-- The scales with `k` observations left (L1016–L1020) for the parameters `H` and `P = P_cut`:
`H(k) = H + γk`, `M_k = ⌈log² H(k)⌉`, `p_k = (log H(k))^P`, `u_k = p_k / √H(k)`. -/
noncomputable def stepH (n L : ℕ) (H : ℝ) (k : ℕ) : ℝ := H + stiffGamma n L * k

/-- `M_k = ⌈log² H(k)⌉` (L1018). -/
noncomputable def stepM (n L : ℕ) (H : ℝ) (k : ℕ) : ℕ := ⌈log (stepH n L H k) ^ 2⌉₊

/-- `p_k = (log H(k))^P` (L1019). -/
noncomputable def stepP (n L : ℕ) (H P : ℝ) (k : ℕ) : ℝ := log (stepH n L H k) ^ P

/-- `u_k = p_k / √H(k)` (L1019). -/
noncomputable def stepU (n L : ℕ) (H P : ℝ) (k : ℕ) : ℝ := stepP n L H P k / √(stepH n L H k)

/-- `δ_k = H(k)^{-3} (log H(k))^D` (L1090). -/
noncomputable def stepDelta (n L : ℕ) (H D : ℝ) (k : ℕ) : ℝ :=
  log (stepH n L H k) ^ D / stepH n L H k ^ 3

/-- `w_k = exp(-p_k^{1/4})` (L1091). -/
noncomputable def stepW (n L : ℕ) (H P : ℝ) (k : ℕ) : ℝ := exp (-stepP n L H P k ^ (1 / 4 : ℝ))

end SigmaModel
