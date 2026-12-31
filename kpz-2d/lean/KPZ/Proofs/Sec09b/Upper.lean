module

public import KPZ.Statements.Sec09b.Drop
public import KPZ.Statements.Sec09b.Tilt
public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Sec09b.Upper.OneFactor
import KPZ.Proofs.Sec09b.Upper.Scale
import KPZ.Proofs.Sec09b.Upper.Variance

/-!
# Proposition 9.25: why the size grows more slowly than `√T`

All steps of the paper's proof of Proposition 9.25 are carried out here, from the statements of
Lemma 9.21 (`IntervalEffectBound`: the energy bound, the variance bound and the square-root
bound with one common constant), Lemma 9.24 (`GroupingLowersEnergy`, with `ε = 1/(32 C_∘²)`)
and Lemma 8.6 (`RoughBounds`, proved: `A(2) ≤ C`):

* the energies at the scales `J^i s` satisfy the recursion of Lemma 9.24; the last one bounds
  the variance; `A(N₀ s) ≤ ½ √N₀ A(s)` for `s ≥ s₀`, `N₀ = J^k` (9.23);
* from (9.23) and the square-root bound to
  `A(T)/A(S) ≤ K (T/S)^{c_*}`, `c_* = 1/2 - log 2 / log N₀`;
* the `L²` bound of Lemma 8.6 bounds the variance.

The hypothesis `SizeGrows` (Proposition 9.17) is not used: the paper's proof of Proposition 9.25
does not use it.
-/

public section

open MeasureTheory ProbabilityTheory

namespace KPZ

/-- **Proposition 9.25** (Why it grows more slowly than `√T`), from Lemma 9.21 and
Lemma 9.24. -/
theorem growthUpperBound_of (h1 : KPZ.IntervalEffectBound.Stmt)
    (h2 : KPZ.GroupingLowersEnergy.Stmt) :
    KPZ.GrowthUpperBound.Stmt := by
  intro η C₀ hC₀
  obtain ⟨C, Cp, hcent⟩ := h1 η C₀ hC₀
  obtain ⟨Cr, Cpr, hCr, hCpr, hrough⟩ := KPZ.roughBounds η C₀ hC₀
  -- the common constant `C_∘ ≥ 1` in the bounds of Lemma 9.21
  set C' : ℝ := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'C : C ≤ C' := le_max_left _ _
  have hC'pos : 0 < C' := by linarith
  -- `ε = 1/(32 C_∘²)`, then `s₀` and `J` of Lemma 9.24
  set ε : ℝ := 1 / (32 * C' ^ 2) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨s₀, J, hJ, hdrop⟩ := h2 η C₀ hC₀ ε hεpos
  -- the integer `k`
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (32 * C') by positivity)
    (show (7 / 8 : ℝ) < 1 by norm_num)
  set k : ℕ := max n 4 with hk
  have hk4 : 4 ≤ k := le_max_right _ _
  have hCk : C' * (7 / 8 : ℝ) ^ k ≤ 1 / 32 := by
    have h1 : (7 / 8 : ℝ) ^ k ≤ (7 / 8) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    calc C' * (7 / 8 : ℝ) ^ k ≤ C' * (1 / (32 * C')) := by
          gcongr; exact h1.trans hn.le
      _ = 1 / 32 := by field_simp
  have hN16 : 16 ≤ J ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
      _ ≤ J ^ k := Nat.pow_le_pow_left hJ k
  refine ⟨Upper.cStarOf (J ^ k), Upper.powerLawConst C' (max s₀ 4) (1 + Cpr 2 * Real.sqrt 2),
    Upper.cStarOf_lt _ hN16, ?_⟩
  intro Ω _ P _ ξ hξ d v hw S T hS hST
  have hW := hw.toWindow
  have hc := hcent Ω P ξ hξ d v hw
  set A : ℝ → ℝ := twoEndedGrowthSize η d v P ξ with hA
  have hA1 : ∀ r, 1 ≤ A r := fun r => by
    simp only [hA, twoEndedGrowthSize]
    linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 r 0 0) P)]
  -- `A(2) ≤ 1 + C √2` by Lemma 8.6
  have hB : A 2 ≤ 1 + Cpr 2 * Real.sqrt 2 := by
    have hr := (hrough d v hW ⊤ le_top (by simp) Ω P ξ hξ 0 2 (by norm_num) 0 0).2.2 2
      (by norm_num)
    have hv := Upper.variance_le_sq_of_eLpNorm P (twoEndedHeight η d v ξ 0 2 0 0)
      (Cpr 2 * Real.sqrt (2 - 0)) (by have := hCpr 2; positivity)
      (by simpa using hr)
    have : Real.sqrt (variance (twoEndedHeight η d v ξ 0 2 0 0) P) ≤ Cpr 2 * Real.sqrt 2 := by
      calc _ ≤ Real.sqrt ((Cpr 2 * Real.sqrt (2 - 0)) ^ 2) := Real.sqrt_le_sqrt hv
        _ = Cpr 2 * Real.sqrt 2 := by
          rw [Real.sqrt_sq (by have := hCpr 2; positivity)]; norm_num
    simp only [hA, twoEndedGrowthSize]
    linarith
  have hsq : ∀ S T : ℝ, 2 ≤ S → S ≤ T → A T ≤ C' * (T / S) ^ (1 / 2 : ℝ) * A S := by
    intro S T hS hST
    have h := hc.2 S T hS hST
    have h0 : 0 ≤ (T / S) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    have h1 : 0 ≤ A S := by linarith [hA1 S]
    calc A T ≤ C * (T / S) ^ (1 / 2 : ℝ) * A S := h
      _ ≤ C' * (T / S) ^ (1 / 2 : ℝ) * A S := by gcongr
  have hone : ∀ s : ℝ, max s₀ 4 ≤ s → A (((J ^ k : ℕ) : ℝ) * s) ≤
      1 / 2 * Real.sqrt ((J ^ k : ℕ) : ℝ) * A s := by
    intro s hs
    refine Upper.one_factor P ξ η d v C' ε (max s₀ 4) J k hJ hk4 hC'1
      (by rw [hε]; field_simp) hCk (le_max_right _ _) ?_ ?_ hsq ?_ s hs
    · intro s hs4 n hn
      have h := (hc.1 s hs4 n hn).2.2
      have h0 : 0 ≤ (n : ℝ) * A s ^ 2 := by positivity
      calc _ ≤ C * n * A s ^ 2 := h
        _ ≤ C' * n * A s ^ 2 := by gcongr
    · intro t ht
      have h := (hc.1 t ht 1 le_rfl).2.1
      simpa using h
    · intro s hs n hn
      exact hdrop Ω P ξ hξ d v hw s (le_trans (le_max_left _ _) hs) n hn
  exact Upper.ratio_bound A C' (J ^ k) hN16 (max s₀ 4) (1 + Cpr 2 * Real.sqrt 2)
    (le_trans (by norm_num) (le_max_right _ _)) (fun r _ => hA1 r) hC'pos.le hB hsq hone S T hS hST

end KPZ
