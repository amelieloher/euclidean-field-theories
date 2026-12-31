module

public import KPZ.Statements.Sec09a.Levels
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Sec09a.LevelCap.Window

/-!
# Estimate (9.10): the bounds

Section 9.3. At an `IsLevelBase` and `ε` small, `ℓ ≥ 1/ε` is
large, so for `4 ≤ u ≤ 6 s̄` the window `u + 2⌈u e^{3ℓ/32}⌉ < s e^ℓ` lies below the range of clause
(1), `Â < 256 b`, and Lemma 9.8 with `Λ = 256` and `α = ℓ/32` applies
(`α₀ ≤ ℓ/32 ≤ b/C` for small `ε`, by clause (2): `ℓ ≤ ε b`). The mean bound is the deficit:
`E[𝔉_u] - γ̄u = -𝖣(u)` with `-C ≤ 𝖣(u) ≤ Â(u) - 1 < 256 b` (Lemma 9.3).
-/

public section

open MeasureTheory ProbabilityTheory

/-- **The bounds (9.10)**, from Lemma 9.8. -/
theorem KPZ.levelCap_of (h1 : KPZ.Concentration.Stmt) : KPZ.LevelCap.Stmt := by
  intro η Cw hCw
  obtain ⟨CD, hCD, hD⟩ := KPZ.deficit_bounds η Cw hCw
  obtain ⟨C₁, c₁, α₀, hC₁, hc₁, hα₀, hC⟩ := h1 η Cw hCw 256 (by norm_num)
  set L₀ : ℝ := max 20000 (max (32 * α₀) CD) with hL₀
  have hL₀pos : 0 < L₀ := lt_max_of_lt_left (by norm_num)
  refine ⟨min (32 / C₁) (min 1 (1 / L₀)), C₁ * Real.sqrt 32, c₁ / 32,
    lt_min (by positivity) (lt_min one_pos (by positivity)), by positivity, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hlev u hu4 hu6
  obtain ⟨hε0, hε1, hw, hN, hs, ha, hb, hℓε, hAs, hAa, hAj, h16, hlog, hℓb, hsb1, hsb2, hsb3⟩ :=
    hlev
  have hεC : ε ≤ 32 / C₁ := hε.trans (min_le_left _ _)
  have hεL : ε ≤ 1 / L₀ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hℓL : L₀ ≤ ℓ := by
    have : L₀ ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      calc L₀ * ε ≤ L₀ * (1 / L₀) := mul_le_mul_of_nonneg_left hεL hL₀pos.le
        _ = 1 := by field_simp
    exact this.trans hℓε
  have hℓ20 : 20000 ≤ ℓ := (le_max_left _ _).trans hℓL
  have hℓα : 32 * α₀ ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓL
  have hℓD : CD ≤ ℓ := ((le_max_right _ _).trans (le_max_right _ _)).trans hℓL
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hℓεb : ℓ ≤ ε * b := by linarith
  have hbℓ : ℓ ≤ b := by nlinarith
  have hα1 : α₀ ≤ ℓ / 32 := by linarith
  have hα2 : ℓ / 32 ≤ b / C₁ := by
    rw [le_div_iff₀ hC₁]
    have : C₁ * ε ≤ 32 := by rwa [le_div_iff₀ hC₁, mul_comm] at hεC
    nlinarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hsbar : (levelSbar s ℓ : ℝ) ≤ s * Real.exp (0.9 * ℓ) := by
    unfold KPZ.levelSbar
    exact Nat.floor_le (by positivity)
  have huR : (u : ℝ) ≤ 6 * (s * Real.exp (0.9 * ℓ)) := by
    have : (u : ℝ) ≤ 6 * (levelSbar s ℓ : ℝ) := by exact_mod_cast hu6
    linarith
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hwin := KPZ.LevelCapAux.window_lt hℓ20 hsR hu0 huR
  have hceil : (0 : ℝ) ≤ (⌈(u : ℝ) * Real.exp (3 * (ℓ / 32))⌉ : ℝ) := by
    have : (0 : ℤ) ≤ ⌈(u : ℝ) * Real.exp (3 * (ℓ / 32))⌉ := Int.ceil_nonneg (by positivity)
    exact_mod_cast this
  have hAu : KPZ.hatGrowthSize η d v P ξ u < 256 * b := by
    apply hAj u hu4
    linarith
  obtain ⟨hmain, hsd⟩ : _ ∧ _ := by
    obtain ⟨h1', h2', h3'⟩ := hC Ω P ξ hξ d v hw u hu4 b (ℓ / 32) hb hα1 hα2 (by
      intro j hj hjw
      refine (hAj j hj ?_).le
      linarith)
    exact ⟨h2', h3'⟩
  have hsdeq : C₁ * b / Real.sqrt (ℓ / 32) = C₁ * Real.sqrt 32 * b / Real.sqrt ℓ := by
    rw [Real.sqrt_div (by linarith)]
    have : 0 < Real.sqrt 32 := by positivity
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro m hm1 hm2 z hz
    have := hmain m hm1 hm2 z hz
    refine this.trans (le_of_eq ?_)
    congr 2
    ring
  · obtain ⟨_, _, _, _, hDef, _⟩ := hD Ω P ξ hξ d v hw
    have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast (by omega : 2 ≤ u)
    obtain ⟨hD1, _⟩ := hDef (u : ℝ) hu2
    have hmax : 1 + KPZ.deficit η d v P ξ u ≤ KPZ.hatGrowthSize η d v P ξ u := le_max_right _ _
    unfold KPZ.deficit at hD1 hmax
    rw [abs_le]
    constructor <;> linarith
  · rw [← hsdeq]
    exact hsd
