module

public import KPZ.Statements.Sec09a.Levels
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Sampled

/-!
# The displacement bounds after (9.10)

Section 9.3. For `u ∈ {s, s̄}` at an `IsLevelBase`, with
`4^i ≤ ub < 4^{i+1}`, clause (3) gives `u log(2 + 4^{-i} N A(N)) ≤ N` (as `u ≤ s̄ ≤ N/16` and
`4^{-i} < 4/(sb)`), and clauses (1)–(3) give
`log N + (Â*(N) + log N) u/N + 𝖣(u) + Â(3u) ≤ 515 b`; Lemma 9.6(ii)
(`PrescribedEnds.partII`) with `C₀ = 515` is the conclusion.
-/

public section

open MeasureTheory

private theorem KPZ.LevelCapAux.exists_mesh {r : ℝ} (hr : 4 ≤ r) :
    ∃ i : ℕ, (4 : ℝ) ^ i ≤ r ∧ r < (4 : ℝ) ^ (i + 1) := by
  have h0 : 0 ≤ Int.log 4 r := by
    rw [Int.log_of_one_le_right 4 (by linarith)]
    exact Int.natCast_nonneg _
  refine ⟨(Int.log 4 r).toNat, ?_, ?_⟩
  · have := Int.zpow_log_le_self (b := 4) (by norm_num) (by linarith : 0 < r)
    rwa [← Int.toNat_of_nonneg h0, zpow_natCast] at this
  · have := Int.lt_zpow_succ_log_self (b := 4) (by norm_num) r
    rwa [← Int.toNat_of_nonneg h0, ← Int.toNat_of_nonneg h0, ← Nat.cast_one,
      ← Nat.cast_add, zpow_natCast] at this

private theorem KPZ.LevelCapAux.mesh_condition {u s sb N A b ε x : ℝ} {i : ℕ} (hs : 4 ≤ s)
    (hb : 1 ≤ b) (hsu : s ≤ u) (hA1 : 1 ≤ A) (hN : 4 ≤ N) (hε0 : 0 < ε) (hεs : ε ≤ 1 / 20000)
    (hx : x = N * A / (s * b)) (hi2 : u * b < (4 : ℝ) ^ (i + 1)) (husb : u ≤ sb)
    (hsbN : sb ≤ N / 16) (hsb3 : sb * Real.log (2 + x) ≤ ε * N) :
    u * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * A) ≤ N := by
  have hsb0 : (0 : ℝ) < s * b := by positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h4i : (0 : ℝ) < 4 ^ i := by positivity
  have hinv : ((4 : ℝ) ^ i)⁻¹ ≤ 4 / (s * b) := by
    rw [inv_eq_one_div, div_le_div_iff₀ h4i hsb0]
    have : s * b ≤ u * b := mul_le_mul_of_nonneg_right hsu (by linarith)
    rw [pow_succ] at hi2
    linarith
  have hle : ((4 : ℝ) ^ i)⁻¹ * N * A ≤ 4 * x := by
    calc ((4 : ℝ) ^ i)⁻¹ * N * A ≤ 4 / (s * b) * N * A := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_right hinv (by linarith)
      _ = 4 * x := by rw [hx]; ring
  have hpos : (0 : ℝ) < 2 + x := by linarith
  have hlog : Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * A) ≤ Real.log 4 + Real.log (2 + x) := by
    rw [← Real.log_mul (by norm_num) hpos.ne']
    apply Real.log_le_log (by positivity)
    linarith
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hl2 : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hεN : ε * N ≤ N / 20000 := by nlinarith
  calc u * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * A)
      ≤ u * (Real.log 4 + Real.log (2 + x)) := mul_le_mul_of_nonneg_left hlog hu0
    _ = u * Real.log 4 + u * Real.log (2 + x) := by ring
    _ ≤ (N / 16) * 3 + sb * Real.log (2 + x) := by
        apply add_le_add
        · exact mul_le_mul (husb.trans hsbN) hl4 hl4' (by linarith)
        · exact mul_le_mul_of_nonneg_right husb hl2
    _ ≤ N := by linarith

private theorem KPZ.LevelCapAux.main_bound {u sb N M LN D H b ε : ℝ} (hb : 1 ≤ b) (hN : 4 ≤ N)
    (hε0 : 0 < ε) (hεs : ε ≤ 1 / 20000) (hM : 0 ≤ M) (hLN : 0 ≤ LN) (hLNb : LN ≤ ε * b)
    (husb : u ≤ sb) (hsbN : sb ≤ N / 16) (hsb2 : sb * M ≤ ε * b * N)
    (hD : D ≤ 256 * b) (hH : H < 256 * b) :
    LN + (M + LN) * u / N + D + H ≤ 515 * b := by
  have hε' : ε * b ≤ b / 20000 := by nlinarith
  have hmid : ((M + LN) * u) / N ≤ ε * b + LN / 16 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : M * u ≤ M * sb := mul_le_mul_of_nonneg_left husb hM
    have h2 : LN * u ≤ LN * (N / 16) := mul_le_mul_of_nonneg_left (husb.trans hsbN) hLN
    nlinarith
  linarith

/-- **The displacement bounds after (9.10)**. -/
theorem KPZ.levelDisplacement_of
    (h2 : KPZ.PrescribedEnds.partII.Stmt) :
    KPZ.LevelDisplacement.Stmt := by
  intro η Cw hCw
  obtain ⟨C, hC, hP⟩ := h2 η Cw hCw 515 (by norm_num)
  refine ⟨1 / 20000, C, by norm_num, hC, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hlev u hu a' n' hrun
  obtain ⟨hε0, hε1, hw, hN, hs, ha, hb, hℓε, hAs, hAa, hAj, h16, hlog, hℓb, hsb1, hsb2, hsb3⟩ :=
    hlev
  have hℓ20 : 20000 ≤ ℓ := by
    have : (20000 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    exact this.trans hℓε
  have hεs : ε ≤ 1 / 20000 := hε
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  -- comparison of `s`, `u`, `s̄`
  have hsbar_le : (levelSbar s ℓ : ℝ) ≤ s * Real.exp (0.9 * ℓ) := by
    unfold KPZ.levelSbar
    exact Nat.floor_le (by positivity)
  have hsle : s ≤ levelSbar s ℓ := by
    unfold KPZ.levelSbar
    apply Nat.le_floor
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
  have husb : u ≤ levelSbar s ℓ := by rcases hu with rfl | rfl <;> omega
  have hsu : s ≤ u := by rcases hu with rfl | rfl <;> omega
  have huR : (u : ℝ) ≤ levelSbar s ℓ := by exact_mod_cast husb
  have hsuR : (s : ℝ) ≤ u := by exact_mod_cast hsu
  have hu4R : (4 : ℝ) ≤ u := hsR.trans hsuR
  have hu4 : 4 ≤ u := by exact_mod_cast hu4R
  have hsbN : (levelSbar s ℓ : ℝ) ≤ N / 16 := by
    have := hsb1.trans (mul_le_mul_of_nonneg_right (min_le_right ε (1 / 16)) (by linarith))
    linarith
  have hsbε : (levelSbar s ℓ : ℝ) ≤ ε * N := hsb1.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (by linarith))
  have h16u : 16 * u ≤ N := by
    have : (16 : ℝ) * u ≤ N := by linarith
    exact_mod_cast this
  -- `3u < s e^ℓ`
  have h3u : (3 : ℝ) * u < s * Real.exp ℓ := by
    have h01 := Real.add_one_le_exp (0.1 * ℓ)
    have hsplit : Real.exp ℓ = Real.exp (0.9 * ℓ) * Real.exp (0.1 * ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hX : 0 < s * Real.exp (0.9 * ℓ) := by positivity
    have : (3 : ℝ) * (s * Real.exp (0.9 * ℓ)) < s * Real.exp (0.9 * ℓ) * Real.exp (0.1 * ℓ) := by
      nlinarith
    rw [hsplit]
    nlinarith
  have hAu : KPZ.hatGrowthSize η d v P ξ u < 256 * b := hAj u hu4 (by linarith)
  have hA3u : KPZ.hatGrowthSize η d v P ξ ((3 : ℝ) * u) < 256 * b := by
    have := hAj (3 * u) (by omega) (by push_cast; exact h3u)
    push_cast at this
    exact this
  have hub : (4 : ℝ) ≤ u * b := by nlinarith
  obtain ⟨i, hi1, hi2⟩ := KPZ.LevelCapAux.exists_mesh hub
  have hA1 : 1 ≤ KPZ.twoEndedGrowthSize η d v P ξ N := by
    have := Real.sqrt_nonneg (ProbabilityTheory.variance (KPZ.twoEndedHeight η d v ξ 0 N 0 0) P)
    unfold KPZ.twoEndedGrowthSize
    linarith
  have hcond := KPZ.LevelCapAux.mesh_condition (i := i) (x := N * KPZ.twoEndedGrowthSize η d v P ξ N
    / (s * b)) hsR hb hsuR hA1 hNR hε0 hεs rfl hi2 huR hsbN hsb3
  have hM : 0 ≤ KPZ.hatGrowthSizeMax η d v P ξ N := by
    unfold KPZ.hatGrowthSizeMax
    apply Real.iSup_nonneg
    intro j
    unfold KPZ.hatGrowthSize
    refine le_trans ?_ (le_max_left _ _)
    unfold KPZ.twoEndedGrowthSize
    have := Real.sqrt_nonneg (ProbabilityTheory.variance
      (KPZ.twoEndedHeight η d v ξ 0 ((j : ℕ) : ℝ) 0 0) P)
    linarith
  have hD : KPZ.deficit η d v P ξ u ≤ 256 * b := by
    have hmax : 1 + KPZ.deficit η d v P ξ u ≤ KPZ.hatGrowthSize η d v P ξ u := le_max_right _ _
    linarith
  have hmain := KPZ.LevelCapAux.main_bound hb hNR hε0 hεs hM hlogN (by linarith)
    huR hsbN hsb2 hD hA3u
  exact hP Ω P ξ hξ d v hw N a' n' hrun u hu4 h16u i hcond b hb hi1 hi2 hmain
