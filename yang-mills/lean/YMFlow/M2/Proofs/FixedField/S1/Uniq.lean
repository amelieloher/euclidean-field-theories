module

public import YMFlow.M2.Proofs.FixedField.S1.Taylor
public import Mathlib.Topology.Order.Basic

/-!
# l.fixedfield, Step 2: uniqueness of the coefficients of an expansion in `s`

If `f(s) = p₀ + s p₁ + s² p₂ + O(s³)` and `f(s) = s^{-2}(g(s) - g(0)) + h(s) - h(0) + o(s²)` as `s → 0⁺`, with `g`
of class `C⁵` and `h` of class `C³` at `0`, then `g'(0) = 0`, `p₀ = g''(0)/2`, `p₁ = g'''(0)/6 + h'(0)` and
`p₂ = g⁗(0)/24 + h''(0)/2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.S1

open Filter Topology

/-- A polynomial in `s^{-1}, 1, s, s²` which is `o(s²)` vanishes. -/
theorem poly_eq_zero {a b c d : ℝ}
    (h : ∀ η > 0, ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → |a / s + b + c * s + d * s ^ 2| ≤ η * s ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  set q : ℝ → ℝ := fun s => (a / s + b + c * s + d * s ^ 2) / s ^ 2 with hq
  have hq0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hs⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs0 hsd => ?_⟩
    have hs0' : 0 < s := hs0
    rw [dist_zero_right, Real.norm_eq_abs] at hsd ⊢
    rw [abs_of_pos hs0'] at hsd
    have h1 := hs s hs0' hsd
    rw [hq]
    simp only
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2), div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hs0' 2]
  have hev : ∀ k : ℕ, ∀ P : ℝ → ℝ, (∀ s, 0 < s → P s = s ^ k * q s) → Tendsto P (𝓝[>] 0) (𝓝 0) := by
    intro k P hP
    have h1 : Tendsto (fun s : ℝ => s ^ k * q s) (𝓝[>] 0) (𝓝 (0 ^ k * 0)) := by
      refine Tendsto.mul ?_ hq0
      exact tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow k).tendsto 0)
    rw [mul_zero] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun s hs => (hP s hs).symm)
  have hlim : ∀ P : ℝ → ℝ, Continuous P → Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := fun P hP =>
    tendsto_nhdsWithin_of_tendsto_nhds (hP.tendsto 0)
  have ha : a = 0 := by
    have h1 := hev 3 (fun s => a + b * s + c * s ^ 2 + d * s ^ 3) (fun s hs => by
      simp only [hq]; field_simp)
    have h2 := hlim (fun s => a + b * s + c * s ^ 2 + d * s ^ 3) (by fun_prop)
    have := tendsto_nhds_unique h2 h1
    simpa using this
  have hb : b = 0 := by
    have h1 := hev 2 (fun s => b + c * s + d * s ^ 2) (fun s hs => by
      simp only [hq, ha, zero_div, zero_add]; field_simp)
    have h2 := hlim (fun s => b + c * s + d * s ^ 2) (by fun_prop)
    have := tendsto_nhds_unique h2 h1
    simpa using this
  have hc : c = 0 := by
    have h1 := hev 1 (fun s => c + d * s) (fun s hs => by
      simp only [hq, ha, hb, zero_div, zero_add]; field_simp)
    have h2 := hlim (fun s => c + d * s) (by fun_prop)
    have := tendsto_nhds_unique h2 h1
    simpa using this
  have hd : d = 0 := by
    have h1 := hev 0 (fun _ => d) (fun s hs => by
      simp only [hq, ha, hb, hc, zero_div, zero_add, zero_mul, pow_zero, one_mul]; field_simp)
    have h2 := hlim (fun _ => d) continuous_const
    exact tendsto_nhds_unique h2 h1
  exact ⟨ha, hb, hc, hd⟩

/-- `D^kg(0)[s,…,s] = s^k g^{(k)}(0)`. -/
theorem iteratedFDeriv_real_apply (g : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    iteratedFDeriv ℝ k g 0 (fun _ => s) = s ^ k * iteratedDeriv k g 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : (fun _ : Fin k => s) = fun _ => s • (1 : ℝ) := by funext; simp
  rw [this, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const]

/-- Taylor's formula of a real function at `0`. -/
theorem taylor_real {g : ℝ → ℝ} (m : ℕ) (hg : ContDiffAt ℝ (m + 1) g 0) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ s : ℝ, 0 ≤ s → s ≤ ρ →
      |g s - ∑ k ∈ Finset.range (m + 1), s ^ k * iteratedDeriv k g 0 / (Nat.factorial k)| ≤ C * s ^ (m + 1) := by
  obtain ⟨ρ, hρ, C, hC, -, -, ht⟩ := exists_taylor_unif m hg
  refine ⟨ρ, hρ, C, hC, fun s hs hsρ => ?_⟩
  have := ht 0 (by simp; exact hρ.le) s (by rw [Real.norm_eq_abs, abs_of_nonneg hs]; exact hsρ)
  simp only [zero_add, iteratedFDeriv_real_apply, Real.norm_eq_abs, abs_of_nonneg hs] at this
  exact this

/-- **Uniqueness of the coefficients.** -/
theorem coeff_unique {f g h : ℝ → ℝ} {p₀ p₁ p₂ : ℝ} (hg : ContDiffAt ℝ 5 g 0) (hh : ContDiffAt ℝ 3 h 0)
    (hA : ∃ C δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ → |f s - (p₀ + s * p₁ + s ^ 2 * p₂)| ≤ C * s ^ 3)
    (hB : ∀ η > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ →
      |f s - ((s ^ 2)⁻¹ * (g s - g 0) + (h s - h 0))| ≤ η * s ^ 2) :
    deriv g 0 = 0 ∧ p₀ = iteratedDeriv 2 g 0 / 2 ∧
      p₁ = iteratedDeriv 3 g 0 / 6 + deriv h 0 ∧
      p₂ = iteratedDeriv 4 g 0 / 24 + iteratedDeriv 2 h 0 / 2 := by
  obtain ⟨C, δ₁, hδ₁, hA⟩ := hA
  obtain ⟨ρg, hρg, Cg, hCg, hTg⟩ := taylor_real 4 (by exact_mod_cast hg)
  obtain ⟨ρh, hρh, Ch, hCh, hTh⟩ := taylor_real 2 (by exact_mod_cast hh)
  set g1 := deriv g 0
  set g2 := iteratedDeriv 2 g 0
  set g3 := iteratedDeriv 3 g 0
  set g4 := iteratedDeriv 4 g 0
  set h1 := deriv h 0
  set h2 := iteratedDeriv 2 h 0
  have key := poly_eq_zero (a := g1) (b := g2 / 2 - p₀) (c := g3 / 6 + h1 - p₁) (d := g4 / 24 + h2 / 2 - p₂)
    (fun η hη => ?_)
  · refine ⟨key.1, by linarith [key.2.1], by linarith [key.2.2.1], by linarith [key.2.2.2]⟩
  obtain ⟨δ₂, hδ₂, hB⟩ := hB (η / 2) (by positivity)
  set K := |C| + Cg + Ch + 1
  have hK : 0 < K := by positivity
  refine ⟨min (min δ₁ δ₂) (min (min ρg ρh) (η / (2 * K))), by positivity, fun s hs hsδ => ?_⟩
  have hs1 : s < δ₁ := lt_of_lt_of_le hsδ ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s < δ₂ := lt_of_lt_of_le hsδ ((min_le_left _ _).trans (min_le_right _ _))
  have hsg : s ≤ ρg := (lt_of_lt_of_le hsδ ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))).le
  have hsh : s ≤ ρh := (lt_of_lt_of_le hsδ ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))).le
  have hsK : s < η / (2 * K) := lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_right _ _))
  have eA := hA s hs hs1
  have eB := hB s hs hs2
  have eg := hTg s hs.le hsg
  have eh := hTh s hs.le hsh
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
    iteratedDeriv_zero, Nat.factorial, Nat.cast_one, div_one] at eg eh
  push_cast at eg eh
  have hs2p : 0 < s ^ 2 := by positivity
  set eG := g s - (g 0 + s ^ 1 * g1 + s ^ 2 * g2 / 2 + s ^ 3 * g3 / 6 + s ^ 4 * g4 / 24) with heG
  set eH := h s - (h 0 + s ^ 1 * h1 + s ^ 2 * h2 / 2) with heH
  have hid : g1 / s + (g2 / 2 - p₀) + (g3 / 6 + h1 - p₁) * s + (g4 / 24 + h2 / 2 - p₂) * s ^ 2 =
      (f s - (p₀ + s * p₁ + s ^ 2 * p₂)) - (f s - ((s ^ 2)⁻¹ * (g s - g 0) + (h s - h 0))) -
        (s ^ 2)⁻¹ * eG - eH := by
    simp only [heG, heH]
    field_simp
    ring
  rw [hid]
  have hGb : |(s ^ 2)⁻¹ * eG| ≤ Cg * s ^ 3 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs2p)]
    calc (s ^ 2)⁻¹ * |eG| ≤ (s ^ 2)⁻¹ * (Cg * s ^ (4 + 1)) :=
          mul_le_mul_of_nonneg_left (by simpa [heG] using eg) (by positivity)
      _ = Cg * s ^ 3 := by field_simp; ring
  have hHb : |eH| ≤ Ch * s ^ 3 := by simpa [heH] using eh
  have hCs : |C| * s ^ 3 + Cg * s ^ 3 + Ch * s ^ 3 ≤ η / 2 * s ^ 2 := by
    have h1 : (|C| + Cg + Ch) * s ≤ η / 2 := by
      have : (|C| + Cg + Ch) * s ≤ K * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
      have h2 : K * s ≤ K * (η / (2 * K)) := mul_le_mul_of_nonneg_left hsK.le hK.le
      have h3 : K * (η / (2 * K)) = η / 2 := by field_simp
      linarith
    nlinarith
  have hCa : C * s ^ 3 ≤ |C| * s ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  calc |(f s - (p₀ + s * p₁ + s ^ 2 * p₂)) - (f s - ((s ^ 2)⁻¹ * (g s - g 0) + (h s - h 0))) -
        (s ^ 2)⁻¹ * eG - eH|
      ≤ |f s - (p₀ + s * p₁ + s ^ 2 * p₂)| + |f s - ((s ^ 2)⁻¹ * (g s - g 0) + (h s - h 0))| +
          |(s ^ 2)⁻¹ * eG| + |eH| := by
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    _ ≤ C * s ^ 3 + η / 2 * s ^ 2 + Cg * s ^ 3 + Ch * s ^ 3 := by gcongr
    _ ≤ η * s ^ 2 := by linarith

end YMFlow.M2.Proofs.FixedField.S1
