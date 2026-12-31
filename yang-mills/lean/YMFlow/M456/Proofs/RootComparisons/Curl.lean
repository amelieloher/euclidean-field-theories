module

public import YMFlow.M456.Statements.Common
public import YMFlow.M456.Proofs.RootComparisons.Basic
public import YMFlow.M456.Proofs.RootComparisons.Lp
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: (e.rootcurl)

With `U^♮_e = Π_s W_s`, `W_s = U^♮(p_s)^{ε_s}` (x.sixth), the second order telescoping bound gives
`|Z_e - Σ_s ε_s Z_{p_s}| ≤ α^{1/2} C_pr N (Σ_s |U(p_s)|)²`; Hölder and Minkowski give the `L³` bound from the
`L⁶` bounds of the plaquettes.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456 MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal

variable {N : ℕ} {L : ℕ+}

theorem absSU_hol_rooted (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) (z : Pt (Torus L)) (r : ℕ) (U : Field (Torus L) (SU N)) (p : Plaq (Torus L)) :
    absSU (hol (rootedField z r U) p) = absSU (hol U p) := by
  rw [rootedField, YMFlow.Lib.Misc.hol_gaugeAct, hconj]

theorem skewPart_zpow (W : SU N) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    skewPart (Lib.SUChart.mat (W ^ k)) = (k : ℝ) • skewPart (Lib.SUChart.mat W) := by
  rcases hk with rfl | rfl
  · simp
  · rw [zpow_neg_one]
    show skewPart (star (Lib.SUChart.mat W)) = _
    rw [skewPart_star]
    simp

theorem absSU_zpow (W : SU N) {k : ℤ} (hk : k = 1 ∨ k = -1) : absSU (W ^ k) = absSU W := by
  rcases hk with rfl | rfl
  · simp
  · rw [zpow_neg_one, YMFlow.Lib.Resolvent.absSU_inv]

/-- The projection of a signed product of holonomies. -/
theorem norm_pr_hol_prod_le (hN : 0 < N) (V : Field (Torus L) (SU N)) (l : List (Plaq (Torus L) × ℤ))
    (hs : ∀ s ∈ l, s.2 = 1 ∨ s.2 = -1) :
    ‖skewPart (Lib.SUChart.mat (l.map fun s => hol V s.1 ^ s.2).prod) -
        (l.map fun s => (s.2 : ℝ) • skewPart (Lib.SUChart.mat (hol V s.1))).sum‖ ≤
      Cpr N * N * (l.map fun s => absSU (hol V s.1)).sum ^ 2 := by
  have h := norm_pr_prod_sub_le (l.map fun s => hol V s.1 ^ s.2)
  have e1 : ((l.map fun s => hol V s.1 ^ s.2).map fun W => skewPart (Lib.SUChart.mat W)).sum =
      (l.map fun s => (s.2 : ℝ) • skewPart (Lib.SUChart.mat (hol V s.1))).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun s hsl => skewPart_zpow _ (hs s hsl)
  have e2 : ((l.map fun s => hol V s.1 ^ s.2).map fun W => ‖Lib.SUChart.mat W - 1‖).sum =
      Real.sqrt N * (l.map fun s => absSU (hol V s.1)).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun s hsl => ?_
    simp only [Function.comp_apply]
    rw [YMFlow.Lib.Taylor.norm_sub_one_eq hN, absSU_zpow _ (hs s hsl)]
  rw [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  ring

/-- (e.rootcurl), pointwise. -/
theorem rootcurl_pointwise (hN : 0 < N) (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) (α : ℝ) (z : Pt (Torus L)) (r : ℕ)
    (U : Field (Torus L) (SU N)) (e : Link (Torus L)) (l : List (Plaq (Torus L) × ℤ))
    (hdec : rootedField z r U e = (l.map fun s => hol (rootedField z r U) s.1 ^ s.2).prod)
    (hs : ∀ s ∈ l, s.2 = 1 ∨ s.2 = -1) :
    ‖rootedLink α z r U e - (l.map fun s => (s.2 : ℝ) • rootedPlaq α z r U s.1).sum‖ ≤
      Real.sqrt α * (Cpr N * N) * (l.map fun s => absSU (hol U s.1)).sum ^ 2 := by
  have e1 : rootedLink α z r U e - (l.map fun s => (s.2 : ℝ) • rootedPlaq α z r U s.1).sum =
      Real.sqrt α • (skewPart (Lib.SUChart.mat (l.map fun s => hol (rootedField z r U) s.1 ^ s.2).prod) -
        (l.map fun s => (s.2 : ℝ) • skewPart (Lib.SUChart.mat (hol (rootedField z r U) s.1))).sum) := by
    rw [smul_sub, rootedLink, hdec, List.smul_sum, List.map_map]
    congr 2
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, rootedPlaq, smul_comm (s.2 : ℝ) (Real.sqrt α)]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg α), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg α)
  have h := norm_pr_hol_prod_le hN (rootedField z r U) l hs
  have e2 : (l.map fun s => absSU (hol (rootedField z r U) s.1)) = l.map fun s => absSU (hol U s.1) :=
    List.map_congr_left fun s _ => absSU_hol_rooted hconj z r U s.1
  rw [e2] at h
  exact h

/-- (e.rootcurl) in `L³`, from `L⁶` bounds `B` of all plaquettes. -/
theorem rootcurl_L3 (hN : 0 < N) (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) {μ : Measure (Field (Torus L) (SU N))} {α B : ℝ}
    (hB : 0 ≤ B) (hsix : ∀ p : Plaq (Torus L), LpLe μ 6 (fun U => absSU (hol U p)) B)
    (z : Pt (Torus L)) (r : ℕ) (e : Link (Torus L)) (l : List (Plaq (Torus L) × ℤ)) (n : ℕ)
    (hn : l.length ≤ n)
    (hdec : ∀ U : Field (Torus L) (SU N), rootedField z r U e = (l.map fun s => hol (rootedField z r U) s.1 ^ s.2).prod)
    (hs : ∀ s ∈ l, s.2 = 1 ∨ s.2 = -1) :
    LpLe μ 3 (fun U => ‖rootedLink α z r U e - (l.map fun s => (s.2 : ℝ) • rootedPlaq α z r U s.1).sum‖)
      (Real.sqrt α * (Cpr N * N) * ((n : ℝ) * B) ^ 2) := by
  have hcont : Continuous fun U : Field (Torus L) (SU N) =>
      ‖rootedLink α z r U e - (l.map fun s => (s.2 : ℝ) • rootedPlaq α z r U s.1).sum‖ := by
    refine continuous_norm.comp (Continuous.sub ?_ ?_)
    · simp only [rootedLink]
      refine Continuous.const_smul ?_ (Real.sqrt α)
      exact YMFlow.Lib.Taylor.skewCLM.continuous.comp
        (continuous_subtype_val.comp (continuous_rootedField_apply z r e))
    · refine continuous_list_sum _ fun s _ => ?_
      have hp : Continuous fun U : Field (Torus L) (SU N) => rootedPlaq α z r U s.1 := by
        simp only [rootedPlaq]
        refine Continuous.const_smul ?_ (Real.sqrt α)
        exact YMFlow.Lib.Taylor.skewCLM.continuous.comp (continuous_subtype_val.comp
          ((YMFlow.Lib.Misc.continuous_hol s.1).comp (YMFlow.Lib.Graphs.continuous_rootedField z r)))
      exact hp.const_smul (s.2 : ℝ)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  set S : Field (Torus L) (SU N) → ℝ := fun U => (l.map fun s => absSU (hol U s.1)).sum with hSdef
  have hS := eLpNorm_list_sum_le (μ := μ) (p := 6) (by norm_num) (fun (s : Plaq (Torus L) × ℤ) U =>
    absSU (hol U s.1)) (fun s => (hsix s.1).1) (fun s => (hsix s.1).2) l
  have h1 : eLpNorm (fun U => ‖rootedLink α z r U e -
      (l.map fun s => (s.2 : ℝ) • rootedPlaq α z r U s.1).sum‖) 3 μ ≤
      eLpNorm (fun U => (Real.sqrt α * (Cpr N * N)) * (S U * S U)) 3 μ := by
    refine eLpNorm_le_of_le fun U => ?_
    rw [abs_of_nonneg (norm_nonneg _), ← sq]
    exact rootcurl_pointwise hN hconj α z r U e l (hdec U) hs
  have h2 := eLpNorm_const_mul_le (μ := μ) (p := 3) (Real.sqrt α * (Cpr N * N)) fun U => S U * S U
  have h3 := eLpNorm_mul_le_66 (μ := μ) hS.1 hS.1
  have hnB : (l.length : ℝ≥0∞) * ENNReal.ofReal B ≤ ENNReal.ofReal (n * B) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    gcongr
  have h4 : eLpNorm S 6 μ ≤ ENNReal.ofReal (n * B) := hS.2.trans hnB
  have hc : 0 ≤ Real.sqrt α * (Cpr N * N) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg Cpr_nonneg (Nat.cast_nonneg N))
  refine h1.trans (h2.trans ?_)
  rw [abs_of_nonneg hc]
  have e : Real.sqrt α * (Cpr N * N) * ((n : ℝ) * B) ^ 2 =
      (Real.sqrt α * (Cpr N * N)) * ((n * B) * (n * B)) := by ring
  rw [e, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact h3.trans ((mul_le_mul' h4 h4).trans (le_of_eq (ENNReal.ofReal_mul (by positivity)).symm))

end YMFlow.M456.Proofs.RootComparisons
