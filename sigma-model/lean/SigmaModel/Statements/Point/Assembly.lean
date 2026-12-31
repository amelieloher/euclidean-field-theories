module

public import SigmaModel.Statements.Point.Tests
public import SigmaModel.Statements.Point.Heat
public import SigmaModel.Statements.Point.Tail

/-!
# Theorems E and F (L444–L451, L469–L482, L7386–L7396, L7797–L7873)

The static test gives the invariant-gap upper bound. On tori the diffusive-time estimate and
the change at earlier times give the relative point law. Pass that law to the plane
before summing in space or integrating in time.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- t.slow, L7386–L7394. Insert the invariant test in the defining infimum. -/
theorem assembleTheoremE (hTest : PointSlowTests.Stmt) : TheoremE.Stmt := by
  intro n hn a ha
  obtain ⟨c, C, β₀, hc, hC, hβ₀, h⟩ := hTest n hn a ha
  refine ⟨C / c, β₀, hβ₀, ?_⟩
  intro β hβ R μ hμ hLaw
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨p, hp, hinv, hvar, henergy⟩ := h β hβ R μ hLaw
  have hvarPos : 0 < varL2 μ p.fst := hc.trans_le hvar
  refine ⟨gap_le_gapInv μ, ?_⟩
  apply iInf_le_of_le p
  apply iInf_le_of_le hp
  apply iInf_le_of_le hvarPos
  apply iInf_le_of_le hinv
  apply ENNReal.ofReal_le_ofReal
  have hβpos := hβ₀.trans_le hβ
  have hT : 0 < tBeta n β := by unfold tBeta rBeta; positivity
  calc
    ‖p.snd‖ ^ 2 / varL2 μ p.fst ≤ (C / tBeta n β) / varL2 μ p.fst :=
      div_le_div_of_nonneg_right henergy hvarPos.le
    _ ≤ (C / tBeta n β) / c := div_le_div_of_nonneg_left (by positivity) hc hvar
    _ = C / c / tBeta n β := by ring

/-- t.point/i, L7800–L7804, the three time cases on tori. -/
theorem pointRelativeTorus (hHeat : PointHeat.Stmt) (hEarly : PointEarly.Stmt)
    (hShort : PointDiagonalShort.Stmt) (hPath : Bg.TorusPaths.Stmt) :
    ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
        PointRelativeLaw (torusLaw β R R n) l β C B₀ := by
  intro n hn a ha l hl
  obtain ⟨Ch, Bh, hCh, hBh, hh⟩ := hHeat n hn a ha l hl
  obtain ⟨c, Ce, Be, hc, hCe, hBe, he⟩ := hEarly n hn a ha l hl
  let ev := spinEigenvalue n l
  have hev : 0 ≤ ev := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    unfold ev spinEigenvalue
    exact mul_nonneg (by positivity) (by linarith)
  refine ⟨Ch + Ce + ev, max Bh Be, hBh.trans (le_max_left _ _), ?_⟩
  intro β R hR hR₃ hRa x y t ht B hB hbig
  let r := max 1 (max (siteDist x y : ℝ) √(β * t))
  let T := pointTime β r
  let μ := torusLaw β R R n
  let S := (B / β) ^ harmonicExponent n l
  have hβ : 0 < β := (by positivity : 0 < (2 * Real.pi)⁻¹).trans_le hB.2.1
  have hBpos : 0 < B := (by positivity : 0 < (2 * Real.pi)⁻¹).trans_le hB.2.2.1
  have hS : 0 ≤ S := by unfold S; positivity
  have hr : 1 ≤ r := le_max_left _ _
  have hdist : (siteDist x y : ℝ) ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hsqrt : √(β * t) ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hsq := Real.sq_sqrt (mul_nonneg hβ.le ht)
  have htT : t ≤ T := by
    apply (le_div_iff₀ hβ).2
    calc
      t * β = (√(β * t)) ^ 2 := by rw [hsq, mul_comm]
      _ ≤ r ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).2 hsqrt
  have hh' : |corrHarmonic μ l T x y - S| ≤ Ch / B * S :=
    hh β r B hB ((le_max_left _ _).trans hbig) R hR₃ hRa x y hdist
  have hchange : |corrHarmonic μ l t x y - corrHarmonic μ l T x y| ≤ (Ce + ev) / B * S := by
    rcases htT.eq_or_lt with htEq | htLt
    · rw [htEq, sub_self, abs_zero]
      positivity
    by_cases hEqDist : r ≤ (siteDist x y : ℝ)
    · obtain ⟨_, _, hbound⟩ :=
        he β r B hB ((le_max_right _ _).trans hbig) R hR₃ hRa x y hEqDist
      have hExp : Real.exp (-c * siteDist x y / r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by positivity)) (by linarith))
      calc
        _ ≤ Ce / B * S * Real.exp (-c * siteDist x y / r) := hbound t ⟨ht, htT⟩
        _ ≤ Ce / B * S := mul_le_of_le_one_right (by positivity) hExp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right hev) hBpos.le) hS
    · have hsqrt' : √(β * t) < r := by
        refine lt_of_le_of_ne hsqrt ?_
        intro e
        have hTt : T = t := by
          unfold T pointTime
          rw [← e, hsq, mul_div_cancel_left₀ _ hβ.ne']
        exact htLt.ne hTt.symm
      have hr' : r = 1 := by
        rcases max_cases (1 : ℝ) (max (siteDist x y : ℝ) √(β * t)) with hh₁ | hh₁
        · exact hh₁.1
        rcases max_cases (siteDist x y : ℝ) √(β * t) with hh₂ | hh₂
        · exact (hEqDist (le_of_eq (hh₁.1.trans hh₂.1))).elim
        · exact (hsqrt'.ne (hh₁.1.trans hh₂.1).symm).elim
      have hd₀ : siteDist x y = 0 := by
        have hd₁ : (siteDist x y : ℝ) < 1 := by simpa [hr'] using lt_of_not_ge hEqDist
        exact Nat.lt_one_iff.mp (by exact_mod_cast hd₁)
      have hxy : x = y := ((hPath R R x y).2.2.2.2.2.1 x y).mp hd₀
      have hB₁ : IsRemaining n β 1 B := by rw [← hr']; exact hB
      have hBβ : B = β := isRemaining_unique hn hB₁ (isRemaining_one hB.2.1)
      have hS₁ : S = 1 := by simp [S, hBβ, hβ.ne']
      have hT₁ : T = 1 / β := by simp [T, pointTime, hr']
      calc
        _ ≤ ev * (T - t) := by rw [← hxy]; exact hShort n hn l hl β hβ R hR₃ x t T ht htT
        _ ≤ (Ce + ev) / B * S := by
          rw [hS₁, mul_one, hBβ, hT₁]
          calc
            ev * (1 / β - t) ≤ ev * (1 / β) := by gcongr; linarith
            _ = ev / β := by ring
            _ ≤ (Ce + ev) / β := div_le_div_of_nonneg_right (by linarith) hβ.le
  calc
    |corrHarmonic μ l t x y - S| ≤
        |corrHarmonic μ l t x y - corrHarmonic μ l T x y| +
          |corrHarmonic μ l T x y - S| := abs_sub_le _ _ _
    _ ≤ (Ce + ev) / B * S + Ch / B * S := add_le_add hchange hh'
    _ = (Ch + Ce + ev) / B * S := by ring

/-- Theorem F, L469–L482. The last two thresholds are combined before choosing K. -/
theorem assembleTheoremF (hHeat : PointHeat.Stmt) (hEarly : PointEarly.Stmt)
    (hShort : PointDiagonalShort.Stmt) (hPath : Bg.TorusPaths.Stmt)
    (hPlane : PointRelativePlane.Stmt) (hSpace : PointSusceptibility.Stmt)
    (hTime : PointTimeIntegral.Stmt) : TheoremF.Stmt := by
  intro n hn a ha l hl
  obtain ⟨A, B₀, hB₀, hTor⟩ := pointRelativeTorus hHeat hEarly hShort hPath n hn a ha l hl
  have hRel : ∀ (β : ℝ) (R : ℕ) (μ : Measure (Config (Site R R) n))
      [IsProbabilityMeasure μ], IsModelLaw n a β R μ → PointRelativeLaw μ l β A B₀ := by
    intro β R μ hμ hLaw
    cases hLaw with
    | torus R h₃ hR => exact hTor β R h₃ hR
    | plane μ hL =>
      let _ : IsProbabilityMeasure μ := hμ
      exact hPlane n hn a ha l hl A B₀ hB₀ hTor β μ hL
  refine ⟨⟨A, B₀, hB₀, hRel⟩, ?_⟩
  obtain ⟨c, C, βs, hc, hβs, hS⟩ := hSpace n hn a ha l hl A B₀ hB₀ hRel
  obtain ⟨βt, hβt, hT⟩ := hTime n hn a ha l hl A B₀ hB₀ hRel
  refine ⟨c, C, max βs βt, hc, hβs.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro β hβ R μ hμ hLaw
    let _ : IsProbabilityMeasure μ := hμ
    exact hS β ((le_max_left _ _).trans hβ) R μ hLaw
  · intro K hK
    obtain ⟨c', C', hc', hT'⟩ := hT K hK
    refine ⟨c', C', hc', ?_⟩
    intro β hβ R μ hμ hLaw
    let _ : IsProbabilityMeasure μ := hμ
    exact hT' β ((le_max_right _ _).trans hβ) R μ hLaw

end SigmaModel

