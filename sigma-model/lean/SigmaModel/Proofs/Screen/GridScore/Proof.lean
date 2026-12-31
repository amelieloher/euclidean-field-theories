module

public import SigmaModel.Proofs.Screen.GridScore.UniformEnergy
public import SigmaModel.Proofs.Screen.GridScore.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
ScreenGridProjectedScore (l.scr.grid, L6096–L6113).
The scalar fixing inequality and Fatou give the bound for the projected score.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

open Bg FormCalc ScreenGridScore

private theorem ScreenGridScore.projected_bound (hDecrease : ScreenDecrease.Stmt) :
    ScreenGridProjectedScore.Stmt := by
  classical
  intro n L hn hL K hK
  obtain ⟨C, hC, henergy⟩ := uniform_energy hDecrease n L hn hL K hK
  refine ⟨2 * C, by positivity, ?_⟩
  intro β B J hdata t w k r₀ S hbox ht hw a o X G f hboundary hinc A hA μ _ hμ M hM V
  let a' := a - ((↑(5 * S) : ZMod t), (↑(5 * S) : ZMod w))
  have hS : S = L ^ (J + k) := by simp [S, r₀, screenSpacing, pow_add, mul_comm]
  have hSpos : 0 < S := by rw [hS]; exact pow_pos (by omega : 0 < L) _
  have hX : X = square a' (10 * S) := rfl
  have hG : G = screenGrid o S X := rfl
  have hGX : G ⊆ X := Finset.filter_subset _ _
  let h : ℝ := (L : ℝ) ^ (J + k / 2)
  have hh : 1 ≤ h := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hβ : 0 < β := by linarith [hdata.1]
  let F := screenBoxScore β X (planeGen A.1 A.2) f
  have hF : Continuous F := score_continuous β X _ f
  have hV : Continuous V := (conditional_mean_continuous (by omega) β (X \ G) hF).pow 2
  have hVi : Integrable V μ :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hVi, ?_⟩
  let P := fun η => ∫ q, V (glue X q η) ∂condLaw β X η
  obtain ⟨_, hPi, hPe⟩ := CondLawFubini.proof n t w (by omega) β μ X hμ ℝ V hVi
  have hP₀ (η : Config (Site t w) n) : 0 ≤ P η :=
    integral_nonneg fun q => sq_nonneg _
  let s (ε : ℝ) := screenSpeed h ε (1 / 100) G
  let I (ε : ℝ) (η : Config (Site t w) n) :=
    screenScalarInverse β X η (fun _ => 1) F (s ε)
  have hI : ∀ ε, Measurable (I ε) :=
    fun ε => scalar_inverse_measurable (by omega) β X hF (s ε)
  have hI₀ (ε : ℝ) (η : Config (Site t w) n) : 0 ≤ I ε η := sq_nonneg _
  have hlim (η : Config (Site t w) n) : P η ≤ liminf (fun ε => I ε η) (𝓝[>] 0) :=
    projected_mean_le_liminf hn hβ hh X G hGX η hF
  let d := 1 + Real.log ((S : ℝ) / r₀)
  have hd₁ : 1 ≤ d := by
    have h := top_log_compare (J := J) (k := k) hL
    simpa only [d, hS, r₀, Nat.cast_pow] using h.2.1
  have hd : 0 < d := by linarith
  have hT : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (I ε) μ ∧ (∫ η, I ε η ∂μ) ≤
        2 * C * M.toReal / d := by
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 100 :=
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin).and
        ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 100)).filter_mono nhdsWithin_le_nhds)
    filter_upwards [he] with ε ⟨hε, hεloc⟩
    have hp (m : ℕ) (hm : m = 0 ∨ max 3 (10 * S + 2) ≤ m) : m = 0 ∨ 3 ≤ m :=
      hm.imp id ((le_max_left _ _).trans)
    have hs := ScreenSpeed.proof (1 / 100) (by norm_num) (by norm_num) t w
      (hp t hbox.2.1) (hp w hbox.2.2) h ε hh hε hεloc X G hGX
    let E := fun η => screenLabelEnergy β (fun x : X => s ε x)
      (screenRotation (screenWeightedLaw β X η (fun _ => 1)) β (fun x : X => s ε x)
        Finset.univ (planeGen A.1 A.2)) Finset.univ
    have hEi : Integrable E μ ∧ (∫ η, E η ∂μ) ≤ C * M.toReal * (S : ℝ) ^ 2 / d := by
      have hEbound := henergy β B J hdata t w k (by simpa only [hS] using hbox)
        (by rw [← hS]; exact ht.elim (fun e => e ▸ dvd_zero _) id)
        (by rw [← hS]; exact hw.elim (fun e => e ▸ dvd_zero _) id)
        a' o A hA μ (by simpa only [← hS, ← hX] using hμ)
        (by simpa only [← hS, ← hX] using hM) ε hε hεloc
      dsimp only at hEbound
      rw [← hS] at hEbound
      exact hEbound
    have hpoint : ∀ η, I ε η ≤ 2 * (S : ℝ)⁻¹ ^ 2 * E η :=
      fun η => scalar_le_energy hn hβ (by exact_mod_cast hSpos) X f hboundary hinc
        (s ε) (fun x => (hs.1 x).1) A η
    have hi : Integrable (I ε) μ :=
      ((hEi.1).const_mul (2 * (S : ℝ)⁻¹ ^ 2)).mono' (hI ε).aestronglyMeasurable
        (.of_forall fun η => by rw [Real.norm_eq_abs, abs_of_nonneg (hI₀ ε η)]; exact hpoint η)
    refine ⟨hi, (integral_mono hi (hEi.1.const_mul _) hpoint).trans ?_⟩
    rw [integral_const_mul]
    calc
      _ ≤ 2 * (S : ℝ)⁻¹ ^ 2 * (C * M.toReal * (S : ℝ) ^ 2 / d) :=
        mul_le_mul_of_nonneg_left hEi.2 (by positivity)
      _ = _ := by field_simp
  rw [← hPe]
  exact integral_le_of_liminf hPi hP₀ hI hI₀ hlim (by positivity) hbound

/-- The grid projected score, using the decrease proposition as its open input. -/
theorem ScreenGridProjectedScore.proof_of (hDecrease : ScreenDecrease.Stmt) :
    ScreenGridProjectedScore.Stmt :=
  ScreenGridScore.projected_bound hDecrease

end SigmaModel
