module

public import SigmaModel.Statements.Screen.Fixed
import SigmaModel.Proofs.Screen.Fixing.Scalar
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field

/-!
# Fixing spins by slowing the diffusion
`ScreenFix`, L5812–L5825. Each smooth scalar test passes to the limit before
the supremum is taken.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

open Bg FormCalc

namespace ScreenFixing

private def testSpeed {t w : ℕ} (E : Finset (Site t w)) (h ε : ℝ) (x : Site t w) : ℝ :=
  if x ∈ E then ε else h

private theorem speed_le_testSpeed {t w : ℕ} (E : Finset (Site t w)) (h ε εloc : ℝ)
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hloc : 0 ≤ εloc) (x : Site t w) :
    0 ≤ screenSpeed h ε εloc E x ∧ screenSpeed h ε εloc E x ≤ testSpeed E h ε x := by
  by_cases hx : x ∈ E
  · have hD : sInf {d : ℕ | ∃ y ∈ E, d = siteDist x y} = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.sInf_le ⟨x, hx, by simp [siteDist]⟩
    simp only [screenSpeed, ite_eq_left (show E.Nonempty from ⟨x, hx⟩), hD, Nat.cast_zero,
      mul_zero, add_zero, testSpeed, ite_eq_left hx]
    exact ⟨le_min hh hε, min_le_right _ _⟩
  · rw [testSpeed, ite_eq_right hx]
    by_cases hE : E.Nonempty
    · rw [screenSpeed, ite_eq_left hE]
      exact ⟨le_min hh (add_nonneg hε (mul_nonneg hloc (Nat.cast_nonneg _))), min_le_left _ _⟩
    · rw [screenSpeed, ite_eq_right hE]
      exact ⟨hh, le_rfl⟩

private theorem test_le_inverse {n t w : ℕ} (β h εloc : ℝ)
    (X E : Finset (Site t w)) (η : Config (Site t w) n)
    (J G : Config (Site t w) n → ℝ)
    [IsFiniteMeasure (screenWeightedLaw β X η J)]
    (hh : 0 ≤ h) (hloc : 0 ≤ εloc) (a : Smooth ℝ X n 0)
    (hG : Continuous G) {ε : ℝ} (hε : 0 ≤ ε) :
    fibreDual (screenWeightedLaw β X η J) (fun x : X => testSpeed E h ε x / √β)
        (fun q => funArr (G (glue X q η))) a ≤
      screenScalarInverse β X η J G (screenSpeed h ε εloc E) := by
  let ν := screenWeightedLaw β X η J
  let W := fun q : Config X n => G (glue X q η)
  let s := fun x : X => testSpeed E h ε x / √β
  let v := fun x : X => screenSpeed h ε εloc E x / √β
  have hW : Continuous W := hG.comp (continuous_glue X η)
  change fibreDual ν s (fun q => funArr (W q)) a ≤ minCost v (funCls ν W)
  refine le_trans ?_ (fibreDual_le_minCost ν v W a)
  rw [fibreDual_speed_formula ν s hW, fibreDual_speed_formula ν v hW]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro I _
  obtain ⟨hv, hvs⟩ := speed_le_testSpeed E h ε εloc hh hε hloc (I 0).1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hv (Real.sqrt_nonneg β))
    (div_le_div_of_nonneg_right hvs (Real.sqrt_nonneg β)) _)
    (integral_nonneg fun q => sq_nonneg _)

private theorem test_tendsto {n t w : ℕ} (β h : ℝ)
    (X E : Finset (Site t w)) (ν : Measure (Config X n)) [IsFiniteMeasure ν]
    {W : Config X n → ℝ} (hW : Continuous W) (a : Smooth ℝ X n 0) :
    Tendsto (fun ε => fibreDual ν (fun x : X => testSpeed E h ε x / √β)
        (fun q => funArr (W q)) a) (𝓝[>] 0)
      (𝓝 (fibreDual ν (fun x : X => if (x : Site t w) ∈ E then 0 else h / √β)
        (fun q => funArr (W q)) a)) := by
  have h0 : (fun x : X => if (x : Site t w) ∈ E then 0 else h / √β) =
      fun x : X => testSpeed E h 0 x / √β := by
    funext x
    by_cases hx : (x : Site t w) ∈ E <;> simp [testSpeed, hx]
  rw [h0]
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simp_rw [fibreDual_speed_formula ν _ hW a]
  have hs (x : X) : Continuous (fun ε => testSpeed E h ε x / √β) := by
    by_cases hx : (x : Site t w) ∈ E
    · simpa only [testSpeed, ite_eq_left hx, id_eq] using continuous_id.div_const (√β)
    · simpa only [testSpeed, ite_eq_right hx] using
        (continuous_const : Continuous (fun _ : ℝ => h / √β))
  apply Continuous.tendsto
  exact continuous_const.sub (continuous_finsetSum _ fun I _ =>
    ((hs (I 0).1).pow 2).mul continuous_const)

end ScreenFixing

open ScreenFixing

theorem ScreenFix.proof_of (hDual : ScreenFixDual.Stmt) : ScreenFix.Stmt := by
  intro n t w β h εloc X E hn hβ hh hloc hloc₁ hEX η J G hJ hJ₀ hG hJE
  let : IsProbabilityMeasure (condLaw β X η) :=
    isProbabilityMeasure_condLaw (by omega) β X η
  let ν := screenWeightedLaw β X η J
  let : IsFiniteMeasure ν := finite_withDensity _ (hJ.comp (continuous_glue X η))
  let W := fun q : Config X n => G (glue X q η)
  let u := fun ε => screenScalarInverse β X η J G (screenSpeed h ε εloc E)
  obtain ⟨_, hsup⟩ := hDual n t w β h εloc X E hn hβ hh hloc hloc₁ hEX η J G hJ hJ₀ hG hJE
  change _ ≤ liminf u (𝓝[>] 0)
  apply hsup.2
  rintro _ ⟨a, rfl⟩
  apply le_of_forall_lt
  intro c hc
  have htest := test_tendsto β h X E ν (hG.comp (continuous_glue X η)) a
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have hev := htest.eventually (eventually_gt_nhds hd)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hub : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) u :=
    ⟨‖funCls ν W‖ ^ 2, eventually_map.mpr (Eventually.of_forall fun ε =>
      (minCost_bounds (fun x : X => screenSpeed h ε εloc E x / √β) (funCls ν W)).2)⟩
  exact hcd.trans_le (le_liminf_of_le hub.isCoboundedUnder_ge
    ((hev.and hε).mono fun ε ⟨he, hp⟩ =>
      he.le.trans (test_le_inverse β h εloc X E η J G (zero_le_one.trans hh) hloc.le a hG hp.le)))

end SigmaModel
