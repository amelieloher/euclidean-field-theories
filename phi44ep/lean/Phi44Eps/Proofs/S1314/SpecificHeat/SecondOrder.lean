module

public import Phi44Eps.Proofs.S9.LinearLoss.Truncate
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S1314.SpecificHeat.JetMass
import Phi44Eps.Proofs.S9.LinearLoss.Localise
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Transfer.ValueBound
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The expansion of the first derivative at the source zero

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5388–5395): the bound of the values at the cut functions, for the expansion in `Expansion.lean`. Let `T` be an even local function of the source with finite norms, and let `u ∈ C²(ℝ³)` decay exponentially with its derivatives, with the constant `B`. Then
`|∂T(f^R)[u^R]| ≤ C B [T]_{1,R} (1+[f]_0)^{40}` and `|∂T(f^R)[u^R] - ∂²T(0)[u^R,f^R]| ≤ C B [T]_{3,R} (1+[f]_0)^{122}`. The functions are first cut off at the distance `L`; then the source `s ↦ s f_L` has finite support, and Taylor's
formula in `s` applies. All series converge as `L → ∞`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open LinearLoss KernelNorm BackPath

/-- The value of order `n+1` at the cut functions. -/
theorem exists_cut_value (n p : ℕ) (hp : p = 40 * (n + 1)) (hn : n + p ≤ 400) {χ : Space → ℝ} (hχ : IsCutoffProfile χ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε R : ℝ} {T : SourceJet},
    ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodJet ε R T → ∀ {f u : Space → ℝ} {B : ℝ}, IsC2Source f → ContDiff ℝ 2 u → 0 ≤ B → (∀ z, HasJet (B * Real.exp (-‖z‖)) u z) →
    ∀ {s L : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ L → ∀ t : Fin (n + 1) → Space → ℝ, t 0 = cutSource χ 1 L u → (∀ i : Fin n, t i.succ = cutSource χ 1 L f) →
      ENNReal.ofReal |jetForm ε R T (n + 1) (cutSource χ s L f) t| ≤ ENNReal.ofReal (K * (B * (1 + c2Amplitude f 0) ^ (n + p))) * jetNorm ε R T (n + 1) := by
  obtain ⟨ψ, P₀, hψ⟩ := exists_locProfile
  obtain ⟨P, hP1, hP0, hP⟩ := exists_profile_bound hχ
  obtain ⟨K, hK, key⟩ := exists_value_le n p hp hn
  have hP₀ := hψ.pos
  have hPpos : 0 < P := by linarith
  refine ⟨K * (16 * P * Real.exp 1 * P₀ * (288 * P * P₀) ^ n * (36 * P) ^ p), by positivity, ?_⟩
  intro ε R T hε H f u B hf hu hB huj s L hs hL t ht0 ht1
  have hL0 := one_pos.trans_le hL
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf0 := c2Amplitude_nonneg f 0
  set A := c2Amplitude f 0 with hA
  obtain ⟨hks, hka⟩ := cutSource_source hχ hP hs hL hf
  have hcomp (i : Fin (n + 1)) : HasCompactSupport (t i) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [ht0]; exact cutSource_compact hP0 1 hL0 u
    · rw [ht1]; exact cutSource_compact hP0 1 hL0 f
  -- a cut function as an integral of tests
  have hcut (φ : Space → ℝ) (hφ : ContDiff ℝ 2 φ) (ω : Space → ℝ) (hω : Continuous ω) (hω0 : ∀ b, 0 ≤ ω b) (hj : ∀ b z, ‖z - b‖ ≤ 1 → HasJet (ω b) (cutSource χ 1 L φ) z) :
      ∃ (a : Space → ℝ) (q : Space → Space → ℝ), Measurable a ∧ (∀ b, |a b| ≤ 4 * ω b * P₀) ∧ (∃ E : ℝ, 0 ≤ E ∧ ∀ b, |a b| ≤ E * Real.exp (-(1 * ‖b‖))) ∧ (∀ b, IsUnitTest b (q b)) ∧ Measurable (Function.uncurry q) ∧
        ∀ ε r : ℝ, scaled ε r (cutSource χ 1 L φ) = fun x => ∫ b, a b * scaled ε r (q b) x := by
    let w : Space → ℝ := fun b => if ‖b‖ ≤ L * P + 1 then ω b else 0
    have hw0 (b : Space) : 0 ≤ w b := by simp only [w]; split_ifs; exacts [hω0 b, le_rfl]
    have hw1 (b : Space) : w b ≤ ω b := by simp only [w]; split_ifs; exacts [le_rfl, hω0 b]
    have hwm : Measurable w := Measurable.ite (measurableSet_le measurable_norm measurable_const) hω.measurable measurable_const
    have hwj (b z : Space) (hz : ‖z - b‖ ≤ 1) : HasJet (w b) (cutSource χ 1 L φ) z := by
      simp only [w]
      split_ifs with hb
      · exact hj b z hz
      · refine HasJet.of_eventually_zero ?_
        have h2 : L * P < ‖z‖ := by
          have := norm_sub_norm_le b z
          rw [norm_sub_rev] at this
          linarith [lt_of_not_ge hb]
        filter_upwards [(continuous_norm.tendsto z).eventually (eventually_gt_nhds h2)] with y hy using cutSource_eq_zero hP0 1 hL0 φ hy
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_tests hψ (cutSource_contDiff hχ 1 L hφ) hwm hwj
    obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : Space) (L * P + 1)).exists_bound_of_continuousOn hω.continuousOn
    have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (by simp; positivity))
    have ha (b : Space) : |4 * w b * P₀| = 4 * w b * P₀ := abs_of_nonneg (by have := hw0 b; positivity)
    refine ⟨fun b => 4 * w b * P₀, q, (hwm.const_mul 4).mul_const P₀, fun b => ?_, ⟨4 * E * P₀ * Real.exp (L * P + 1), by positivity, exp_bound_of_ball (by positivity) (fun b hb => ?_) fun b => ?_⟩, hq1, hq2, hq3⟩
    · rw [ha]
      have := hw1 b
      gcongr
    · simp only [w, ite_eq_right (not_le.2 hb)]
      ring
    · rw [ha]
      have : w b ≤ E := by
        simp only [w]
        split_ifs with hb
        · exact (le_abs_self _).trans (hE b (by simpa using hb))
        · exact hE0
      gcongr
  -- the first function
  obtain ⟨a₀, q₀, ha₀m, ha₀, ⟨E₀, hE₀, ha₀e⟩, hq₀, hq₀m, hq₀e⟩ := hcut u hu (fun b => 4 * P * Real.exp 1 * B * Real.exp (-‖b‖)) (by fun_prop) (fun b => by positivity) fun b z hz => by
    refine ((hP 1 h1 L hL z).mul (contDiff_const.mul (hχ.contDiff.comp (contDiff_id.const_smul _))) hu (huj z)).mono ?_
    have h2 : Real.exp (-‖z‖) ≤ Real.exp 1 * Real.exp (-‖b‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := norm_sub_norm_le b z
      rw [norm_sub_rev] at this
      linarith
    calc 4 * P * (B * Real.exp (-‖z‖)) ≤ 4 * P * (B * (Real.exp 1 * Real.exp (-‖b‖))) := by gcongr
      _ = _ := by ring
  -- the source
  obtain ⟨a₁, q₁, ha₁m, ha₁, ⟨E₁, hE₁, ha₁e⟩, hq₁, hq₁m, hq₁e⟩ := hcut f hf.1 (fun b => 72 * P * A * (1 + ‖b‖)) (by fun_prop) (fun b => by positivity) fun b z hz => by
    refine (cutSource_jet hχ hP h1 hL hf 0 z).mono ?_
    rw [sub_zero]
    have h2 : 1 + ‖z‖ ≤ 2 * (1 + ‖b‖) := by
      have := norm_sub_norm_le z b
      linarith [norm_nonneg b]
    calc _ ≤ 36 * P * A * (2 * (1 + ‖b‖)) := by gcongr
      _ = _ := by ring
  let a : Fin (n + 1) → Space → ℝ := Fin.cons a₀ fun _ => a₁
  let q : Fin (n + 1) → Space → Space → ℝ := Fin.cons q₀ fun _ => q₁
  have hfam : IsFamily a q := by
    refine ⟨⟨max E₀ E₁, 1, one_pos, fun i b => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact (ha₀e b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · exact (ha₁e b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · exact Fin.cases ha₀m (fun _ => ha₁m) i
    · exact Fin.cases hq₀ (fun _ => hq₁) i
    · exact Fin.cases hq₀m (fun _ => hq₁m) i
  have hdir : direction ε R a q = fun i => scaled ε R (t i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [ht0, hq₀e]; rfl
    · rw [ht1, hq₁e]; rfl
  have hW : 1 + c2Amplitude (cutSource χ s L f) 0 ≤ 36 * P * (1 + A) := by
    have h2 := hka 0
    nlinarith
  have hlin : ∀ h, IsSource h → Transfer.IsLinearAt T (n + 1) h := fun h hh => H.jet.linear (n + 1) (Nat.le_add_left 1 n) h hh
  have hval := key (jetValue_bounded (l := n + 1) hε H (Nat.le_add_left 1 n)) (measurable_jetSup H.one_le hlin) (formSup_shift _) hks hfam (B := 16 * P * Real.exp 1 * P₀ * B) (D := 288 * P * P₀ * A) (by positivity) (by positivity)
    (fun b => (ha₀ b).trans (le_of_eq (by ring))) (fun i b => (ha₁ b).trans (le_of_eq (by ring))) hW
  rw [hdir, jetValue_scaled H (Nat.le_add_left 1 n) hks hcomp, ← formNorm_eq_mass] at hval
  refine hval.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h2 : A ^ n ≤ (1 + A) ^ n := pow_le_pow_left₀ hf0 (by linarith) n
  rw [mul_pow _ A, mul_pow _ (1 + A), pow_add]
  calc _ = K * (16 * P * Real.exp 1 * P₀ * (288 * P * P₀) ^ n * (36 * P) ^ p) * (B * (A ^ n * (1 + A) ^ p)) := by ring
    _ ≤ _ := by gcongr

end Phi44Eps.Proofs.SpecificHeat
