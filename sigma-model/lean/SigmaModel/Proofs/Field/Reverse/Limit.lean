module

public import SigmaModel.Proofs.Field.Reverse.ShortStep
public import SigmaModel.Proofs.Field.Reverse.Mesh
import SigmaModel.Proofs.Process.Path.FellerPath
import SigmaModel.Proofs.Bg.Lp.Step.OneStep
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The scalar increment estimate for `FieldReverse`

The drift contribution in the finite mesh estimate tends to zero. Continuity
of the Feller semigroup identifies the endpoint increment in L8087–L8091.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace SigmaModel.FieldReverse

open Bg

noncomputable section

variable {R n : ℕ} [NeZero R] {β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}
variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)}
variable {K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)}
variable [∀ t, IsMarkovKernel (K t)]

local notation "State" => Config (Site R R) n
local notation "π" => torusLaw β R R n

private theorem step_tendsto (T : ℝ≥0) :
    Tendsto (fun j : ℕ => T / ((j + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
  simpa [div_eq_mul_inv] using h

private theorem endpoints_tendsto (G : C(State, ℝ)) (hF : IsProcessFeller Q)
    (hq : IsLangevin β R P q) (s T : ℝ≥0) (m : ℕ) :
    let step := fun j : ℕ => T / ((j + 1 : ℕ) : ℝ≥0)
    Tendsto (fun j : ℕ => ∫ o,
      ((G (q (s + T) o) + Q (step j) G (q (s + T) o)) -
        (G (q s o) + Q (step j) G (q s o))) ^ (2 * m) ∂P) atTop
      (𝓝 (∫ o, ((G (q (s + T) o) + G (q (s + T) o)) -
        (G (q s o) + G (q s o))) ^ (2 * m) ∂P)) := by
  intro step
  have hG (t : ℝ≥0) : Measurable (fun o => G (q t o)) :=
    G.continuous.measurable.comp (hq.measurable t)
  have hS (j : ℕ) (t : ℝ≥0) : Measurable (fun o => Q (step j) G (q t o)) :=
    (Q (step j) G).continuous.measurable.comp (hq.measurable t)
  have hb (j : ℕ) (x : State) : ‖Q (step j) G x‖ ≤ ‖G‖ :=
    ((Q (step j) G).norm_coe_le_norm x).trans
      (((Q (step j)).le_opNorm G).trans ((mul_le_mul_of_nonneg_right
        (hF.contractive _) (norm_nonneg _)).trans_eq (one_mul _)))
  refine tendsto_integral_of_dominated_convergence (fun _ => ((‖G‖ + ‖G‖) + (‖G‖ + ‖G‖)) ^
    (2 * m)) (fun j => ((((hG _).add (hS j _)).sub
      ((hG _).add (hS j _))).pow_const _).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun j => .of_forall fun o => by
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _ |>.trans ?_) _
      exact add_le_add ((norm_add_le _ _).trans (add_le_add (G.norm_coe_le_norm _) (hb j _)))
        ((norm_add_le _ _).trans (add_le_add (G.norm_coe_le_norm _) (hb j _)))
  · refine .of_forall fun o => ?_
    have hstep : Tendsto step atTop (𝓝 0) := step_tendsto T
    have hc (x : State) : Tendsto (fun j => Q (step j) G x) atTop (𝓝 (G x)) := by
      have he : Tendsto (fun u : ℝ≥0 => Q u G x) (𝓝 0) (𝓝 (Q 0 G x)) :=
        ((continuous_eval_const x).comp (hF.c0.continuous G)).continuousAt
      simpa [Function.comp_def, hF.c0.zero] using he.comp hstep
    exact ((tendsto_const_nhds.add (hc _)).sub (tendsto_const_nhds.add (hc _))).pow _

private theorem mesh_limit (m : ℕ) (hm : 1 ≤ m) (C : ℝ)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) (hq : IsLangevin β R P q)
    (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (G : C(State, ℝ)) (s T : ℝ≥0) (A D : ℝ)
    (hy : ∀ u h : ℝ≥0, ∫ o, (G (q (u + h) o) - G (q u o)) ^ (2 * m) ∂P ≤
      C * (h : ℝ) ^ m * A + C * (h : ℝ) ^ (2 * m) * D ^ (2 * m)) :
    ∫ o, (G (q (s + T) o) - G (q s o)) ^ (2 * m) ∂P ≤
      ((4 : ℝ) ^ m * 4 ^ m * (3 * 4 ^ m) ^ m * C) * (T : ℝ) ^ m * A := by
  let B : ℝ := 4 ^ m * 4 ^ m * (3 * 4 ^ m) ^ m * C
  let step := fun j : ℕ => T / ((j + 1 : ℕ) : ℝ≥0)
  have hfin (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0) * step j = T := by
    dsimp [step]
    rw [mul_comm, div_mul_cancel₀]
    positivity
  have he (j : ℕ) :
      ∫ o, ((G (q (s + T) o) + Q (step j) G (q (s + T) o)) -
          (G (q s o) + Q (step j) G (q s o))) ^ (2 * m) ∂P ≤
        B * (T : ℝ) ^ m * (A + (step j : ℝ) ^ m * D ^ (2 * m)) := by
    let h := step j
    have hh := mesh_moment hn hR hβ hq hF hQ hK G m hm s h (j + 1)
      (C * (h : ℝ) ^ m * A + C * (h : ℝ) ^ (2 * m) * D ^ (2 * m)) (fun u => hy u h)
    rw [hfin j] at hh
    refine hh.trans_eq ?_
    have hh_pow : (((j + 1 : ℕ) : ℝ) ^ m) * (h : ℝ) ^ m = (T : ℝ) ^ m := by
      rw [← mul_pow]
      exact congrArg (fun x : ℝ≥0 => (x : ℝ) ^ m) (hfin j)
    rw [show (h : ℝ) ^ (2 * m) = (h : ℝ) ^ m * (h : ℝ) ^ m by rw [two_mul, pow_add],
      show (3 * (4 : ℝ) ^ m * ↑(j + 1)) ^ m =
        (3 * (4 : ℝ) ^ m) ^ m * ((j + 1 : ℕ) : ℝ) ^ m by rw [mul_pow]]
    calc
      _ = B * ((((j + 1 : ℕ) : ℝ) ^ m) * (h : ℝ) ^ m) *
          (A + (h : ℝ) ^ m * D ^ (2 * m)) := by dsimp [B]; ring
      _ = _ := by rw [hh_pow]
  have ht₀ : Tendsto (fun j => (step j : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mpr (step_tendsto T)
  have ht₁ := (ht₀.pow m).mul_const (D ^ (2 * m))
  have ht₂ := (tendsto_const_nhds (x := A)).add ht₁
  have hb : Tendsto (fun j => B * (T : ℝ) ^ m * (A + (step j : ℝ) ^ m * D ^ (2 * m)))
      atTop (𝓝 (B * (T : ℝ) ^ m * A)) := by
    simpa [zero_pow (show m ≠ 0 by omega)] using ht₂.const_mul (B * (T : ℝ) ^ m)
  have hle := le_of_tendsto_of_tendsto (endpoints_tendsto G hF hq s T m) hb
    (Eventually.of_forall he)
  refine le_trans ?_ hle
  apply integral_mono
  · exact Integrable.of_bound
      (((G.continuous.measurable.comp (hq.measurable (s + T))).sub
        (G.continuous.measurable.comp (hq.measurable s))).pow_const _).aestronglyMeasurable
      ((‖G‖ + ‖G‖) ^ (2 * m)) (.of_forall fun o => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (G.norm_coe_le_norm _) (G.norm_coe_le_norm _))) _)
  · refine Integrable.of_bound ?_ (((‖G‖ + ‖G‖) + (‖G‖ + ‖G‖)) ^ (2 * m)) ?_
    · have hG (t : ℝ≥0) := G.continuous.measurable.comp (hq.measurable t)
      exact ((((hG _).add (hG _)).sub ((hG _).add (hG _))).pow_const _).aestronglyMeasurable
    · refine .of_forall fun o => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (G.norm_coe_le_norm _)
          (G.norm_coe_le_norm _))) ((norm_add_le _ _).trans (add_le_add (G.norm_coe_le_norm _)
            (G.norm_coe_le_norm _))))) _
  · intro o
    dsimp only
    rw [show G (q (s + T) o) + G (q (s + T) o) - (G (q s o) + G (q s o)) =
      2 * (G (q (s + T) o) - G (q s o)) by ring, mul_pow]
    exact le_mul_of_one_le_left ((even_two_mul m).pow_nonneg _) (one_le_pow₀ (by norm_num))

/-- The real component increment moment, with a constant depending only on the order. -/
theorem scalar_moment (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n R : ℕ) [NeZero R] (β : ℝ), 3 ≤ n → 3 ≤ R → 0 < β →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (F : (Site R R → Amb n) → ℝ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ s T : ℝ≥0,
        (∫ o, (F (ambientConfig (q (s + T) o)) - F (ambientConfig (q s o))) ^ (2 * m) ∂P) ≤
          B * (T : ℝ) ^ m *
            (∫ x : Config (Site R R) n, rotationEnergy F (ambientConfig x) ^ m
              ∂torusLaw β R R n) := by
  obtain ⟨C, hC, hstep⟩ := OneStep.proof.1 m hm
  refine ⟨4 ^ m * 4 ^ m * (3 * 4 ^ m) ^ m * C, by positivity, ?_⟩
  intro n R _ β hn hR hβ Ω _ P _ q hq F hF s T
  have : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega) β R R
  obtain ⟨V, Q, hV, hFeller, hQ, hgen⟩ := exists_torus_transition hn hR hβ
  obtain ⟨K, hMarkov, hzero, -, hK⟩ := FellerKernel.proof Q hFeller
  obtain ⟨D, -, hraw⟩ := short_step_moment C m hstep hn hR hβ hq hFeller hQ hK hzero hV hF hgen
  exact mesh_limit m hm C hn hR hβ hq hFeller hQ hK
    (onSpins F hF.continuous) s T _ D hraw

end

end SigmaModel.FieldReverse
