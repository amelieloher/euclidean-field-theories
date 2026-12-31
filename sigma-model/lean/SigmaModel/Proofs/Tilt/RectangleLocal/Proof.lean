module

public import SigmaModel.Statements.Tilt.RectangleMoments
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Tilt.RectangleLocal.Geometry
public import SigmaModel.Proofs.Tilt.RectangleLocal.Law

/-!
# `TiltRectangleLocalization`, P2:L5303–5312
The test is a fixed linear combination of posterior means of microscopic averages. The posterior
is local by `CalTestsLocal` (P2:L5160–5164, L5175–5179). A conditional vertex draw keeps the
vertices of the rectangle, so it keeps every spin within one collar of the descendants of the
offsets of a site of the twice trimmed square. Averaging over that draw therefore changes the
test by `C exp (-c √b)`. The bounded values of `b` are absorbed in `C` by the bound of the
posterior.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal Tilt

/-- The common output test varies little when the exterior vertices are replaced,
P2:L5310–5312, from the locality of the posterior. -/
theorem TiltRectangleLocalization.proof_of (tests : CalTestsLocal.Stmt) :
    TiltRectangleLocalization.Stmt := by
  unfold CalTestsLocal.Stmt at tests
  unfold TiltRectangleLocalization.Stmt Tilt.ForLargeRules
  refine Cal.forLargeRules_mono (fun r hr h _ => ?_) tests
  obtain ⟨C₀, c, P, hC₀, hc, H₀, hH₀, h⟩ := h
  refine ⟨H₀, hH₀, fun H hH j k hjk A _ u => ?_⟩
  -- the constants, chosen before the schedule
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max (r.CL * (H + k)) 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := hBdef ▸ le_max_right _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℕ, A₀ = ∑ a ∈ A, (a.1.valMinAbs.natAbs + a.2.valMinAbs.natAbs) :=
    ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, d₀ = 2 * (A₀ + r.t.mesh + 1) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C₀ * B ^ ⌈spinNu r.n 1⌉₊ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hMdef ▸ mul_nonneg hC₀.le (pow_nonneg hB0 _)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = C₀ * B ^ P + 2 * M * Real.exp (c * d₀) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    positivity
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, ∀ n, U n = ∑ a : A × Fin n, |u n a| := ⟨_, fun _ => rfl⟩
  have hU0 : ∀ n, 0 ≤ U n := fun n => hU n ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨U r.n * G + 1, c, by have := mul_nonneg (hU0 r.n) hG0; linarith, hc, ?_⟩
  intro s hs D hsH E hr' hpt hk hj
  dsimp only
  intro _ o h' b _ _ _ i x hx
  set ik := Cal.levelAt s k hk with hik
  set ij := Cal.levelAt s j hj with hij
  have hikv : ik.val = s.J - k := rfl
  have hijv : ij.val = s.J - j := rfl
  have _ := s.levelNeZero hs true ik
  have hD := hr'.1
  have hn : s.n = r.n := hD.1
  have hmesh : s.mesh = r.t.mesh := hD.2.2.1
  have hikij : ik ≤ ij := Fin.le_def.mpr (by omega)
  have hE := h s hs D (hsH ▸ hH) E hr' ik ij hikij
  -- the strength of level `k`
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hD.2.2.2.2.2.2.2.2.2.1
  have hbk : 1 ≤ D.b ik.val := hs.2.2.2.2.1.trans (hclock.2.2.1 _ (by omega))
  have hbB : D.b ik.val ≤ B := by
    have h1 := (hclock.2.2.2.2.1 ik.val (by omega)).2.2
    rw [hikv, show s.J - (s.J - k) = k by omega, hsH] at h1
    exact h1.trans (hBdef ▸ le_max_left _ _)
  have hbound : ∀ (y : s.LevelSite true ij) (V : Level s true ik),
      V ∈ outputSupport s true ik r.a₂ r.cut → ‖E.Y ik ij V y‖ ≤ M := by
    intro y V hV
    refine ((hE y).2.1 V hV).trans ?_
    rw [hMdef, ← hn]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hbk) hbB _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbk (Nat.le_ceil _)
  -- the two tests
  obtain ⟨hmo, -⟩ := TiltRectangleLocalization.vertexWeight_bounds E hr hr' ik
  obtain ⟨K, hK, hKe, hKa⟩ := TiltRectangleLocalization.conditional_kernel E hr hr' ik
    (vertexRectangle hs ik o i)
  set Y := vertexTest E ik j hj A (u s.n) x with hYdef
  have hY : ∀ ω, Y ω = ∑ a : A × Fin s.n,
      u s.n a * E.Y ik ij (Cal.output (K := s.mesh) E.samplers ω) (placed s.L j x a.1) a.2 :=
    fun _ => rfl
  have hYm : Measurable Y := by
    rw [funext hY]
    refine Finset.measurable_sum _ fun a _ => Measurable.const_mul ?_ _
    exact (EuclideanSpace.proj (𝕜 := ℝ) a.2).continuous.measurable.comp
      ((hE (placed s.L j x a.1)).1.comp hmo)
  have hloc : localTest E r ik (vertexRectangle hs ik o i) Y = fun ω => ∫ ω', Y ω' ∂K ω := by
    funext ω
    rw [hKe]
    rfl
  -- a linear combination of bounded coordinates is bounded
  have hsum : ∀ (v : A × Fin s.n → ℝ) (b₀ : ℝ), (∀ a, |v a| ≤ b₀) →
      |∑ a, u s.n a * v a| ≤ U r.n * b₀ := by
    intro v b₀ hv
    rw [← hn, hU, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv a) (abs_nonneg _)
  have hcoord : ∀ (v : Amb s.n) (a : Fin s.n), |v a| ≤ ‖v‖ := fun v a =>
    PiLp.norm_apply_le v a
  refine ⟨hYm, ?_, fun ω => ?_⟩
  · rw [hloc]
    exact (hYm.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hYb : ∀ ω', ‖Y ω'‖ ≤ U r.n * M := by
    intro ω'
    rw [Real.norm_eq_abs, hY]
    exact hsum _ _ fun a => (hcoord _ _).trans (hbound _ _ (hpt ik ω'))
  have hYi : Integrable Y (K ω) :=
    Integrable.of_bound hYm.aestronglyMeasurable _ (ae_of_all _ hYb)
  -- the test at a draw which keeps the rectangle
  have hmain : ∀ ω', (∀ z ∈ vertexRectangle hs ik o i, ω' z = ω z) →
      ‖Y ω - Y ω'‖ ≤ (U r.n * G) * Real.exp (-c * Real.sqrt b) := by
    intro ω' hω'
    have hfield : ∀ α ∈ A,
        ‖E.Y ik ij (Cal.output (K := s.mesh) E.samplers ω) (placed s.L j x α) -
          E.Y ik ij (Cal.output (K := s.mesh) E.samplers ω') (placed s.L j x α)‖ ≤
        G * Real.exp (-c * Real.sqrt b) := by
      intro α hα
      have hsqrt : Real.sqrt b ≤ collar b := Nat.le_ceil _
      by_cases hsmall : d₀ ≤ collar b
      · have hαA : α.1.valMinAbs.natAbs + α.2.valMinAbs.natAbs ≤ A₀ := hA₀ ▸
          Finset.single_le_sum (f := fun a : Site 0 0 =>
            a.1.valMinAbs.natAbs + a.2.valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) hα
        have hmeshJ : s.mesh ∣ s.sideAt true s.J := by
          simp [Schedule.sideAt, referenceSide, referenceTerminal]
        have heq : Set.EqOn (Cal.output (K := s.mesh) E.samplers ω)
            (Cal.output (K := s.mesh) E.samplers ω')
            (Compact.neighbourhood (descendants s hs true ik ij {placed s.L j x α})
              (collar b)) := by
          intro p hp
          refine CalSamplingLaw.output_local hs.2.2.2.1
            (Finset.univ \ vertexRectangle hs ik o i) ω ω' (fun z hz => ?_) p (fun hmem => ?_)
          · rw [Finset.mem_sdiff, not_and, not_not] at hz
            exact (hω' z (hz (Finset.mem_univ _))).symm
          · obtain ⟨z, hz, hpz⟩ := Finset.mem_biUnion.mp hmem
            exact (Finset.mem_sdiff.mp hz).2
              (TiltRectangleLocalization.mem_vertexRectangle hs hjk hk hmeshJ hikv hijv o x i
                hx α (A₀ := A₀) (by omega) (by omega) (by rw [hmesh, ← hd₀]; exact hsmall)
                p (Finset.mem_coe.mp hp) z hpz)
        refine ((hE (placed s.L j x α)).2.2 _ _ (hpt ik ω) (hpt ik ω') (collar b) heq).trans ?_
        have h1 : C₀ * D.b ik.val ^ P ≤ G := by
          refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hbk) hbB _)
            hC₀.le).trans ?_
          rw [hGdef]
          exact le_add_of_nonneg_right (by positivity)
        refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hG0
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hsqrt hc.le
      · have h1 : Real.sqrt b ≤ d₀ := hsqrt.trans (by exact_mod_cast (Nat.lt_of_not_le hsmall).le)
        have h2 : 1 ≤ Real.exp (c * d₀) * Real.exp (-c * Real.sqrt b) := by
          rw [← Real.exp_add, Real.one_le_exp_iff, neg_mul, ← sub_eq_add_neg, sub_nonneg]
          exact mul_le_mul_of_nonneg_left h1 hc.le
        refine (norm_sub_le _ _).trans ((add_le_add (hbound _ _ (hpt ik ω))
          (hbound _ _ (hpt ik ω'))).trans ?_)
        rw [← two_mul]
        refine (le_mul_of_one_le_right (by positivity) h2).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [hGdef]
        exact le_add_of_nonneg_left (by positivity)
    have hdiff : Y ω - Y ω' = ∑ a : A × Fin s.n, u s.n a *
        (E.Y ik ij (Cal.output (K := s.mesh) E.samplers ω) (placed s.L j x a.1) -
          E.Y ik ij (Cal.output (K := s.mesh) E.samplers ω') (placed s.L j x a.1)) a.2 := by
      rw [hY, hY, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [PiLp.sub_apply, mul_sub]
    rw [Real.norm_eq_abs, hdiff, mul_assoc]
    exact hsum _ _ fun a => (hcoord _ _).trans (hfield a.1.1 a.1.2)
  have hsub : Y ω - ∫ ω', Y ω' ∂K ω = ∫ ω', (Y ω - Y ω') ∂K ω := by
    rw [integral_sub (integrable_const _) hYi, integral_const, probReal_univ, one_smul]
  rw [hloc]
  change |Y ω - ∫ ω', Y ω' ∂K ω| ≤ _
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const ((hKa ω).mono hmain)).trans ?_
  rw [probReal_univ, mul_one]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end SigmaModel
