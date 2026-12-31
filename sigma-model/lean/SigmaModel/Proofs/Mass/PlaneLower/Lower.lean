module

public import SigmaModel.Statements.Mass.Plane
import SigmaModel.Proofs.Mass.PlaneLower.Geometry

/-!
# MassPlaneLower (L6616)

The screened axial bound passes to the dyadic plane limit, and the
logarithmic limit gives the mass lower bound.

-/

public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

namespace SigmaModel

/-- `MassPlaneLower.Stmt` is a consequence of `ScreenDecay.Stmt` as both are written. -/
theorem MassPlaneLower.proof : MassPlaneLower.Stmt := by
  intro hdecay n hn
  obtain ⟨L₀, hL₀, h⟩ := hdecay n hn
  let L := 2 ^ L₀
  have hLL : L₀ ≤ L := (Nat.lt_two_pow_self).le
  obtain ⟨H₀, hH₀, h⟩ := h L hLL ⟨L₀, rfl⟩
  obtain ⟨j₀, A₀, C, c, β₀, hA₀, hC, hc, hHβ, _, h⟩ := h H₀ le_rfl
  refine ⟨c, β₀, hc, by linarith, fun β hβ μ hμ m hm => ?_⟩
  obtain ⟨hj₀, h⟩ := h β hβ
  obtain ⟨R, hmono, hdy, hlim⟩ := hμ
  have hr : 0 < rBeta n β := Real.exp_pos _
  -- each axial correlation has the screened bound
  have key (k : ℕ) : axialCorr μ.1 k ≤ C * Real.exp (-c * k / rBeta n β) := by
    have hcont : Continuous fun q : Config (Site 0 0) n =>
        ⟪(q (0, 0) : Amb n), (q ((k : ZMod 0), 0) : Amb n)⟫_ℝ := by fun_prop
    let f : BoundedContinuousFunction (Config (Site 0 0) n) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩
    have hl := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f
    refine le_of_tendsto hl ?_
    obtain ⟨l, hl'⟩ : ∃ l, screenBase n L j₀ H₀ β = 2 ^ l :=
      ⟨L₀ * (gridTop n L H₀ β - j₀), by simp [screenBase, L, pow_mul]⟩
    filter_upwards [eventually_ge_atTop (2 * k + A₀ * 2 ^ l)] with j hj
    have hRj : j ≤ R j := hmono.id_le j
    obtain ⟨s, hs⟩ := hdy j
    have hs' : A₀ * 2 ^ l ≤ 2 ^ s := by omega
    have hls : l ≤ s := by
      refine (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (le_trans ?_ hs')
      exact Nat.le_mul_of_pos_left _ hA₀
    have hsplit : 2 ^ s = 2 ^ (s - l) * 2 ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hls]
    have hA : A₀ ≤ 2 ^ (s - l) := by
      rw [hsplit] at hs'; exact Nat.le_of_mul_le_mul_right hs' (by positivity)
    have hT : R j + 3 = 2 ^ (s - l) * screenBase n L j₀ H₀ β := by rw [hs, hl', hsplit]
    have hb := (h (s - l) (s - l) (R j + 3) (R j + 3) hA hA hT hT
      (((0 : ℤ) : ZMod _), ((0 : ℤ) : ZMod _)) (((k : ℤ) : ZMod _), ((0 : ℤ) : ZMod _))).2
    have hdist := MassPlaneGeometry.siteDist_axis (T := R j + 3) (W := R j + 3)
      (k := k) (by omega)
    simp only [Int.cast_zero] at hb
    rw [hdist] at hb
    have hm : Measurable (unfold :
        Config (Site (R j + 3) (R j + 3)) n → Config (Site 0 0) n) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    refine le_of_eq_of_le ?_ hb
    change ∫ q, f q ∂(Measure.map unfold (torusLaw β (R j + 3) (R j + 3) n)) = _
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  -- the limit of the logarithms
  have hlow : ∀ k : ℕ, c / rBeta n β - Real.log C / ((k + 1 : ℕ) : ℝ) ≤
      -(Real.log (axialCorr μ.1 (k + 1)) / ((k + 1 : ℕ) : ℝ)) := by
    intro k
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log (hm.1 (k + 1)) (key (k + 1))
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
    rw [← neg_div, le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']
    have : -c * ((k + 1 : ℕ) : ℝ) / rBeta n β =
        -(c / rBeta n β * ((k + 1 : ℕ) : ℝ)) := by ring
    linarith
  have h0 : Tendsto (fun k : ℕ => c / rBeta n β - Real.log C / ((k + 1 : ℕ) : ℝ))
      atTop
      (𝓝 (c / rBeta n β - 0)) := by
    refine tendsto_const_nhds.sub ?_
    exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  rw [sub_zero] at h0
  exact le_of_tendsto_of_tendsto' h0 hm.2 hlow

end SigmaModel

