module

public import SigmaModel.Proofs.Stiff.Convexity.Radial
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The site terms of the modified potential

P2:L2483–2489: a convex flat profile of the radial half squared chord to the centre.
It is convex, has a bounded Hessian and temperate growth, and its force vanishes near
the centre.
-/

public section

namespace SigmaModel.ConditionalConvexity

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

variable (χ : PassProfile (1/4) (1/2)) {d : ℕ}

/-- The half squared chord to the centre with the extended radial function. -/
@[expose] noncomputable def chordFun (v z : Amb d) : ℝ :=
  1 - Real.sqrt (1 - ‖v‖ ^ 2) + Real.sqrt (1 - ‖v‖ ^ 2) * radialNorm χ z - inner ℝ v z

theorem radialChord_eq (v z : Amb d) : radialChord χ z v = chordFun χ v z := by
  simp only [radialChord, chordFun, radialNorm, radialG_eq χ (norm_nonneg z)]

theorem chordFun_contDiff (v : Amb d) : ContDiff ℝ (⊤ : ℕ∞) (chordFun χ v) :=
  (contDiff_const.add (contDiff_const.mul (radialNorm_contDiff χ))).sub
    (innerSL ℝ v).contDiff

theorem chordFun_temperate (v : Amb d) : Function.HasTemperateGrowth (chordFun χ v) :=
  ((Function.HasTemperateGrowth.const _).add
    ((Function.HasTemperateGrowth.const _).mul (radialNorm_temperate χ))).sub
    (innerSL ℝ v).hasTemperateGrowth

theorem chordFun_convex (v : Amb d) : ConvexOn ℝ univ (chordFun χ v) := by
  have h1 := (radialNorm_convex (E := Amb d) χ).smul (Real.sqrt_nonneg (1 - ‖v‖ ^ 2))
  have h2 : ConcaveOn ℝ univ (fun z : Amb d => inner ℝ v z) :=
    (innerSL ℝ v).toLinearMap.concaveOn convex_univ
  refine ((h1.add_const (1 - Real.sqrt (1 - ‖v‖ ^ 2))).sub h2).congr fun z _ => ?_
  simp only [chordFun, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Near the pole the chord to a nearby centre is quadratic. -/
theorem chordFun_le {v z : Amb d} (hv : ‖v‖ ≤ 1/4) (hz : ‖z‖ ≤ 1/4) :
    chordFun χ v z ≤ ‖z - v‖ ^ 2 := by
  set a := Real.sqrt (1 - ‖v‖ ^ 2) with ha
  set c := Real.sqrt (1 - ‖z‖ ^ 2) with hc
  have hsq : ∀ x : ℝ, 0 ≤ x → x ≤ 1/4 → 0 ≤ 1 - x ^ 2 := fun x h0 h1 => by nlinarith
  have ha2 : a ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (hsq _ (norm_nonneg _) hv)
  have hc2 : c ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (hsq _ (norm_nonneg _) hz)
  have hlow : ∀ x : ℝ, 0 ≤ x → x ≤ 1/4 → 3/4 ≤ Real.sqrt (1 - x ^ 2) := fun x h0 h1 =>
    Real.le_sqrt_of_sq_le (by nlinarith)
  have ha3 : 3/4 ≤ a := hlow _ (norm_nonneg _) hv
  have hc3 : 3/4 ≤ c := hlow _ (norm_nonneg _) hz
  have hdiff : |a - c| ≤ ‖z - v‖ := by
    have h1 : (a - c) * (a + c) = (‖z‖ - ‖v‖) * (‖z‖ + ‖v‖) := by
      linear_combination ha2 - hc2
    have h2 : |a - c| * (a + c) ≤ ‖z - v‖ * (a + c) := by
      rw [← abs_of_pos (show 0 < a + c by linarith), ← abs_mul, h1, abs_mul,
        abs_of_pos (show 0 < a + c by linarith)]
      refine mul_le_mul (abs_norm_sub_norm_le _ _) ?_ (abs_nonneg _) (norm_nonneg _)
      rw [abs_of_nonneg (by positivity)]
      linarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hG : radialNorm χ z = 1 - c := radialSmooth_small χ (norm_nonneg _) hz
  have hn := norm_sub_sq_real z v
  rw [real_inner_comm] at hn
  have h3 : (a - c) ^ 2 ≤ ‖z - v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h4 : chordFun χ v z = ((a - c) ^ 2 + ‖z - v‖ ^ 2) / 2 := by
    rw [chordFun, hG, ← ha]
    linear_combination (-1/2 : ℝ) * ha2 - (1/2 : ℝ) * hc2 - (1/2 : ℝ) * hn
  rw [h4]
  linarith

variable {k : ℝ → ℝ} {s₀ s₁ : ℝ}

/-- One site term: the profile of the chord. -/
@[expose] noncomputable def siteFun (k : ℝ → ℝ) (v z : Amb d) : ℝ :=
  twicePrim k (chordFun χ v z)

theorem siteFun_contDiff (h : Density k s₀ s₁) (v : Amb d) :
    ContDiff ℝ (⊤ : ℕ∞) (siteFun χ k v) :=
  (contDiff_twicePrim h.smooth).comp (chordFun_contDiff χ v)

theorem siteFun_temperate (h : Density k s₀ s₁) (v : Amb d) :
    Function.HasTemperateGrowth (siteFun χ k v) :=
  h.temperate.comp (chordFun_temperate χ v)

theorem siteFun_convex (h : Density k s₀ s₁) (v : Amb d) :
    ConvexOn ℝ univ (siteFun χ k v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine le_trans (h.twice_monotone ?_) (h.twice_convex.2 (mem_univ _) (mem_univ _) ha hb hab)
  exact (chordFun_convex χ v).2 (mem_univ x) (mem_univ y) ha hb hab

theorem siteFun_hess_nonneg (h : Density k s₀ s₁) (v z w : Amb d) :
    0 ≤ fderiv ℝ (fderiv ℝ (siteFun χ k v)) z w w :=
  fderiv2_nonneg_of_convex (siteFun_convex χ h v)
    ((siteFun_contDiff χ h v).of_le (by exact WithTop.coe_le_coe.mpr le_top)) z w

theorem siteFun_hess_le (h : Density k s₀ s₁) {v : Amb d} (hv : ‖v‖ ≤ 1/4) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z w : Amb d,
      fderiv ℝ (fderiv ℝ (siteFun χ k v)) z w w ≤ κ * ‖w‖ ^ 2 := by
  obtain ⟨C, hC, hG⟩ := radialNorm_hess_le (E := Amb d) χ
  set a := Real.sqrt (1 - ‖v‖ ^ 2) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖v‖])
  have ha3 : 3/4 ≤ a := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg v])
  set α := prim k s₁ with hα
  have hα0 : 0 ≤ α := h.prim_nonneg _
  have hF : ContDiff ℝ 2 (siteFun χ k v) :=
    (siteFun_contDiff χ h v).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hG2 : ContDiff ℝ 2 (radialNorm χ : Amb d → ℝ) :=
    (radialNorm_contDiff χ).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  set R := 4 * s₁ + 2 with hR
  have hs1 : 0 < s₁ := h.pos.trans_le h.le
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Amb d) R).exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
  refine ⟨max (max M (α * C)) 0, le_max_right _ _, fun z w => ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · have h1 := hM z (by simpa using hz)
    have h2 := (iteratedFDeriv ℝ 2 (siteFun χ k v) z).le_opNorm ![w, w]
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, sq]
    exact h2.trans (mul_le_mul_of_nonneg_right
      (h1.trans ((le_max_left _ _).trans (le_max_left _ _))) (by positivity))
  have hbig : s₁ < chordFun χ v z := by
    have hz' : R < ‖z‖ := not_le.mp hz
    have h1 : ‖z‖ ^ 2 / 2 ≤ radialNorm χ z := half_sq_le_radialSmooth χ (norm_nonneg _)
    have h2 : inner ℝ v z ≤ ‖z‖ / 4 := by
      refine (real_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg z]
    have h3 : 3/4 * (‖z‖ ^ 2 / 2) ≤ a * radialNorm χ z :=
      mul_le_mul ha3 h1 (by positivity) ha0
    have h4 : s₁ < ‖z‖ ^ 2 / 4 - ‖z‖ / 4 := by
      have : (4 * s₁ + 2) * (4 * s₁ + 1) < ‖z‖ * (‖z‖ - 1) :=
        mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
    simp only [chordFun, ← ha]
    nlinarith [sq_nonneg ‖z‖]
  set β := prim (fun t => t * k t) s₁ with hβ
  have heq : siteFun χ k v =ᶠ[𝓝 z] fun y =>
      (α * a) * radialNorm χ y + (-(α • innerSL ℝ v)) y + (α * (1 - a) - β) := by
    have : ∀ᶠ y in 𝓝 z, s₁ < chordFun χ v y :=
      (chordFun_contDiff χ v).continuous.continuousAt.eventually_const_lt hbig
    filter_upwards [this] with y hy
    rw [siteFun, h.twice_high hy.le, ← hα, ← hβ, chordFun, ← ha]
    simp only [_root_.neg_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    ring
  have hd2 : fderiv ℝ (fderiv ℝ (siteFun χ k v)) z =
      (α * a) • fderiv ℝ (fderiv ℝ (radialNorm χ : Amb d → ℝ)) z := by
    have e1 : fderiv ℝ (siteFun χ k v) =ᶠ[𝓝 z] fun y =>
        (α * a) • fderiv ℝ (radialNorm χ) y + (-(α • innerSL ℝ v)) := by
      filter_upwards [heq.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]
      refine HasFDerivAt.fderiv ?_
      exact (((hG2.differentiable (by simp) y).hasFDerivAt.const_mul (α * a)).add
        (-(α • innerSL ℝ v)).hasFDerivAt).add_const _
    rw [e1.fderiv_eq, fderiv_add_const]
    exact fderiv_fun_const_smul
      ((hG2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z) _
  rw [hd2]
  change (α * a) * fderiv ℝ (fderiv ℝ (radialNorm χ : Amb d → ℝ)) z w w ≤ _
  calc _ ≤ (α * a) * (C * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left (hG z w) (mul_nonneg hα0 ha0)
    _ ≤ (α * 1) * (C * ‖w‖ ^ 2) := by gcongr
    _ = (α * C) * ‖w‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
        (sq_nonneg _)

/-- The force of a site term vanishes while the chord is below the flat radius. -/
theorem siteFun_flat (h : Density k s₀ s₁) {v z : Amb d} (hz : chordFun χ v z ≤ s₀) :
    fderiv ℝ (siteFun χ k v) z = 0 := by
  have h1 := (hasDerivAt_twicePrim h.smooth.continuous (chordFun χ v z)).comp_hasFDerivAt z
    ((chordFun_contDiff χ v).differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (twicePrim k ∘ chordFun χ v) z = 0
  rw [h1.fderiv, h.prim_low hz, zero_smul]

end SigmaModel.ConditionalConvexity
