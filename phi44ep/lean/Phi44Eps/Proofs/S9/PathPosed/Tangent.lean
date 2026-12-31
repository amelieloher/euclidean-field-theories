module

public import Phi44Eps.Proofs.S9.PathPosed.Volterra
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The solution is differentiable in the data

For the equation `U_r = m_r + ∫_r^b D_u(U_u) du` of `Volterra.lean` let `D'_u(f)` be the directional derivative of `D_u` at `f`. Then the solution with the data `m + t q` has at `t = 0` the derivative `V`,
`V_r = q + ∫_r^b D'_u(U_u) V_u du`, at every `r` and every point (`paper/phi44eps.tex`, lines 3188 and 3224).

The difference quotients converge at every point only, not in the norm. So Gronwall's lemma is applied to the upper limit of the errors, and Fatou's lemma gives the inequality for the upper limit.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PathPosed

variable {X Y : Type} [Countable Y] {w : X → ℝ} {ρ : Y → X} {L : X → Y → ℝ≥0∞} {K a b : ℝ}

/-- Fatou's lemma for upper limits and a sum over a countable set. -/
private theorem limsup_tsum_le {f : ℕ → Y → ℝ≥0∞} {g : Y → ℝ≥0∞} (h : ∀ n y, f n y ≤ g y) (hg : ∑' y, g y ≠ ⊤) :
    limsup (fun n => ∑' y, f n y) atTop ≤ ∑' y, limsup (fun n => f n y) atTop := by
  let _ : MeasurableSpace Y := ⊤
  have := limsup_lintegral_le (μ := Measure.count) (f := f) g (fun n => measurable_from_top) (fun n => .of_forall (h n)) (by rwa [lintegral_count])
  simpa only [lintegral_count] using this

/-- **Gronwall's lemma for upper limits.** If the errors `e_n` are bounded by `C w` and satisfy the linear inequality up to terms that tend to zero, they tend to zero. -/
private theorem tendsto_zero_of_gronwall (hL : IsMajorant w ρ L K) {C : ℝ} (hC : 0 ≤ C) {e : ℕ → ℝ → X → ℝ≥0∞} {η : ℕ → X → ℝ≥0∞}
    (hm : ∀ n x, Measurable fun r => e n r x) (hb : ∀ n r x, e n r x ≤ ENNReal.ofReal (C * w x)) (hη : ∀ x, Tendsto (fun n => η n x) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ r ∈ Icc a b, ∀ x, e n r x ≤ η n x + ∫⁻ u in Ioc r b, ∑' y, L x y * e n u (ρ y)) :
    ∀ r ∈ Icc a b, ∀ x, Tendsto (fun n => e n r x) atTop (𝓝 0) := by
  have hbs (n : ℕ) (u : ℝ) (x : X) : ∑' y, L x y * e n u (ρ y) ≤ ENNReal.ofReal (C * K * w x) := hL.tsum_le hC (hb n u) x
  have key := hL.gronwall (a := a) (b := b) (e := fun r x => limsup (fun n => e n r x) atTop) le_rfl hC
    (fun r _ x => limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => hb n r x)) (fun r hr x => ?_)
  · intro r hr x
    have h := key r hr x
    simp only [mul_zero, zero_mul, ENNReal.ofReal_zero] at h
    exact tendsto_of_le_liminf_of_limsup_le (zero_le) h
  · rw [zero_mul, ENNReal.ofReal_zero, zero_add]
    calc limsup (fun n => e n r x) atTop ≤ limsup (fun n => η n x + ∫⁻ u in Ioc r b, ∑' y, L x y * e n u (ρ y)) atTop :=
          limsup_le_limsup (he.mono fun n h => h r hr x)
      _ = limsup (fun n => ∫⁻ u in Ioc r b, ∑' y, L x y * e n u (ρ y)) atTop := ENNReal.limsup_add_of_left_tendsto_zero (hη x) _
      _ ≤ ∫⁻ u in Ioc r b, limsup (fun n => ∑' y, L x y * e n u (ρ y)) atTop := by
          refine limsup_lintegral_le (fun _ => ENNReal.ofReal (C * K * w x)) (fun n => Measurable.tsum fun y => (hm n _).const_mul _)
            (fun n => .of_forall fun u => hbs n u x) ?_
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
      _ ≤ ∫⁻ u in Ioc r b, ∑' y, L x y * limsup (fun n => e n u (ρ y)) atTop := by
          refine lintegral_mono fun u => ?_
          have hfin : ∑' y, L x y * ENNReal.ofReal (C * w (ρ y)) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL.tsum_le hC (e := fun x => ENNReal.ofReal (C * w x)) (fun _ => le_rfl) x)
          have hLy (y : Y) : L x y ≠ ⊤ := by
            have h := ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL.row x)) (ENNReal.le_tsum y)
            exact fun h0 => h (by rw [h0, ENNReal.top_mul (ENNReal.ofReal_pos.2 (hL.pos _)).ne'])
          refine (limsup_tsum_le (fun n y => mul_le_mul_right (hb n u (ρ y)) (L x y)) hfin).trans_eq ?_
          exact tsum_congr fun y => ENNReal.limsup_const_mul_of_ne_top (hLy y)

/-- **The derivative of the solution in the data.** `U t` is the solution with the data `m + t q`, and `V` solves the linear equation along `U 0`. -/
theorem hasDerivAt_solution (hL : IsMajorant w ρ L K) (hab : a ≤ b) {D : ℝ → (X → ℝ) → X → ℝ} {D' : ℝ → (X → ℝ) → (X → ℝ) → X → ℝ} (hD : IsLipschitz w ρ L a b D)
    (hd : ∀ u ∈ Icc a b, ∀ f v, Grows w f → Grows w v → ∀ x, HasDerivAt (fun t : ℝ => D u (f + t • v) x) (D' u f v x) 0)
    {m : ℝ → X → ℝ} {q : X → ℝ} (hq : Grows w q) {U : ℝ → ℝ → X → ℝ} {V : ℝ → X → ℝ}
    (hU : ∀ t, Regular w a b (U t)) (eU : ∀ t, ∀ r ∈ Icc a b, ∀ x, U t r x = (m r x + t * q x) + ∫ u in r..b, D u (U t u) x)
    (hV : Regular w a b V) (hD' : IsLipschitz w ρ L a b fun u => D' u (U 0 u)) (eV : ∀ r ∈ Icc a b, ∀ x, V r x = q x + ∫ u in r..b, D' u (U 0 u) (V u) x) :
    ∀ r ∈ Icc a b, ∀ x, HasDerivAt (fun t => U t r x) (V r x) 0 := by
  obtain ⟨Q, hQ⟩ := hq
  obtain ⟨B, hB⟩ := hV.growth
  have hK := hL.const
  have hB' : ∀ r ∈ Icc a b, ∀ x, |V r x| ≤ |B| * w x := fun r hr x => (hB r hr x).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (hL.pos x).le)
  set C := 2 * |Q| * Real.exp (2 * K * (b - a)) with hCdef
  have hC : 0 ≤ C := by positivity
  -- the difference quotients are bounded
  have hquot (t : ℝ) : ∀ r ∈ Icc a b, ∀ x, |U t r x - U 0 r x| ≤ |t| * (C * w x) := by
    intro r hr x
    have h := abs_sub_le_of_solutions hL hD (hU t) (hU 0) (eU t) (eU 0) (c := |t| * |Q|) (by positivity) (fun r _ x => by
      rw [zero_mul, add_zero, add_sub_cancel_left, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hQ x).trans (mul_le_mul_of_nonneg_right (le_abs_self Q) (hL.pos x).le)) (abs_nonneg t)) r hr x
    refine h.trans ?_
    have h1 : Real.exp (2 * K * (b - r)) ≤ Real.exp (2 * K * (b - a)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity))
    calc _ = |t| * (2 * |Q| * Real.exp (2 * K * (b - r)) * w x) := by ring
      _ ≤ _ := by
        have := (hL.pos x).le
        rw [hCdef]
        gcongr
  intro r hr x
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_of_seq_tendsto fun s hs => ?_
  have hs0 : Tendsto s atTop (𝓝 0) := hs.mono_right nhdsWithin_le_nhds
  have hne : ∀ᶠ n in atTop, s n ≠ 0 := hs.eventually eventually_mem_nhdsWithin
  let π : ℝ → ℝ := fun r => projIcc a b hab r
  have hπ (r : ℝ) : π r ∈ Icc a b := (projIcc a b hab r).2
  have hπr {r : ℝ} (hr : r ∈ Icc a b) : π r = r := by simp only [π, projIcc_of_mem hab hr]
  let δ : ℕ → ℝ → X → ℝ := fun n r x => (s n)⁻¹ * (U (s n) r x - U 0 r x)
  let e : ℕ → ℝ → X → ℝ≥0∞ := fun n r x => ENNReal.ofReal |δ n (π r) x - V (π r) x|
  have hδ (n : ℕ) : ∀ r ∈ Icc a b, ∀ x, |δ n r x| ≤ C * w x := by
    intro r hr x
    have h0 : 0 ≤ C * w x := mul_nonneg hC (hL.pos x).le
    rcases eq_or_ne (s n) 0 with h | h
    · simpa [δ, h] using h0
    · rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 h)]
      exact hquot (s n) r hr x
  have hπc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) : Continuous fun r => f (π r) :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hπ
  -- the remainder in the direction `V`
  let σ : ℕ → ℝ → X → ℝ := fun n u x => (s n)⁻¹ * (D u (fun x => U 0 u x + s n * V u x) x - D u (U 0 u) x) - D' u (U 0 u) (V u) x
  have hUV (n : ℕ) : Regular w a b fun r x => U 0 r x + s n * V r x := (hU 0).add (hV.const_mul _)
  have hσ0 (x : X) : ∀ u ∈ Icc a b, Tendsto (fun n => σ n u x) atTop (𝓝 0) := by
    intro u hu
    have h := (hasDerivAt_iff_tendsto_slope.1 (hd u hu (U 0 u) (V u) ((hU 0).grows hu) (hV.grows hu) x)).comp hs
    have h' := h.sub_const (D' u (U 0 u) (V u) x)
    rw [sub_self] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply, slope_def_module, sub_zero, smul_eq_mul, zero_smul, add_zero, σ]
    rfl
  have hσb (n : ℕ) (x : X) : ∀ u ∈ Icc a b, |σ n u x| ≤ 2 * (|B| * K * w x) := by
    intro u hu
    have h0 : 0 ≤ |B| * K * w x := mul_nonneg (by positivity) (hL.pos x).le
    have h1 := hD'.abs_le hL hu (abs_nonneg B) (hB' u hu) x
    have h2 := hD.abs_sub_le hL hu ((hUV n).grows hu) ((hU 0).grows hu) (A := |s n| * |B|) (by positivity) (fun x => by
      rw [add_sub_cancel_left, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB' u hu x) (abs_nonneg _)) x
    have h3 : |(s n)⁻¹ * (D u (fun x => U 0 u x + s n * V u x) x - D u (U 0 u) x)| ≤ |B| * K * w x := by
      rcases eq_or_ne (s n) 0 with h | h
      · simpa [h] using h0
      · rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 h)]
        exact h2.trans_eq (by ring)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add h3 h1)
  have hσm (n : ℕ) (x : X) : AEStronglyMeasurable (fun u => σ n u x) (volume.restrict (Icc a b)) :=
    (((hD.meas _ (hUV n) x).sub (hD.meas _ (hU 0) x)).const_mul _).sub (hD'.meas V hV x)
  have hη (x : X) : Tendsto (fun n => ∫⁻ u in Icc a b, ENNReal.ofReal |σ n u x|) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (Icc a b)) (F := fun n u => ENNReal.ofReal |σ n u x|) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (2 * (|B| * K * w x))) (fun n => (hσm n x).norm.aemeasurable.ennreal_ofReal)
      (fun n => (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => ENNReal.ofReal_le_ofReal (hσb n x u hu)))
      (by rw [lintegral_const, Measure.restrict_apply_univ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => by
        have h := (ENNReal.continuous_ofReal.tendsto _).comp (hσ0 x u hu).abs
        rw [abs_zero, ENNReal.ofReal_zero] at h
        exact h))
    simpa using h
  have key := tendsto_zero_of_gronwall (a := a) (b := b) hL (C := C + |B|) (by positivity) (e := e) (η := fun n x => ∫⁻ u in Icc a b, ENNReal.ofReal |σ n u x|)
    (fun n x => ?_) (fun n r x => ?_) hη ?_ r hr x
  · have h1 : Tendsto (fun n => |δ n r x - V r x|) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, e, hπr hr, ENNReal.toReal_ofReal (abs_nonneg _)]
    have h2 := (tendsto_zero_iff_abs_tendsto_zero _).2 h1
    have h3 := h2.add_const (V r x)
    rw [zero_add] at h3
    refine h3.congr fun n => ?_
    simp only [δ, sub_add_cancel, Function.comp_apply, slope_def_module, sub_zero, smul_eq_mul]
  · have h1 : Continuous fun r => δ n (π r) x := continuous_const.mul ((hπc ((hU (s n)).continuousOn x)).sub (hπc ((hU 0).continuousOn x)))
    exact (h1.sub (hπc (hV.continuousOn x))).abs.measurable.ennreal_ofReal
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hδ n _ (hπ r) x) (hB' _ (hπ r) x))
  · filter_upwards [hne] with n hn r hr x
    have hreg : Regular w a b (U (s n)) := hU (s n)
    have hi1 := hD.intervalIntegrable hL hreg x hr
    have hi0 := hD.intervalIntegrable hL (hU 0) x hr
    have hiV := hD.intervalIntegrable hL (hUV n) x hr
    have hi' := hD'.intervalIntegrable hL hV x hr
    have h1 : δ n r x - V r x = (∫ u in r..b, σ n u x) + ∫ u in r..b, (s n)⁻¹ * (D u (U (s n) u) x - D u (fun x => U 0 u x + s n * V u x) x) := by
      rw [← intervalIntegral.integral_add (((hiV.sub hi0).const_mul _).sub hi') ((hi1.sub hiV).const_mul _)]
      have h2 : (fun u => σ n u x + (s n)⁻¹ * (D u (U (s n) u) x - D u (fun x => U 0 u x + s n * V u x) x)) =
          fun u => (s n)⁻¹ * (D u (U (s n) u) x - D u (U 0 u) x) - D' u (U 0 u) (V u) x := by
        funext u
        simp only [σ]
        ring
      rw [h2, intervalIntegral.integral_sub ((hi1.sub hi0).const_mul _) hi', intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi0]
      simp only [δ]
      rw [eU (s n) r hr x, eU 0 r hr x, eV r hr x]
      field_simp
      ring
    have hπr' := hπr hr
    calc e n r x = ENNReal.ofReal |δ n r x - V r x| := by simp only [e, hπr']
      _ ≤ ENNReal.ofReal |∫ u in r..b, σ n u x| + ENNReal.ofReal |∫ u in r..b, (s n)⁻¹ * (D u (U (s n) u) x - D u (fun x => U 0 u x + s n * V u x) x)| := by
          rw [h1]
          exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le
      _ ≤ _ := by
          refine add_le_add ((ofReal_abs_integral_le hr.2).trans (lintegral_mono_set fun u hu => ⟨hr.1.trans hu.1.le, hu.2⟩)) ?_
          refine (ofReal_abs_integral_le hr.2).trans (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
          have hu' : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
          rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
          refine (mul_le_mul_right (hD.lip u hu' _ _ (hreg.grows hu') ((hUV n).grows hu') x) _).trans ?_
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
          simp only [δ, hπr hu']
          congr 1
          field_simp
          ring

end Phi44Eps.Proofs.PathPosed
