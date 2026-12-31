module

public import Phi44Eps.Proofs.S9.PathPosed.Volterra
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The solution of the integral equation is a random variable

The paper's Lemma 9.11 takes for granted that the path `h_r` is a random variable (`paper/phi44eps.tex`, lines 3185 and 3240). Let `U_r = m_r + ∫_r^b D_u(U_u) du` with random data `m`. The data are the limit of data `m_n` that are
functions of finitely many values of `m`: Bernstein polynomials in the time, at finitely many points. The solution with the data `m_n` depends continuously on these values, by `abs_sub_le_of_solutions`, and it converges to `U`, by
Gronwall's lemma for upper limits (as in `S9/PathPosed/Tangent.lean`, where that lemma is private).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology unitInterval

namespace Phi44Eps.Proofs.BackPath

open PathPosed

section Limit

variable {X Y : Type} [Countable Y] {w : X → ℝ} {ρ : Y → X} {L : X → Y → ℝ≥0∞} {K a b : ℝ}

omit [Countable Y] in
private theorem limsup_tsum_le {f : ℕ → Y → ℝ≥0∞} {F : Y → ℝ≥0∞} (hf : ∀ n y, f n y ≤ F y) (hF : ∑' y, F y ≠ ⊤) : limsup (fun n => ∑' y, f n y) atTop ≤ ∑' y, limsup (fun n => f n y) atTop := by
  let _ : MeasurableSpace Y := ⊤
  have := limsup_lintegral_le (μ := Measure.count) F (fun n => measurable_from_top (f := f n)) (fun n => .of_forall (hf n)) (by rwa [lintegral_count])
  simpa only [lintegral_count] using this

/-- Gronwall's lemma for upper limits. -/
private theorem tendsto_zero_of_gronwall (hL : IsMajorant w ρ L K) {C : ℝ} (hC : 0 ≤ C) {e η : ℕ → ℝ → X → ℝ≥0∞}
    (hm : ∀ n x, Measurable fun r => e n r x) (hb : ∀ n r x, e n r x ≤ ENNReal.ofReal (C * w x)) (hη : ∀ r ∈ Icc a b, ∀ x, Tendsto (fun n => η n r x) atTop (𝓝 0))
    (he : ∀ n, ∀ r ∈ Icc a b, ∀ x, e n r x ≤ η n r x + ∫⁻ u in Ioc r b, ∑' y, L x y * e n u (ρ y)) :
    ∀ r ∈ Icc a b, ∀ x, Tendsto (fun n => e n r x) atTop (𝓝 0) := by
  have hbs (n : ℕ) (u : ℝ) (x : X) : ∑' y, L x y * e n u (ρ y) ≤ ENNReal.ofReal (C * K * w x) := hL.tsum_le hC (hb n u) x
  have key := hL.gronwall (a := a) (b := b) (e := fun r x => limsup (fun n => e n r x) atTop) le_rfl hC
    (fun r _ x => limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => hb n r x)) (fun r hr x => ?_)
  · intro r hr x
    have h := key r hr x
    simp only [mul_zero, zero_mul, ENNReal.ofReal_zero] at h
    exact tendsto_of_le_liminf_of_limsup_le (zero_le) h
  · rw [zero_mul, ENNReal.ofReal_zero, zero_add]
    calc limsup (fun n => e n r x) atTop ≤ limsup (fun n => η n r x + ∫⁻ u in Ioc r b, ∑' y, L x y * e n u (ρ y)) atTop :=
          limsup_le_limsup (.of_forall fun n => he n r hr x)
      _ = limsup (fun n => ∫⁻ u in Ioc r b, ∑' y, L x y * e n u (ρ y)) atTop := ENNReal.limsup_add_of_left_tendsto_zero (hη r hr x) _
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

/-- **Continuity in the data**: the solutions converge if the data converge at the points `ρ y` and `x`, with a common bound. -/
private theorem tendsto_solution (hL : IsMajorant w ρ L K) (hab : a ≤ b) {D : ℝ → (X → ℝ) → X → ℝ} (hD : IsLipschitz w ρ L a b D) {m U : ℝ → X → ℝ} {mn Un : ℕ → ℝ → X → ℝ}
    (hU : Regular w a b U) (eU : ∀ r ∈ Icc a b, ∀ x, U r x = m r x + ∫ u in r..b, D u (U u) x) (hUn : ∀ n, Regular w a b (Un n)) (eUn : ∀ n, ∀ r ∈ Icc a b, ∀ x, Un n r x = mn n r x + ∫ u in r..b, D u (Un n u) x)
    {A : ℝ} (hA : 0 ≤ A) (hmA : ∀ n, ∀ r ∈ Icc a b, ∀ x, |mn n r x - m r x| ≤ A * w x) (x₀ : X) (hlim : ∀ r ∈ Icc a b, ∀ y : Option Y, Tendsto (fun n => mn n r (y.elim x₀ ρ)) atTop (𝓝 (m r (y.elim x₀ ρ)))) :
    ∀ r ∈ Icc a b, Tendsto (fun n => Un n r x₀) atTop (𝓝 (U r x₀)) := by
  have hK := hL.const
  let π : ℝ → ℝ := fun r => projIcc a b hab r
  have hπ (r : ℝ) : π r ∈ Icc a b := (projIcc a b hab r).2
  have hπr {r : ℝ} (hr : r ∈ Icc a b) : π r = r := by simp only [π, projIcc_of_mem hab hr]
  have hπc {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) : Continuous fun r => F (π r) := hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hπ
  let pt : Option Y → X := fun y => y.elim x₀ ρ
  have hL' : IsMajorant (fun y => w (pt y)) (some : Y → Option Y) (fun y => L (pt y)) K := ⟨fun y => hL.pos _, hK, fun y => hL.row (pt y)⟩
  have hdiff (n : ℕ) : ∀ r ∈ Icc a b, ∀ x, |Un n r x - U r x| ≤ 2 * A * Real.exp (2 * K * (b - a)) * w x := by
    intro r hr x
    refine (abs_sub_le_of_solutions hL hD (hUn n) hU (eUn n) eU hA (hmA n) r hr x).trans ?_
    have h1 : Real.exp (2 * K * (b - r)) ≤ Real.exp (2 * K * (b - a)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity))
    have := (hL.pos x).le
    gcongr
  have key := tendsto_zero_of_gronwall (a := a) (b := b) hL' (C := 2 * A * Real.exp (2 * K * (b - a))) (by positivity) (e := fun n r y => ENNReal.ofReal |Un n (π r) (pt y) - U (π r) (pt y)|)
    (η := fun n r y => ENNReal.ofReal |mn n r (pt y) - m r (pt y)|) (fun n y => ?_) (fun n r y => ENNReal.ofReal_le_ofReal (hdiff n _ (hπ r) _)) (fun r hr y => ?_) (fun n r hr y => ?_)
  · intro r hr
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (key r hr none)
    have h2 : Tendsto (fun n => |Un n r x₀ - U r x₀|) atTop (𝓝 0) := by
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply, hπr hr, ENNReal.toReal_ofReal (abs_nonneg _), pt, Option.elim_none]
    have h3 := ((tendsto_zero_iff_abs_tendsto_zero _).2 h2).add_const (U r x₀)
    simpa only [zero_add, sub_add_cancel] using h3
  · exact ((hπc ((hUn n).continuousOn _)).sub (hπc (hU.continuousOn _))).abs.measurable.ennreal_ofReal
  · have h1 := ((hlim r hr y).sub_const (m r (pt y))).abs
    rw [show m r (y.elim x₀ ρ) - m r (pt y) = 0 from sub_self _, abs_zero] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  · have hi1 := hD.intervalIntegrable hL (hUn n) (pt y) hr
    have hi2 := hD.intervalIntegrable hL hU (pt y) hr
    have h1 : Un n r (pt y) - U r (pt y) = (mn n r (pt y) - m r (pt y)) + ∫ u in r..b, (D u (Un n u) (pt y) - D u (U u) (pt y)) := by
      rw [intervalIntegral.integral_sub hi1 hi2, eUn n r hr, eU r hr]
      ring
    rw [hπr hr, h1]
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
    refine (ofReal_abs_integral_le hr.2).trans (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
    have hu' : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
    rw [hπr hu']
    exact hD.lip u hu' _ _ ((hUn n).grows hu') (hU.grows hu') (pt y)

end Limit

/-! ### Data that depend on finitely many values -/

section Finite

variable {X : Type} {w : X → ℝ} {a b : ℝ}

/-- The parameter in `[0,1]` of a time. -/
private noncomputable def unitTime (a b v : ℝ) : I := projIcc 0 1 zero_le_one ((v - a) / (b - a))

private noncomputable def timeOf (a b : ℝ) (s : I) : ℝ := a + (b - a) * s

private theorem timeOf_mem (hab : a ≤ b) (s : I) : timeOf a b s ∈ Icc a b := by
  have h1 := s.2.1
  have h2 := s.2.2
  have h3 := sub_nonneg.2 hab
  constructor <;> unfold timeOf <;> nlinarith

private theorem timeOf_unitTime {v : ℝ} (hv : v ∈ Icc a b) : timeOf a b (unitTime a b v) = v := by
  rcases eq_or_lt_of_le (hv.1.trans hv.2) with h | h
  · have : v = a := le_antisymm (hv.2.trans h.ge) hv.1
    simp [timeOf, h, this]
  · have h1 : 0 < b - a := sub_pos.2 h
    have h2 : (v - a) / (b - a) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hv.1) h1.le, (div_le_one h1).2 (by linarith [hv.2])⟩
    rw [timeOf, unitTime, projIcc_of_mem zero_le_one h2]
    field_simp
    ring

open Classical in
/-- The data with the values `c`. -/
private noncomputable def interp (a b : ℝ) (n : ℕ) (F : Finset X) (c : Fin (n + 1) × F → ℝ) (v : ℝ) (x : X) : ℝ :=
  if h : x ∈ F then ∑ k : Fin (n + 1), bernstein n k (unitTime a b v) * c (k, ⟨x, h⟩) else 0

private theorem abs_interp_sub_le {n : ℕ} {F : Finset X} {c c' : Fin (n + 1) × F → ℝ} {v : ℝ} {x : X} {A : ℝ} (hA : 0 ≤ A) (h : ∀ k, ∀ hx : x ∈ F, |c (k, ⟨x, hx⟩) - c' (k, ⟨x, hx⟩)| ≤ A) :
    |interp a b n F c v x - interp a b n F c' v x| ≤ A := by
  unfold interp
  split_ifs with hx
  · rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k : Fin (n + 1), bernstein n k (unitTime a b v) * A := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg bernstein_nonneg]
          exact mul_le_mul_of_nonneg_left (h k hx) bernstein_nonneg
      _ = A := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
  · simpa using hA

private theorem interp_zero (n : ℕ) (F : Finset X) (v : ℝ) (x : X) : interp a b n F 0 v x = 0 := by
  unfold interp
  split_ifs <;> simp

private theorem abs_interp_le {n : ℕ} {F : Finset X} {c : Fin (n + 1) × F → ℝ} {v : ℝ} {x : X} {A : ℝ} (hA : 0 ≤ A) (h : ∀ k, ∀ hx : x ∈ F, |c (k, ⟨x, hx⟩)| ≤ A) : |interp a b n F c v x| ≤ A := by
  have h1 := abs_interp_sub_le (a := a) (b := b) (c := c) (c' := 0) (v := v) (x := x) hA fun k hx => by simpa using h k hx
  rwa [interp_zero, sub_zero] at h1

private theorem continuous_interp (n : ℕ) (F : Finset X) (c : Fin (n + 1) × F → ℝ) (x : X) : Continuous fun v => interp a b n F c v x := by
  have h1 : Continuous (unitTime a b) := continuous_projIcc.comp (by fun_prop)
  unfold interp
  split_ifs
  · exact continuous_finsetSum _ fun k _ => ((bernstein n k).continuous.comp h1).mul continuous_const
  · exact continuous_const

private theorem exists_weight (hw : ∀ x, 0 < w x) (F : Finset X) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ F, 1 ≤ A * w x := by
  refine ⟨∑ x ∈ F, (w x)⁻¹, Finset.sum_nonneg fun x _ => inv_nonneg.2 (hw x).le, fun x hx => ?_⟩
  have h1 := Finset.single_le_sum (f := fun x => (w x)⁻¹) (fun x _ => inv_nonneg.2 (hw x).le) hx
  calc 1 = (w x)⁻¹ * w x := (inv_mul_cancel₀ (hw x).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hw x).le

private theorem interp_sub_le_weight {F : Finset X} {A : ℝ} (hA0 : 0 ≤ A) (hw : ∀ x, 0 < w x) (hA : ∀ x ∈ F, 1 ≤ A * w x) {n : ℕ} (c c' : Fin (n + 1) × F → ℝ) (v : ℝ) (x : X) :
    |interp a b n F c v x - interp a b n F c' v x| ≤ dist c c' * A * w x := by
  refine abs_interp_sub_le (mul_nonneg (mul_nonneg dist_nonneg hA0) (hw x).le) fun k hx => ?_
  rw [mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right dist_nonneg (hA x hx))
  rw [← Real.dist_eq]
  exact dist_le_pi_dist c c' (k, ⟨x, hx⟩)

private theorem regular_interp (hw : ∀ x, 0 < w x) (n : ℕ) (F : Finset X) (c : Fin (n + 1) × F → ℝ) : Regular w a b (interp a b n F c) := by
  obtain ⟨A, hA0, hA⟩ := exists_weight hw F
  refine ⟨⟨dist c 0 * A, fun v _ x => ?_⟩, fun x => (continuous_interp n F c x).continuousOn⟩
  have h := interp_sub_le_weight (a := a) (b := b) hA0 hw hA c 0 v x
  rwa [interp_zero, sub_zero] at h

/-- The approximations converge. -/
private theorem tendsto_interp (hab : a ≤ b) {f : ℝ → X → ℝ} {F : ℕ → Finset X} {x : X} (hx : ∀ᶠ n in atTop, x ∈ F n) (hf : ContinuousOn (fun v => f v x) (Icc a b)) {v : ℝ} (hv : v ∈ Icc a b) :
    Tendsto (fun n => interp a b n (F n) (fun i => f (timeOf a b (bernstein.z i.1)) i.2) v x) atTop (𝓝 (f v x)) := by
  let φ : C(I, ℝ) := ⟨fun s => f (timeOf a b s) x, hf.comp_continuous (by unfold timeOf; fun_prop) (timeOf_mem hab)⟩
  have h1 := ((continuous_eval_const (F := C(I, ℝ)) (unitTime a b v)).tendsto φ).comp (bernsteinApproximation_uniform φ)
  have h2 : φ (unitTime a b v) = f v x := by
    change f (timeOf a b (unitTime a b v)) x = f v x
    rw [timeOf_unitTime hv]
  rw [h2] at h1
  refine h1.congr' (hx.mono fun n hn => ?_)
  simp only [Function.comp_apply, bernsteinApproximation.apply, interp, hn, dite_eq_left, smul_eq_mul]
  rfl

end Finite

/-- **The solution is a random variable.** -/
theorem aemeasurable_solution {X Y Ω : Type} [Countable Y] [MeasurableSpace Ω] {P : Measure Ω} {w : X → ℝ} {ρ : Y → X} {L : X → Y → ℝ≥0∞} {K a b : ℝ} (hL : IsMajorant w ρ L K) {D : ℝ → (X → ℝ) → X → ℝ} (hD : IsLipschitz w ρ L a b D)
    (hab : a ≤ b) {m U : Ω → ℝ → X → ℝ} (hm : ∀ v ∈ Icc a b, ∀ x, AEMeasurable (fun ω => m ω v x) P) (hmr : ∀ᵐ ω ∂P, Regular w a b (m ω))
    (hU : ∀ᵐ ω ∂P, Regular w a b (U ω) ∧ ∀ r ∈ Icc a b, ∀ x, U ω r x = m ω r x + ∫ u in r..b, D u (U ω u) x) {r : ℝ} (hr : r ∈ Icc a b) (x₀ : X) : AEMeasurable (fun ω => U ω r x₀) P := by
  classical
  obtain ⟨s, hs⟩ := exists_surjective_nat (Option Y)
  let pt : Option Y → X := fun y => y.elim x₀ ρ
  let F : ℕ → Finset X := fun n => (Finset.range n).image fun j => pt (s j)
  have hF (y : Option Y) : ∀ᶠ n in atTop, pt y ∈ F n := by
    obtain ⟨j, rfl⟩ := hs y
    filter_upwards [eventually_gt_atTop j] with n hn
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)
  -- the solutions for data with finitely many values
  have hsol (n : ℕ) (c : Fin (n + 1) × F n → ℝ) := exists_solution hL hD hab (regular_interp (a := a) (b := b) hL.pos n (F n) c)
  choose Ψ hΨ eΨ using hsol
  have hcont (n : ℕ) : Continuous fun c => Ψ n c r x₀ := by
    obtain ⟨A, hA0, hA⟩ := exists_weight hL.pos (F n)
    have h0 : 0 ≤ 2 * A * Real.exp (2 * K * (b - r)) * w x₀ := mul_nonneg (by positivity) (hL.pos x₀).le
    refine (LipschitzWith.of_dist_le_mul (K := ⟨_, h0⟩) fun c c' => ?_).continuous
    have h := abs_sub_le_of_solutions hL hD (hΨ n c) (hΨ n c') (eΨ n c) (eΨ n c') (c := dist c c' * A) (by positivity) (fun v _ x => interp_sub_le_weight hA0 hL.pos hA c c' v x) r hr x₀
    rw [Real.dist_eq]
    refine h.trans_eq ?_
    change _ = 2 * A * Real.exp (2 * K * (b - r)) * w x₀ * dist c c'
    ring
  let c : (n : ℕ) → Ω → Fin (n + 1) × F n → ℝ := fun n ω i => m ω (timeOf a b (bernstein.z i.1)) i.2
  have hc (n : ℕ) : AEMeasurable (c n) P := aemeasurable_pi_iff.2 fun i => hm _ (timeOf_mem hab _) _
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ω => Ψ n (c n ω) r x₀) (fun n => (hcont n).measurable.comp_aemeasurable (hc n)) ?_
  filter_upwards [hmr, hU] with ω hω hω'
  obtain ⟨A, hA⟩ := hω.growth
  have hA' : ∀ v ∈ Icc a b, ∀ x, |m ω v x| ≤ |A| * w x := fun v hv x => (hA v hv x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hL.pos x).le)
  refine tendsto_solution hL hab hD hω'.1 hω'.2 (fun n => hΨ n (c n ω)) (fun n => eΨ n (c n ω)) (A := 2 * |A|) (by positivity) (fun n v hv x => ?_) x₀ (fun v hv y => tendsto_interp hab (hF y) (hω.continuousOn _) hv) r hr
  have h1 : |interp a b n (F n) (c n ω) v x| ≤ |A| * w x := abs_interp_le (mul_nonneg (abs_nonneg A) (hL.pos x).le) fun k _ => hA' _ (timeOf_mem hab _) x
  calc _ ≤ |interp a b n (F n) (c n ω) v x| + |m ω v x| := abs_sub _ _
    _ ≤ |A| * w x + |A| * w x := add_le_add h1 (hA' v hv x)
    _ = _ := by ring

end Phi44Eps.Proofs.BackPath
