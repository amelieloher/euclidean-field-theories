module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A backward integral equation in a weighted supremum norm

The equation e.src.path of `paper/phi44eps.tex` (line 3185) in the form `U_r = m_r + ∫_r^b D_u(U_u) du` on `[a,b]`, for functions on a set `X` with a weight `w > 0`. The differences of `D_u` at two functions are
bounded by a kernel `L x y`, where `y` runs through a countable set `Y` of points `ρ y` of `X`, with `∑_y L x y w(ρ y) ≤ K w(x)`. Here are Gronwall's lemma, and the existence and uniqueness of the solution of growth `w`
("Picard's iteration", line 3188). The norm has the additional factor `e^{2K(b-r)}`, which makes the map a contraction on the whole interval.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PathPosed

variable {X Y : Type}

/-- `f` grows at most like the weight `w`. -/
@[expose] def Grows (w f : X → ℝ) : Prop := ∃ A : ℝ, ∀ x, |f x| ≤ A * w x

/-- `U` is continuous in `r ∈ [a,b]`, and it grows at most like `w`, uniformly in `r`. -/
structure Regular (w : X → ℝ) (a b : ℝ) (U : ℝ → X → ℝ) : Prop where
  growth : ∃ A : ℝ, ∀ r ∈ Icc a b, ∀ x, |U r x| ≤ A * w x
  continuousOn : ∀ x, ContinuousOn (fun r => U r x) (Icc a b)

/-- The kernel `L` is bounded in the norm with the weight `w`. -/
structure IsMajorant (w : X → ℝ) (ρ : Y → X) (L : X → Y → ℝ≥0∞) (K : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  const : 0 < K
  row : ∀ x, ∑' y, L x y * ENNReal.ofReal (w (ρ y)) ≤ ENNReal.ofReal (K * w x)

/-- The conditions on the right side `D` of the equation. -/
structure IsLipschitz (w : X → ℝ) (ρ : Y → X) (L : X → Y → ℝ≥0∞) (a b : ℝ) (D : ℝ → (X → ℝ) → X → ℝ) : Prop where
  zero : ∀ u ∈ Icc a b, ∀ x, D u 0 x = 0
  lip : ∀ u ∈ Icc a b, ∀ f f', Grows w f → Grows w f' → ∀ x, ENNReal.ofReal |D u f x - D u f' x| ≤ ∑' y, L x y * ENNReal.ofReal |f (ρ y) - f' (ρ y)|
  meas : ∀ U, Regular w a b U → ∀ x, AEStronglyMeasurable (fun u => D u (U u) x) (volume.restrict (Icc a b))

theorem Regular.grows {w : X → ℝ} {a b : ℝ} {U : ℝ → X → ℝ} (hU : Regular w a b U) {r : ℝ} (hr : r ∈ Icc a b) : Grows w (U r) :=
  hU.growth.imp fun _ h => h r hr

theorem Regular.add {w : X → ℝ} {a b : ℝ} {U V : ℝ → X → ℝ} (hU : Regular w a b U) (hV : Regular w a b V) : Regular w a b fun r x => U r x + V r x := by
  obtain ⟨A, hA⟩ := hU.growth
  obtain ⟨B, hB⟩ := hV.growth
  refine ⟨⟨A + B, fun r hr x => ?_⟩, fun x => (hU.continuousOn x).add (hV.continuousOn x)⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hA r hr x) (hB r hr x))

theorem Regular.const_mul {w : X → ℝ} {a b : ℝ} {U : ℝ → X → ℝ} (hU : Regular w a b U) (c : ℝ) : Regular w a b fun r x => c * U r x := by
  obtain ⟨A, hA⟩ := hU.growth
  refine ⟨⟨|c| * A, fun r hr x => ?_⟩, fun x => continuousOn_const.mul (hU.continuousOn x)⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA r hr x) (abs_nonneg _)

theorem Regular.const {w : X → ℝ} {f : X → ℝ} (hf : Grows w f) (a b : ℝ) : Regular w a b fun _ => f :=
  ⟨hf.imp fun _ h _ _ => h, fun _ => continuousOn_const⟩

section Majorant

variable {w : X → ℝ} {ρ : Y → X} {L : X → Y → ℝ≥0∞} {K : ℝ}

theorem IsMajorant.tsum_le (hL : IsMajorant w ρ L K) {A : ℝ} (hA : 0 ≤ A) {e : X → ℝ≥0∞} (he : ∀ x, e x ≤ ENNReal.ofReal (A * w x)) (x : X) :
    ∑' y, L x y * e (ρ y) ≤ ENNReal.ofReal (A * K * w x) := by
  calc ∑' y, L x y * e (ρ y) ≤ ∑' y, ENNReal.ofReal A * (L x y * ENNReal.ofReal (w (ρ y))) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [mul_left_comm, ← ENNReal.ofReal_mul hA]
        gcongr
        exact he _
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (K * w x) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact hL.row x
    _ = _ := by rw [← ENNReal.ofReal_mul hA, mul_assoc]

/-- The exponential factor of the norm. -/
private theorem lintegral_exp_le {κ : ℝ} (hκ : 0 < κ) {c : ℝ} (hc : 0 ≤ c) {r b : ℝ} (hr : r ≤ b) :
    ∫⁻ u in Ioc r b, ENNReal.ofReal (c * Real.exp (κ * (b - u))) ≤ ENNReal.ofReal (c / κ * (Real.exp (κ * (b - r)) - 1)) := by
  have hcont : Continuous fun u => c * Real.exp (κ * (b - u)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc) (.of_forall fun u => by positivity), ← intervalIntegral.integral_of_le hr]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hd (u : ℝ) : HasDerivAt (fun u => -(c / κ) * Real.exp (κ * (b - u))) (c * Real.exp (κ * (b - u))) u := by
    have h := (((hasDerivAt_id u).const_sub b).const_mul κ).exp.const_mul (-(c / κ))
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcont.intervalIntegrable _ _)]
  simp
  ring

/-- **Gronwall's lemma** in the weighted norm, for functions with values in `[0,∞]`. No measurability is needed, since only upper bounds of the integral are used. -/
theorem IsMajorant.gronwall (hL : IsMajorant w ρ L K) {a b c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) {e : ℝ → X → ℝ≥0∞}
    (hb : ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal (C * w x))
    (he : ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal (c * w x) + ∫⁻ u in Ioc r b, ∑' y, L x y * e u (ρ y)) :
    ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal (2 * c * Real.exp (2 * K * (b - r)) * w x) := by
  have hK := hL.const
  have hE {r : ℝ} (hr : r ∈ Icc a b) : 1 ≤ Real.exp (2 * K * (b - r)) := Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 hr.2))
  have key (n : ℕ) : ∀ r ∈ Icc a b, ∀ x, e r x ≤ ENNReal.ofReal ((2 * c + C * (1 / 2) ^ n) * Real.exp (2 * K * (b - r)) * w x) := by
    induction n with
    | zero =>
      intro r hr x
      refine (hb r hr x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hL.pos x).le))
      rw [pow_zero, mul_one]
      nlinarith [hE hr]
    | succ n ih =>
      intro r hr x
      set A := 2 * c + C * (1 / 2) ^ n with hA
      have hA0 : 0 ≤ A := by positivity
      have hw := (hL.pos x).le
      have h1 : ∫⁻ u in Ioc r b, ∑' y, L x y * e u (ρ y) ≤ ENNReal.ofReal (A * K * w x / (2 * K) * (Real.exp (2 * K * (b - r)) - 1)) := by
        refine le_trans (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_) (lintegral_exp_le (by positivity) (by positivity) hr.2)
        refine (hL.tsum_le (by positivity) (ih u ⟨hr.1.trans hu.1.le, hu.2⟩) x).trans_eq ?_
        congr 1
        ring
      refine (he r hr x).trans ((add_le_add le_rfl h1).trans ?_)
      have h2 : A * K * w x / (2 * K) = A / 2 * w x := by field_simp
      rw [h2, ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (by linarith [hE hr]))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : c + A / 2 * (Real.exp (2 * K * (b - r)) - 1) ≤ (2 * c + C * (1 / 2) ^ (n + 1)) * Real.exp (2 * K * (b - r)) := by
        have h4 : A / 2 = c + C * (1 / 2) ^ (n + 1) := by rw [hA, pow_succ]; ring
        have h5 : 0 ≤ C * (1 / 2) ^ (n + 1) := by positivity
        rw [h4]
        nlinarith [hE hr]
      calc _ = (c + A / 2 * (Real.exp (2 * K * (b - r)) - 1)) * w x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 hw
  intro r hr x
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * c + C * (1 / 2) ^ n) * Real.exp (2 * K * (b - r)) * w x)) atTop
      (𝓝 (ENNReal.ofReal ((2 * c + C * 0) * Real.exp (2 * K * (b - r)) * w x))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C).const_add _).mul_const _ |>.mul_const _
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n r hr x

end Majorant

/-! ### The integral equation -/

section Equation

variable {w : X → ℝ} {ρ : Y → X} {L : X → Y → ℝ≥0∞} {K a b : ℝ} {D : ℝ → (X → ℝ) → X → ℝ}

theorem IsLipschitz.abs_sub_le (hL : IsMajorant w ρ L K) (hD : IsLipschitz w ρ L a b D) {u : ℝ} (hu : u ∈ Icc a b) {f f' : X → ℝ} (hf : Grows w f) (hf' : Grows w f')
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ x, |f x - f' x| ≤ A * w x) (x : X) : |D u f x - D u f' x| ≤ A * K * w x :=
  (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA hL.const.le) (hL.pos x).le)).1
    ((hD.lip u hu f f' hf hf' x).trans (hL.tsum_le hA (e := fun x => ENNReal.ofReal |f x - f' x|) (fun x => ENNReal.ofReal_le_ofReal (h x)) x))

theorem grows_zero : Grows w 0 := ⟨0, fun x => by simp⟩

theorem IsLipschitz.abs_le (hL : IsMajorant w ρ L K) (hD : IsLipschitz w ρ L a b D) {u : ℝ} (hu : u ∈ Icc a b) {f : X → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x, |f x| ≤ A * w x) (x : X) : |D u f x| ≤ A * K * w x := by
  simpa only [hD.zero u hu x, sub_zero] using hD.abs_sub_le hL hu ⟨A, h⟩ grows_zero hA (fun x => by simpa using h x) x

theorem IsLipschitz.integrableOn (hL : IsMajorant w ρ L K) (hD : IsLipschitz w ρ L a b D) {U : ℝ → X → ℝ} (hU : Regular w a b U) (x : X) :
    IntegrableOn (fun u => D u (U u) x) (Icc a b) := by
  obtain ⟨A, hA⟩ := hU.growth
  refine Integrable.mono' (g := fun _ => |A| * K * w x) (integrable_const _) (hD.meas U hU x) ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => ?_))
  exact hD.abs_le hL hu (abs_nonneg A) (fun x => (hA u hu x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hL.pos x).le)) x

theorem IsLipschitz.intervalIntegrable (hL : IsMajorant w ρ L K) (hD : IsLipschitz w ρ L a b D) {U : ℝ → X → ℝ} (hU : Regular w a b U) (x : X) {r : ℝ}
    (hr : r ∈ Icc a b) : IntervalIntegrable (fun u => D u (U u) x) volume r b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).2 ((hD.integrableOn hL hU x).mono_set (Icc_subset_Icc_left hr.1))

/-- The difference of two solutions. -/
theorem ofReal_abs_integral_le {F : ℝ → ℝ} {r : ℝ} (hr : r ≤ b) : ENNReal.ofReal |∫ u in r..b, F u| ≤ ∫⁻ u in Ioc r b, ENNReal.ofReal |F u| := by
  have h := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc r b)) F
  rw [intervalIntegral.integral_of_le hr]
  simpa only [← ofReal_norm, Real.norm_eq_abs] using h

/-- **Dependence on the data**: if the inhomogeneous terms differ by at most `c w`, the solutions differ by at most `2c e^{2K(b-r)} w`. -/
theorem abs_sub_le_of_solutions (hL : IsMajorant w ρ L K) (hD : IsLipschitz w ρ L a b D) {m m' U U' : ℝ → X → ℝ} (hU : Regular w a b U) (hU' : Regular w a b U')
    (eU : ∀ r ∈ Icc a b, ∀ x, U r x = m r x + ∫ u in r..b, D u (U u) x) (eU' : ∀ r ∈ Icc a b, ∀ x, U' r x = m' r x + ∫ u in r..b, D u (U' u) x)
    {c : ℝ} (hc : 0 ≤ c) (hm : ∀ r ∈ Icc a b, ∀ x, |m r x - m' r x| ≤ c * w x) :
    ∀ r ∈ Icc a b, ∀ x, |U r x - U' r x| ≤ 2 * c * Real.exp (2 * K * (b - r)) * w x := by
  obtain ⟨A, hA⟩ := hU.growth
  obtain ⟨A', hA'⟩ := hU'.growth
  have key := hL.gronwall (a := a) (b := b) (e := fun r x => ENNReal.ofReal |U r x - U' r x|) hc (C := |A| + |A'|) (by positivity)
    (fun r hr x => ENNReal.ofReal_le_ofReal ?_) (fun r hr x => ?_)
  · intro r hr x
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hL.pos x).le)).1 (key r hr x)
  · rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add ((hA r hr x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hL.pos x).le))
      ((hA' r hr x).trans (mul_le_mul_of_nonneg_right (le_abs_self A') (hL.pos x).le)))
  · have h1 : U r x - U' r x = (m r x - m' r x) + ∫ u in r..b, (D u (U u) x - D u (U' u) x) := by
      rw [intervalIntegral.integral_sub (hD.intervalIntegrable hL hU x hr) (hD.intervalIntegrable hL hU' x hr), eU r hr x, eU' r hr x]
      ring
    rw [h1]
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (hm r hr x)) ?_))
    refine (ofReal_abs_integral_le hr.2).trans (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
    have hu' : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
    exact hD.lip u hu' _ _ (hU.grows hu') (hU'.grows hu') x

/-- There is at most one solution of growth `w`. -/
theorem eq_of_solutions (hL : IsMajorant w ρ L K) (hD : IsLipschitz w ρ L a b D) {m U U' : ℝ → X → ℝ} (hU : Regular w a b U) (hU' : Regular w a b U')
    (eU : ∀ r ∈ Icc a b, ∀ x, U r x = m r x + ∫ u in r..b, D u (U u) x) (eU' : ∀ r ∈ Icc a b, ∀ x, U' r x = m r x + ∫ u in r..b, D u (U' u) x) :
    ∀ r ∈ Icc a b, U r = U' r := by
  intro r hr
  funext x
  have h := abs_sub_le_of_solutions hL hD hU hU' eU eU' le_rfl (fun r _ x => by simp) r hr x
  rw [mul_zero, zero_mul, zero_mul] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- **Existence.** The equation has a solution of growth `w`. -/
theorem exists_solution (hL : IsMajorant w ρ L K) (hD : IsLipschitz w ρ L a b D) (hab : a ≤ b) {m : ℝ → X → ℝ} (hm : Regular w a b m) :
    ∃ U, Regular w a b U ∧ ∀ r ∈ Icc a b, ∀ x, U r x = m r x + ∫ u in r..b, D u (U u) x := by
  classical
  have hK := hL.const
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  let E : ℝ → ℝ := fun r => Real.exp (2 * K * (b - r))
  have hE0 (r : ℝ) : 0 < E r := Real.exp_pos _
  have hE1 {r : ℝ} (hr : r ∈ Icc a b) : 1 ≤ E r := Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 hr.2))
  have hEa {r : ℝ} (hr : r ∈ Icc a b) : E r ≤ E a := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity))
  have hEc : Continuous E := by fun_prop
  let B := BoundedContinuousFunction (Icc a b × X) ℝ
  -- the path that belongs to a bounded function
  let S : B → ℝ → X → ℝ := fun f r x => f (projIcc a b hab r, x) * (E r * w x)
  have hSf (f g : B) (r : ℝ) (x : X) : |S f r x - S g r x| ≤ dist f g * E r * w x := by
    have h1 : S f r x - S g r x = (f (projIcc a b hab r, x) - g (projIcc a b hab r, x)) * (E r * w x) := by ring
    rw [h1, abs_mul, abs_of_pos (mul_pos (hE0 r) (hL.pos x)), mul_assoc]
    exact mul_le_mul_of_nonneg_right (f.dist_coe_le_dist (g := g) _) (mul_pos (hE0 r) (hL.pos x)).le
  have hSr (f : B) : Regular w a b (S f) := by
    refine ⟨⟨‖f‖ * E a, fun r hr x => ?_⟩, fun x => ?_⟩
    · rw [abs_mul, abs_of_pos (mul_pos (hE0 r) (hL.pos x)), mul_assoc]
      exact mul_le_mul (f.norm_coe_le_norm _) (mul_le_mul_of_nonneg_right (hEa hr) (hL.pos x).le) (mul_pos (hE0 r) (hL.pos x)).le (norm_nonneg _)
    · exact ((f.continuous.comp (continuous_projIcc.prodMk continuous_const)).mul (hEc.mul continuous_const)).continuousOn
  -- the right side of the equation
  let T : (ℝ → X → ℝ) → ℝ → X → ℝ := fun U r x => m r x + ∫ u in r..b, D u (U u) x
  have hTr {U : ℝ → X → ℝ} (hU : Regular w a b U) : Regular w a b (T U) := by
    obtain ⟨A, hA⟩ := hU.growth
    refine hm.add ⟨⟨|A| * K * (b - a), fun r hr x => ?_⟩, fun x => ?_⟩
    · have hA' : ∀ u ∈ Icc a b, |D u (U u) x| ≤ |A| * K * w x := fun u hu =>
        hD.abs_le hL hu (abs_nonneg A) (fun x => (hA u hu x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hL.pos x).le)) x
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := b) (f := fun u => D u (U u) x) (C := |A| * K * w x) fun u hu => by
        rw [uIoc_of_le hr.2] at hu
        exact hA' u ⟨hr.1.trans hu.1.le, hu.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr.2)] at h
      have h0 : 0 ≤ |A| * K * w x := mul_nonneg (by positivity) (hL.pos x).le
      calc _ ≤ |A| * K * w x * (b - r) := h
        _ ≤ |A| * K * w x * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hr.1]) h0
        _ = _ := by ring
    · have hi : IntegrableOn (fun u => D u (U u) x) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact hD.integrableOn hL hU x
      have h := intervalIntegral.continuousOn_primitive_interval_left hi
      rwa [uIcc_of_le hab] at h
  have hbound {U : ℝ → X → ℝ} (hU : Regular w a b U) : ∃ A, ∀ p : Icc a b × X, ‖U p.1 p.2 / (E p.1 * w p.2)‖ ≤ A := by
    obtain ⟨A, hA⟩ := hU.growth
    refine ⟨|A|, fun p => ?_⟩
    have hp := mul_pos (hE0 p.1) (hL.pos p.2)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    calc _ ≤ A * w p.2 := hA _ p.1.2 _
      _ ≤ |A| * (E p.1 * w p.2) := mul_le_mul (le_abs_self A) (le_mul_of_one_le_left (hL.pos _).le (hE1 p.1.2)) (hL.pos _).le (abs_nonneg A)
  have hcont {U : ℝ → X → ℝ} (hU : Regular w a b U) : Continuous fun p : Icc a b × X => U p.1 p.2 / (E p.1 * w p.2) := by
    refine continuous_prod_of_discrete_right.2 fun x => ?_
    exact (continuousOn_iff_continuous_domRestrict.1 (hU.continuousOn x)).div ((hEc.comp continuous_subtype_val).mul (continuous_const (y := w x)))
      fun r => (mul_pos (hE0 r) (hL.pos x)).ne'
  let Q (U : ℝ → X → ℝ) (hU : Regular w a b U) : B :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p => U p.1 p.2 / (E p.1 * w p.2)) (hcont hU) (hbound hU).choose (hbound hU).choose_spec
  let F : B → B := fun f => Q (T (S f)) (hTr (hSr f))
  have hF : ContractingWith (1 / 2) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun p => ?_
    obtain ⟨⟨r, hr⟩, x⟩ := p
    have hp := mul_pos (hE0 r) (hL.pos x)
    have e1 : F f (⟨r, hr⟩, x) - F g (⟨r, hr⟩, x) = (∫ u in r..b, (D u (S f u) x - D u (S g u) x)) / (E r * w x) := by
      rw [intervalIntegral.integral_sub (hD.intervalIntegrable hL (hSr f) x hr) (hD.intervalIntegrable hL (hSr g) x hr)]
      change T (S f) r x / (E r * w x) - T (S g) r x / (E r * w x) = _
      simp only [T]
      ring
    rw [Real.dist_eq, e1, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have hd : 0 ≤ dist f g := dist_nonneg
    have h2 : ENNReal.ofReal |∫ u in r..b, (D u (S f u) x - D u (S g u) x)| ≤ ENNReal.ofReal (dist f g * K * w x / (2 * K) * (E r - 1)) := by
      refine (ofReal_abs_integral_le hr.2).trans (le_trans (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
        (lintegral_exp_le (by positivity) (mul_nonneg (by positivity) (hL.pos x).le) hr.2))
      have hu' : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
      refine ENNReal.ofReal_le_ofReal ((hD.abs_sub_le hL hu' ((hSr f).grows hu') ((hSr g).grows hu') (mul_nonneg hd (hE0 u).le) (hSf f g u) x).trans_eq ?_)
      simp only [E]
      ring
    have hE' := hE1 hr
    have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (hL.pos x).le) (by positivity)) (by linarith))).1 h2
    refine h3.trans ?_
    have h4 : dist f g * K * w x / (2 * K) = dist f g * w x / 2 := by field_simp
    rw [h4]
    have h5 : 0 ≤ dist f g * w x := mul_nonneg hd (hL.pos x).le
    push_cast
    nlinarith
  let _ : Nonempty B := ⟨0⟩
  have hfix := hF.fixedPoint_isFixedPt
  set f := hF.fixedPoint with hf
  refine ⟨S f, hSr f, fun r hr x => ?_⟩
  have hp := mul_pos (hE0 r) (hL.pos x)
  have h1 : F f (⟨r, hr⟩, x) = f (⟨r, hr⟩, x) := by rw [hfix]
  have h2 : F f (⟨r, hr⟩, x) = T (S f) r x / (E r * w x) := rfl
  have h3 : S f r x = f (⟨r, hr⟩, x) * (E r * w x) := by simp only [S, projIcc_of_mem hab hr]
  rw [h3, ← h1, h2, div_mul_cancel₀ _ hp.ne']

end Equation

end Phi44Eps.Proofs.PathPosed
