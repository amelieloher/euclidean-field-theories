module

public import SigmaModel.Proofs.Grad.HistoryCoupling.Metric
public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import SigmaModel.Proofs.Stiff.GridStrip.Schur

/-!
# The metric comparison in expectation (towards `GradHistoryCoupling`, P2:L3557–3569)

Second moments of the local terms, the row and column sums of the local kernel, and the square sum
of the exponential envelope `H_x(w)`.
-/

public section

open MeasureTheory
open SigmaModel.Compact
open scoped ENNReal NNReal

namespace SigmaModel.GradHistoryCoupling

open Grad

/-! ### Second moments -/

section Lp

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

theorem euclidLp_two_nonneg (f : Ω → E) : 0 ≤ euclidLp μ 2 f := ENNReal.toReal_nonneg

theorem integral_norm_sq {f : Ω → E} (hf : MemLp f 2 μ) :
    ∫ ω, ‖f ω‖ ^ 2 ∂μ = euclidLp μ 2 f ^ 2 := by
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [euclidLp, ENNReal.coe_ofNat, h, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _),
    ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

theorem memLp_two_of_lintegral {f : Ω → E} (hf : AEStronglyMeasurable f μ) {M : ℝ}
    (hM : 0 ≤ M) (h : ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal (M ^ 2)) :
    MemLp f 2 μ ∧ euclidLp μ 2 f ≤ M := by
  have e : ∀ ω, ‖f ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f ω‖ ^ 2) := by
    intro ω
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
  have h1 : eLpNorm f 2 μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat, e]
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg M) (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul hM]
    norm_num
  have h2 : MemLp f 2 μ := h1.trans_lt ENNReal.ofReal_lt_top
  exact ⟨h2, ENNReal.toReal_le_of_le_ofReal hM h1⟩

theorem integral_mul_le_euclidLp {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ euclidLp μ 2 f * euclidLp μ 2 g := by
  have h := real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp, Lp.norm_toLp, L2.inner_def] at h
  refine le_of_eq_of_le (integral_congr_ae ?_) h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2, Real.inner_apply, mul_comm]

theorem euclidLp_two_add_le {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    euclidLp μ 2 (fun ω => f ω + g ω) ≤ euclidLp μ 2 f + euclidLp μ 2 g := by
  have h : eLpNorm (fun ω => f ω + g ω) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
    eLpNorm_add_le (by norm_num)
  unfold euclidLp
  rw [ENNReal.coe_ofNat, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h

/-- Cauchy–Schwarz for a product of two sums. -/
theorem integral_add_mul_add_le {f g h k : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) (hk : MemLp k 2 μ) {a b c e : ℝ} (ha : euclidLp μ 2 f ≤ a)
    (hb : euclidLp μ 2 g ≤ b) (hc : euclidLp μ 2 h ≤ c) (he : euclidLp μ 2 k ≤ e) :
    Integrable (fun ω => (f ω + g ω) * (h ω + k ω)) μ ∧
      ∫ ω, (f ω + g ω) * (h ω + k ω) ∂μ ≤ (a + b) * (c + e) := by
  have h1 : MemLp (fun ω => f ω + g ω) 2 μ := hf.add hg
  have h2 : MemLp (fun ω => h ω + k ω) 2 μ := hh.add hk
  refine ⟨h1.integrable_mul h2, (integral_mul_le_euclidLp h1 h2).trans ?_⟩
  have h3 := (euclidLp_two_add_le hf hg).trans (add_le_add ha hb)
  have h4 := (euclidLp_two_add_le hh hk).trans (add_le_add hc he)
  exact mul_le_mul h3 h4 (euclidLp_two_nonneg _) ((euclidLp_two_nonneg _).trans h3)

end Lp

/-! ### Kernel sums -/

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
theorem siteDist_symm' (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1 x.1, ← neg_sub y.2 x.2, ZMod.natAbs_valMinAbs_neg,
    ZMod.natAbs_valMinAbs_neg]

/-- The sum of an exponential weight over a torus, uniformly in the period. -/
@[expose] noncomputable def expSum (a : ℝ) : ℝ := (2 * (1 + 1 / a)) ^ 2

theorem sum_exp_le {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ y, Real.exp (-a * siteDist x y) ≤ expSum a :=
  GridStrip.sum_exp_dist ha x

theorem sum_kap_le {aW BW : ℝ} (haW : 0 < aW) (hBW : 0 ≤ BW)
    {W : Matrix (Site R R) (Site R R) ℝ}
    (hW : ∀ x, ∑ y, Real.exp (aW * siteDist x y) * |W x y| ≤ BW) :
    (∀ x, ∑ y, kap W x y ≤ BW * expSum aW + BW + 49) ∧
      ∀ y, ∑ x, kap W x y ≤ BW * expSum aW + BW + 49 := by
  have hS : 0 ≤ expSum aW := sq_nonneg _
  have hent : ∀ x y, |W x y| ≤ BW * Real.exp (-aW * siteDist x y) := by
    intro x y
    have h1 : Real.exp (aW * siteDist x y) * |W x y| ≤ BW :=
      (Finset.single_le_sum (f := fun y => Real.exp (aW * siteDist x y) * |W x y|)
        (fun z _ => by positivity) (Finset.mem_univ y)).trans (hW x)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-aW * siteDist x y)).le
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at h2
    rw [neg_mul, mul_comm BW]
    exact h2
  have hrow : ∀ x, ∑ y, |W x y| ≤ BW := fun x =>
    (Finset.sum_le_sum fun y _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (by positivity))).trans (hW x)
  have hcol : ∀ y, ∑ x, |W x y| ≤ BW * expSum aW := by
    intro y
    refine (Finset.sum_le_sum fun x _ => hent x y).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hBW
    simp only [siteDist_symm' _ y]
    exact sum_exp_le haW y
  refine ⟨fun x => ?_, fun y => ?_⟩
  · simp only [kap, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have := hrow x
    have := sum_nbr_le x
    have := mul_nonneg hBW hS
    linarith
  · simp only [kap, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : ∑ x, nbr x y ≤ 48 := by
      have e : ∀ x, nbr x y = nbr y x := fun x => by unfold nbr; rw [siteDist_symm']
      simp only [e]
      exact sum_nbr_le y
    have := hcol y
    linarith

/-- The square sum of the exponential envelope over blocks of bounded size. -/
theorem sum_envelope_sq_le {X : Type*} [Fintype X] (idx : X → Site R R) {C a : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a)
    (hcard : ∀ o, ((Finset.univ.filter fun x => idx x = o).card : ℝ) ≤ C)
    {E : Type*} [NormedAddCommGroup E] (w : Site R R → E) :
    ∑ x, (∑ Y, Real.exp (-a * siteDist (idx x) Y) * ‖w Y‖) ^ 2 ≤
      C * expSum a ^ 2 * ∑ Y, ‖w Y‖ ^ 2 := by
  set h : Site R R → ℝ := fun o => ∑ Y, Real.exp (-a * siteDist o Y) * ‖w Y‖ with hh
  have hS : 0 ≤ expSum a := sq_nonneg _
  have h1 : ∀ o, h o ^ 2 ≤ expSum a * ∑ Y, Real.exp (-a * siteDist o Y) * ‖w Y‖ ^ 2 := by
    intro o
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := fun Y => Real.exp (-a * siteDist o Y))
      (g := fun Y => Real.exp (-a * siteDist o Y) * ‖w Y‖ ^ 2)
      (fun _ _ => (Real.exp_pos _).le) (fun _ _ => by positivity)
      (fun _ _ => le_of_eq (by ring))).trans ?_
    exact mul_le_mul_of_nonneg_right (sum_exp_le ha o)
      (Finset.sum_nonneg fun _ _ => by positivity)
  have h2 : ∑ o, h o ^ 2 ≤ expSum a ^ 2 * ∑ Y, ‖w Y‖ ^ 2 := by
    refine (Finset.sum_le_sum fun o _ => h1 o).trans ?_
    rw [← Finset.mul_sum, sq (expSum a), mul_assoc, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ hS
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Y _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [siteDist_symm' _ Y]
    exact sum_exp_le ha Y
  have h3 : ∑ x, h (idx x) ^ 2 ≤ C * ∑ o, h o ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := idx)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    have e : ∑ x ∈ Finset.univ.filter (fun x => idx x = o), h (idx x) ^ 2 =
        ((Finset.univ.filter fun x => idx x = o).card : ℝ) * h o ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
    rw [e]
    exact mul_le_mul_of_nonneg_right (hcard o) (sq_nonneg _)
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 hC).trans (le_of_eq ?_))
  ring

/-! ### The metric in expectation -/

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem continuous_metric (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ) :
    Continuous fun p : Config (Site R R) n × (Site R R → Amb n) => metric Kvel W p.1 p.2 := by
  have hp : (0 : ℝ) ≤ Compact.p := by norm_num [Compact.p]
  have h1 : Continuous fun p : Config (Site R R) n × (Site R R → Amb n) =>
      ∑ x, rowMass W x * ‖p.2 x‖ ^ 2 := by fun_prop
  have h2 : Continuous fun p : Config (Site R R) n × (Site R R → Amb n) =>
      pairForm W p.1 p.2 := by
    unfold pairForm area
    fun_prop
  have h3 : Continuous fun p : Config (Site R R) n × (Site R R → Amb n) =>
      edgeForm p.1 p.2 := by
    unfold edgeForm projectedEdge
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
    refine Continuous.if_const _ ?_ continuous_const
    unfold Bg.spinProj
    fun_prop
  have h4 : Continuous fun p : Config (Site R R) n × (Site R R → Amb n) =>
      chordForm p.1 p.2 := by
    unfold chordForm edgeVariation Bg.ambientConfig
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ (by fun_prop)
    refine Continuous.rpow_const (Continuous.sqrt (continuous_finsetSum _ fun y _ => ?_))
      fun _ => Or.inr hp
    refine Continuous.if_const _ ?_ continuous_const
    fun_prop
  unfold metric
  exact ((h1.add h2).add (continuous_const.mul h3)).add h4

theorem aestronglyMeasurable_metric (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    {q : Ω → Config (Site R R) n} {v : Ω → Site R R → Amb n}
    (hq : AEStronglyMeasurable q μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun ω => metric Kvel W (q ω) (v ω)) μ :=
  Continuous.comp_aestronglyMeasurable
    (g := fun p : Config (Site R R) n × (Site R R → Amb n) => metric Kvel W p.1 p.2)
    (f := fun ω => (q ω, v ω)) (continuous_metric Kvel W) (hq.prodMk hv)

theorem integrable_metric [IsFiniteMeasure μ] {Kvel : ℝ} (hK : 0 ≤ Kvel)
    (W : Matrix (Site R R) (Site R R) ℝ) {q : Ω → Config (Site R R) n}
    {v : Ω → Site R R → Amb n} (hq : AEStronglyMeasurable q μ)
    (hv : ∀ x, MemLp (fun ω => v ω x) 2 μ) :
    Integrable (fun ω => metric Kvel W (q ω) (v ω)) μ := by
  have hvm : AEStronglyMeasurable v μ :=
    (aemeasurable_pi_iff.2 fun x =>
      (hv x).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hb : Integrable (fun ω => (4 * Kvel + 3000) *
      ∑ x, ∑ y, kap W x y * (‖v ω x‖ + ‖v ω y‖) ^ 2) μ := by
    refine (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_).const_mul _
    have h : MemLp (fun ω => ‖v ω x‖ + ‖v ω y‖) 2 μ := (hv x).norm.add (hv y).norm
    exact h.integrable_sq.const_mul _
  refine hb.mono' (aestronglyMeasurable_metric Kvel W hq hvm) (.of_forall fun ω => ?_)
  exact abs_metric_le (q ω) (v ω) Kvel hK W

/-- **The metric comparison in expectation.** P2:L3562–3569. -/
theorem integral_metric_le [IsFiniteMeasure μ] {Kvel : ℝ} (hK : 0 ≤ Kvel)
    (W : Matrix (Site R R) (Site R R) ℝ) (H : Site R R → ℝ)
    (q q' : Ω → Config (Site R R) n) (v v' : Ω → Site R R → Amb n)
    (hq : AEStronglyMeasurable q μ) (hv : AEStronglyMeasurable v μ)
    {A N M A' ε Λ : ℝ}
    (hδ : ∀ x, MemLp (fun ω => ‖v ω x - v' ω x‖) 2 μ ∧
      euclidLp μ 2 (fun ω => ‖v ω x - v' ω x‖) ≤ A * ε * H x)
    (hn : ∀ x, MemLp (fun ω => ‖v ω x‖ + ‖v' ω x‖) 2 μ ∧
      euclidLp μ 2 (fun ω => ‖v ω x‖ + ‖v' ω x‖) ≤ N * H x)
    (hs : ∀ x, MemLp (fun ω => ‖v' ω x‖ ^ 2) 2 μ ∧
      euclidLp μ 2 (fun ω => ‖v' ω x‖ ^ 2) ≤ M * H x ^ 2)
    (hD : ∀ x, MemLp (fun ω => ‖(q ω x : Amb n) - q' ω x‖) 2 μ ∧
      euclidLp μ 2 (fun ω => ‖(q ω x : Amb n) - q' ω x‖) ≤ A' * ε)
    (hΛr : ∀ x, ∑ y, kap W x y ≤ Λ) (hΛc : ∀ y, ∑ x, kap W x y ≤ Λ)
    (hG : Integrable (fun ω => metric Kvel W (q' ω) (v' ω)) μ)
    (hc : 0 ≤ (2 * A * N + 2 * M * A') * ε) :
    Integrable (fun ω => metric Kvel W (q ω) (v ω)) μ ∧
      ∫ ω, metric Kvel W (q ω) (v ω) ∂μ ≤
        ∫ ω, metric Kvel W (q' ω) (v' ω) ∂μ +
          (4 * Kvel + 3000) * ((2 * A * N + 2 * M * A') * ε * (2 * Λ * ∑ x, H x ^ 2)) := by
  set c := (2 * A * N + 2 * M * A') * ε with hcdef
  have hK' : 0 ≤ 4 * Kvel + 3000 := by linarith
  have hT : ∀ x y, Integrable (fun ω => term (q ω) (q' ω) (v ω) (v' ω) x y) μ ∧
      ∫ ω, term (q ω) (q' ω) (v ω) (v' ω) x y ∂μ ≤ c * (H x ^ 2 + H y ^ 2) := by
    intro x y
    have h1 := integral_add_mul_add_le (hδ x).1 (hδ y).1 (hn x).1 (hn y).1 (hδ x).2 (hδ y).2
      (hn x).2 (hn y).2
    have h2 := integral_add_mul_add_le (hs x).1 (hs y).1 (hD x).1 (hD y).1 (hs x).2 (hs y).2
      (hD x).2 (hD y).2
    refine ⟨h1.1.add h2.1, ?_⟩
    unfold term
    rw [integral_add h1.1 h2.1]
    refine (add_le_add h1.2 h2.2).trans ?_
    have hsq : (H x + H y) ^ 2 ≤ 2 * (H x ^ 2 + H y ^ 2) := by
      nlinarith [sq_nonneg (H x - H y)]
    have hAN : 0 ≤ A * ε * N * (2 * (H x ^ 2 + H y ^ 2) - (H x + H y) ^ 2) := by
      have h0 : ∀ z, 0 ≤ A * ε * H z ∧ 0 ≤ N * H z := fun z =>
        ⟨(euclidLp_two_nonneg _).trans (hδ z).2, (euclidLp_two_nonneg _).trans (hn z).2⟩
      have h3 : 0 ≤ (A * ε * H x + A * ε * H y) * (N * H x + N * H y) :=
        mul_nonneg (add_nonneg (h0 x).1 (h0 y).1) (add_nonneg (h0 x).2 (h0 y).2)
      have h4 : 0 ≤ A * ε * N * (H x + H y) ^ 2 := by nlinarith
      rcases eq_or_ne (H x + H y) 0 with hz | hz
      · have hx0 : 0 ≤ A * ε * N * (H x ^ 2) := by
          have := mul_nonneg (h0 x).1 (h0 x).2
          nlinarith
        have hy0 : 0 ≤ A * ε * N * (H y ^ 2) := by
          have := mul_nonneg (h0 y).1 (h0 y).2
          nlinarith
        rw [hz]
        nlinarith
      · have hpos : 0 < (H x + H y) ^ 2 := by positivity
        exact mul_nonneg (nonneg_of_mul_nonneg_left h4 hpos) (by linarith)
    rw [hcdef]
    nlinarith
  set G := fun ω => (4 * Kvel + 3000) *
    ∑ x, ∑ y, kap W x y * term (q ω) (q' ω) (v ω) (v' ω) x y with hGdef
  have hGi : Integrable G μ :=
    (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (hT x y).1.const_mul _).const_mul _
  have hdiff : ∀ ω, |metric Kvel W (q ω) (v ω) - metric Kvel W (q' ω) (v' ω)| ≤ G ω :=
    fun ω => abs_metric_sub (q ω) (q' ω) (v ω) (v' ω) Kvel hK W
  have hF : Integrable (fun ω => metric Kvel W (q ω) (v ω)) μ := by
    refine (hG.norm.add hGi).mono' (aestronglyMeasurable_metric Kvel W hq hv)
      (.of_forall fun ω => ?_)
    have h := abs_sub_abs_le_abs_sub (metric Kvel W (q ω) (v ω))
      (metric Kvel W (q' ω) (v' ω))
    have := hdiff ω
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith
  refine ⟨hF, ?_⟩
  have h1 : ∫ ω, metric Kvel W (q ω) (v ω) ∂μ ≤
      ∫ ω, metric Kvel W (q' ω) (v' ω) ∂μ + ∫ ω, G ω ∂μ := by
    rw [← integral_add hG hGi]
    refine integral_mono hF (hG.add hGi) fun ω => ?_
    have := (abs_le.1 (hdiff ω)).2
    change _ ≤ metric Kvel W (q' ω) (v' ω) + G ω
    linarith
  refine h1.trans (add_le_add le_rfl ?_)
  have h2 : ∫ ω, G ω ∂μ = (4 * Kvel + 3000) *
      ∑ x, ∑ y, kap W x y * ∫ ω, term (q ω) (q' ω) (v ω) (v' ω) x y ∂μ := by
    rw [hGdef, integral_const_mul, integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ => (hT x y).1.const_mul _]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [integral_finsetSum _ fun y _ => (hT x y).1.const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ hK'
  have h3 : ∑ x, ∑ y, kap W x y * ∫ ω, term (q ω) (q' ω) (v ω) (v' ω) x y ∂μ ≤
      ∑ x, ∑ y, c * (kap W x y * H x ^ 2 + kap W x y * H y ^ 2) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine (mul_le_mul_of_nonneg_left (hT x y).2 (kap_nonneg W x y)).trans (le_of_eq ?_)
    ring
  refine h3.trans ?_
  have h4 : ∑ x, ∑ y, kap W x y * H x ^ 2 ≤ Λ * ∑ x, H x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hΛr x) (sq_nonneg _)
  have h5 : ∑ x, ∑ y, kap W x y * H y ^ 2 ≤ Λ * ∑ x, H x ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hΛc y) (sq_nonneg _)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

end SigmaModel.GradHistoryCoupling
