module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import KPZ.Proofs.Foundations.Flow.Weak.LocalSeries
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Free.Heat
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth periodized heat kernels on positive time windows

Factor the displaced Gaussian into its value at the observation point and
an exponential of a linear function of two transformed parameters. Compact
parameter windows give summable Gaussian bounds on every order of derivatives.
-/

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ENNReal Topology RealInnerProductSpace

namespace KPZ.Foundations

private noncomputable def liftExponent (z : Plane) : ℝ × Plane →L[ℝ] ℝ :=
  ‖z‖ ^ 2 • ContinuousLinearMap.fst ℝ ℝ Plane +
    (innerSL ℝ z).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

private theorem liftExponent_apply (z : Plane) (p : ℝ × Plane) :
    liftExponent z p = ‖z‖ ^ 2 * p.1 + ⟪z, p.2⟫_ℝ := rfl

private theorem liftExponent_norm (z : Plane) :
    ‖liftExponent z‖ ≤ ‖z‖ ^ 2 + ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [liftExponent_apply, Real.norm_eq_abs]
  calc
    _ ≤ |‖z‖ ^ 2 * p.1| + |⟪z, p.2⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖z‖ ^ 2 * ‖p‖ + ‖z‖ * ‖p‖ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le p) (sq_nonneg _))
        ((abs_real_inner_le_norm z p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)))
    _ = _ := by ring

private theorem exp_linear_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x => Real.exp (L x)) x‖ ≤ Real.exp (L x) * ‖L‖ ^ i := by
  change ‖iteratedFDeriv ℝ i (Real.exp ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (Real.contDiff_exp (n := (⊤ : ℕ∞))) x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := iteratedDeriv_exp_const_mul i 1
  simp only [one_mul, one_pow] at h
  rw [h, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem exp_linear_gaussian_bound {a R : ℝ} (ha : 0 < a) {p : ℝ × Plane}
    (hpa : p.1 ≤ -a) (hpR : ‖p.2‖ ≤ R) (z : Plane) {i n : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun u => Real.exp (liftExponent z u)) p‖ ≤
      ((Nat.factorial n : ℝ) * (8 / a) ^ n * Real.exp (R ^ 2 / (2 * a) + a / 8)) *
        Real.exp (-(a / 4) * ‖z‖ ^ 2) := by
  let Z := ‖z‖
  let C := R ^ 2 / (2 * a)
  have hR := (norm_nonneg _).trans hpR
  have hq : R * Z ≤ a / 2 * Z ^ 2 + C := by
    have hc : 0 ≤ (a * Z - R) ^ 2 := sq_nonneg _
    refine le_of_mul_le_mul_right (a := 2 * a) ?_ (by positivity)
    dsimp only [C]
    field_simp
    nlinarith
  have hExp : liftExponent z p ≤ -(a / 2) * Z ^ 2 + C := by
    rw [liftExponent_apply]
    have h₁ := mul_le_mul_of_nonneg_left hpa (sq_nonneg Z)
    have h₂ := (real_inner_le_norm z p.2).trans (mul_le_mul_of_nonneg_left hpR (norm_nonneg z))
    dsimp only [Z] at hq ⊢ h₁
    nlinarith only [h₁, h₂, hq]
  have hL : ‖liftExponent z‖ ≤ 1 + 2 * Z ^ 2 :=
    (liftExponent_norm z).trans (by dsimp only [Z]; nlinarith [sq_nonneg (‖z‖ - 1)])
  have hPow : ‖liftExponent z‖ ^ i ≤ (1 + 2 * Z ^ 2) ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hL i).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg Z]) hi)
  have hAbsorb : (1 + 2 * Z ^ 2) ^ n ≤
      ((Nat.factorial n : ℝ) * (8 / a) ^ n) * Real.exp (a / 8 + a / 4 * Z ^ 2) := by
    let u := a / 8 * (1 + 2 * Z ^ 2)
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hs := (div_le_iff₀ (by positivity : 0 < (Nat.factorial n : ℝ))).1 (Real.pow_div_factorial_le_exp u hu n)
    have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ (8 / a) ^ n by positivity)
    calc
      _ = u ^ n * (8 / a) ^ n := by
        rw [← mul_pow]
        congr 1
        dsimp only [u]
        field_simp
      _ ≤ _ := h
      _ = _ := by
        rw [show u = a / 8 + a / 4 * Z ^ 2 by dsimp only [u]; ring]
        ring
  calc
    _ ≤ Real.exp (liftExponent z p) * ‖liftExponent z‖ ^ i := exp_linear_norm _ _ _
    _ ≤ Real.exp (-(a / 2) * Z ^ 2 + C) *
        (((Nat.factorial n : ℝ) * (8 / a) ^ n) * Real.exp (a / 8 + a / 4 * Z ^ 2)) := by
      exact mul_le_mul (Real.exp_le_exp.mpr hExp) (hPow.trans hAbsorb) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_left_comm, mul_assoc (↑(Nat.factorial n) * (8 / a) ^ n), ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private noncomputable def heatParam (α : ℝ → ℝ) (p : ℝ × Plane) : ℝ × Plane :=
  (-(2 * α p.1)⁻¹, (α p.1)⁻¹ • p.2)

private theorem heat_factor (α : ℝ → ℝ) {p : ℝ × Plane} (hp : 0 < α p.1) (z : Plane) :
    heatKernel (α p.1) (p.2 - z) =
      heatKernel (α p.1) p.2 * Real.exp (liftExponent z (heatParam α p)) := by
  simp only [heatKernel, mul_assoc, ← Real.exp_add, liftExponent_apply, norm_sub_sq_real,
    heatParam, real_inner_smul_right, real_inner_comm p.2 z]
  congr 2
  field_simp
  ring

private theorem compact_deriv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set E} (hK : IsCompact K) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  have h (i : ℕ) : ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ B :=
    hK.exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (by exact_mod_cast
      (le_top : (i : ℕ∞) ≤ ⊤))).continuousOn
  choose B hB using h
  refine ⟨max 1 ((Finset.range (n + 1)).sup' ⟨0, by simp⟩ B), le_max_left _ _, ?_⟩
  intro i hi x hx
  exact (hB i x hx).trans ((Finset.le_sup' B (Finset.mem_range_succ_iff.2 hi)).trans (le_max_right _ _))

/-- Smooth positive time changes of the periodized Gaussian admit termwise derivatives. -/
public theorem flowMild_heat_series {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {α : ℝ → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hpos : ∀ t, 0 < α t) :
    let F (z : lattice l) (p : ℝ × Plane) := heatKernel (α p.1) (p.2 - z)
    let Q (p : ℝ × Plane) := periodize l (heatKernel (α p.1)) p.2
    ContDiff ℝ (⊤ : ℕ∞) Q ∧
      ∀ n p, (Summable fun z => iteratedFDeriv ℝ n (F z) p) ∧
        iteratedFDeriv ℝ n Q p = ∑' z, iteratedFDeriv ℝ n (F z) p := by
  dsimp only
  let P (p : ℝ × Plane) := heatKernel (α p.1) p.2
  let U := heatParam α
  let E (z : lattice l) (p : ℝ × Plane) := Real.exp (liftExponent z (U p))
  let F (z : lattice l) (p : ℝ × Plane) := heatKernel (α p.1) (p.2 - z)
  let Q (p : ℝ × Plane) := periodize l (heatKernel (α p.1)) p.2
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := by
    have hαp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => α p.1) := hα.comp contDiff_fst
    exact (((hαp.const_smul (2 : ℝ)).inv (fun p => by positivity [hpos p.1])).neg).prodMk
      ((hαp.inv (fun p => (hpos p.1).ne')).smul contDiff_snd)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := by
    have hαp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => α p.1) := hα.comp contDiff_fst
    have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => ‖p.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    exact ((hαp.const_smul (2 * Real.pi : ℝ)).inv
      (fun p => by positivity [hpos p.1, Real.pi_pos])).mul
      ((hnorm.neg.div (hαp.const_smul (2 : ℝ)) (fun p => by positivity [hpos p.1])).exp)
  have hE (z : lattice l) : ContDiff ℝ (⊤ : ℕ∞) (E z) :=
    (Real.contDiff_exp.comp (liftExponent z).contDiff).comp hU
  have hfactor (z : lattice l) : F z = fun p => P p * E z p :=
    funext fun p => heat_factor α (hpos p.1) z
  have hF (z : lattice l) : ContDiff ℝ (⊤ : ℕ∞) (F z) := by
    rw [hfactor]
    exact hP.mul (hE z)
  have hlocal (p : ℝ × Plane) : ∃ u : ℕ → lattice l → ℝ, (∀ n, Summable (u n)) ∧
      ∀ n z x, x ∈ ball p 1 → ‖iteratedFDeriv ℝ n (F z) x‖ ≤ u n z := by
    let K := closedBall p 1
    have hK : IsCompact K := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hU.continuous.snd).continuousOn
    obtain ⟨A, hAle, hA⟩ := hK.exists_isMaxOn ⟨p, mem_closedBall_self zero_le_one⟩
      (hU.continuous.fst).continuousOn
    let a := -(U A).1
    have ha : 0 < a := by
      change 0 < -(-(2 * α A.1)⁻¹)
      rw [neg_neg]
      positivity [hpos A.1]
    have hposU (x : ℝ × Plane) (hx : x ∈ K) : (U x).1 ≤ -a := by
      dsimp only [a]
      rw [neg_neg]
      exact hA hx
    choose BP hBP hBPb using fun n => compact_deriv_bound hP hK n
    choose BU hBU hBUb using fun n => compact_deriv_bound hU hK n
    let C (n : ℕ) := (Nat.factorial n : ℝ) * (8 / a) ^ n * Real.exp (M ^ 2 / (2 * a) + a / 8)
    let W (n : ℕ) := ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * BP n * ((Nat.factorial (n - i) : ℝ) * C (n - i) * BU n ^ (n - i))
    let g (z : lattice l) := Real.exp (-(a / 4) * ‖(z : Plane)‖ ^ 2)
    have hg : Summable g := KPZ.freeGaussianLatticeSummable (ENNReal.toReal_pos hl.ne'
      hlt.ne).ne' (by positivity)
    refine ⟨fun n z => W n * g z, fun n => hg.mul_left _, ?_⟩
    intro n z x hx
    have hxK := ball_subset_closedBall hx
    have hEm (j : ℕ) (hj : j ≤ n) :
        ‖iteratedFDeriv ℝ j (E z) x‖ ≤ (Nat.factorial j : ℝ) * (C j * g z) * BU n ^ j := by
      change ‖iteratedFDeriv ℝ j ((fun p => Real.exp (liftExponent z p)) ∘ U) x‖ ≤ _
      apply norm_iteratedFDeriv_comp_le (Real.contDiff_exp.comp (liftExponent z).contDiff) hU
        (by simp) x
      · intro i hi
        exact exp_linear_gaussian_bound ha (hposU x hxK) (hM x hxK) (z : Plane) hi
      · intro i hi hi'
        exact (hBUb n i (hi'.trans hj) x hxK).trans (le_self_pow₀ (hBU n) (by omega))
    rw [hfactor]
    refine (norm_iteratedFDeriv_mul_le hP (hE z) x
      (by simp)).trans ?_
    dsimp only [W]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hb := mul_le_mul (hBPb n i hin x hxK) (hEm (n - i) (Nat.sub_le n i))
      (norm_nonneg _) ((zero_le_one : (0 : ℝ) ≤ 1).trans (hBP n))
    calc
      _ ≤ (n.choose i : ℝ) * (BP n * ((Nat.factorial (n - i) : ℝ) *
          (C (n - i) * g z) * BU n ^ (n - i))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  refine ⟨contDiff_iff_contDiffAt.2 (fun p => ?_), fun n p => ?_⟩
  · obtain ⟨u, hu, hb⟩ := hlocal p
    have hs := flowMild_smooth_series isOpen_ball (convex_ball p 1) hF hu hb
    exact hs.contDiffAt (ball_mem_nhds p zero_lt_one)
  · obtain ⟨u, hu, hb⟩ := hlocal p
    have hp : p ∈ ball p 1 := mem_ball_self zero_lt_one
    exact ⟨Summable.of_norm_bounded (hu n) fun z => hb n z p hp,
      flowMild_iterated_series isOpen_ball (convex_ball p 1) hF hu hb n p hp⟩

end KPZ.Foundations
