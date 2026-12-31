module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The inverse of a kernel with nonpositive entries off the diagonal

Let `q = Q(-Δ)` be summable with `q(x) ≤ 0` for `x ≠ 0`, and let `w ≥ 0` be a multiplicative weight, `w(x+y) = w(x)w(y)`, with `∑ q w ≥ κ > 0`. Then `Q(-Δ)⁻¹` has a nonnegative kernel `G` with
`∑ G w ≤ 1/κ`: for a large number `M` the kernel `J = M - q` is nonnegative with `∑ J w ≤ M - κ`, and `G = ∑ₙ Jⁿ/M^{n+1}`. With `w = 1` this is used for the covariance `G_R⁰ = (A + D_R)⁻¹`
(`paper/phi44eps.tex`, line 2482), with `w(x) = e^{±x_k/(5R)}` for its moments (line 2489).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.Cutoff

theorem integrableOn_comp_lapSymbol {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) : IntegrableOn (fun p => F (lapSymbol p)) brillouinZone :=
  (Fourier.continuous_comp_lapSymbol hF).continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone

theorem integrableOn_mul_cos {f : Space → ℝ} (hf : IntegrableOn f brillouinZone) (x : Site) :
    IntegrableOn (fun p => f p * Real.cos (momentumDot p x)) brillouinZone :=
  hf.mul_bdd (c := 1) (Real.continuous_cos.comp (Fourier.continuous_momentumDot x)).aestronglyMeasurable
    (.of_forall fun _ => Real.abs_cos_le_one _)

/-- The product of two functions of `-Δ` is the convolution of their kernels. -/
theorem hasSum_laplaceKernel_mul {F H : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hs : Summable (laplaceKernel F))
    (hH : IntegrableOn (fun p => H (lapSymbol p)) brillouinZone) (x : Site) :
    HasSum (fun y => laplaceKernel F (x - y) * laplaceKernel H y) (laplaceKernel (fun s => F s * H s) x) := by
  have hFH : IntegrableOn (fun p => F (lapSymbol p) * H (lapSymbol p)) brillouinZone :=
    hH.continuousOn_mul (Fourier.continuous_comp_lapSymbol hF).continuousOn Fourier.isCompact_brillouinZone
  have h := latticeFourier.2.2.1 (laplaceKernel F) (fun p => ((H (lapSymbol p) : ℝ) : ℂ)) hs (Integrable.ofReal hH) x
  have hm : (fun p => Phi44Eps.latticeFourier (laplaceKernel F) p * ((H (lapSymbol p) : ℝ) : ℂ)) =
      fun p => ((F (lapSymbol p) * H (lapSymbol p) : ℝ) : ℂ) := by
    funext p
    rw [latticeFourier.2.2.2.1 F hF hs p, Complex.ofReal_mul]
  rw [hm, ← Fourier.laplaceKernel_eq_zoneCoefficient (F := fun s => F s * H s) hFH] at h
  refine Complex.hasSum_ofReal.mp (h.congr_fun fun y => ?_)
  rw [← Fourier.laplaceKernel_eq_zoneCoefficient hH, Complex.ofReal_mul]

/-- The kernel of the identity. -/
theorem laplaceKernel_one (x : Site) : laplaceKernel (fun _ => 1) x = if x = 0 then 1 else 0 := by
  have h := Fourier.laplaceKernel_eq_zoneCoefficient (F := fun _ => 1) (integrableOn_comp_lapSymbol continuousOn_const) x
  rw [Complex.ofReal_one, Fourier.zoneCoefficient_one] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

theorem laplaceKernel_congr {F H : ℝ → ℝ} (h : ∀ s, 0 ≤ s → F s = H s) (x : Site) : laplaceKernel F x = laplaceKernel H x := by
  unfold laplaceKernel
  congr 2
  funext p
  rw [h _ (Fourier.lapSymbol_nonneg p)]

theorem laplaceKernel_add {F H : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hH : ContinuousOn H (Ici 0)) (x : Site) :
    laplaceKernel (fun s => F s + H s) x = laplaceKernel F x + laplaceKernel H x := by
  unfold laplaceKernel
  rw [← mul_add, ← integral_add (integrableOn_mul_cos (integrableOn_comp_lapSymbol hF) x) (integrableOn_mul_cos (integrableOn_comp_lapSymbol hH) x)]
  simp_rw [add_mul]

private theorem laplaceKernel_const_sub {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (M : ℝ) (x : Site) :
    laplaceKernel (fun s => M - F s) x = (if x = 0 then M else 0) - laplaceKernel F x := by
  have h1 : (if x = 0 then M else 0) = M * laplaceKernel (fun _ => 1) x := by rw [laplaceKernel_one, mul_ite, mul_one, mul_zero]
  have h2 : ∫ p in brillouinZone, (M - F (lapSymbol p)) * Real.cos (momentumDot p x) =
      M * (∫ p in brillouinZone, 1 * Real.cos (momentumDot p x)) - ∫ p in brillouinZone, F (lapSymbol p) * Real.cos (momentumDot p x) := by
    rw [← integral_const_mul, ← integral_sub
      ((integrableOn_mul_cos (integrableOn_comp_lapSymbol (F := fun _ => 1) continuousOn_const) x).const_mul M)
      (integrableOn_mul_cos (integrableOn_comp_lapSymbol hF) x)]
    congr 1
    funext p
    ring
  rw [h1, laplaceKernel, laplaceKernel, laplaceKernel, h2]
  ring

section

variable {w : Site → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x y, w (x + y) = w x * w y) (hw1 : w 0 = 1)
include hw0 hw hw1

/-- The powers of a nonnegative kernel are nonnegative, and their weighted sums are at most the powers of the weighted sum. -/
private theorem powers {S : ℝ → ℝ} (hS : ContinuousOn S (Ici 0)) (hs : Summable (laplaceKernel S)) (hpos : ∀ x, 0 ≤ laplaceKernel S x) {b : ℝ}
    (hb : ∀ s : Finset Site, ∑ x ∈ s, laplaceKernel S x * w x ≤ b) (n : ℕ) :
    (∀ x, 0 ≤ laplaceKernel (fun u => S u ^ n) x) ∧ ∀ s : Finset Site, ∑ x ∈ s, laplaceKernel (fun u => S u ^ n) x * w x ≤ b ^ n := by
  have hb0 : 0 ≤ b := by simpa using hb ∅
  induction n with
  | zero =>
    simp only [pow_zero, laplaceKernel_one]
    refine ⟨fun x => by split_ifs <;> simp, fun s => ?_⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs <;> simp [hw1]
  | succ n ih =>
    have hconv (x : Site) := hasSum_laplaceKernel_mul hS hs (integrableOn_comp_lapSymbol (hS.pow n)) x
    have he : (fun u => S u * S u ^ n) = fun u => S u ^ (n + 1) := funext fun u => (pow_succ' (S u) n).symm
    simp only [Pi.pow_apply] at hconv
    rw [he] at hconv
    refine ⟨fun x => (hconv x).nonneg fun y => mul_nonneg (hpos _) (ih.1 y), fun s => ?_⟩
    have hsum := hasSum_sum fun (x : Site) (_ : x ∈ s) => (hconv x).mul_right (w x)
    refine hasSum_le_of_sum_le hsum fun t => ?_
    calc ∑ y ∈ t, ∑ x ∈ s, laplaceKernel S (x - y) * laplaceKernel (fun u => S u ^ n) y * w x
        = ∑ y ∈ t, laplaceKernel (fun u => S u ^ n) y * w y * ∑ z ∈ s.map (Equiv.subRight y).toEmbedding, laplaceKernel S z * w z := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_map, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx : w x = w (x - y) * w y := by rw [← hw, sub_add_cancel]
          simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply]
          rw [hx]
          ring
      _ ≤ ∑ y ∈ t, laplaceKernel (fun u => S u ^ n) y * w y * b :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (ih.1 y) (hw0 y))
      _ ≤ b ^ n * b := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (ih.2 t) hb0
      _ = b ^ (n + 1) := (pow_succ b n).symm

/-- **The inverse of a kernel with nonpositive entries off the diagonal.** -/
theorem inverse_nonneg_and_sum_le {Q : ℝ → ℝ} (hQ : ContinuousOn Q (Ici 0)) (hs : Summable (laplaceKernel Q))
    (hneg : ∀ x, x ≠ 0 → laplaceKernel Q x ≤ 0) {a : ℝ} (ha : 0 < a) (hQa : ∀ p, a ≤ Q (lapSymbol p)) {κ : ℝ} (hκ : 0 < κ)
    (hsum : ∀ s : Finset Site, 0 ∈ s → κ ≤ ∑ x ∈ s, laplaceKernel Q x * w x) :
    (∀ x, 0 ≤ laplaceKernel (fun u => (Q u)⁻¹) x) ∧ ∀ s : Finset Site, ∑ x ∈ s, laplaceKernel (fun u => (Q u)⁻¹) x * w x ≤ κ⁻¹ := by
  obtain ⟨B, hB⟩ := Fourier.isCompact_brillouinZone.exists_bound_of_continuousOn (Fourier.continuous_comp_lapSymbol hQ).continuousOn
  set M : ℝ := |B| + |laplaceKernel Q 0| + a with hM
  have hM0 : 0 < M := by positivity
  have hQM {p : Space} (hp : p ∈ brillouinZone) : Q (lapSymbol p) ≤ M := by
    have h1 := (le_abs_self _).trans (hB p hp)
    linarith [le_abs_self B, abs_nonneg (laplaceKernel Q 0)]
  have haM : a ≤ M := by linarith [abs_nonneg B, abs_nonneg (laplaceKernel Q 0)]
  let S : ℝ → ℝ := fun u => M - Q u
  have hS : ContinuousOn S (Ici 0) := continuousOn_const.sub hQ
  have hSk (x : Site) : laplaceKernel S x = (if x = 0 then M else 0) - laplaceKernel Q x := laplaceKernel_const_sub hQ M x
  have hSs : Summable (laplaceKernel S) := ((hasSum_ite_eq (0 : Site) M).summable.sub hs).congr fun x => (hSk x).symm
  have hS0 (x : Site) : 0 ≤ laplaceKernel S x := by
    rw [hSk]
    split_ifs with hx
    · rw [hx]
      linarith [abs_nonneg B, le_abs_self (laplaceKernel Q 0)]
    · linarith [hneg x hx]
  have hSb (s : Finset Site) : ∑ x ∈ s, laplaceKernel S x * w x ≤ M - κ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 0 s) fun x _ _ => mul_nonneg (hS0 x) (hw0 x)).trans ?_
    have h := hsum (insert 0 s) (Finset.mem_insert_self 0 s)
    simp only [hSk, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true, hw1, mul_one]
    linarith
  have hP := powers hw0 hw hw1 hS hSs hS0 hSb
  have hκM : 0 ≤ M - κ := by simpa using hSb ∅
  have hgeom {b : ℝ} (h0 : 0 ≤ M - b) (hb : 0 < b) : HasSum (fun n : ℕ => (M - b) ^ n * (M ^ (n + 1))⁻¹) b⁻¹ := by
    have h := (hasSum_geometric_of_lt_one (div_nonneg h0 hM0.le) ((div_lt_one hM0).mpr (by linarith))).mul_right M⁻¹
    have he : (1 - (M - b) / M)⁻¹ * M⁻¹ = b⁻¹ := by
      rw [← mul_inv]
      congr 1
      field_simp
      ring
    rw [he] at h
    refine h.congr_fun fun n => ?_
    rw [div_pow, pow_succ, mul_inv, div_eq_mul_inv, mul_assoc]
  -- The Neumann series
  have hG (x : Site) : HasSum (fun n : ℕ => laplaceKernel (fun u => S u ^ n) x * (M ^ (n + 1))⁻¹) (laplaceKernel (fun u => (Q u)⁻¹) x) := by
    have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) :=
      isFiniteMeasure_restrict.mpr Fourier.isCompact_brillouinZone.measure_lt_top.ne
    have h := hasSum_integral_of_dominated_convergence (μ := (volume : Measure Space).restrict brillouinZone)
      (F := fun (n : ℕ) p => S (lapSymbol p) ^ n * Real.cos (momentumDot p x) * (M ^ (n + 1))⁻¹)
      (f := fun p => (Q (lapSymbol p))⁻¹ * Real.cos (momentumDot p x))
      (fun n _ => (M - a) ^ n * (M ^ (n + 1))⁻¹)
      (fun n => ((integrableOn_mul_cos (integrableOn_comp_lapSymbol (hS.pow n)) x).mul_const _).aestronglyMeasurable)
      (fun n => (ae_restrict_iff' Fourier.measurableSet_brillouinZone).mpr (.of_forall fun p hp => by
        have h0 : 0 ≤ S (lapSymbol p) := sub_nonneg.mpr (hQM hp)
        have h1 : S (lapSymbol p) ≤ M - a := sub_le_sub_left (hQa p) M
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg h0 n), Real.norm_of_nonneg (by positivity : 0 ≤ (M ^ (n + 1))⁻¹)]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (pow_nonneg h0 n) (Real.abs_cos_le_one _)).trans (pow_le_pow_left₀ h0 h1 n))
          (by positivity)))
      (.of_forall fun p => (hgeom (sub_nonneg.mpr haM) ha).summable) (integrable_const _)
      ((ae_restrict_iff' Fourier.measurableSet_brillouinZone).mpr (.of_forall fun p hp => by
        refine ((hgeom (sub_nonneg.mpr (hQM hp)) (ha.trans_le (hQa p))).mul_right (Real.cos (momentumDot p x))).congr_fun fun n => ?_
        ring))
    refine (h.mul_left ((2 * Real.pi)⁻¹ ^ 3)).congr_fun fun n => ?_
    rw [integral_mul_const, laplaceKernel]
    ring
  refine ⟨fun x => (hG x).nonneg fun n => mul_nonneg ((hP n).1 x) (by positivity), fun s => ?_⟩
  refine hasSum_le (fun n => ?_) (hasSum_sum fun (x : Site) (_ : x ∈ s) => (hG x).mul_right (w x)) (hgeom hκM hκ)
  calc ∑ x ∈ s, laplaceKernel (fun u => S u ^ n) x * (M ^ (n + 1))⁻¹ * w x
      = (∑ x ∈ s, laplaceKernel (fun u => S u ^ n) x * w x) * (M ^ (n + 1))⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hP n).2 s) (by positivity)

end

end Phi44Eps.Proofs.Cutoff
