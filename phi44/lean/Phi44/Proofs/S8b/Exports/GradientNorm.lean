module

public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S8b.Exports.GradientTaylor
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniform gradient norm for a zero-linear odd observable

The normalized Taylor estimate in paper lines 2519–2525 is summed
using site exponential moments.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal ContDiff

private theorem exports_weighted_lp_two {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (F : I → X → ℝ)
    (hF : ∀ i, MemLp (F i) 2 μ) {K : ℝ} (hK : ∀ i, lpNorm (F i) 2 μ ≤ K) :
    MemLp (fun q => ∑ i, w i * F i q) 2 μ ∧
      lpNorm (fun q => ∑ i, w i * F i q) 2 μ ≤ (∑ i, w i) * K := by
  let G : I → X → ℝ := fun i => w i • F i
  have hG (i : I) : MemLp (G i) 2 μ := (hF i).const_smul _
  have he : (fun q => ∑ i, w i * F i q) = ∑ i, G i := by
    funext q
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine ⟨memLp_finsetSum' _ fun i _ => hG i, (lpNorm_sum_le (fun i _ => hG i) (by norm_num)).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  change lpNorm (w i • F i) 2 μ ≤ w i * K
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hK i) (hw i)

private theorem exports_product_exp_le (a b c : ℝ) :
    |a| * |b| * Real.exp |c| ≤
      Real.exp (3 * |a|) + Real.exp (3 * |b|) + Real.exp (3 * |c|) := by
  have hA : |a| ≤ Real.exp |a| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hB : |b| ≤ Real.exp |b| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul hA hB (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg |c|)
  rw [← Real.exp_add, ← Real.exp_add] at hp
  refine hp.trans ?_
  rcases le_total |a| |b| with hab |hba
  · rcases le_total |b| |c| with hbc |hcb
    · have h := Real.exp_le_exp.mpr (show |a| + |b| + |c| ≤ 3 * |c| by linarith)
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h := Real.exp_le_exp.mpr (show |a| + |b| + |c| ≤ 3 * |b| by linarith)
      exact h.trans ((le_add_of_nonneg_left (Real.exp_nonneg _)).trans (le_add_of_nonneg_right (Real.exp_nonneg _)))
  · rcases le_total |a| |c| with hac |hca
    · have h := Real.exp_le_exp.mpr (show |a| + |b| + |c| ≤ 3 * |c| by linarith)
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h := Real.exp_le_exp.mpr (show |a| + |b| + |c| ≤ 3 * |a| by linarith)
      exact h.trans ((le_add_of_nonneg_right (Real.exp_nonneg _)).trans (le_add_of_nonneg_right (Real.exp_nonneg _)))

/-- The gradient bound in (e.oddgrad), given a uniform site exponential
moment in L². -/
public theorem exports_odd_gradient_norm {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {r K E : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hsite : ∀ x : TorusSite N, MemLp (fun φ => Real.exp (3 * |φ x|)) 2 μ ∧
      lpNorm (fun φ => Real.exp (3 * |φ x|)) 2 μ ≤ E)
    {F : TorusField N → ℂ} {j : TorusSite N} (hF : IsOddObservable j r 1 K F)
    (h₁ : fderiv ℝ F 0 = 0) :
    (∀ x, MemLp (partialAt F x) 2 μ) ∧
      sqNormField μ (classicalGrad F) ≤ ENNReal.ofReal ((K * (coerciveExpMass r ^ 4 * (3 * E))) ^ 2) := by
  let w (a y : TorusSite N) := Real.exp (-r * torusDist a y)
  let d := ((N : ℝ) ^ 2)⁻¹
  let D := coerciveExpMass r
  let f (y : TorusSite N) (φ : TorusField N) := Real.exp (3 * |φ y|)
  let T (a y z u : TorusSite N) (φ : TorusField N) := f y φ + f z φ + f u φ
  let U (a y z : TorusSite N) (φ : TorusField N) := ∑ u, w a u * T a y z u φ
  let V (a y : TorusSite N) (φ : TorusField N) := ∑ z, w a z * U a y z φ
  let S (a : TorusSite N) (φ : TorusField N) := ∑ y, w a y * V a y φ
  let B (x : TorusSite N) (φ : TorusField N) := ∑ a, w a x * S a φ
  have hw (a y : TorusSite N) : 0 ≤ w a y := Real.exp_nonneg _
  have hD : 0 ≤ D := (coerciveExpMass_pos hr).le
  have hrow (a : TorusSite N) : (∑ y, w a y) ≤ D := coercive_sum_exp r hr a
  have hcol (x : TorusSite N) : (∑ a, w a x) ≤ D := by
    simpa only [w, coercive_dist_comm x] using hrow x
  have hT (a y z u : TorusSite N) : MemLp (T a y z u) 2 μ ∧ lpNorm (T a y z u) 2 μ ≤ 3 * E := by
    obtain ⟨hy, hy'⟩ := hsite y
    obtain ⟨hz, hz'⟩ := hsite z
    obtain ⟨hu, hu'⟩ := hsite u
    refine ⟨(hy.add hz).add hu, ?_⟩
    change lpNorm (f y + f z + f u) 2 μ ≤ _
    exact (lpNorm_add_le (hy.add hz) (by norm_num)).trans
      ((add_le_add (lpNorm_add_le hy (by norm_num)) le_rfl).trans (by
        change lpNorm (f y) 2 μ + lpNorm (f z) 2 μ + lpNorm (f u) 2 μ ≤ 3 * E
        linarith only [hy', hz', hu']))
  have hU (a y z : TorusSite N) : MemLp (U a y z) 2 μ ∧ lpNorm (U a y z) 2 μ ≤ D * (3 * E) := by
    obtain ⟨h, h'⟩ := exports_weighted_lp_two (w a) (hw a) (T a y z) (fun u => (hT a y z u).1)
      (fun u => (hT a y z u).2)
    exact ⟨h, h'.trans (mul_le_mul_of_nonneg_right (hrow a) (by positivity))⟩
  have hV (a y : TorusSite N) : MemLp (V a y) 2 μ ∧ lpNorm (V a y) 2 μ ≤ D * (D * (3 * E)) := by
    obtain ⟨h, h'⟩ := exports_weighted_lp_two (w a) (hw a) (U a y) (fun z => (hU a y z).1)
      (fun z => (hU a y z).2)
    exact ⟨h, h'.trans (mul_le_mul_of_nonneg_right (hrow a) (by positivity))⟩
  have hS (a : TorusSite N) : MemLp (S a) 2 μ ∧ lpNorm (S a) 2 μ ≤ D * (D * (D * (3 * E))) := by
    obtain ⟨h, h'⟩ := exports_weighted_lp_two (w a) (hw a) (V a) (fun y => (hV a y).1)
      (fun y => (hV a y).2)
    exact ⟨h, h'.trans (mul_le_mul_of_nonneg_right (hrow a) (by positivity))⟩
  have hB (x : TorusSite N) : MemLp (B x) 2 μ ∧ lpNorm (B x) 2 μ ≤ D ^ 4 * (3 * E) := by
    obtain ⟨h, h'⟩ := exports_weighted_lp_two (fun a => w a x) (fun a => hw a x) S
      (fun a => (hS a).1) (fun a => (hS a).2)
    refine ⟨h, h'.trans ((mul_le_mul_of_nonneg_right (hcol x) (by positivity)).trans_eq ?_)⟩
    ring
  have hp (x : TorusSite N) (φ : TorusField N) : ‖partialAt F x φ‖ ≤ (K * d) * B x φ := by
    let B₀ (y z : TorusSite N) :=
      (K * d) * ∑ a, w a x * (w a y * (w a z * ∑ u, w a u * Real.exp |φ u|))
    have ht (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (y z : TorusSite N) :
        ‖derivEntryC 3 F (s • φ) (Fin.cons z (Fin.cons y ![x]))‖ ≤ B₀ y z := by
      have hh := hF.2.2.2 (s • φ) (Fin.cons z (Fin.cons y ![x]))
      rw [one_smul] at hh
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hxs : Fin.cons z (Fin.cons y ![x]) = ![z, y, x] := by
        funext i
        fin_cases i <;> rfl
      simp only [hxs, envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_three,
        Matrix.cons_val_zero, mul_add, Real.exp_add, w]
      refine Finset.sum_le_sum fun a _ => ?_
      have he (u : TorusSite N) : Real.exp |(s • φ) u| ≤ Real.exp |φ u| := by
        apply Real.exp_le_exp.mpr
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hs.2
      have ha := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
        mul_le_mul_of_nonneg_left (he u) (hw a u))
      have hc := mul_le_mul_of_nonneg_left ha (mul_nonneg (hw a x) (mul_nonneg (hw a y) (hw a z)))
      have h1 : (![z, y, x] : Fin 3 → TorusSite N) 1 = y := rfl
      have h2 : (![z, y, x] : Fin 3 → TorusSite N) 2 = x := rfl
      rw [h1, h2]
      simpa only [w, mul_assoc, mul_left_comm, mul_comm] using hc
    refine (exports_odd_gradient_pointwise hF.1 hF.2.1 h₁ φ x B₀ ht).trans ?_
    have hsum : (∑ y, ∑ z, |φ y| * |φ z| * B₀ y z) =
        (K * d) * ∑ a, w a x *
          ∑ y, w a y * ∑ z, w a z * ∑ u, w a u * (|φ y| * |φ z| * Real.exp |φ u|) := by
      dsimp only [B₀]
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        enter [2, y]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hsum]
    unfold B S V U T f
    gcongr with a _ y _ z _ u _
    exact exports_product_exp_le _ _ _
  have hL (x : TorusSite N) : MemLp (partialAt F x) 2 μ ∧
      lpNorm (partialAt F x) 2 μ ≤ (K * d) * (D ^ 4 * (3 * E)) := by
    have hF₂ : ContDiff ℝ 2 F := hF.1.of_le (by simp)
    have hc : Continuous (partialAt F x) :=
      (hF₂.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const
    have hi := (hB x).1.const_smul (K * d)
    have hdom : ∀ᵐ φ ∂μ, ‖partialAt F x φ‖ ≤ ‖((K * d) • B x) φ‖ :=
      ae_of_all _ fun φ => (hp x φ).trans (le_abs_self _)
    refine ⟨hi.mono hc.aestronglyMeasurable hdom, ?_⟩
    refine (lpNorm_mono_real hi (hp x)).trans ?_
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ K * d)]
    exact mul_le_mul_of_nonneg_left (hB x).2 (by positivity)
  refine ⟨fun x => (hL x).1, ?_⟩
  have hm (x : TorusSite N) :
      (∫⁻ φ, ‖partialAt F x φ‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (((K * d) * (D ^ 4 * (3 * E))) ^ 2) := by
    have he : eLpNorm (partialAt F x) 2 μ = (∫⁻ φ, ‖partialAt F x φ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hL x).1.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
    have hh := ENNReal.ofReal_le_ofReal (hL x).2
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal (hL x).1.eLpNorm_ne_top, he] at hh
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ K * d * (D ^ 4 * (3 * E)))]
    simpa only [ENNReal.rpow_ofNat] using
      (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).mp (by simpa only [one_div] using hh)
  unfold sqNormField classicalGrad
  rw [lintegral_finsetSum' _ (fun x _ => ((hL x).1.aestronglyMeasurable.aemeasurable.enorm).pow_const (2 : ℕ))]
  refine (Finset.sum_le_sum fun x _ => hm x).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Finset.card_univ, show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite], Nat.cast_pow]
  congr 1
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  dsimp only [d, D]
  field_simp [hN]

end Phi44.Proofs
