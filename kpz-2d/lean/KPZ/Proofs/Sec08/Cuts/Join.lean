module

public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# The simultaneous join bound

Use the semiconvexity from the proof of Lemma 8.7. Pairing opposite displacements
and integrating the Gaussian lower bound over the full space gives the estimate there.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CutsProof

private theorem lintegral_centered_gaussian {k : ℕ} :
    (∫⁻ u : Fin k → Plane, ENNReal.ofReal (Real.exp (-(∑ i, ‖u i‖ ^ 2)))) =
      ENNReal.ofReal (Real.pi ^ k) := by
  let f (z : Plane) := Real.exp (-‖z‖ ^ 2)
  have he (u : Fin k → Plane) : Real.exp (-(∑ i, ‖u i‖ ^ 2)) =
      ∏ i : Fin k, f (u i) := by
    simp only [f, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hi : Integrable f := by
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by norm_num : 0 < (1 : ℂ).re) 0 (0 : Plane)).re
    simpa only [f, neg_mul, one_mul, zero_mul, add_zero, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, RCLike.re_eq_complex_re, Complex.exp_ofReal_re] using hg
  have hf : ∫ z : Plane, f z = Real.pi := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := Plane) (b := 1) zero_lt_one
    simpa only [f, neg_mul, one_mul, finrank_euclideanSpace, Fintype.card_fin,
      Nat.cast_ofNat, div_one, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] using h
  simp_rw [he]
  have hI : Integrable (fun u : Fin k → Plane => ∏ i, f (u i)) :=
    Integrable.fintype_prod (fun _ : Fin k => hi)
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le),
    integral_fintype_prod_volume_eq_prod (fun _ : Fin k => f)]
  simp only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem semiconvex_exp_integral {k : ℕ} {f : (Fin k → Plane) → ℝ} (hf : Measurable f)
    (c : Fin k → Plane)
    (hmid : ∀ u, f c - ∑ i, ‖u i‖ ^ 2 ≤ (f (c + u) + f (c - u)) / 2) :
    ENNReal.ofReal (Real.exp (f c)) ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (f z)) := by
  let G (z : Fin k → Plane) := ENNReal.ofReal (Real.exp (f z))
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hf)
  have hpt (u : Fin k → Plane) :
      2 * ENNReal.ofReal (Real.exp (f c - ∑ i, ‖u i‖ ^ 2)) ≤ G (c + u) + G (c - u) := by
    have h := convexOn_exp.2 (Set.mem_univ (f (c + u))) (Set.mem_univ (f (c - u)))
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) + 1/2 = 1)
    simp only [smul_eq_mul] at h
    have harg : (1 / 2 : ℝ) * f (c + u) + (1 / 2 : ℝ) * f (c - u) =
        (f (c + u) + f (c - u)) / 2 := by ring
    rw [harg] at h
    have hle := (Real.exp_le_exp.mpr (hmid u)).trans h
    have hh : 2 * Real.exp (f c - ∑ i, ‖u i‖ ^ 2) ≤
        Real.exp (f (c + u)) + Real.exp (f (c - u)) := by linarith only [hle]
    simpa only [G, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le] using ENNReal.ofReal_le_ofReal hh
  have hn : MeasurePreserving (fun u : Fin k → Plane => -u) volume volume :=
    volume_preserving_pi (fun _ : Fin k => Measure.measurePreserving_neg (volume : Measure Plane))
  have huv : (∫⁻ u, G (c - u)) = ∫⁻ u, G u := by
    conv_lhs => simp only [sub_eq_add_neg]
    rw [hn.lintegral_comp (show Measurable fun u => G (c + u) from
      hG.comp (measurable_const.add measurable_id))]
    exact lintegral_add_left_eq_self G c
  have hua : (∫⁻ u, G (c + u)) = ∫⁻ u, G u := lintegral_add_left_eq_self G c
  have h : (∫⁻ u : Fin k → Plane, 2 * ENNReal.ofReal (Real.exp (f c - ∑ i, ‖u i‖ ^ 2))) ≤
      ∫⁻ u, G (c + u) + G (c - u) := lintegral_mono hpt
  have hfact (u : Fin k → Plane) :
      Real.exp (f c - ∑ i, ‖u i‖ ^ 2) = Real.exp (f c) * Real.exp (-(∑ i, ‖u i‖ ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  simp_rw [hfact, ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc] at h
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top),
    lintegral_centered_gaussian,
    lintegral_add_left (show Measurable fun u => G (c + u) from hG.comp (measurable_const.add measurable_id)),
    hua, huv, ← two_mul] at h
  rw [mul_assoc, ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at h
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.pi ^ k) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith only [Real.pi_gt_three]))
  exact (le_mul_of_one_le_right' hp).trans h

private theorem cutPositions_add_sub {k : ℕ} (x y : Plane) (z u : Fin k → Plane) (i : Fin (k + 2)) :
    cutPositions x y (z + u) i = cutPositions x y z i + cutPositions 0 0 u i ∧
    cutPositions x y (z - u) i = cutPositions x y z i - cutPositions 0 0 u i := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun a => ?_) j) i
  · simp only [cutPositions, Fin.cons_zero, add_zero, sub_zero, and_self]
  · simp only [cutPositions, Fin.cons_succ, Fin.snoc_last, add_zero, sub_zero, and_self]
  · simp only [cutPositions, Fin.cons_succ, Fin.snoc_castSucc, Pi.add_apply, Pi.sub_apply, and_self]

private theorem sum_cutPositions_zero {k : ℕ} (u : Fin k → Plane) :
    (∑ j : Fin (k + 1), (‖cutPositions 0 0 u j.castSucc‖ ^ 2 +
      ‖cutPositions 0 0 u j.succ‖ ^ 2) / 2) = ∑ i, ‖u i‖ ^ 2 := by
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hL : (∑ j : Fin (k + 1), ‖cutPositions 0 0 u j.castSucc‖ ^ 2) = ∑ i, ‖u i‖ ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [cutPositions, Fin.castSucc_zero, Fin.cons_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc, zero_add]
  have hR : (∑ j : Fin (k + 1), ‖cutPositions 0 0 u j.succ‖ ^ 2) = ∑ i, ‖u i‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [cutPositions, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [hL, hR]
  ring

private theorem heat_log_midpoint {A : Plane × Plane → ℝ}
    (hA : ConvexOn ℝ univ fun z => A z + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)
    (z u : Plane × Plane) :
    A z - (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / 2 ≤ (A (z + u) + A (z - u)) / 2 := by
  have h := hA.2 (mem_univ (z + u)) (mem_univ (z - u))
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  have hz : (1/2 : ℝ) • (z + u) + (1/2 : ℝ) • (z - u) = z := by module
  rw [hz] at h
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
  linarith only [h, parallelogram_law_with_norm ℝ z.1 u.1, parallelogram_law_with_norm ℝ z.2 u.2]

private theorem cut_midpoint {k : ℕ} (x y : Plane) (A : Fin (k + 1) → Plane × Plane → ℝ)
    (c : ℝ) (hA : ∀ j, ConvexOn ℝ univ fun z => A j z + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)
    (xs u : Fin k → Plane) :
    let f (z : Fin k → Plane) := (∑ j, A j (cutPositions x y z j.castSucc,
      cutPositions x y z j.succ)) - c
    f xs - ∑ i, ‖u i‖ ^ 2 ≤ (f (xs + u) + f (xs - u)) / 2 := by
  let p (z : Fin k → Plane) (j : Fin (k + 1)) :=
    (cutPositions x y z j.castSucc, cutPositions x y z j.succ)
  let f (z : Fin k → Plane) := (∑ j, A j (p z j)) - c
  change f xs - ∑ i, ‖u i‖ ^ 2 ≤ (f (xs + u) + f (xs - u)) / 2
  have ha (j : Fin (k + 1)) : p (xs + u) j = p xs j +
      (cutPositions 0 0 u j.castSucc, cutPositions 0 0 u j.succ) := by
    exact Prod.ext (cutPositions_add_sub x y xs u j.castSucc).1
      (cutPositions_add_sub x y xs u j.succ).1
  have hb (j : Fin (k + 1)) : p (xs - u) j = p xs j -
      (cutPositions 0 0 u j.castSucc, cutPositions 0 0 u j.succ) := by
    exact Prod.ext (cutPositions_add_sub x y xs u j.castSucc).2
      (cutPositions_add_sub x y xs u j.succ).2
  have h (j : Fin (k + 1)) : A j (p xs j) -
      (‖cutPositions 0 0 u j.castSucc‖ ^ 2 + ‖cutPositions 0 0 u j.succ‖ ^ 2) / 2 ≤
      (A j (p (xs + u) j) + A j (p (xs - u) j)) / 2 := by
    rw [ha j, hb j]
    let uz : Plane × Plane := (cutPositions 0 0 u j.castSucc, cutPositions 0 0 u j.succ)
    exact heat_log_midpoint (A := A j) (hA j) (p xs j) uz
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [Finset.sum_sub_distrib, sum_cutPositions_zero, ← Finset.sum_div, Finset.sum_add_distrib] at hsum
  dsimp only [f]
  linarith only [hsum]

/-- A lower bound for the logarithm of the total mass of the cut density, uniformly in the cuts. -/
public theorem log_cutMass_lower {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}
    (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (x y : Plane) (ω : Ω) (hfin : cutMass η d v ξ r x y ω ≠ ⊤) (xs : Fin k → Plane) :
    (∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
      (cutPositions x y xs j.castSucc) (cutPositions x y xs j.succ) ω) +
      Real.log (bridgeCutDensity r x y xs) - k / 6 ≤ Real.log (cutMass η d v ξ r x y ω).toReal := by
  let A (j : Fin (k + 1)) (z : Plane × Plane) :=
    twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) z.1 z.2 ω +
      Real.log (heatKernel (r j.succ - r j.castSucc) (z.2 - z.1))
  let p (z : Fin k → Plane) (j : Fin (k + 1)) :=
    (cutPositions x y z j.castSucc, cutPositions x y z j.succ)
  let c := Real.log (heatKernel (r (Fin.last (k + 1)) - r 0) (y - x))
  let f (z : Fin k → Plane) := (∑ j, A j (p z j)) - c
  have hp (j : Fin (k + 1)) :
      Measurable fun z => p z j :=
    (measurable_cutPositions x y j.castSucc).prodMk (measurable_cutPositions x y j.succ)
  have hA (j : Fin (k + 1)) := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ _ _ (hr j)
  have hf : Measurable f := by
    apply Measurable.sub_const
    refine Finset.measurable_sum _ fun j _ => (show Measurable (A j) from ?_).comp (hp j)
    unfold A
    refine ((hA j).2.2.2 ω).measurable.add (Real.measurable_log.comp ?_)
    unfold heatKernel
    fun_prop
  have hmid : ∀ u, f xs - ∑ i, ‖u i‖ ^ 2 ≤ (f (xs + u) + f (xs - u)) / 2 :=
    cut_midpoint x y A c (fun j => (hA j).2.2.1 ω) xs
  have hlog (z : Fin k → Plane) : f z =
      (∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω) +
        Real.log (bridgeCutDensity r x y z) := by
    have hheat (j : Fin (k + 1)) :
        0 < heatKernel (r j.succ - r j.castSucc)
          (cutPositions x y z j.succ - cutPositions x y z j.castSucc) :=
      KPZ.Foundations.HeightHeat.kernel_pos (by linarith [hr j]) _
    have ht : 0 < r (Fin.last (k + 1)) - r 0 :=
      sub_pos.2 (strictMono_times r hr (by change 0 < k + 1; omega))
    rw [bridgeCutDensity, Real.log_div (Finset.prod_pos fun i _ => hheat i).ne'
      (KPZ.Foundations.HeightHeat.kernel_pos ht _).ne',
      Real.log_prod (fun i _ => (hheat i).ne')]
    dsimp only [f, A, p, c]
    rw [Finset.sum_add_distrib]
    ring
  have hm := semiconvex_exp_integral hf xs hmid
  have hG (z : Fin k → Plane) : ENNReal.ofReal (Real.exp (f z)) =
      ENNReal.ofReal (bridgeCutDensity r x y z) * ∏ j : Fin (k + 1),
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
          (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω)) := by
    have hq := bridgeCutDensity_pos r (strictMono_times r hr) x y z
    rw [hlog, Real.exp_add, Real.exp_log hq, ENNReal.ofReal_mul (Real.exp_pos _).le,
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), mul_comm]
  simp_rw [hG] at hm
  have hm' : ENNReal.ofReal (Real.exp (f xs)) ≤ cutMass η d v ξ r x y ω := by
    rw [hG]
    exact hm
  have hreal : Real.exp (f xs) ≤ (cutMass η d v ξ r x y ω).toReal := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono hfin hm'
  have h := Real.log_le_log (Real.exp_pos _) hreal
  rw [Real.log_exp, hlog] at h
  linarith only [h, (show (0 : ℝ) ≤ k / 6 by positivity)]

end KPZ.CutsProof
