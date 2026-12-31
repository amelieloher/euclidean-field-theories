module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.WeightedProduct
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.KernelLp
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# ZonalSmoothingWeighted (L3280–L3282)

The two marginals of the absolute differentiated kernel have the same uniform
bound. Only sites hit by the rotation word contribute derivative costs.
-/

public section

open MeasureTheory Set Metric

namespace SigmaModel.Bg

noncomputable section

namespace ZonalWeighted

private abbrev End (n : ℕ) := Amb n →L[ℝ] Amb n

private theorem abs_integral_site_bound {n : ℕ} (e o : Sph n) {ε B R : ℝ} (k : Sph n → ℝ)
    (hk : Continuous k) (r : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hB : 0 < B)
    (hcap : (sphUnif n).real (closedBall e (2 * ε)) ≤ R * normalizer ε e)
    (hb : ∀ v, |k v| ≤ (closedBall e (2 * ε)).indicator
      (fun _ => B / ε ^ r / normalizer ε o) v) :
    (∫ v, |k v| ∂sphUnif n) ≤ R * B / ε ^ r := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let d := B / ε ^ r / normalizer ε o
  have hN := normalizer_pos hε hε' o
  calc
    _ ≤ ∫ v : Sph n, (closedBall e (2 * ε)).indicator (fun _ => d) v ∂sphUnif n :=
      integral_mono ((continuous_abs.comp hk).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ((integrable_const _).indicator
          measurableSet_closedBall) hb
    _ = (sphUnif n).real (closedBall e (2 * ε)) * d := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    _ ≤ (R * normalizer ε o) * d := mul_le_mul_of_nonneg_right
      ((normalizer_eq ε e o) ▸ hcap) (div_nonneg (div_nonneg hB.le (pow_nonneg hε.le _)) hN.le)
    _ = _ := by dsimp [d]; field_simp [hN.ne', hε.ne']

private theorem site_bound (n : ℕ) (hn : 0 < n) :
    ∃ D : ℕ → ℝ, (∀ r, 1 ≤ D r) ∧
      ∀ w : List (End n), (∀ A ∈ w, ‖A‖ ≤ 1) → ∀ j, w.length ≤ j →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → ∀ e o : Sph n,
        (∫ v, |siteKernel ε (normalizer ε o) w (e, v)| ∂sphUnif n) ≤
          (D j / ε) ^ w.length ∧
        (∫ v, |siteKernel ε (normalizer ε o) w (v, e)| ∂sphUnif n) ≤
          (D j / ε) ^ w.length := by
  obtain ⟨R, hR, hcap⟩ := cap_mass_bound n hn
  choose B hB hb using siteKernel_bound n
  let D := fun j => 1 + ∑ r ∈ Finset.range (j + 1), R * B r
  have hD (j : ℕ) : 1 ≤ D j :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => mul_nonneg hR.le (hB r).le)
  refine ⟨D, hD, fun w hw j hj ε hε hε' e o => ?_⟩
  cases w with
  | nil =>
    have h₁ (u v : Sph n) :
        siteKernel ε (normalizer ε o) [] ((u : Amb n), (v : Amb n)) = zonalDensity ε u v := by
      rw [siteKernel_nil hε hε', normalizer_eq ε o u]
      rfl
    simp only [h₁, List.length_nil, pow_zero]
    simp_rw [zonalDensity_symm ε _ e, abs_of_nonneg (nonneg_zonalDensity _ hε hε' _)]
    exact ⟨(integral_zonalDensity e hε hε').le, (integral_zonalDensity e hε hε').le⟩
  | cons a w =>
    let r := (a :: w).length
    have hDr : R * B r ≤ D j :=
      (Finset.single_le_sum (fun k _ => mul_nonneg hR.le (hB k).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
    have hDpow : R * B r / ε ^ r ≤ (D j / ε) ^ r := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (hDr.trans (le_self_pow₀ (hD j) (by simp [r]))) (pow_nonneg hε.le _)
    have hb' := hb r (a :: w) rfl hw hε hε' (normalizer_pos hε hε' o)
    have hp (v : Sph n) :
        (closedBall v (2 * ε)).indicator (fun _ => B r / ε ^ r / normalizer ε o) e =
          (closedBall e (2 * ε)).indicator (fun _ => B r / ε ^ r / normalizer ε o) v := by
      classical
      have he : e ∈ closedBall v (2 * ε) ↔ v ∈ closedBall e (2 * ε) := by
        simp [mem_closedBall, dist_comm e v]
      by_cases hv : v ∈ closedBall e (2 * ε) <;> simp [hv, he]
    have hsm := (smooth_siteKernel ε (normalizer ε o) (a :: w)).continuous
    constructor
    · have hcont := hsm.comp (continuous_const.prodMk continuous_subtype_val :
          Continuous (fun v : Sph n => ((e : Amb n), (v : Amb n))))
      exact (abs_integral_site_bound e o _ hcont r hε hε' (hB r) (hcap e ε hε hε')
        (hb' e)).trans hDpow
    · have hcont := hsm.comp (continuous_subtype_val.prodMk continuous_const :
          Continuous (fun v : Sph n => ((v : Amb n), (e : Amb n))))
      refine (abs_integral_site_bound e o _ hcont r hε hε' (hB r) (hcap e ε hε hε') ?_).trans hDpow
      exact fun v => (hb' v e).trans_eq (hp v)

private theorem product_bound {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ} {ε : ℝ}
    (o : Sph n) (w : List (KernelLetter ι n)) (q : Config ι n)
    (hB : ∀ x : ι,
      (∫ v, |siteKernel ε (normalizer ε o) (siteLetters x w) (q x, v)| ∂sphUnif n) ≤
        (D / ε) ^ (siteLetters x w).length ∧
      (∫ v, |siteKernel ε (normalizer ε o) (siteLetters x w) (v, q x)| ∂sphUnif n) ≤
        (D / ε) ^ (siteLetters x w).length) :
    (∫ v, |productKernel ε (normalizer ε o) w (ambientConfig q, ambientConfig v)|
        ∂productUnif ι n) ≤ D ^ w.length / ε ^ w.length ∧
    (∫ v, |productKernel ε (normalizer ε o) w (ambientConfig v, ambientConfig q)|
        ∂productUnif ι n) ≤ D ^ w.length / ε ^ w.length := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have hproduct (k : ι → Sph n → ℝ) (hk : ∀ x v, 0 ≤ k x v)
      (hi : ∀ x, (∫ v, k x v ∂sphUnif n) ≤ (D / ε) ^ (siteLetters x w).length) :
      (∫ v, ∏ x, k x (v x) ∂productUnif ι n) ≤ D ^ w.length / ε ^ w.length := by
    rw [productUnif, integral_fintype_prod_eq_prod k, ← div_pow, ← siteLetters_length_sum w,
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg (hk i)) (fun i _ => hi i)
  constructor
  · simpa only [productKernel, ambientConfig, Finset.abs_prod] using
      hproduct (fun x v => |siteKernel ε (normalizer ε o) (siteLetters x w) (q x, v)|)
        (fun _ _ => abs_nonneg _) (fun x => (hB x).1)
  · simpa only [productKernel, ambientConfig, Finset.abs_prod] using
      hproduct (fun x v => |siteKernel ε (normalizer ε o) (siteLetters x w) (v, q x)|)
        (fun _ _ => abs_nonneg _) (fun x => (hB x).2)

private theorem productKernel_support {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (o : Sph n) (w : List (KernelLetter ι n)) (hw : ∀ a ∈ w, ‖a.2‖ ≤ 1)
    (q v : Config ι n)
    (hnz : productKernel ε (normalizer ε o) w (ambientConfig q, ambientConfig v) ≠ 0) :
    ∀ x, dist (q x) (v x) ≤ 2 * ε := by
  intro x
  apply le_of_not_gt
  intro hd
  have hunit (A : Amb n →L[ℝ] Amb n) (ha : A ∈ siteLetters x w) : ‖A‖ ≤ 1 :=
    hw (x, A) (siteLetters_mem (x := x) (w := w) ha)
  have hz : siteKernel ε (normalizer ε o) (siteLetters x w)
      ((q x : Amb n), (v x : Amb n)) = 0 :=
    siteKernel_zero_of_dist_gt (n := n) (siteLetters x w) hunit (ε := ε)
      (N := normalizer ε o) hε hε' (normalizer_pos hε hε' o) (q x) (v x) hd
  exact hnz (productKernel_eq_zero (ε := ε) (N := normalizer ε o) w
    (ambientConfig q) (ambientConfig v) x hz)

end ZonalWeighted

open ZonalWeighted

private theorem zonalSmoothingWeighted_aux : ZonalSmoothingWeighted.Stmt := by
  intro n hn r
  obtain ⟨D, hD, hsite⟩ := site_bound n hn
  refine ⟨D r ^ r, pow_pos (zero_lt_one.trans_le (hD r)) _, ?_⟩
  intro ι E _ _ _ _ _ ε p K u F G hε hε' hp hK hui hu hratio hF hFM hG hG0 w hr hw
  obtain ⟨M, hM⟩ := hFM
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  let o : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, by
    simp⟩
  let k (qv : Config ι n × Config ι n) :=
    productKernel ε (normalizer ε o) w (ambientConfig qv.1, ambientConfig qv.2)
  have hc : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hk : Continuous k := (smooth_productKernel ε (normalizer ε o) w).continuous.comp
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  have hm (q : Config ι n) := product_bound o w q (fun x => hsite (siteLetters x w)
    (fun a ha => (hw _ (siteLetters_mem ha)).2) r (by
      rw [← hr, ← siteLetters_length_sum w]
      exact Finset.single_le_sum (f := fun i => (siteLetters i w).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
    hε hε' (q x) o)
  apply integral_rpow_kernel_le (productUnif ι n) k hk u hui hu F (rotWord w G ∘ ambientConfig)
    hF M hM (continuous_rotWord_trace w hG)
    (productKernel_representation hε hε' o F hF M hM G hG hG0 w hw)
    hp (div_pos (pow_pos (zero_lt_one.trans_le (hD r)) _) (pow_pos hε _)) (zero_le_one.trans hK)
  · intro q
    simpa only [k, hr] using (hm q).1
  · intro v
    simpa only [k, hr] using (hm v).2
  · intro q v h
    exact hratio q v (productKernel_support hε hε' o w (fun a ha => (hw a ha).2) q v h)

theorem ZonalSmoothingWeighted.proof : ZonalSmoothingWeighted.Stmt := zonalSmoothingWeighted_aux

end

end SigmaModel.Bg
