module

public import SigmaModel.Statements.Bg.Lp.OneStep
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Stationary one-step estimates

Proves `OneStep.Stmt` for the short-time and covariance estimates at L8087–L8091
and L8205–L8224. The generator convention is fixed at L219–L226.
-/

public section

open MeasureTheory Set

namespace SigmaModel.Bg.OneStep

variable {E : Type} [MeasurableSpace E] {μ : Measure E}
  {ν : ℝ → Measure (E × E)}

private theorem stepProbability [IsProbabilityMeasure μ] (law : TwoTimeLaw μ ν)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (ν t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    (law.fst t ht ▸ inferInstanceAs (IsProbabilityMeasure μ))

private theorem integral_fst (law : TwoTimeLaw μ ν) {t : ℝ} (ht : 0 ≤ t)
    {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
    (∫ z, f z.1 ∂ν t) = ∫ x, f x ∂μ := by
  rw [← integral_map measurable_fst.aemeasurable (law.fst t ht ▸ hf), law.fst t ht]

private theorem integral_snd (law : TwoTimeLaw μ ν) {t : ℝ} (ht : 0 ≤ t)
    {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
    (∫ z, f z.2 ∂ν t) = ∫ x, f x ∂μ := by
  rw [← integral_map measurable_snd.aemeasurable (law.snd t ht ▸ hf), law.snd t ht]

private theorem integral_diagonal_zero (law : TwoTimeLaw μ ν) {f : E × E → ℝ}
    (hf : Measurable f) (hzero : ∀ x, f (x, x) = 0) : ∫ z, f z ∂ν 0 = 0 := by
  have hdiag : Measurable (fun x : E => (x, x)) := measurable_id.prodMk measurable_id
  rw [law.zero, integral_map_of_stronglyMeasurable hdiag hf.stronglyMeasurable]
  simp [hzero]

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)

private theorem increment_bound {E : Type} {G : E → ℝ} {K : ℝ} (hG : ∀ x, |G x| ≤ K) (z : E × E) :
    |G z.2 - G z.1| ≤ 2 * K :=
  (abs_sub _ _).trans (by linarith [hG z.1, hG z.2])

private theorem derivative_upper {f df : ℝ → ℝ} {h B : ℝ} (hh : 0 ≤ h)
    (hDeriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt f (df t) (Ici 0) t)
    (hBound : ∀ t ∈ Icc 0 h, df t ≤ B) :
    ∀ t ∈ Icc 0 h, f t - f 0 ≤ B * t := by
  have hCont : ContinuousOn f (Icc 0 h) := fun t ht =>
    (hDeriv t ht).continuousWithinAt.mono fun _ hx => hx.1
  have hAt : ∀ t ∈ interior (Icc 0 h), HasDerivAt f (df t) t := by
    intro t ht
    rw [interior_Icc] at ht
    exact (hDeriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Ici_mem_nhds ht.1)
  intro t ht
  simpa only [sub_zero] using
    (convex_Icc (0 : ℝ) h).image_sub_le_mul_sub_of_deriv_le hCont
      (fun x hx => (hAt x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hAt x hx).deriv ▸ hBound x (interior_subset hx))
      0 (left_mem_Icc.mpr hh) t ht ht.1

private theorem power_mul_le (n : ℕ) (hn : 1 ≤ n) {x y L : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L) :
    x ^ (n - 1) * y ≤ x ^ n / L + L ^ (n - 1) * y ^ n := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rcases le_total x (L * y) with h | h
  · calc
      x ^ (n - 1) * y ≤ (L * y) ^ (n - 1) * y := by gcongr
      _ = L ^ (n - 1) * y ^ n := by rw [mul_pow, mul_assoc, ← pow_succ, hn']
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hy' : y ≤ x / L := (le_div_iff₀ hL).2 (by simpa [mul_comm] using h)
    calc
      x ^ (n - 1) * y ≤ x ^ (n - 1) * (x / L) := by gcongr
      _ = x ^ n / L := by rw [← mul_div_assoc, ← pow_succ, hn']
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private theorem derivative_abs {f df : ℝ → ℝ} {h B : ℝ} (hh : 0 ≤ h)
    (hDeriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt f (df t) (Ici 0) t)
    (hBound : ∀ t ∈ Icc 0 h, |df t| ≤ B) :
    |f h - f 0| ≤ B * h := by
  have ht := right_mem_Icc.mpr hh
  refine abs_le.mpr ⟨?_, derivative_upper hh hDeriv
    (fun t ht => (le_abs_self _).trans (hBound t ht)) h ht⟩
  have hneg := derivative_upper hh (fun t ht => (hDeriv t ht).neg)
    (fun t ht => (neg_le_abs _).trans (hBound t ht)) h ht
  simp only [Pi.neg_apply] at hneg
  linarith

private theorem derivative_le_affine {f df : ℝ → ℝ} {h B : ℝ} (hh : 0 < h)
    (hDeriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt f (df t) (Ici 0) t) (hzero : f 0 = 0)
    (hB : 0 ≤ B) (hBound : ∀ t ∈ Icc 0 h, df t ≤ f t / (2 * h) + B) : f h ≤ 2 * h * B := by
  have hCont : ContinuousOn f (Icc 0 h) := fun t ht =>
    (hDeriv t ht).continuousWithinAt.mono fun _ hx => hx.1
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hh.le⟩ hCont
  have hsmax' : ∀ t ∈ Icc 0 h, f t ≤ f s := fun t ht => hsmax ht
  have hs0 : 0 ≤ f s := hzero ▸ hsmax' 0 (left_mem_Icc.mpr hh.le)
  have hSlope : 0 ≤ f s / (2 * h) + B := by positivity
  have hup := derivative_upper (B := f s / (2 * h) + B) hh.le hDeriv
    (fun t ht => (hBound t ht).trans
      (add_le_add_left (div_le_div_of_nonneg_right (hsmax' t ht) (show 0 ≤ 2 * h by positivity)) B))
    s hs
  rw [hzero, sub_zero] at hup
  have hscale : (f s / (2 * h) + B) * h = f s / 2 + B * h := by
    field_simp
  have := hup.trans ((mul_le_mul_of_nonneg_left hs.2 hSlope).trans_eq hscale)
  exact (hsmax' h (right_mem_Icc.mpr hh.le)).trans (by linarith)

private theorem moment_integrand_le (m : ℕ) (hm : 1 ≤ m) {x a b D L : ℝ}
    (ha : 0 ≤ a) (hb : |b| ≤ D) (hL : 0 < L) :
    (2 * m : ℝ) * x ^ (2 * m - 1) * b +
        (2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 2) * a ≤
      (2 * m : ℝ) ^ 2 * (x ^ (2 * m) / L) +
        (2 * m : ℝ) * L ^ (2 * m - 1) * D ^ (2 * m) +
        (2 * m : ℝ) * (2 * m - 1) * L ^ (m - 1) * a ^ m := by
  have hEven : |x| ^ (2 * m) = x ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
  have hDrift : x ^ (2 * m - 1) * b ≤ x ^ (2 * m) / L + L ^ (2 * m - 1) * D ^ (2 * m) := by
    calc
      _ ≤ |x| ^ (2 * m - 1) * D := by
        rw [← abs_pow]
        exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      _ ≤ _ := by
        rw [← hEven]
        exact power_mul_le (2 * m) (by omega) (abs_nonneg _) ((abs_nonneg _).trans hb) hL
  have hEnergy : x ^ (2 * m - 2) * a ≤ x ^ (2 * m) / L + L ^ (m - 1) * a ^ m := by
    rw [show 2 * m - 2 = 2 * (m - 1) by omega, pow_mul, pow_mul]
    exact power_mul_le m hm (sq_nonneg _) ha hL
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hCoeff : 0 ≤ (2 * m : ℝ) * (2 * m - 1) :=
    mul_nonneg (by positivity) (by linarith)
  have hd := mul_le_mul_of_nonneg_left hDrift (show 0 ≤ (2 * m : ℝ) by positivity)
  have he := mul_le_mul_of_nonneg_left hEnergy hCoeff
  convert add_le_add hd he using 1 <;> ring

private theorem moment_slope [IsProbabilityMeasure μ]
    {G a b : E → ℝ} {K D L t : ℝ} {m : ℕ} (hm : 1 ≤ m) (hL : 0 < L)
    (law : TwoTimeLaw μ ν) (hG : Measurable G) (ha : Measurable a) (hb : Measurable b)
    (bounds : ∀ x, |G x| ≤ K ∧ 0 ≤ a x ∧ a x ≤ K ∧ |b x| ≤ D) (ht : 0 ≤ t) :
    (∫ z, (2 * m : ℝ) * (G z.2 - G z.1) ^ (2 * m - 1) * b z.2 +
        (2 * m : ℝ) * (2 * m - 1) * (G z.2 - G z.1) ^ (2 * m - 2) * a z.2 ∂ν t) ≤
      ((2 * m : ℝ) ^ 2 / L) * (∫ z, (G z.2 - G z.1) ^ (2 * m) ∂ν t) +
        (2 * m : ℝ) * L ^ (2 * m - 1) * D ^ (2 * m) +
        (2 * m : ℝ) * (2 * m - 1) * L ^ (m - 1) * (∫ x, a x ^ m ∂μ) := by
  let := stepProbability law ht
  let δ : E × E → ℝ := fun z => G z.2 - G z.1
  have hδ : Measurable δ := (hG.comp measurable_snd).sub (hG.comp measurable_fst)
  have hδbound (k : ℕ) (z : E × E) : |δ z ^ k| ≤ (2 * K) ^ k := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (increment_bound (fun x => (bounds x).1) z) k
  have iδ (k : ℕ) : Integrable (fun z => δ z ^ k) (ν t) :=
    integrable_bounded (hδ.pow_const k) (hδbound k)
  have iA : Integrable (fun z => a z.2 ^ m) (ν t) := by
    refine integrable_bounded ((ha.comp measurable_snd).pow_const m) (B := K ^ m) fun z => ?_
    rw [abs_pow, abs_of_nonneg (bounds z.2).2.1]
    exact pow_le_pow_left₀ (bounds z.2).2.1 (bounds z.2).2.2.1 m
  have iDrift : Integrable (fun z => δ z ^ (2 * m - 1) * b z.2) (ν t) := by
    rw [show (fun z => δ z ^ (2 * m - 1) * b z.2) = fun z => b z.2 * δ z ^ (2 * m - 1) from
      funext fun _ => mul_comm _ _]
    exact (iδ (2 * m - 1)).bdd_mul (c := D) (hb.comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          simpa only [Function.comp_apply, Real.norm_eq_abs] using (bounds z.2).2.2.2)
  have iEnergy : Integrable (fun z => δ z ^ (2 * m - 2) * a z.2) (ν t) := by
    rw [show (fun z => δ z ^ (2 * m - 2) * a z.2) = fun z => a z.2 * δ z ^ (2 * m - 2) from
      funext fun _ => mul_comm _ _]
    exact (iδ (2 * m - 2)).bdd_mul (c := K) (ha.comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (bounds z.2).2.1] using (bounds z.2).2.2.1)
  let n : ℝ := 2 * m
  let A : ℝ := n * L ^ (2 * m - 1) * D ^ (2 * m)
  let B : ℝ := n * (n - 1) * L ^ (m - 1)
  have i1 : Integrable (fun z => (n ^ 2 / L) * δ z ^ (2 * m)) (ν t) :=
    (iδ _).const_mul _
  have i2 : Integrable (fun _ : E × E => A) (ν t) := integrable_const _
  have i3 : Integrable (fun z => B * a z.2 ^ m) (ν t) := iA.const_mul _
  calc
    _ ≤ ∫ z, ((n ^ 2 / L) * δ z ^ (2 * m) + A + B * a z.2 ^ m) ∂ν t := by
      refine integral_mono ?_ ((i1.add i2).add i3) fun z => ?_
      · convert (iDrift.const_mul n).add (iEnergy.const_mul (n * (n - 1))) using 1
        funext z
        simp only [Pi.add_apply, n, δ, mul_assoc]
      simpa only [n, A, B, div_mul_eq_mul_div, mul_div_assoc] using
        moment_integrand_le m hm (bounds z.2).2.1 (bounds z.2).2.2.2 hL (x := δ z)
    _ = _ := by
      have e1 := integral_add (i1.add i2) i3
      have e2 := integral_add i1 i2
      simp only [Pi.add_apply] at e1 e2
      rw [e1, e2]
      simp [n, A, B, δ, integral_const_mul,
        integral_snd law ht (ha.pow_const m).aestronglyMeasurable]

private theorem moment_bound : MomentBound := by
  intro m hm
  let n : ℝ := 2 * m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; linarith
  have hn' : 0 ≤ n - 1 := by dsimp [n]; linarith
  let c : ℝ := 2 * n ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let cDrift : ℝ := 2 * n * c ^ (2 * m - 1)
  let cEnergy : ℝ := 2 * n * (n - 1) * c ^ (m - 1)
  refine ⟨max cEnergy cDrift, (show 0 < cDrift by dsimp [cDrift]; positivity).trans_le
    (le_max_right _ _), ?_⟩
  intro E _ μ _ ν G a b K D law hG ha hb bounds hD hgen h hh
  let F : ℝ → ℝ := fun t => ∫ z, (G z.2 - G z.1) ^ (2 * m) ∂ν t
  have hMeas : Measurable fun z : E × E => (G z.2 - G z.1) ^ (2 * m) :=
    ((hG.comp measurable_snd).sub (hG.comp measurable_fst)).pow_const _
  have hzero : F 0 = 0 :=
    integral_diagonal_zero law hMeas (fun x => by simp [show 2 * m ≠ 0 by omega])
  change F h ≤ _
  rcases hh.eq_or_lt with rfl | hh
  · simp [hzero, show m ≠ 0 by omega]
  let L : ℝ := c * h
  have hL : 0 < L := mul_pos hc hh
  let A : ℝ := ∫ x, a x ^ m ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => pow_nonneg (bounds x).2.1 _
  let B : ℝ := n * L ^ (2 * m - 1) * D ^ (2 * m) + n * (n - 1) * L ^ (m - 1) * A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let dF : ℝ → ℝ := fun t =>
    ∫ z, n * (G z.2 - G z.1) ^ (2 * m - 1) * b z.2 +
      n * (n - 1) * (G z.2 - G z.1) ^ (2 * m - 2) * a z.2 ∂ν t
  have hDeriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt F (dF t) (Ici 0) t := by
    intro t ht
    simpa only [F, dF, n, Nat.cast_mul, Nat.cast_ofNat, one_mul] using
      hgen (2 * m) (by omega) le_rfl (fun _ => 1) measurable_const (by simp) t ht.1
  have hscale : n ^ 2 / L = (2 * h)⁻¹ := by
    dsimp [L, c]
    field_simp
  have hBound : ∀ t ∈ Icc 0 h, dF t ≤ F t / (2 * h) + B := by
    intro t ht
    have hs := moment_slope hm hL law hG ha hb bounds ht.1
    change dF t ≤ (n ^ 2 / L) * F t + n * L ^ (2 * m - 1) * D ^ (2 * m) +
      n * (n - 1) * L ^ (m - 1) * A at hs
    rw [hscale, ← div_eq_inv_mul, add_assoc] at hs
    exact hs
  have hEst := derivative_le_affine hh hDeriv hzero hB hBound
  have hExp (k : ℕ) (hk : 1 ≤ k) : h * h ^ (k - 1) = h ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  calc
    F h ≤ 2 * h * B := hEst
    _ = cEnergy * h ^ m * A + cDrift * h ^ (2 * m) * D ^ (2 * m) := by
      dsimp only [B, L, cEnergy, cDrift]
      simp only [mul_pow]
      rw [← hExp m hm, ← hExp (2 * m) (by omega)]
      ring
    _ ≤ _ := by gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _

private theorem abs_integral_le_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ᵐ x ∂P, |f x| ≤ g x) : |∫ x, f x ∂P| ≤ ∫ x, g x ∂P :=
  abs_integral_le_integral_abs.trans (integral_mono_ae hf.abs hg h)

private theorem weighted_first_moment [IsProbabilityMeasure μ]
    {G b a w : E → ℝ} {D h : ℝ} (law : TwoTimeLaw μ ν)
    (hG : Measurable G) (hb : Measurable b) (hD : 0 ≤ D) (hbD : ∀ x, |b x| ≤ D)
    (hgen : GeneratorPowers ν G a b 2) (hh : 0 ≤ h)
    (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1) :
    |∫ z, w z.1 * (G z.2 - G z.1) ∂ν h| ≤ h * D * (∫ x, |w x| ∂μ) := by
  let F : ℝ → ℝ := fun t => ∫ z, w z.1 * (G z.2 - G z.1) ∂ν t
  let dF : ℝ → ℝ := fun t => ∫ z, w z.1 * b z.2 ∂ν t
  have hMeas := (hw.comp measurable_fst).mul
    ((hG.comp measurable_snd).sub (hG.comp measurable_fst))
  have hzero : F 0 = 0 := integral_diagonal_zero law hMeas (fun x => by simp)
  have hDeriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt F (dF t) (Ici 0) t := by
    intro t ht
    simpa [F, dF] using hgen 1 le_rfl (by decide) w hw hw1 t ht.1
  have hSlope : ∀ t ∈ Icc 0 h, |dF t| ≤ D * (∫ x, |w x| ∂μ) := by
    intro t ht
    let := stepProbability law ht.1
    have hpt (z : E × E) : |w z.1 * b z.2| ≤ D * |w z.1| := by
      rw [abs_mul, mul_comm D]
      gcongr
      exact hbD z.2
    have hwi : Integrable (fun z => |w z.1|) (ν t) :=
      (integrable_bounded (hw.comp measurable_fst) fun z => hw1 z.1).abs
    have hfi : Integrable (fun z => w z.1 * b z.2) (ν t) := by
      refine integrable_bounded ((hw.comp measurable_fst).mul (hb.comp measurable_snd))
        (B := D) fun z => (hpt z).trans ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw1 z.1) hD
    have hle := abs_integral_le_of_ae hfi (hwi.const_mul D)
      (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, integral_fst law ht.1 (f := fun x => |w x|)
      (continuous_abs.measurable.comp hw).aestronglyMeasurable] at hle
    exact hle
  have hEst := derivative_abs hh hDeriv hSlope
  rw [hzero, sub_zero] at hEst
  simpa only [F, mul_right_comm D, mul_comm h] using hEst

private theorem conditional_mean_bound [IsProbabilityMeasure μ]
    {G a b d : E → ℝ} {D h : ℝ} (law : TwoTimeLaw μ ν)
    (hG : Measurable G) (hb : Measurable b) (hD : 0 ≤ D) (hbD : ∀ x, |b x| ≤ D)
    (hgen : GeneratorPowers ν G a b 2) (hh : 0 ≤ h) (hd : Integrable d μ)
    (hmean : ∀ w : E → ℝ, Measurable w → (∀ x, |w x| ≤ 1) →
      (∫ z, w z.1 * (G z.2 - G z.1) ∂ν h) = ∫ x, w x * d x ∂μ) :
    ∀ᵐ x ∂μ, |d x| ≤ h * D := by
  classical
  have hsets (s : Set E) (hs : MeasurableSet s) :
      |∫ x in s, d x ∂μ| ≤ ∫ _ in s, h * D ∂μ := by
    let w : E → ℝ := s.indicator (fun _ => 1)
    have hw : Measurable w := measurable_const.indicator hs
    have hw1 (x : E) : |w x| ≤ 1 := by by_cases hx : x ∈ s <;> simp [w, hx]
    have hwd : (fun x => w x * d x) = s.indicator d := by
      funext x
      by_cases hx : x ∈ s <;> simp [w, hx]
    have hwabs : (fun x => |w x|) = w := by
      funext x
      by_cases hx : x ∈ s <;> simp [w, hx]
    have he := weighted_first_moment law hG hb hD hbD hgen hh hw hw1
    rw [hmean w hw hw1, hwd, integral_indicator hs, hwabs] at he
    change _ ≤ h * D * (∫ x, s.indicator (fun _ => 1) x ∂μ) at he
    rw [integral_indicator hs] at he
    simpa only [integral_const, smul_eq_mul, mul_one, one_mul, mul_comm] using he
  have hUpper : d ≤ᵐ[μ] fun _ => h * D :=
    ae_le_of_forall_setIntegral_le hd (integrable_const _) fun s hs _ =>
      (le_abs_self _).trans (hsets s hs)
  have hLower : (fun _ => -(h * D)) ≤ᵐ[μ] d := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hd fun s hs _ => ?_
    rw [integral_neg]
    exact (abs_le.mp (hsets s hs)).1
  filter_upwards [hLower, hUpper] with x h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

private theorem increment_l1 [IsProbabilityMeasure μ]
    {G a b : E → ℝ} {K D C h : ℝ}
    (law : TwoTimeLaw μ ν) (hG : Measurable G) (ha : Measurable a)
    (bounds : ∀ x, |G x| ≤ K ∧ 0 ≤ a x ∧ a x ≤ K ∧ |b x| ≤ D)
    (hD : 0 ≤ D) (hC : 0 < C)
    (hMoment : ∀ t, 0 ≤ t → (∫ z, (G z.2 - G z.1) ^ 2 ∂ν t) ≤
      C * t * (∫ x, a x ∂μ) + C * t ^ 2 * D ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    (∫ z, |G z.2 - G z.1| ∂ν t) ≤ Real.sqrt C * (Real.sqrt (h * K) + h * D) := by
  let := stepProbability law ht.1
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have hK : 0 ≤ K := (bounds x).2.1.trans (bounds x).2.2.1
  have hh : 0 ≤ h := ht.1.trans ht.2
  let δ : E × E → ℝ := fun z => G z.2 - G z.1
  have hδ : Measurable δ := (hG.comp measurable_snd).sub (hG.comp measurable_fst)
  have hδb := increment_bound (fun x => (bounds x).1)
  have iδ : Integrable δ (ν t) := integrable_bounded hδ hδb
  have iδ2 : Integrable (fun z => δ z ^ 2) (ν t) := by
    refine integrable_bounded (hδ.pow_const 2) (B := (2 * K) ^ 2) fun z => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hδb z) 2
  have hSquare :
      (∫ z, |δ z| ∂ν t) ^ 2 ≤ ∫ z, δ z ^ 2 ∂ν t := by
    have hi : Integrable ((fun x : ℝ => x ^ 2) ∘ fun z => |δ z|) (ν t) := by
      simpa only [Function.comp_def, sq_abs] using iδ2
    simpa only [sq_abs] using (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
      (by fun_prop) isClosed_Ici (Filter.Eventually.of_forall fun z => abs_nonneg (δ z))
      iδ.abs hi
  have haInt : Integrable a μ := integrable_bounded ha fun x => by
    rw [abs_of_nonneg (bounds x).2.1]
    exact (bounds x).2.2.1
  have haK : (∫ x, a x ∂μ) ≤ K := by
    simpa using integral_mono haInt (integrable_const K) (fun x => (bounds x).2.2.1)
  have ha0 : 0 ≤ ∫ x, a x ∂μ := integral_nonneg fun x => (bounds x).2.1
  have ht0 := ht.1
  have hth := ht.2
  have hEst :
      (∫ z, δ z ^ 2 ∂ν t) ≤ C * (h * K + (h * D) ^ 2) := by
    calc
      _ ≤ C * t * (∫ x, a x ∂μ) + C * t ^ 2 * D ^ 2 := hMoment t ht.1
      _ ≤ C * h * K + C * h ^ 2 * D ^ 2 := by gcongr
      _ = _ := by ring
  have hFinal : C * (h * K + (h * D) ^ 2) ≤ (Real.sqrt C * (Real.sqrt (h * K) + h * D)) ^ 2 := by
    rw [mul_pow (Real.sqrt C), Real.sq_sqrt hC.le]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    nlinarith [Real.sq_sqrt (mul_nonneg hh hK),
      mul_nonneg (Real.sqrt_nonneg (h * K)) (mul_nonneg hh hD)]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    (hSquare.trans (hEst.trans hFinal))

private theorem abs_mul_le_bounds {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem raw_covariance_slope [IsProbabilityMeasure μ]
    {G a b w : E → ℝ} {K D ε R t : ℝ} (law : TwoTimeLaw μ ν) (ht : 0 ≤ t)
    (hG : Measurable G) (ha : Measurable a) (hb : Measurable b)
    (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1)
    (bounds : ∀ x, |G x| ≤ K ∧ 0 ≤ a x ∧ a x ≤ K ∧ |b x| ≤ D)
    (hOsc : (∫ z, |a z.2 - a z.1| ∂ν t) ≤ ε)
    (hAbs : (∫ z, |G z.2 - G z.1| ∂ν t) ≤ R) :
    |(∫ z, w z.1 * (2 * (G z.2 - G z.1) * b z.2 + 2 * a z.2) ∂ν t) -
        2 * (∫ x, w x * a x ∂μ)| ≤ 2 * ε + 2 * D * R := by
  let := stepProbability law ht
  let δ : E × E → ℝ := fun z => G z.2 - G z.1
  let α : E × E → ℝ := fun z => a z.2 - a z.1
  have hδ : Measurable δ := (hG.comp measurable_snd).sub (hG.comp measurable_fst)
  have hα : Measurable α := (ha.comp measurable_snd).sub (ha.comp measurable_fst)
  have hW := hw.comp (measurable_fst : Measurable (Prod.fst : E × E → E))
  have hδb := increment_bound fun x => (bounds x).1
  have haK (x : E) : |a x| ≤ K := by
    rw [abs_of_nonneg (bounds x).2.1]
    exact (bounds x).2.2.1
  have hαb := increment_bound haK
  have iδ : Integrable δ (ν t) := integrable_bounded hδ hδb
  have iα : Integrable α (ν t) := integrable_bounded hα hαb
  have hDrift (z : E × E) : |2 * δ z * b z.2| ≤ 2 * |δ z| * D :=
    abs_mul_le_bounds (abs_mul_le_bounds (abs_of_nonneg (by positivity)).le le_rfl)
      (bounds z.2).2.2.2
  have iRaw : Integrable (fun z => w z.1 * (2 * δ z * b z.2 + 2 * a z.2)) (ν t) := by
    refine integrable_bounded (hW.mul (((measurable_const.mul hδ).mul
      (hb.comp measurable_snd)).add (measurable_const.mul (ha.comp measurable_snd))))
      (B := 2 * (2 * K) * D + 2 * K) fun z => ?_
    have hb0 := (abs_nonneg _).trans (bounds z.2).2.2.2
    have h1 : |2 * δ z * b z.2| ≤ 2 * (2 * K) * D := (hDrift z).trans (by gcongr; exact hδb z)
    have h2 : |2 * a z.2| ≤ 2 * K :=
      abs_mul_le_bounds (abs_of_nonneg (by positivity)).le (haK _)
    simpa only [one_mul] using abs_mul_le_bounds (hw1 z.1)
      ((abs_add_le _ _).trans (add_le_add h1 h2))
  have iBase : Integrable (fun z => 2 * (w z.1 * a z.1)) (ν t) := by
    refine (integrable_bounded (hW.mul (ha.comp measurable_fst)) (B := K) fun z => ?_).const_mul 2
    change |w z.1 * a z.1| ≤ K
    simpa only [one_mul] using abs_mul_le_bounds (hw1 z.1) (haK _)
  have hBase : (∫ z, 2 * (w z.1 * a z.1) ∂ν t) = 2 * ∫ x, w x * a x ∂μ := by
    rw [integral_const_mul,
      integral_fst law ht (f := fun x => w x * a x) (hw.mul ha).aestronglyMeasurable]
  have hPoint (z : E × E) :
      |w z.1 * (2 * δ z * b z.2 + 2 * a z.2) - 2 * (w z.1 * a z.1)| ≤
        2 * D * |δ z| + 2 * |α z| := by
    rw [show w z.1 * (2 * δ z * b z.2 + 2 * a z.2) - 2 * (w z.1 * a z.1) =
      w z.1 * (2 * δ z * b z.2 + 2 * α z) by dsimp only [α]; ring]
    have hE : |2 * α z| ≤ 2 * |α z| :=
      abs_mul_le_bounds (abs_of_nonneg (by positivity)).le le_rfl
    have hD' : |2 * δ z * b z.2| ≤ 2 * D * |δ z| := by
      simpa only [mul_right_comm] using hDrift z
    simpa only [one_mul] using abs_mul_le_bounds (hw1 z.1)
      ((abs_add_le _ _).trans (add_le_add hD' hE))
  have hi := ((iδ.abs.const_mul (2 * D)).add (iα.abs.const_mul 2))
  have hEst := abs_integral_le_of_ae (iRaw.sub iBase) hi (Filter.Eventually.of_forall hPoint)
  have e := integral_add (iδ.abs.const_mul (2 * D)) (iα.abs.const_mul 2)
  simp only [Pi.sub_apply, Pi.add_apply] at hEst
  rw [integral_sub iRaw iBase, hBase, e, integral_const_mul, integral_const_mul] at hEst
  exact hEst.trans (by
    have hD : 0 ≤ D := by
      obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
      exact (abs_nonneg _).trans (bounds x).2.2.2
    linarith [mul_le_mul_of_nonneg_left hAbs (show 0 ≤ 2 * D by positivity)])

private theorem raw_covariance [IsProbabilityMeasure μ]
    {G a b w : E → ℝ} {K D ε R h : ℝ} (law : TwoTimeLaw μ ν) (hh : 0 < h)
    (hG : Measurable G) (ha : Measurable a) (hb : Measurable b)
    (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1)
    (bounds : ∀ x, |G x| ≤ K ∧ 0 ≤ a x ∧ a x ≤ K ∧ |b x| ≤ D)
    (hgen : GeneratorPowers ν G a b 2)
    (hOsc : ∀ t ∈ Icc 0 h, (∫ z, |a z.2 - a z.1| ∂ν t) ≤ ε)
    (hAbs : ∀ t ∈ Icc 0 h, (∫ z, |G z.2 - G z.1| ∂ν t) ≤ R) :
    |(∫ z, w z.1 * (G z.2 - G z.1) ^ 2 ∂ν h) / h - 2 * (∫ x, w x * a x ∂μ)| ≤
      2 * ε + 2 * D * R := by
  let Q : ℝ := 2 * ∫ x, w x * a x ∂μ
  let F : ℝ → ℝ := fun t => ∫ z, w z.1 * (G z.2 - G z.1) ^ 2 ∂ν t
  let dF : ℝ → ℝ := fun t => ∫ z, w z.1 * (2 * (G z.2 - G z.1) * b z.2 + 2 * a z.2) ∂ν t
  have hMeas := (hw.comp measurable_fst).mul
    (((hG.comp measurable_snd).sub (hG.comp measurable_fst)).pow_const 2)
  have hzero : F 0 = 0 := integral_diagonal_zero law hMeas (fun x => by simp)
  have hDeriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt F (dF t) (Ici 0) t := by
    intro t ht
    simpa [F, dF, show (2 : ℝ) - 1 = 1 by norm_num] using
      hgen 2 (by decide) le_rfl w hw hw1 t ht.1
  have hDeriv' (t : ℝ) (ht : t ∈ Icc 0 h) :
      HasDerivWithinAt (fun t => F t - Q * t) (dF t - Q) (Ici 0) t := by
    have hLinear : HasDerivWithinAt (fun t => Q * t) Q (Ici 0) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul Q).hasDerivWithinAt
    exact (hDeriv t ht).sub hLinear
  have hSlope (t : ℝ) (ht : t ∈ Icc 0 h) : |dF t - Q| ≤ 2 * ε + 2 * D * R :=
    raw_covariance_slope law ht.1 hG ha hb hw hw1 bounds (hOsc t ht) (hAbs t ht)
  have he := derivative_abs hh.le hDeriv' hSlope
  rw [hzero, mul_zero, sub_zero, sub_zero] at he
  have hEq : F h / h - Q = (F h - Q * h) / h := by
    field_simp
  change |F h / h - Q| ≤ _
  rw [hEq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact he

private theorem centering_covariance [IsProbabilityMeasure μ]
    {G d w : E → ℝ} {K D R h : ℝ} (law : TwoTimeLaw μ ν) (hh : 0 < h) (hD : 0 ≤ D)
    (hG : Measurable G) (hGK : ∀ x, |G x| ≤ K) (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1)
    (hd : Integrable d μ) (hdB : ∀ᵐ x ∂μ, |d x| ≤ h * D)
    (hAbs : (∫ z, |G z.2 - G z.1| ∂ν h) ≤ R) :
    |(∫ z, w z.1 * (G z.2 - G z.1 - d z.1) ^ 2 ∂ν h) / h -
        (∫ z, w z.1 * (G z.2 - G z.1) ^ 2 ∂ν h) / h| ≤ 2 * D * R + h * D ^ 2 := by
  let := stepProbability law hh.le
  let δ : E × E → ℝ := fun z => G z.2 - G z.1
  let c : E × E → ℝ := fun z => d z.1
  let u : E × E → ℝ := fun z => w z.1 * (δ z - c z) ^ 2
  let v : E × E → ℝ := fun z => w z.1 * δ z ^ 2
  have hδ : Measurable δ := (hG.comp measurable_snd).sub (hG.comp measurable_fst)
  have hW := hw.comp (measurable_fst : Measurable (Prod.fst : E × E → E))
  have hδb := increment_bound hGK
  have iδ : Integrable δ (ν h) := integrable_bounded hδ hδb
  have hdc : Integrable d (Measure.map Prod.fst (ν h)) := by rw [law.fst h hh.le]; exact hd
  have hc : Integrable c (ν h) := hdc.comp_measurable measurable_fst
  have hdB' : ∀ᵐ z ∂ν h, |c z| ≤ h * D := by
    apply ae_of_ae_map (p := fun x => |d x| ≤ h * D) measurable_fst.aemeasurable
    rw [law.fst h hh.le]
    exact hdB
  have iRaw : Integrable v (ν h) := by
    refine integrable_bounded (hW.mul (hδ.pow_const 2)) (B := (2 * K) ^ 2) fun z => ?_
    have hpow : |δ z ^ 2| ≤ (2 * K) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hδb z) 2
    simpa only [v, one_mul] using abs_mul_le_bounds (hw1 z.1) hpow
  have iCentered : Integrable u (ν h) := by
    have hdiff : AEStronglyMeasurable (fun z => δ z - c z) (ν h) :=
      hδ.aestronglyMeasurable.sub hc.aestronglyMeasurable
    have hu : AEStronglyMeasurable u (ν h) := by
      rw [show u = (w ∘ Prod.fst) * ((fun z => δ z - c z) * (fun z => δ z - c z)) by
        funext z
        simp only [u, pow_two, Pi.mul_apply, Function.comp_apply]]
      exact hW.aestronglyMeasurable.mul (hdiff.mul hdiff)
    refine Integrable.of_bound hu ((2 * K + h * D) ^ 2) ?_
    filter_upwards [hdB'] with z hz
    have hpow : |(δ z - c z) ^ 2| ≤ (2 * K + h * D) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hδb z) hz)) 2
    simpa only [u, Real.norm_eq_abs, one_mul] using abs_mul_le_bounds (hw1 z.1) hpow
  have hpt : ∀ᵐ z ∂ν h, |u z - v z| ≤ (2 * (h * D)) * |δ z| + (h * D) ^ 2 := by
    filter_upwards [hdB'] with z hz
    have heq : u z - v z = w z.1 * (-(2 * c z * δ z) + c z ^ 2) := by
      dsimp only [u, v]
      ring
    rw [heq]
    have hprod : |2 * c z * δ z| ≤ (2 * (h * D)) * |δ z| :=
      abs_mul_le_bounds (abs_mul_le_bounds (abs_of_nonneg (by positivity)).le hz) le_rfl
    have hpow : |c z ^ 2| ≤ (h * D) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have hneg : |-(2 * c z * δ z)| ≤ (2 * (h * D)) * |δ z| := by
      rw [abs_neg]
      exact hprod
    have hsum := (abs_add_le (-(2 * c z * δ z)) (c z ^ 2)).trans (add_le_add hneg hpow)
    simpa only [one_mul] using abs_mul_le_bounds (hw1 z.1) hsum
  have i1 := iδ.abs.const_mul (2 * (h * D))
  have i2 : Integrable (fun _ : E × E => (h * D) ^ 2) (ν h) := integrable_const _
  have hEst := abs_integral_le_of_ae (iCentered.sub iRaw) (i1.add i2) hpt
  have heq := integral_add i1 i2
  simp only [Pi.sub_apply, Pi.add_apply] at hEst
  rw [integral_sub iCentered iRaw, heq, integral_const_mul] at hEst
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hEst
  change |(∫ z, u z ∂ν h) / h - (∫ z, v z ∂ν h) / h| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  calc
    _ ≤ (2 * (h * D)) * (∫ z, |δ z| ∂ν h) + (h * D) ^ 2 := hEst
    _ ≤ (2 * (h * D)) * R + (h * D) ^ 2 := by gcongr
    _ = _ := by ring

private theorem covariance_bound : CovarianceBound := by
  obtain ⟨C₀, hC₀, hMoment⟩ := moment_bound 1 le_rfl
  let c := Real.sqrt C₀
  let C := 4 * c + 1
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro E _ μ _ ν G a b d K D h ε law hG ha hb bounds hD hh _ hgen hd hOsc hmean
  have hdB := conditional_mean_bound law hG hb hD (fun x => (bounds x).2.2.2)
    hgen hh.le hd hmean
  let R := c * (Real.sqrt (h * K) + h * D)
  have hAbs (t : ℝ) (ht : t ∈ Icc 0 h) :
      (∫ z, |G z.2 - G z.1| ∂ν t) ≤ R := by
    refine increment_l1 law hG ha bounds hD hC₀ (fun t ht => ?_) ht
    simpa using hMoment E μ ν G a b K D law hG ha hb bounds hD hgen t ht
  refine ⟨hdB, ?_⟩
  intro w hw hw1
  have hRaw := raw_covariance law hh hG ha hb hw hw1 bounds hgen hOsc hAbs
  have hCenter := centering_covariance law hh hD hG (fun x => (bounds x).1)
    hw hw1 hd hdB (hAbs h (right_mem_Icc.mpr hh.le))
  let F := (∫ z, w z.1 * (G z.2 - G z.1 - d z.1) ^ 2 ∂ν h) / h
  let B := (∫ z, w z.1 * (G z.2 - G z.1) ^ 2 ∂ν h) / h
  let A := 2 * (∫ x, w x * a x ∂μ)
  calc
    |F - A| ≤ |F - B| + |B - A| := abs_sub_le _ _ _
    _ ≤ (2 * D * R + h * D ^ 2) + (2 * ε + 2 * D * R) := add_le_add hCenter hRaw
    _ ≤ 2 * ε + C * D * Real.sqrt (h * K) + C * h * D ^ 2 := by
      dsimp only [C, R]
      nlinarith [mul_nonneg hD (Real.sqrt_nonneg (h * K))]

end SigmaModel.Bg.OneStep

namespace SigmaModel

theorem Bg.OneStep.proof : Bg.OneStep.Stmt :=
  ⟨Bg.OneStep.moment_bound, Bg.OneStep.covariance_bound⟩

end SigmaModel
