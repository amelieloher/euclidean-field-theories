module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# DiskCovariance: global test functions on a product of balls (P2:L2784–2798)

A smooth function on a finite product of balls which is bounded with bounded site gradients
is, near every point of the product, eventually equal to a sequence of compactly supported
smooth functions with the same bound and site gradients bounded uniformly in the sequence.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SigmaModel.DiskCovariance

/-- A smooth radial retraction into a ball, the identity on a smaller ball, with a
derivative bound independent of the two radii. -/
theorem exists_retraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ δ : ℝ} (hδ : 0 < δ) (h : 2*δ < ρ) :
    ∃ φ : E → E, ContDiff ℝ (↑(⊤ : ENat)) φ ∧ (∀ v, ‖φ v‖ ≤ ρ - δ) ∧
      (∀ v, ‖v‖ < ρ - 2*δ → φ =ᶠ[𝓝 v] id) ∧ ∀ v, ‖fderiv ℝ φ v‖ ≤ 2 := by
  set ψ : ℝ → ℝ := fun s => Real.smoothTransition ((ρ - δ - s)/δ) with hψ
  have hψs : ContDiff ℝ (↑(⊤ : ENat)) ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)
  have hψc : Continuous ψ := hψs.continuous
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => Real.smoothTransition.nonneg _
  have hψ1 : ∀ s, ψ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  have hψone : ∀ s ≤ ρ - 2*δ, ψ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  have hψzero : ∀ s, ρ - δ ≤ s → ψ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  set g : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ψ s with hg
  have hgd : ∀ t, HasDerivAt g (ψ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable _ _)
      hψc.stronglyMeasurable.stronglyMeasurableAtFilter hψc.continuousAt
  have hgs : ContDiff ℝ (↑(⊤ : ENat)) g := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hgd t).differentiableAt, ?_⟩
    rwa [show deriv g = ψ from funext fun t => (hgd t).deriv]
  have hgid : ∀ t ≤ ρ - 2*δ, g t = t := by
    intro t ht
    have h1 : ∫ s in (0 : ℝ)..t, ψ s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => hψone s ?_
      exact hs.2.trans (max_le (by linarith) ht)
    rw [hg]
    simp only [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hg0 : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun s _ => hψ0 s
  have hgle : ∀ t, 0 ≤ t → g t ≤ t := by
    intro t ht
    have h1 := intervalIntegral.integral_mono_on ht (hψc.intervalIntegrable (μ := volume) 0 t)
      (intervalIntegrable_const (c := (1 : ℝ))) fun s _ => hψ1 s
    simpa [hg] using h1
  have hgtop : ∀ t, 0 ≤ t → g t ≤ ρ - δ := by
    intro t ht
    by_cases htr : t ≤ ρ - δ
    · exact (hgle t ht).trans htr
    have hr : 0 ≤ ρ - δ := by linarith
    have h1 : g t = g (ρ - δ) := by
      have h2 : ∫ s in (ρ - δ)..t, ψ s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro s hs
          rw [uIcc_of_le (not_le.1 htr).le] at hs
          exact hψzero s hs.1
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (hψc.intervalIntegrable (μ := volume) 0 (ρ - δ)) (hψc.intervalIntegrable (ρ - δ) t)
      rw [h2, add_zero] at h3
      exact h3.symm
    rw [h1]
    exact hgle _ hr
  set φ : E → E := fun v => (g ‖v‖ / ‖v‖) • v with hφ
  have hid : ∀ v : E, ‖v‖ < ρ - 2*δ → φ =ᶠ[𝓝 v] id := by
    intro v hv
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with w
      (hw : ‖w‖ < ρ - 2*δ)
    by_cases h0 : w = 0
    · simp [hφ, h0]
    · simp [hφ, hgid _ hw.le, div_self (norm_ne_zero_iff.2 h0)]
  have hfar : ∀ v : E, ¬‖v‖ < ρ - 2*δ → v ≠ 0 := by
    intro v hv h0
    rw [h0, norm_zero] at hv
    exact hv (by linarith)
  refine ⟨φ, ?_, ?_, hid, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun v => ?_
    by_cases hv : ‖v‖ < ρ - 2*δ
    · exact contDiffAt_id.congr_of_eventuallyEq (hid v hv)
    · have h0 := hfar v hv
      have hn := contDiffAt_norm ℝ (n := (↑(⊤ : ENat))) h0
      exact ((hgs.contDiffAt.comp v hn).div hn (norm_ne_zero_iff.2 h0)).smul contDiffAt_id
  · intro v
    by_cases h0 : v = 0
    · simp [hφ, h0]
      linarith
    have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
    rw [hφ]
    simp only
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hg0 _ hn.le) hn.le),
      div_mul_cancel₀ _ hn.ne']
    exact hgtop _ hn.le
  · intro v
    by_cases hv : ‖v‖ < ρ - 2*δ
    · rw [(hid v hv).fderiv_eq, fderiv_id]
      exact ContinuousLinearMap.norm_id_le.trans one_le_two
    have h0 := hfar v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
    have hnd : HasFDerivAt (fun w : E => ‖w‖) (fderiv ℝ (fun w : E => ‖w‖) v) v :=
      ((contDiffAt_norm ℝ (n := 1) h0).differentiableAt one_ne_zero).hasFDerivAt
    have hn1 : ‖fderiv ℝ (fun w : E => ‖w‖) v‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))
    have hq : HasDerivAt (fun t => g t / t) ((ψ ‖v‖ - g ‖v‖ / ‖v‖) / ‖v‖) ‖v‖ := by
      refine ((hgd _).div (hasDerivAt_id _) hn.ne').congr_deriv ?_
      simp only [id_eq]
      field_simp
    have hd : HasFDerivAt φ ((g ‖v‖ / ‖v‖) • ContinuousLinearMap.id ℝ E +
        (((ψ ‖v‖ - g ‖v‖ / ‖v‖) / ‖v‖) • fderiv ℝ (fun w : E => ‖w‖) v).smulRight v) v :=
      (hq.comp_hasFDerivAt v hnd).smul (hasFDerivAt_id v)
    have hl0 : 0 ≤ g ‖v‖ / ‖v‖ := div_nonneg (hg0 _ hn.le) hn.le
    have hl1 : g ‖v‖ / ‖v‖ ≤ 1 := (div_le_one hn).2 (hgle _ hn.le)
    have hk : |ψ ‖v‖ - g ‖v‖ / ‖v‖| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [hψ1 ‖v‖], by linarith [hψ0 ‖v‖]⟩
    have h1 : ‖(g ‖v‖ / ‖v‖) • ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hl0]
      exact (mul_le_mul hl1 ContinuousLinearMap.norm_id_le (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have h2 : ‖(((ψ ‖v‖ - g ‖v‖ / ‖v‖) / ‖v‖) •
        fderiv ℝ (fun w : E => ‖w‖) v).smulRight v‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos hn]
      calc _ ≤ |ψ ‖v‖ - g ‖v‖ / ‖v‖| / ‖v‖ * 1 * ‖v‖ := by gcongr
        _ = |ψ ‖v‖ - g ‖v‖ / ‖v‖| := by field_simp
        _ ≤ 1 := hk
    rw [hd.fderiv]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq one_add_one_eq_two)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private def siteL (x : ι) : EuclidCoords ι d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x,a))

omit [Fintype ι] [DecidableEq ι] in
private theorem siteL_apply (x : ι) (z : EuclidCoords ι d) : siteL x z = euclidSite z x := rfl

omit [Fintype ι] in
private theorem site_single (x y : ι) (a : Fin d) :
    euclidSite (Pi.single (x,a) 1) y =
      if y = x then EuclideanSpace.single a 1 else 0 := by
  split_ifs with h <;> ext b <;> simp [euclidSite, Pi.single_apply, Prod.ext_iff, h]

omit [DecidableEq ι] in
/-- The product of the balls of radius `ρ` is open. -/
theorem isOpen_productBall (ρ : ℝ) :
    IsOpen {z : EuclidCoords ι d | ∀ x, ‖euclidSite z x‖ < ρ} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt (siteL x).continuous.norm continuous_const

/-- Coordinate derivative after a sitewise map. -/
private theorem retracted_deriv {f : EuclidCoords ι d → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : Differentiable ℝ φ)
    (hφ2 : ∀ v, ‖fderiv ℝ φ v‖ ≤ 2) {Φ : EuclidCoords ι d → EuclidCoords ι d}
    (hΦ : ∀ z x a, Φ z (x,a) = φ (euclidSite z x) a) (z : EuclidCoords ι d)
    (hf : DifferentiableAt ℝ f (Φ z)) {C : ℝ}
    (hC : ∀ x, ‖euclidSite (euclidGrad f (Φ z)) x‖ ≤ C) (x : ι) (a : Fin d) :
    |fderiv ℝ (f ∘ Φ) z (Pi.single (x,a) 1)| ≤ 2*C := by
  have hd : HasFDerivAt Φ (ContinuousLinearMap.pi fun c : EuclidCoord ι d =>
      (EuclideanSpace.proj c.2).comp ((fderiv ℝ φ (siteL c.1 z)).comp (siteL c.1))) z := by
    refine hasFDerivAt_pi.2 fun c => ?_
    have h1 := (hφ (siteL c.1 z)).hasFDerivAt.comp z (siteL c.1).hasFDerivAt
    refine ((EuclideanSpace.proj c.2).hasFDerivAt.comp z h1).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    exact hΦ w c.1 c.2
  set w := fderiv ℝ φ (euclidSite z x) (EuclideanSpace.single a 1) with hw
  have hw2 : ‖w‖ ≤ 2 := by
    have h1 := (fderiv ℝ φ (euclidSite z x)).le_opNorm (EuclideanSpace.single a (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    exact h1.trans (hφ2 _)
  have hv : fderiv ℝ Φ z (Pi.single (x,a) 1) =
      fun c : EuclidCoord ι d => if c.1 = x then w c.2 else 0 := by
    funext c
    rw [hd.fderiv]
    change (fderiv ℝ φ (siteL c.1 z) (siteL c.1 (Pi.single (x,a) 1))) c.2 = _
    rw [siteL_apply, siteL_apply, site_single]
    split_ifs with h
    · rw [h]
    · simp
  have hsum : ∀ (L : EuclidCoords ι d →L[ℝ] ℝ) (v : EuclidCoords ι d),
      L v = ∑ c, v c * L (Pi.single c 1) := by
    intro L v
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum]
  have hin : fderiv ℝ (f ∘ Φ) z (Pi.single (x,a) 1) =
      inner ℝ w (euclidSite (euclidGrad f (Φ z)) x) := by
    rw [fderiv_comp z hf hd.differentiableAt, ContinuousLinearMap.comp_apply, hv,
      hsum, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [↓reduceIte]
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rfl
    · intro y _ hy
      simp [hy]
    · simp
  rw [hin, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hw2 (hC x) (norm_nonneg _) zero_le_two)

omit [DecidableEq ι] in
private theorem jets_of_compactSupport {F : EuclidCoords ι d → ℝ}
    (hF : ContDiff ℝ (↑(⊤ : ENat)) F) (hs : HasCompactSupport F) :
    Bg.HasPolynomialJets F := by
  refine ⟨hF, fun r => ?_⟩
  obtain ⟨C, hC⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) r).exists_bound_of_continuous
    (hF.continuous_iteratedFDeriv (m := r) (by exact_mod_cast le_top))
  exact ⟨C, 0, (norm_nonneg _).trans (hC 0), fun z => by simpa using hC z⟩

private theorem norm_le_sum (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ≤ ∑ a, |v a| := by
  have h : ∑ a, EuclideanSpace.single a (v a) = v := by
    ext b
    simp [Finset.sum_apply]
  conv_lhs => rw [← h]
  refine (norm_sum_le _ _).trans_eq ?_
  simp

/-- Compactly supported smooth functions which agree eventually, near every point of the
product of balls, with a bounded smooth function on it, with uniform bounds. -/
theorem exists_tests (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, ∀ (f : EuclidCoords ι d → ℝ) (C : ℝ),
      ContDiffOn ℝ (↑(⊤ : ENat)) f {z | ∀ x, ‖euclidSite z x‖ < ρ} →
      (∀ z : EuclidCoords ι d, (∀ x, ‖euclidSite z x‖ < ρ) → |f z| ≤ C) →
      (∀ z : EuclidCoords ι d, (∀ x, ‖euclidSite z x‖ < ρ) →
        ∀ x, ‖euclidSite (euclidGrad f z) x‖ ≤ C) →
      ∃ F : ℕ → EuclidCoords ι d → ℝ,
        (∀ n, Bg.HasPolynomialJets (F n)) ∧ (∀ n z, |F n z| ≤ C) ∧
        (∀ n z x, ‖euclidSite (euclidGrad (F n) z) x‖ ≤ K*C) ∧
        ∀ z : EuclidCoords ι d, (∀ x, ‖euclidSite z x‖ < ρ) →
          ∀ᶠ n in atTop, F n =ᶠ[𝓝 z] f := by
  let η : ContDiffBump (0 : EuclidCoords ι d) := ⟨ρ + 1, ρ + 2, by linarith, by linarith⟩
  have hηs : ContDiff ℝ (↑(⊤ : ENat)) η := η.contDiff
  obtain ⟨Kη, hKη⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hηs.continuous_fderiv (by simp))
  refine ⟨(d : ℝ) * (2 + Kη), fun f C hf hfC hgC => ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans
    (hfC 0 fun x => by
      rw [show euclidSite (0 : EuclidCoords ι d) x = 0 from (siteL x).map_zero, norm_zero]
      exact hρ)
  have hδ : ∀ n : ℕ, 0 < ρ/(n+3) ∧ 2*(ρ/(n+3)) < ρ := by
    intro n
    have h3 : (0 : ℝ) < n+3 := by positivity
    refine ⟨div_pos hρ h3, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ h3]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose φ hφs hφb hφid hφd using fun n : ℕ =>
    exists_retraction (E := EuclideanSpace ℝ (Fin d)) (hδ n).1 (hδ n).2
  set Φ : ℕ → EuclidCoords ι d → EuclidCoords ι d :=
    fun n z c => φ n (euclidSite z c.1) c.2 with hΦ
  have hΦs : ∀ n, ContDiff ℝ (↑(⊤ : ENat)) (Φ n) := by
    intro n
    refine contDiff_pi.2 fun c => ?_
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) c.2).contDiff.comp
      ((hφs n).comp (siteL (d := d) c.1).contDiff)
    exact h1
  have hΦD : ∀ n z x, ‖euclidSite (Φ n z) x‖ < ρ := fun n z x =>
    (hφb n (euclidSite z x)).trans_lt (by linarith [(hδ n).1])
  have hfΦ : ∀ n, ContDiff ℝ (↑(⊤ : ENat)) (f ∘ Φ n) := fun n =>
    contDiffOn_univ.1 (hf.comp (hΦs n).contDiffOn fun z _ => hΦD n z)
  set F : ℕ → EuclidCoords ι d → ℝ := fun n z => η z * f (Φ n z) with hF
  refine ⟨F, fun n => jets_of_compactSupport (hηs.mul (hfΦ n)) η.hasCompactSupport.mul_right,
    ?_, ?_, ?_⟩
  · intro n z
    simp only [hF]
    rw [abs_mul, abs_of_nonneg η.nonneg]
    exact (mul_le_mul η.le_one (hfC _ (hΦD n z)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul C)
  · intro n z x
    have hcoord : ∀ a, |euclidGrad (F n) z (x,a)| ≤ (2 + Kη) * C := by
      intro a
      have hfd : DifferentiableAt ℝ f (Φ n z) :=
        (hf.contDiffAt ((isOpen_productBall ρ).mem_nhds (hΦD n z))).differentiableAt
          (by simp)
      have h1 := retracted_deriv ((hφs n).differentiable (by simp)) (hφd n)
        (Φ := Φ n) (fun _ _ _ => rfl) z hfd (hgC _ (hΦD n z)) x a
      have h2 : |fderiv ℝ η z (Pi.single (x,a) 1)| ≤ Kη := by
        have h3 := (fderiv ℝ η z).le_opNorm (Pi.single (x,a) (1 : ℝ))
        rw [Pi.norm_single, norm_one, mul_one] at h3
        exact h3.trans (hKη z)
      have h4 : euclidGrad (F n) z (x,a) =
          η z * fderiv ℝ (f ∘ Φ n) z (Pi.single (x,a) 1) +
            f (Φ n z) * fderiv ℝ η z (Pi.single (x,a) 1) := by
        have h5 := ((hηs.differentiable (by simp) z).hasFDerivAt).mul
          (((hfΦ n).differentiable (by simp) z).hasFDerivAt)
        change fderiv ℝ (F n) z (Pi.single (x,a) 1) = _
        rw [show fderiv ℝ (F n) z = _ from h5.fderiv]
        rfl
      rw [h4, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg η.nonneg]
        exact (mul_le_mul η.le_one h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [abs_mul, mul_comm Kη]
        exact mul_le_mul (hfC _ (hΦD n z)) h2 (abs_nonneg _) hC
    refine (norm_le_sum _).trans ((Finset.sum_le_sum fun a _ => hcoord a).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro z hz
    have hev : ∀ᶠ n : ℕ in atTop, ∀ x, ‖euclidSite z x‖ < ρ - 2*(ρ/(n+3)) := by
      refine eventually_all.2 fun x => ?_
      have h1 : Tendsto (fun n : ℕ => ρ - 2*(ρ/(n+3))) atTop (𝓝 (ρ - 2*0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
        exact tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
      rw [mul_zero, sub_zero] at h1
      exact h1.eventually_const_lt (hz x)
    filter_upwards [hev] with n hn
    have hid : ∀ᶠ w in 𝓝 z, ∀ x, φ n (euclidSite w x) = euclidSite w x :=
      eventually_all.2 fun x =>
        (siteL x).continuous.continuousAt.eventually (hφid n (euclidSite z x) (hn x))
    have hη1 : (η : EuclidCoords ι d → ℝ) =ᶠ[𝓝 z] 1 := by
      refine η.eventuallyEq_one_of_mem_ball ?_
      rw [Metric.mem_ball, dist_zero_right]
      refine ((pi_norm_le_iff_of_nonneg hρ.le).2 fun c => ?_).trans_lt (lt_add_one ρ)
      exact (PiLp.norm_apply_le (euclidSite z c.1) c.2).trans (hz c.1).le
    filter_upwards [hid, hη1] with w hw h1
    have hΦw : Φ n w = w := by
      funext c
      simp only [hΦ, hw c.1]
      rfl
    simp [hF, hΦw, h1]

end SigmaModel.DiskCovariance
