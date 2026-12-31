module

public import SigmaModel.Proofs.Compact.LocalCentres.Radial
public import SigmaModel.Proofs.Compact.Quartic.Normalized
public import SigmaModel.Proofs.Compact.MinimumMatch.IncrementLocality
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! First-jet estimates along normalized interpolation, P2:L1212–1217. -/

public section

namespace SigmaModel.CompactReflectedMagnitude

open Compact CompactQuartic
open CompactMinimumComparison (fderiv_agreement)

noncomputable section

variable {R n : ℕ} [NeZero R]

/-- The ambient segment joining two spin fields. -/
def line (q r : Config (Site R R) n) (t : ℝ) : Site R R → Amb n :=
  (fun x => (q x : Amb n)) + t • (fun x => (r x : Amb n) - q x)

omit [NeZero R] in
theorem line_hasDerivAt (q r : Config (Site R R) n) (t : ℝ) :
    HasDerivAt (line q r) (fun x => (r x : Amb n) - q x) t := by
  rw [hasDerivAt_pi]
  intro x
  change HasDerivAt (fun t : ℝ => (q x : Amb n) + t • ((r x : Amb n) - q x))
    ((r x : Amb n) - q x) t
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const
    ((r x : Amb n) - q x)).const_add (q x : Amb n)

omit [NeZero R] in
@[simp] theorem line_zero (q r : Config (Site R R) n) :
    line q r 0 = fun x => (q x : Amb n) := by simp [line]

omit [NeZero R] in
@[simp] theorem line_one (q r : Config (Site R R) n) :
    line q r 1 = fun x => (r x : Amb n) := by
  funext x
  simp [line, Pi.add_apply]

omit [NeZero R] in
private theorem line_near {q r : Config (Site R R) n} {u t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ x, ‖(r x : Amb n) - q x‖ ≤ u)
    (x : Site R R) : ‖line q r t x - (q x : Amb n)‖ ≤ u := by
  change ‖(q x : Amb n) + t • ((r x : Amb n) - q x) - q x‖ ≤ u
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  calc
    _ ≤ t * u := mul_le_mul_of_nonneg_left (hu x) ht.1
    _ ≤ u := by
      have hu' := (norm_nonneg ((r x : Amb n) - q x)).trans (hu x)
      simpa using mul_le_mul_of_nonneg_right ht.2 hu'

private theorem hat_near (v : Amb n) (hv : v ≠ 0) (e : Sph n) :
    ‖hat v - (e : Amb n)‖ ≤ 2 * ‖v - (e : Amb n)‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h : ‖hat v - v‖ = |1 - ‖v‖| := by
    rw [hat, show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc
      _ = |(‖v‖⁻¹ - 1) * ‖v‖| := by rw [abs_mul, abs_of_nonneg hp.le]
      _ = _ := by rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
  calc
    _ ≤ ‖hat v - v‖ + ‖v - (e : Amb n)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (hat v) v (e : Amb n)
    _ ≤ _ := by
      rw [h]
      have hh := abs_norm_sub_norm_le (e : Amb n) v
      rw [he, norm_sub_rev] at hh
      linarith

omit [NeZero R] in
theorem line_data {q r : Config (Site R R) n} {τ t : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1) (hq : q ∈ chart (τ / 8))
    (hd : ∀ x, ‖(r x : Amb n) - q x‖ ≤ τ / 8)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z : Config (Site R R) n, z ∈ chart τ ∧
      (∀ x, (z x : Amb n) = hat (line q r t x)) ∧
      (∀ x, (1 / 2 : ℝ) ≤ ‖line q r t x‖) := by
  have hn (x : Site R R) : (1 / 2 : ℝ) ≤ ‖line q r t x‖ := by
    have h := norm_le_norm_sub_add (q x : Amb n) (line q r t x)
    rw [norm_sub_rev, spin_norm] at h
    linarith [line_near ht hd x]
  have hz (x : Site R R) : line q r t x ≠ 0 := by
    intro h
    have := hn x
    rw [h, norm_zero] at this
    norm_num at this
  let z : Config (Site R R) n := fun x => unitSpin (line q r t x) (hz x)
  have hnear (x : Site R R) : ‖(z x : Amb n) - q x‖ ≤ τ / 4 := by
    change ‖hat (line q r t x) - q x‖ ≤ _
    linarith [hat_near (line q r t x) (hz x) (q x), line_near ht hd x]
  refine ⟨z, ?_, fun _ => rfl, hn⟩
  intro e
  unfold chord
  have h := dist_triangle (z e.1 : Amb n) (q e.1 : Amb n) (z e.tip : Amb n)
  have h' := dist_triangle (q e.1 : Amb n) (q e.tip : Amb n) (z e.tip : Amb n)
  simp only [dist_eq_norm] at h h'
  rw [norm_sub_rev (q e.tip : Amb n)] at h'
  have hq' := hq e
  unfold chord at hq'
  linarith [hnear e.1, hnear e.tip]

theorem fderiv_unit_bound {τ C c : ℝ} {G : Config (Site R R) n → ℝ}
    (hG : IsRegularEnergy τ C c G) {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (x : Site R R) (v : Amb n) :
    |fderiv ℝ (normalizedExtension G) (fun y => (q y : Amb n)) (Pi.single x v)| ≤
      C * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have h := hG.2.2.1 q hq 1 (by omega) (by omega)
    ![x] ![w] (fun i => by fin_cases i; exact hw)
  have hdiam : diameter ![x] = 0 := by
    unfold diameter
    simp [siteDist]
  simp only [jet, iteratedFDeriv_one_apply, Matrix.cons_val_zero, hdiam, Nat.cast_zero,
    mul_zero, Real.exp_zero, mul_one] at h
  have he : v = ‖v‖ • w := by simp [w, smul_smul, hp.ne']
  conv_lhs => rw [he]
  rw [Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hp.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h hp.le

theorem fderiv_radial {τ : ℝ} {G : Config (Site R R) n → ℝ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart τ)))
    (v : Site R R → Amb n) (q : Config (Site R R) n) (hq : q ∈ chart τ)
    (hn : ∀ x, (1 / 2 : ℝ) ≤ ‖v x‖) (he : ∀ x, (q x : Amb n) = hat (v x))
    (w : Site R R → Amb n) :
    fderiv ℝ (normalizedExtension G) v w =
      ∑ x, fderiv ℝ (normalizedExtension G) (fun y => (q y : Amb n))
        (Pi.single x (‖v x‖⁻¹ • w x)) := by
  let A : (Site R R → Amb n) →L[ℝ] (Site R R → Amb n) :=
    CompactLocalCentres.scaleSites (fun x => ‖v x‖⁻¹)
  have hA : A v = fun x => (q x : Amb n) := by
    funext x
    rw [he x]
    rfl
  have hcomp : normalizedExtension G ∘ A = normalizedExtension G := by
    funext p
    exact normalizedExtension_pos_scale G p _ (fun x => inv_pos.mpr (by linarith [hn x]))
  have hd := (smooth_at_config hG hq).differentiableAt (by norm_num)
  have hd' : DifferentiableAt ℝ (normalizedExtension G) (A v) := hA.symm ▸ hd
  conv_lhs => rw [← hcomp]
  rw [fderiv_comp v hd' A.differentiableAt, A.fderiv, hA,
    ContinuousLinearMap.comp_apply]
  have hs : A w = ∑ x, Pi.single x (‖v x‖⁻¹ • w x) := by
    ext x j
    simp [A, Finset.sum_apply, Finset.sum_pi_single]
  rw [hs, map_sum]

/-- The rescaled velocity at a site along the normalized segment. -/
def lineVelocity (q r : Config (Site R R) n) (t : ℝ) (x : Site R R) : Amb n :=
  ‖line q r t x‖⁻¹ • ((r x : Amb n) - q x)

omit [NeZero R] in
theorem lineVelocity_le {q r : Config (Site R R) n} {t : ℝ}
    (hd : ∀ x, ‖(r x : Amb n) - q x‖ ≤ 1)
    (hn : ∀ x, (1 / 2 : ℝ) ≤ ‖line q r t x‖) (x : Site R R) :
    ‖lineVelocity q r t x‖ ≤ 2 := by
  rw [lineVelocity, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h : ‖line q r t x‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [hn x]) (by norm_num)]
    linarith [hn x]
  exact (mul_le_mul h (hd x) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem lineEnergy_deriv {τ C c : ℝ} {G : Config (Site R R) n → ℝ}
    (hG : IsRegularEnergy τ C c G) (q r z : Config (Site R R) n) (t : ℝ)
    (hz : z ∈ chart τ) (he : ∀ x, (z x : Amb n) = hat (line q r t x))
    (hn : ∀ x, (1 / 2 : ℝ) ≤ ‖line q r t x‖) :
    HasDerivAt (fun t => normalizedExtension G (line q r t))
      (∑ x, fderiv ℝ (normalizedExtension G) (fun y => (z y : Amb n))
        (Pi.single x (lineVelocity q r t x))) t := by
  have hv : line q r t ∈ ambientChart (chart τ) := by
    have hne (x : Site R R) : line q r t x ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [hn x])
    refine ⟨hne, ?_⟩
    have h : (fun x => unitSpin (line q r t x) (hne x)) = z := by
      funext x
      exact Subtype.ext (he x).symm
    rw [h]
    exact hz
  have hd := (hG.1.contDiffAt ((chart_open τ).mem_nhds hv)).differentiableAt (by norm_num)
  have h := hd.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt q r t)
  rw [fderiv_radial hG.1 _ z hz hn he] at h
  exact h

/-- Bound a signed difference of two increments by a sum of local agreement weights.
The weights are required only at sites where one of the segments moves. -/
theorem line_increment_difference {τ C c : ℝ} {G : Config (Site R R) n → ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1) (hC : 0 < C) (hG : IsRegularEnergy τ C c G)
    (q r q' r' : Config (Site R R) n)
    (hq : q ∈ chart (τ / 8)) (hq' : q' ∈ chart (τ / 8))
    (hd : ∀ x, ‖(r x : Amb n) - q x‖ ≤ τ / 8)
    (hd' : ∀ x, ‖(r' x : Amb n) - q' x‖ ≤ τ / 8)
    (A : Finset (Site R R)) (W : Site R R → ℝ)
    (hfix : ∀ x ∉ A, r x = q x ∧ r' x = q' x)
    (hW : ∀ x ∈ A, 1 ≤ W x ∨ ∃ s : ℕ, Real.exp (-c * s) ≤ W x ∧
      ∀ y, siteDist y x ≤ s → q y = q' y ∧ r y = r' y) :
    |(G r - G q) - (G r' - G q')| ≤ 4 * C * ∑ x ∈ A, W x := by
  classical
  let f t := normalizedExtension G (line q r t) - normalizedExtension G (line q' r' t)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ b : ℝ, HasDerivAt f b t ∧ |b| ≤ 4 * C * ∑ x ∈ A, W x := by
    obtain ⟨z, hz, he, hn⟩ := line_data hτ hτ' hq hd ht
    obtain ⟨z', hz', he', hn'⟩ := line_data hτ hτ' hq' hd' ht
    let L x := fderiv ℝ (normalizedExtension G) (fun y => (z y : Amb n))
      (Pi.single x (lineVelocity q r t x))
    let L' x := fderiv ℝ (normalizedExtension G) (fun y => (z' y : Amb n))
      (Pi.single x (lineVelocity q' r' t x))
    have hL : ∀ x, ‖lineVelocity q r t x‖ ≤ 2 :=
      lineVelocity_le (fun x => (hd x).trans (by linarith)) hn
    have hL' : ∀ x, ‖lineVelocity q' r' t x‖ ≤ 2 :=
      lineVelocity_le (fun x => (hd' x).trans (by linarith)) hn'
    have hb (x : Site R R) (hx : x ∈ A) : |L x - L' x| ≤ 4 * C * W x := by
      rcases hW x hx with h | ⟨s, hs, ha⟩
      · have h₁ := (fderiv_unit_bound hG hz x _).trans
          (mul_le_mul_of_nonneg_left (hL x) hC.le)
        have h₂ := (fderiv_unit_bound hG hz' x _).trans
          (mul_le_mul_of_nonneg_left (hL' x) hC.le)
        change |L x| ≤ _ at h₁
        change |L' x| ≤ _ at h₂
        have h₃ : |L x - L' x| ≤ |L x| + |L' x| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (L x) (L' x)
        nlinarith [mul_nonneg hC.le (sub_nonneg.mpr h)]
      · have hline (y : Site R R) (hy : siteDist y x ≤ s) :
            line q r t y = line q' r' t y := by
          simp [line, (ha y hy).1, (ha y hy).2]
        have hag (y : Site R R) (hy : siteDist y x ≤ s) : z y = z' y := by
          apply Subtype.ext
          rw [he y, he' y, hline y hy]
        have hself : siteDist x x ≤ s := by simp [siteDist]
        have hvel : lineVelocity q' r' t x = lineVelocity q r t x := by
          simp [lineVelocity, hline x hself, (ha x hself).1, (ha x hself).2]
        have hh := fderiv_agreement hG hz hz' x s hag (lineVelocity q r t x)
        change |L x - L' x| ≤ _
        dsimp only [L']
        rw [hvel]
        refine hh.trans ?_
        have hpos := Real.exp_pos (-c * (s : ℝ))
        have hh' := mul_le_mul_of_nonneg_left (hL x) (mul_nonneg hC.le hpos.le)
        have hW' := hpos.le.trans hs
        nlinarith [mul_le_mul_of_nonneg_left hs hC.le, mul_nonneg hC.le hW']
    have hzero (x : Site R R) (hx : x ∉ A) : L x - L' x = 0 := by
      simp [L, L', lineVelocity, (hfix x hx).1, (hfix x hx).2]
    refine ⟨(∑ x, L x) - ∑ x, L' x,
      (lineEnergy_deriv hG q r z t hz he hn).sub
        (lineEnergy_deriv hG q' r' z' t hz' he' hn'), ?_⟩
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ A)
      (fun x _ hx => hzero x hx), Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)
  have hdiff : DifferentiableOn ℝ f (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hderiv t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1)
    hdiff.continuousOn (hdiff.mono Set.Ioo_subset_Icc_self)
  obtain ⟨b, hb, hbound⟩ := hderiv t (Set.Ioo_subset_Icc_self ht)
  rw [hb.deriv, sub_zero, div_one] at ht'
  have he : f 1 - f 0 = (G r - G q) - (G r' - G q') := by
    simp only [f, line_zero, line_one, normalizedExtension_coe]
    ring
  rwa [ht', he] at hbound

end

end SigmaModel.CompactReflectedMagnitude

