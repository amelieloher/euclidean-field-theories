module

public import KPZ.Proofs.Foundations.Flow.Primitive.Profiles
import KPZ.Proofs.Foundations.Flow.Primitive.GlobalVersion
import KPZ.Proofs.Foundations.Flow.Primitive.SupMoment
import KPZ.Proofs.Foundations.Flow.RegularDeriv
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Common.Noise

/-!
# Continuous versions of the coordinate derivatives

The Hilbert-space norm of a signed profile increment is controlled by the
square root of the time increment and by the spatial displacement. Apply
Kolmogorov–Chentsov to each scalar coordinate derivative, with the time and
both spatial coordinates as joint parameters.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public noncomputable def coordDeriv : List (Fin 2) → (Coord → E) → Coord → E
  | [], f => f
  | i :: α, f => fun x => fderiv ℝ (coordDeriv α f) x (Pi.single i 1)

public theorem smooth_coordDeriv (α : List (Fin 2)) {f : Coord → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

public theorem coordDeriv_eq (α : List (Fin 2)) {f : Coord → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : Coord) :
    coordDeriv α f z = iteratedFDeriv ℝ α.length f z (fun k => Pi.single (α.get k) 1) := by
  induction α generalizing z with
  | nil => simp only [coordDeriv, List.length_nil, iteratedFDeriv_zero_apply]
  | cons i α ih =>
    simp only [coordDeriv, List.length_cons]
    rw [show coordDeriv α f = fun z =>
      iteratedFDeriv ℝ α.length f z (fun k => Pi.single (α.get k) 1) from funext ih]
    have hd := (hf.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top α.length)).differentiableAt (x := z)
    rw [hd.iteratedFDeriv_succ_apply_left']
    rfl

private theorem coordDeriv_sub (α : List (Fin 2)) {f g : Coord → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    coordDeriv α (fun x => f x - g x) = fun x => coordDeriv α f x - coordDeriv α g x := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    simp only [coordDeriv, ih]
    have hf' : DifferentiableAt ℝ (coordDeriv α f) x :=
      ((smooth_coordDeriv α hf).differentiable (by simp)).differentiableAt
    have hg' : DifferentiableAt ℝ (coordDeriv α g) x :=
      ((smooth_coordDeriv α hg).differentiable (by simp)).differentiableAt
    have h := hf'.hasFDerivAt.sub hg'.hasFDerivAt
    change fderiv ℝ (coordDeriv α f - coordDeriv α g) x (Pi.single i 1) = _
    rw [h.fderiv, sub_apply]

private theorem norm_coordDeriv_le (α : List (Fin 2)) {f : Coord → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Coord) :
    ‖coordDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ α.length f x‖ := by
  rw [coordDeriv_eq α hf]
  simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ α.length f x).le_opNorm (fun i => Pi.single (α.get i) 1)

private theorem norm_fderiv_coordDeriv_le (α : List (Fin 2)) {f : Coord → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Coord) :
    ‖fderiv ℝ (coordDeriv α f) x‖ ≤ ‖iteratedFDeriv ℝ (α.length + 1) f x‖ := by
  let u : Fin α.length → Coord := fun k => Pi.single (α.get k) 1
  let U := ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.length => Coord) E u
  have he : coordDeriv α f = U ∘ iteratedFDeriv ℝ α.length f :=
    funext (coordDeriv_eq α hf)
  have hd := (hf.differentiable_iteratedFDeriv
    (by exact_mod_cast WithTop.coe_lt_top α.length)).differentiableAt (x := x)
  rw [he, (U.hasFDerivAt.comp x hd.hasFDerivAt).fderiv, ← norm_fderiv_iteratedFDeriv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  change ‖F u‖ ≤ 1 * ‖F‖
  simpa only [u, Pi.norm_single, norm_one, Finset.prod_const_one, mul_one, one_mul] using F.le_opNorm u

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

public theorem ae_noise_coordinate (hξ : IsRegularWhiteNoise l ξ P)
    {g : Coord → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, ∀ α x,
      coordDeriv α (fun y => ξ (g y) ω) x = ξ (coordDeriv α g x) ω := by
  have he := ae_all_iff.2 fun α : List (Fin 2) =>
    (regularDeriv l Ω P ξ hξ 2 _ (smooth_coordDeriv α hg)).mono fun _ h => h.2
  filter_upwards [he] with ω hw α
  induction α with
  | nil => intro x; rfl
  | cons i α ih =>
    intro x
    simp only [coordDeriv]
    rw [funext ih]
    exact hw α x _

private theorem signed_jet_bound (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (α : List (Fin 2)) :
    ∃ B ≥ 0, (∀ s t : ℝ, ∀ x : Coord,
      ‖coordDeriv α (signedProfile η d v l t) x -
        coordDeriv α (signedProfile η d v l s) x‖ ≤ B * Real.sqrt |t - s|) ∧
    ∀ t : ℝ, ∀ x y : Coord,
      ‖coordDeriv α (signedProfile η d v l t) y -
        coordDeriv α (signedProfile η d v l t) x‖ ≤ B * Real.sqrt |t| * ‖y - x‖ := by
  obtain ⟨B, hB, hbound⟩ := profile_deriv_bound (η := η) hd hv hl (α.length + 1)
  refine ⟨B, hB, ?_, ?_⟩
  · have hpos (s t : ℝ) (hst : s ≤ t) (x : Coord) :
        ‖coordDeriv α (signedProfile η d v l t) x -
          coordDeriv α (signedProfile η d v l s) x‖ ≤ B * Real.sqrt |t - s| := by
      rcases hst.eq_or_lt with rfl | hst
      · simp
      · change ‖(fun y => coordDeriv α (signedProfile η d v l t) y -
            coordDeriv α (signedProfile η d v l s) y) x‖ ≤ _
        rw [← coordDeriv_sub α (smooth_signedProfile hd hv hl t) (smooth_signedProfile hd hv hl s),
          signedProfile_sub hd hv hl hst.le, abs_of_nonneg (sub_nonneg.mpr hst.le)]
        exact (norm_coordDeriv_le α (smooth_profile hd hv hl s t) x).trans
          (hbound s t hst _ (Nat.le_succ _) x)
    intro s t x
    rcases le_total s t with h | h
    · exact hpos s t h x
    · rw [norm_sub_rev, abs_sub_comm]
      exact hpos t s h x
  · intro t x y
    have hs := smooth_signedProfile (η := η) hd hv hl t
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun u _ => ((smooth_coordDeriv α hs).differentiable (by simp)).differentiableAt)
      _ (convex_univ : Convex ℝ (Set.univ : Set Coord)) (mem_univ _) (mem_univ _)
    intro z _
    refine (norm_fderiv_coordDeriv_le α hs z).trans ?_
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have he : signedProfile η d v l t = -profile η d v l t 0 := by
        funext x
        rw [signedProfile, ite_eq_right ht.not_ge]
        rfl
      rw [he, iteratedFDeriv_neg_apply, norm_neg, abs_of_neg ht]
      simpa only [zero_sub] using hbound t 0 ht _ le_rfl z
    · have he : signedProfile η d v l 0 = 0 := by
        funext x
        rw [signedProfile, ite_eq_left le_rfl]
        exact profile_self hd hv hl 0 x
      rw [he]
      simp
    · have he : signedProfile η d v l t = profile η d v l 0 t := by
        funext x
        rw [signedProfile, ite_eq_left ht.le]
      rw [he, abs_of_nonneg ht.le]
      simpa only [sub_zero] using hbound 0 t ht _ le_rfl z

private theorem joint_jet_bound (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (α : List (Fin 2)) (n : ℕ) :
    ∃ C ≥ 0, ∀ u ∈ (box n : Set (Fin 3 → ℝ)), ∀ w ∈ box n,
      ‖coordDeriv α (signedProfile η d v l (w 0)) (Fin.tail w) -
        coordDeriv α (signedProfile η d v l (u 0)) (Fin.tail u)‖ ≤
      C * Real.sqrt (dist u w) := by
  obtain ⟨B, hB, ht, hx⟩ := signed_jet_bound (η := η) hd hv hl α
  let R := radius n
  have hR : 0 ≤ R := by dsimp [R, radius]; positivity
  refine ⟨B + B * Real.sqrt R * Real.sqrt (2 * R), by positivity, ?_⟩
  intro u hu w hw
  change u ∈ Icc (fun _ => -R) (fun _ => R) at hu
  change w ∈ Icc (fun _ => -R) (fun _ => R) at hw
  have hdist : dist u w ≤ 2 * R := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hu.1 i, hw.2 i], by linarith [hw.1 i, hu.2 i]⟩
  have htime : |w 0 - u 0| ≤ dist u w := by
    rw [dist_comm, dist_eq_norm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (w - u) 0
  have hspace : ‖Fin.tail w - Fin.tail u‖ ≤ dist u w := by
    rw [dist_comm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact norm_le_pi_norm (w - u) i.succ
  have hsqrt : dist u w ≤ Real.sqrt (2 * R) * Real.sqrt (dist u w) := by
    calc
      _ = Real.sqrt (dist u w) * Real.sqrt (dist u w) :=
        (Real.mul_self_sqrt dist_nonneg).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdist) (Real.sqrt_nonneg _)
  have hu0 : |u 0| ≤ R := abs_le.mpr ⟨hu.1 0, hu.2 0⟩
  let A := coordDeriv α (signedProfile η d v l (w 0)) (Fin.tail w)
  let D := coordDeriv α (signedProfile η d v l (u 0)) (Fin.tail w)
  let F := coordDeriv α (signedProfile η d v l (u 0)) (Fin.tail u)
  change ‖A - F‖ ≤ _
  rw [show A - F = (A - D) + (D - F) by abel]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  apply add_le_add
  · exact (ht (u 0) (w 0) (Fin.tail w)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htime) hB)
  · refine (hx (u 0) (Fin.tail u) (Fin.tail w)).trans ?_
    rw [mul_assoc (B * Real.sqrt R)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu0) hB)
      (hspace.trans hsqrt) (norm_nonneg _) (by positivity)

private theorem stdMoment_eight_lt_top :
    (∫⁻ x : ℝ, ‖x‖ₑ ^ (8 : ℝ) ∂gaussianReal 0 1) < ⊤ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal 8)
    ENNReal.ofReal_ne_top).eLpNorm_lt_top
  rwa [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
    continuous_id.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)] at h

/-- Each iterated spatial coordinate derivative has a jointly continuous modification. -/
public theorem jet_version (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) [IsProbabilityMeasure P] (α : List (Fin 2)) :
    ∃ Y : ℝ → Coord → Ω → ℝ, (∀ t x, Measurable (Y t x)) ∧
      (∀ t x, Y t x =ᵐ[P] ξ (coordDeriv α (signedProfile η d v l t) x)) ∧
      ∀ ω, Continuous (fun z : ℝ × Coord => Y z.1 z.2 ω) := by
  let H (u : Fin 3 → ℝ) := coordDeriv α (signedProfile η d v l (u 0)) (Fin.tail u)
  let X (u : Fin 3 → ℝ) := ξ (H u)
  have hX (u : Fin 3 → ℝ) : Measurable (X u) :=
    hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)
  obtain ⟨Z, hZm, hZe, hZc⟩ := global_version P X hX (p := 8) (q := 1)
    (by norm_num) zero_lt_one (by
      intro n
      obtain ⟨C, hC, hbound⟩ := joint_jet_bound (η := η) hd hv hl α n
      let J := ∫⁻ x : ℝ, ‖x‖ₑ ^ (8 : ℝ) ∂gaussianReal 0 1
      refine ⟨C ^ 8 * J.toReal, by positivity, ?_⟩
      intro u hu w hw
      have h := primitive_eval_moment_le hξ (p := 8) (by norm_num) (H w - H u) (hbound u hu w hw)
      have he : ∀ᵐ ω ∂P, edist (X u ω) (X w ω) ^ (8 : ℝ) =
          ENNReal.ofReal (|ξ (H w - H u) ω| ^ (8 : ℝ)) := by
        filter_upwards [IsWhiteNoise.ae_eval_sub hξ (H w) (H u)] with ω he
        rw [edist_comm, edist_eq_enorm_sub]
        change ‖ξ (H w) ω - ξ (H u) ω‖ₑ ^ (8 : ℝ) = _
        rw [he, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      rw [lintegral_congr_ae he]
      refine h.trans_eq ?_
      rw [← ENNReal.ofReal_toReal stdMoment_eight_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h8 : (C * Real.sqrt (dist u w)) ^ (8 : ℝ) =
          (C * Real.sqrt (dist u w)) ^ (8 : ℕ) := Real.rpow_natCast _ 8
      have h4 : dist u w ^ ((↑(3 : ℕ) : ℝ) + 1) = dist u w ^ (4 : ℕ) := by
        rw [show (↑(3 : ℕ) : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h8, h4, mul_pow, show Real.sqrt (dist u w) ^ 8 = dist u w ^ 4 by
        rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt dist_nonneg]]
      exact mul_right_comm (C ^ (8 : ℕ)) (dist u w ^ (4 : ℕ)) J.toReal)
  refine ⟨fun t x => Z (Fin.cons t x), fun _ _ => hZm _, ?_, ?_⟩
  · intro t x
    simpa only [X, H, Fin.cons_zero, Fin.tail_cons] using hZe (Fin.cons t x)
  · intro ω
    apply (hZc ω).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst : ℝ × Coord → ℝ))
    · simp only [Fin.cons_succ]
      fun_prop

end KPZ.Foundations.Primitive
