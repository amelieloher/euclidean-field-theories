module

public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc21

/-!
# x.gaussianenergy, helper: `C_m K_m u = u` on fields orthogonal to the gradients (13:312)

For a kernel `K` of the class (e.class) with integrable transverse inverse `C(k)` and `C(k)K̂(k) = Π(k)` on
`[-π,π]⁴ \ {0}`, and a finitely supported real field `u` with `Σ_e u(e)(∇φ)(e) = 0` for all finitely
supported `φ`: `Σ_x C(e,x)(Ku)(x) = u(e)`, where `C = covKernel C(·)`. By `Facts.Fourier.L1Stmt`
(inversion, convolution rule) and `h(k)*û(k) = 0`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

/-- `Σ_x C(e,x) w(x) = (2π)^{-4} Re ∫ e^{ik·e}(C(k)ŵ(k))_{e₂} dk` for `w ∈ ℓ¹` and an integrable symbol `C`. -/
theorem covKernel_tsum (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (hY : ∀ i j, IntegrableOn (fun k => Y k i j) kbox)
    {w : Field ℤ ℝ} (hw : Summable fun x => |w x|) (e : Link ℤ) :
    ∑' x, covKernel Y e x * w x =
      ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * (Y k *ᵥ fourierField w k) e.2).re := by
  set G : Link ℤ → (Dir → ℝ) → ℂ := fun x k => ewave k e.1 * Y k e.2 x.2 * ((w x : ℂ) * star (ewave k x.1))
  have hGn : ∀ x k, ‖G x k‖ = |w x| * ‖Y k e.2 x.2‖ := fun x k => by
    simp only [G, norm_mul, norm_ewave, norm_star, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hGint : ∀ x, Integrable (G x) (volume.restrict kbox) := fun x => by
    refine Integrable.mono' ((hY e.2 x.2).norm.const_mul |w x|) ?_ (Filter.Eventually.of_forall fun k =>
      (hGn x k).le)
    exact (((continuous_ewave e.1).aestronglyMeasurable.mul (hY e.2 x.2).aestronglyMeasurable).mul
      (aestronglyMeasurable_const.mul (continuous_ewave x.1).star.aestronglyMeasurable))
  set B : ℝ := ∑ j, ∫ k in kbox, ‖Y k e.2 j‖
  have hB : ∀ j, ∫ k in kbox, ‖Y k e.2 j‖ ≤ B := fun j =>
    Finset.single_le_sum (f := fun j => ∫ k in kbox, ‖Y k e.2 j‖)
      (fun j _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ j)
  have hsum : Summable fun x => ∫ k in kbox, ‖G x k‖ := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun _ => norm_nonneg _) (fun x => ?_)
      (hw.mul_right B)
    simp_rw [hGn]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB x.2) (abs_nonneg _)
  have hterm : ∀ x, covKernel Y e x * w x = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, G x k).re := fun x => by
    have : ∫ k in kbox, G x k = (∫ k in kbox, ewave k e.1 * star (ewave k x.1) * Y k e.2 x.2) * (w x : ℂ) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun k => by simp only [G]; ring)
    rw [this, Complex.re_mul_ofReal]
    unfold covKernel
    ring
  have hpt : ∀ k, ∑' x, G x k = ewave k e.1 * (Y k *ᵥ fourierField w k) e.2 := fun k => by
    have hs : Summable fun x : Link ℤ => Y k e.2 x.2 * ((w x : ℂ) * star (ewave k x.1)) := by
      refine Summable.of_norm_bounded (hw.mul_left (∑ j, ‖Y k e.2 j‖)) fun x => ?_
      rw [norm_mul, norm_mul, norm_star, norm_ewave, Complex.norm_real, Real.norm_eq_abs, mul_one]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => ‖Y k e.2 j‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ x.2)) (abs_nonneg _)
    simp only [G, mul_assoc]
    rw [tsum_mul_left]
    congr 1
    rw [Summable.tsum_prod hs]
    simp_rw [tsum_fintype]
    rw [Summable.tsum_finsetSum fun j _ => (show Summable fun b : Pt ℤ =>
      Y k e.2 j * ((w (b, j) : ℂ) * star (ewave k b)) from hs.comp_injective (fun a b h => (Prod.mk.inj h).1 :
        Function.Injective fun a : Pt ℤ => ((a, j) : Link ℤ)))]
    simp only [Matrix.mulVec, dotProduct, fourierField]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_mul_left]
  have hsumC : Summable fun x => ∫ k in kbox, G x k :=
    Summable.of_norm_bounded hsum fun x => norm_integral_le_integral_norm _
  rw [tsum_congr hterm, tsum_mul_left, ← Complex.re_tsum hsumC,
    integral_tsum_of_summable_integral_norm hGint hsum]
  simp_rw [hpt]

/-- `h(k)*û(k) = 0` for a finitely supported `u` orthogonal to the gradients. -/
theorem star_hvec_dot_fourier {u : Field ℤ ℝ} {S : Finset (Link ℤ)} (hS : ∀ e ∉ S, u e = 0)
    (hu : ∀ φ : Pt ℤ →₀ ℝ, ∑' e, u e * gradFin φ e = 0) (k : Dir → ℝ) :
    star (hvec k) ⬝ᵥ fourierField u k = 0 := by
  classical
  set g : Pt ℤ → ℂ := fun y => star (ewave k y)
  set Pts : Finset (Pt ℤ) := S.image Prod.fst ∪ S.image Link.tgt
  -- the orthogonality, tested on the indicator of a point
  have hδ : ∀ y : Pt ℤ, ∑ e ∈ S, u e * ((if e.tgt = y then 1 else 0) - (if e.1 = y then 1 else 0)) = 0 := by
    intro y
    have h := hu (Finsupp.single y 1)
    rw [tsum_eq_sum (s := S) fun e he => by rw [hS e he, zero_mul]] at h
    refine (Finset.sum_congr rfl fun e _ => ?_).trans h
    rw [gradFin_apply]
    simp only [grad, Finsupp.single_apply, eq_comm (a := y)]
  have hgrad : ∑ e ∈ S, (u e : ℂ) * (g e.tgt - g e.1) = 0 := by
    have hex : ∀ e ∈ S, g e.tgt - g e.1 =
        ∑ y ∈ Pts, g y * (((if e.tgt = y then 1 else 0 : ℝ) - (if e.1 = y then 1 else 0 : ℝ) : ℝ) : ℂ) := by
      intro e he
      have h1 : e.tgt ∈ Pts := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
      have h2 : e.1 ∈ Pts := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
      simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
      simp only [apply_ite (fun t : ℝ => (t : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos h1, if_pos h2]
    rw [Finset.sum_congr rfl fun e he => by rw [hex e he]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    have := congrArg (fun t : ℝ => (t : ℂ) * g y) (hδ y)
    simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast
    ring
  have hF : ∀ i, fourierField u k i = ∑ x ∈ S.image Prod.fst, (u (x, i) : ℂ) * g x := fun i =>
    fourierField_eq_sum u _ (fun x i hx => hS _ fun h => hx (Finset.mem_image_of_mem Prod.fst h)) k i
  have hstar : ∀ i x, star (hvec k i) * g x = g (x + unit i) - g x := fun i x => by
    simp only [g, Lib.Misc.hvec_eq, star_sub, star_one, ewave_add, star_mul]
    ring
  rw [← hgrad]
  simp only [dotProduct, Pi.star_apply, hF, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsub : ∀ x ∈ S.image Prod.fst, ∑ i, star (hvec k i) * ((u (x, i) : ℂ) * g x) =
      ∑ i, (u (x, i) : ℂ) * (g (Link.tgt (x, i)) - g x) := fun x _ =>
    Finset.sum_congr rfl fun i _ => by rw [Link.tgt, ← hstar]; ring
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_product']
  refine Finset.sum_subset (fun e he => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩)
    (fun e _ he => by rw [hS e he]; simp) |>.symm.trans ?_
  rfl

/-- `Ku = Σ_{f ∈ S} K(·,f)u(f)` is absolutely summable for `u` supported in `S`. -/
theorem summable_act {η ν : ℝ} {Kk : Kern} (hη : 0 < η) (hν : 0 ≤ ν) (hcl : InClass η ν Kk)
    {u : Field ℤ ℝ} {S : Finset (Link ℤ)} (hS : ∀ e ∉ S, u e = 0) :
    (∀ x, Kk.act u x = ∑ f ∈ S, Kk x f * u f) ∧ Summable fun x => |Kk.act u x| := by
  have hact : ∀ x, Kk.act u x = ∑ f ∈ S, Kk x f * u f := fun x => by
    unfold Kern.act
    rw [tsum_eq_sum (s := S) fun f hf => by rw [hS f hf, smul_zero]]
    rfl
  refine ⟨hact, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_)
    (summable_sum (s := S) fun f _ => (Lib.Misc.rowB_of_wnorm hν (inv_pos.2 hη).le hcl.2.2.1 f).1.mul_right |u f|)⟩
  rw [hact]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun f _ => ?_))
  show |Kk x f * u f| = |Kk f x| * |u f|
  rw [abs_mul, hcl.isSymm x f]

/-- **The key identity** (13:312, `K_mC_m = Π`, `Πu = u`): `Σ_x C(e,x)(Ku)(x) = u(e)` for a finitely
supported `u` orthogonal to the gradients. -/
theorem cov_act_eq (hF : Facts.Fourier.L1Stmt) {η ν : ℝ} {Kk : Kern} (hη : 0 < η) (hν : 0 ≤ ν)
    (hcl : InClass η ν Kk) (hint : ∀ i i', IntegrableOn (fun k => Kk.transInv k i i') kbox)
    (hinv : ∀ k ∈ kbox, k ≠ 0 → Kk.transInv k * Kk.symbolK k = piK k)
    {u : Field ℤ ℝ} {S : Finset (Link ℤ)} (hS : ∀ e ∉ S, u e = 0)
    (hu : ∀ φ : Pt ℤ →₀ ℝ, ∑' e, u e * gradFin φ e = 0) (e : Link ℤ) :
    ∑' x, covKernel Kk.transInv e x * Kk.act u x = u e := by
  have hu1 : Summable fun x => |u x| :=
    summable_of_ne_finset_zero (s := S) fun x hx => by rw [hS x hx, abs_zero]
  have hw := (summable_act hη hν hcl hS).2
  obtain ⟨-, hinvF, hconv⟩ := hF u hu1
  have hconv' := hconv Kk hcl.transInv ⟨η⁻¹, Lib.Misc.rowB_of_wnorm hν (inv_pos.2 hη).le hcl.2.2.1⟩
  rw [covKernel_tsum _ hint hw e, hinvF e]
  congr 2
  have h0 : ∀ᵐ k ∂(volume.restrict kbox), k ≠ (0 : Dir → ℝ) :=
    ae_restrict_of_ae (by simpa using (Set.countable_singleton (0 : Dir → ℝ)).ae_notMem volume)
  have hmem : ∀ᵐ k ∂(volume.restrict kbox), k ∈ kbox :=
    ae_restrict_mem (by unfold kbox; exact measurableSet_Icc)
  refine integral_congr_ae ?_
  filter_upwards [h0, hmem] with k hk0 hk
  rw [hconv', Matrix.mulVec_mulVec, hinv k hk hk0, show piK k *ᵥ fourierField u k = fourierField u k from
    Lib.Misc.pi_mulVec_perp (star_hvec_dot_fourier hS hu k),
    mul_comm]

/-- `|C(e,e')| ≤ (2π)^{-4} Σ_{i,j} ∫ |C(k)_{ij}|` for `C = covKernel Y`. -/
theorem abs_covKernel_le (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (e e' : Link ℤ) :
    |covKernel Y e e'| ≤ ((2 * Real.pi) ^ 4)⁻¹ * ∑ i : Dir, ∑ j : Dir, ∫ k in kbox, ‖Y k i j‖ := by
  unfold covKernel
  have hc : 0 ≤ ((2 * Real.pi) ^ 4)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  have e1 : ∀ k, ‖ewave k e.1 * star (ewave k e'.1) * Y k e.2 e'.2‖ = ‖Y k e.2 e'.2‖ := fun k => by
    rw [norm_mul, norm_mul, norm_star, norm_ewave, norm_ewave, one_mul, one_mul]
  simp only [e1]
  have hnn : ∀ i j, 0 ≤ ∫ k in kbox, ‖Y k i j‖ := fun i j => integral_nonneg fun _ => norm_nonneg _
  calc ∫ k in kbox, ‖Y k e.2 e'.2‖ ≤ ∑ j : Dir, ∫ k in kbox, ‖Y k e.2 j‖ :=
        Finset.single_le_sum (f := fun j => ∫ k in kbox, ‖Y k e.2 j‖) (fun j _ => hnn _ j) (Finset.mem_univ _)
    _ ≤ ∑ i : Dir, ∑ j : Dir, ∫ k in kbox, ‖Y k i j‖ :=
        Finset.single_le_sum (f := fun i => ∑ j : Dir, ∫ k in kbox, ‖Y k i j‖)
          (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ _)

end YMFlow.M456.Proofs.GaussianEnergy
