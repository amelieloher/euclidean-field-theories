module

public import YMFlow.M3.Proofs.Generator.Cut
public import YMFlow.Lib.Misc.PI1
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# l.generator, helper: symbols from functions which are smooth away from the origin

`thc b` is the cutoff at the origin which is one at all displacements of the joint lattice. A function which is smooth
away from the origin and homogeneous there up to a function of the dilation is, times `thc b`, a symbol; the partial
derivatives of symbols are symbols.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {ι : Type} {ℓ : ι → ℝ} {e : ℝ} {c : ℕ}

/-- A smooth function with the bounds away from the origin is a symbol. -/
theorem sym_ge (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ)
    (h : ∀ q : ℕ, ∃ K : ℝ, ∀ x, r ≤ ‖x‖ → ‖iteratedFDeriv ℝ q f x‖ ≤ K * (1 + ‖x‖) ^ (e - q) * Lg (1 / 2) ‖x‖ ^ c) :
    Sym ℓ e c (fun _ => f) := by
  have h1 : ∀ q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ K * (1 + ‖x‖) ^ (e - q) * Lg (1 / 2) ‖x‖ ^ c := by
    intro q
    obtain ⟨K, hK⟩ := h q
    have hc : ContinuousOn (fun x : Dir → ℝ => ‖iteratedFDeriv ℝ q f x‖ / (1 + ‖x‖) ^ (e - q)) (Metric.closedBall 0 r) := by
      refine ((hf.continuous_iteratedFDeriv (m := q) (by exact_mod_cast le_top)).norm.div ?_ fun x => ?_).continuousOn
      · exact (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (by have := norm_nonneg x; show 1 + ‖x‖ ≠ 0; positivity)
      · positivity
    obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : Dir → ℝ) r).bddAbove_image hc
    refine ⟨max 0 (max K K'), le_max_left _ _, fun x => ?_⟩
    have hp : (0 : ℝ) < (1 + ‖x‖) ^ (e - q) := by positivity
    have hl := one_le_Lg_pow (ℓ := 1 / 2) le_rfl (norm_nonneg x) c
    rcases le_total r ‖x‖ with hx | hx
    · refine (hK x hx).trans ?_
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _)
    · have h2 := hK' ⟨x, by simpa using hx, rfl⟩
      dsimp only at h2
      rw [div_le_iff₀ hp] at h2
      have h3 : K' ≤ max 0 (max K K') := (le_max_right _ _).trans (le_max_right _ _)
      calc _ ≤ K' * (1 + ‖x‖) ^ (e - q) := h2
        _ ≤ max 0 (max K K') * (1 + ‖x‖) ^ (e - q) * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (mul_nonneg (le_max_left _ _) hp.le)
  choose K hK hb using h1
  refine ⟨fun _ => hf, K, hK, fun i q x => (hb q x).trans ?_⟩
  have h4 : (0 : ℝ) < (1 + ‖x‖) ^ (e - q) := by positivity
  have h5 : Lg (1 / 2) ‖x‖ ≤ Lg (ℓ i) ‖x‖ := by unfold Lg; linarith [hℓ i]
  have h6 := one_le_Lg (ℓ := 1 / 2) le_rfl (norm_nonneg x)
  have h7 := hK q
  gcongr

/-- Constants. -/
theorem sym_cst {a : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ i r, 0 ≤ r → |a i| ≤ A * Lg (ℓ i) r ^ c) :
    Sym ℓ 0 c (fun i _ => a i) := by
  refine ⟨fun i => contDiff_const, fun _ => A, fun _ => hA, fun i q x => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
    exact h i _ (norm_nonneg x)
  · rw [iteratedFDeriv_const_of_ne hq.ne', Pi.zero_apply, norm_zero]
    have := (abs_nonneg _).trans (h i _ (norm_nonneg x))
    rw [mul_right_comm]
    positivity

/-- The partial derivatives. -/
theorem Sym.pd {f : ι → (Dir → ℝ) → ℝ} (h : Sym ℓ e c f) (k : Dir) :
    Sym ℓ (e - 1) c (fun i x => fderiv ℝ (f i) x (Pi.single k 1)) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  have hs : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (f i)) := fun i => (h.smooth i).fderiv_right (by exact_mod_cast le_rfl)
  refine ⟨fun i => (hs i).clm_apply contDiff_const, fun q => K (q + 1), fun q => hK _, fun i q x => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ q (fun x => fderiv ℝ (f i) x (Pi.single k 1)) x‖ ≤
      ‖(Pi.single k 1 : Dir → ℝ)‖ * ‖iteratedFDeriv ℝ q (fderiv ℝ (f i)) x‖ :=
    norm_iteratedFDeriv_clm_apply_const (hs i).contDiffAt (by exact_mod_cast le_top)
  have h2 : ‖(Pi.single k 1 : Dir → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  rw [h2, one_mul, norm_iteratedFDeriv_fderiv] at h1
  refine h1.trans ((hb i (q + 1) x).trans (le_of_eq ?_))
  rw [Nat.cast_add, Nat.cast_one, show e - ((q : ℝ) + 1) = e - 1 - q by ring]

/-- The bounds of a function which is homogeneous up to a function of the dilation. -/
theorem hom_bound {f : (Dir → ℝ) → ℝ} {d : ℝ} {g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ x : Dir → ℝ, x ≠ 0 → f (r • x) = r ^ d * f x + g r) (q : ℕ) (hq : q ≠ 0 ∨ ∀ r, g r = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ q f x‖ ≤ K * ‖x‖ ^ (d - q) := by
  have ho : IsOpen ({0}ᶜ : Set (Dir → ℝ)) := isOpen_compl_singleton
  have hat : ∀ x : Dir → ℝ, x ≠ 0 → ContDiffAt ℝ ∞ f x := fun x hx => hf.contDiffAt (ho.mem_nhds hx)
  have hc : ContinuousOn (iteratedFDeriv ℝ q f) (Metric.sphere 0 1) := fun x hx =>
    ((hat x (by rintro rfl; simp at hx)).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : Dir → ℝ) 1).bddAbove_image hc.norm
  refine ⟨max 0 K, le_max_left _ _, fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set r := ‖x‖ with hrd
  set y := r⁻¹ • x with hy
  have hxy : r • y = x := by rw [hy, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hy0 : y ≠ 0 := by rintro h; rw [h, norm_zero] at hy1; exact zero_ne_one hy1
  let L : (Dir → ℝ) ≃L[ℝ] (Dir → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have hL : ∀ z, L z = r • z := fun z => rfl
  have e1 : iteratedFDeriv ℝ q (f ∘ L) y = (iteratedFDeriv ℝ q f x).compContinuousLinearMap fun _ => (L : (Dir → ℝ) →L[ℝ] Dir → ℝ) := by
    have h1 := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := y) (Set.mem_univ _) q
    rwa [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hL, hxy] at h1
  have e2 : iteratedFDeriv ℝ q (f ∘ L) y = r ^ d • iteratedFDeriv ℝ q f y := by
    have h1 : f ∘ L =ᶠ[𝓝 y] fun z => r ^ d • f z + g r := by
      filter_upwards [ho.mem_nhds hy0] with z hz
      exact hh r hr z hz
    rw [(h1.iteratedFDeriv ℝ q).eq_of_nhds]
    have h2 : ContDiffAt ℝ q f y := (hat y hy0).of_le (by exact_mod_cast le_top)
    rw [fun_iteratedFDeriv_add_apply (h2.const_smul _) contDiffAt_const, iteratedFDeriv_const_smul_apply' h2]
    rcases hq with hq | hq
    · rw [iteratedFDeriv_const_of_ne hq, Pi.zero_apply, add_zero]
    · simp only [hq]
      rw [show iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) y = 0 from
        congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)) y, add_zero]
  have e3 : (iteratedFDeriv ℝ q f x).compContinuousLinearMap (fun _ => (L : (Dir → ℝ) →L[ℝ] Dir → ℝ)) =
      r ^ q • iteratedFDeriv ℝ q f x := by
    ext m
    have := (iteratedFDeriv ℝ q f x).map_smul_univ (fun _ => r) m
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have e4 : r ^ q • iteratedFDeriv ℝ q f x = r ^ d • iteratedFDeriv ℝ q f y := by rw [← e3, ← e1, e2]
  have e5 := congrArg norm e4
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr q),
    abs_of_pos (Real.rpow_pos_of_pos hr d)] at e5
  have h3 : ‖iteratedFDeriv ℝ q f y‖ ≤ max 0 K := (hK ⟨y, by simpa using hy1, rfl⟩).trans (le_max_right _ _)
  rw [Real.rpow_sub hr, Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (pow_pos hr q), mul_comm, e5, mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- The cutoff at the origin. -/
def thc (b : ℕ) (x : Dir → ℝ) : ℝ := 1 - Lib.Taylor.phi (6 * b) x

theorem thc_one {b : ℕ} (hb : 1 ≤ b) {x : Dir → ℝ} (h : (3 * (b : ℝ))⁻¹ ≤ ‖x‖) : thc b x = 1 := by
  have h1 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [thc, Lib.Taylor.phi_eq_zero (by positivity) (le_trans (le_of_eq ?_) h), sub_zero]
  field_simp; norm_num

theorem thc_zero {b : ℕ} (hb : 1 ≤ b) {x : Dir → ℝ} (h : ‖x‖ ≤ 1 / (6 * (b : ℝ))) : thc b x = 0 := by
  have h1 : (0 : ℝ) < b := by exact_mod_cast hb
  exact Lib.Taylor.psi_eq_zero (by positivity) h

theorem contDiff_thc (b : ℕ) : ContDiff ℝ ∞ (thc b) := contDiff_const.sub (Lib.Taylor.contDiff_phi _)

theorem thc_smooth {b : ℕ} (hb : 1 ≤ b) {f : (Dir → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ContDiff ℝ ∞ fun x => thc b x * f x := by
  have h1 : (0 : ℝ) < b := by exact_mod_cast hb
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h2 : {y : Dir → ℝ | ‖y‖ < 1 / (6 * (b : ℝ))} ∈ 𝓝 x :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by rw [hx]; show ‖(0 : Dir → ℝ)‖ < _; rw [norm_zero]; positivity)
    filter_upwards [h2] with y hy
    rw [thc_zero hb (le_of_lt hy), zero_mul]
  · exact (contDiff_thc b).contDiffAt.mul (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hx))

/-- **Symbols from functions which are smooth away from the origin.** -/
theorem sym_th {b : ℕ} (hb : 1 ≤ b) (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {f : (Dir → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (h : ∀ q : ℕ, ∃ K : ℝ, ∀ x, 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ q f x‖ ≤ K * (1 + ‖x‖) ^ (e - q) * Lg (1 / 2) ‖x‖ ^ c) :
    Sym ℓ e c (fun _ x => thc b x * f x) := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine sym_ge hℓ (thc_smooth hb hf) 1 fun q => ?_
  obtain ⟨K, hK⟩ := h q
  refine ⟨K, fun x hx => (le_of_eq (congrArg norm ?_)).trans (hK x hx)⟩
  have h2 : (3 * (b : ℝ))⁻¹ < 1 := by rw [inv_lt_one₀ (by positivity)]; linarith
  have h3 : (fun x => thc b x * f x) =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (h2.trans_le hx)] with y hy
    rw [thc_one hb (le_of_lt hy), one_mul]
  exact (h3.iteratedFDeriv ℝ q).eq_of_nhds

/-- The powers of the norm and of the weight. -/
theorem rpow_wt {r : ℝ} (hr : 1 ≤ r) (s : ℝ) : r ^ s ≤ 2 ^ |s| * (1 + r) ^ s := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have h1 := Real.one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) hs
    have h2 := Real.rpow_le_rpow (by linarith) (show r ≤ 1 + r by linarith) hs
    have h3 : (0 : ℝ) ≤ (1 + r) ^ s := by positivity
    nlinarith
  · rw [abs_of_nonpos hs, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hs

/-- Homogeneous functions. -/
theorem sym_hom {b : ℕ} (hb : 1 ≤ b) (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {f : (Dir → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ x : Dir → ℝ, x ≠ 0 → f (r • x) = r ^ e * f x) : Sym ℓ e 0 (fun _ x => thc b x * f x) := by
  refine sym_th hb hℓ hf fun q => ?_
  obtain ⟨K, hK, h⟩ := hom_bound (g := fun _ => 0) hf (fun r hr x hx => by rw [hh r hr x hx, add_zero]) q (Or.inr fun _ => rfl)
  refine ⟨K * 2 ^ |e - q|, fun x hx => (h x (by rintro rfl; rw [norm_zero] at hx; linarith)).trans ?_⟩
  rw [pow_zero, mul_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_wt hx _) hK

/-- Smooth homogeneous functions. -/
theorem sym_poly (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hh : ∀ r : ℝ, 0 < r → ∀ x : Dir → ℝ, x ≠ 0 → f (r • x) = r ^ e * f x) : Sym ℓ e 0 (fun _ => f) := by
  refine sym_ge hℓ hf 1 fun q => ?_
  obtain ⟨K, hK, h⟩ := hom_bound (g := fun _ => 0) hf.contDiffOn (fun r hr x hx => by rw [hh r hr x hx, add_zero]) q (Or.inr fun _ => rfl)
  refine ⟨K * 2 ^ |e - q|, fun x hx => (h x (by rintro rfl; rw [norm_zero] at hx; linarith)).trans ?_⟩
  rw [pow_zero, mul_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_wt hx _) hK

end YMFlow.M3.Proofs.Generator
