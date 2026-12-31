module

public import SigmaModel.Proofs.Spin.ActionExpansion.Kinetic
public import SigmaModel.Proofs.Spin.ActionExpansion.GramCoordinates
public import SigmaModel.Proofs.Spin.ActionExpansion.Error
import Mathlib.Tactic.Ring

/-!
# The folded kinetic form for SpinActionExpansion

L3324 and L3477 compare the truncated kinetic quadratic with the full
periodized kernel. The difference uses the absolute sum of the discarded tail.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

private theorem fold_conv_action (T : Periods G) (a : Lattice → ℝ)
    (ha : Summable (fun k => |a k|)) (x : G) (f : G → ℝ) :
    (∑ y, foldKernel T.lift T.proj (convKer a) x y * f y) =
      ∑' k, a k * f (x + T.proj k) := by
  let v (k : Lattice) := a (k - T.lift x) * f (T.proj k)
  have ha' : Summable (fun k => |a (k - T.lift x)|) :=
    (Equiv.subRight (T.lift x)).summable_iff.mpr ha
  have hv : Summable v := by
    refine (ha'.mul_right (∑ y, |f y|)).of_norm_bounded fun k => ?_
    simp only [Real.norm_eq_abs, v, abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun y _ => abs_nonneg (f y))
      (Finset.mem_univ (T.proj k))) (abs_nonneg _)
  let el := Equiv.sigmaFiberEquiv T.proj
  have hs := el.summable_iff.mpr hv
  calc
    _ = ∑ y : G, ∑' z : {z : Lattice // T.proj z = y}, v z.1 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [foldKernel, ← tsum_mul_right]
      exact tsum_congr fun z => by simp only [convKer, v, z.property]
    _ = ∑' z, v z := (tsum_fintype _).symm.trans (hs.tsum_sigma.symm.trans (el.tsum_eq v))
    _ = _ := by
      rw [← (Equiv.addLeft (T.lift x)).tsum_eq v]
      exact tsum_congr fun k => by simp [v, T.proj_lift]

theorem fold_conv_row_abs (T : Periods G) (a : Lattice → ℝ)
    (ha : Summable (fun k => |a k|)) (x : G) :
    ∑ y, |foldKernel T.lift T.proj (convKer a) x y| ≤ ∑' z, |a z| := by
  refine (Finset.sum_le_sum (g := fun y => foldKernel T.lift T.proj
    (convKer (fun k => |a k|)) x y) fun y _ => ?_).trans ?_
  · unfold foldKernel
    have ha' : Summable (fun k => |a (k - T.lift x)|) :=
      (Equiv.subRight (T.lift x)).summable_iff.mpr ha
    have hh : Summable (fun k : {k : Lattice // T.proj k = y} =>
        ‖a (k.1 - T.lift x)‖) := by
      have H := ha'.subtype (fun k => T.proj k = y)
      change Summable (fun k : {k : Lattice // T.proj k = y} => |a (k.1 - T.lift x)|) at H
      exact H.congr (fun k => (Real.norm_eq_abs _).symm)
    simpa only [Real.norm_eq_abs, convKer] using norm_tsum_le_tsum_norm hh
  · simpa only [mul_one, convKer] using (fold_conv_action T (fun k => |a k|) (by
      simpa only [abs_abs] using ha) x (fun _ => 1)).le

theorem folded_truncated_quadratic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Periods G) (σ : ℝ) (hσ : 0 ≤ σ) (κ : Lattice → ℝ) (u : G → E) :
    (∑ x, ∑ y, foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y *
      inner ℝ (u x) (u y)) =
      ∑ x, ∑ r ∈ spinActionSites σ, spinActionKernel σ κ r *
        inner ℝ (u x) (u (x + T.proj r)) := by
  have hzero (r : Lattice) (hr : r ∉ spinActionSites σ) : spinActionKernel σ κ r = 0 := by
    by_cases h : r = 0
    · subst r
      exact (hr (Finset.mem_filter.mpr ⟨spinWindow_centre _ _, by
        simpa [euclNorm] using pow_nonneg hσ 5⟩)).elim
    · simp [spinActionKernel, h, hr]
  have hs : Summable (fun k => |spinActionKernel σ κ k|) :=
    summable_of_ne_finset_zero (s := spinActionSites σ) fun k hk => by simp [hzero k hk]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fold_conv_action T _ hs]
  exact tsum_eq_sum fun k hk => by simp [hzero k hk]

private def gramFunctional (k : G → G → ℝ) : (G × G → ℝ) →L[ℝ] ℝ :=
  ∑ x : G × G, (k x.1 x.2 / 2) • ContinuousLinearMap.proj x

theorem kinetic_tail_bound {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : V →L[ℝ] (G → E)) (k : G → G → ℝ) (x : V) {A M R : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 1 ≤ R) (hL : ‖L‖ ≤ M) (hx : ‖x‖ ≤ R)
    (hk : ∀ x, ∑ y, |k x y| ≤ A) :
    ErrorLe (fun z => (∑ x, ∑ y, k x y * inner ℝ (L z x) (L z y)) / 2)
      x (3 * (Fintype.card G : ℝ) * A * M ^ 2 * R ^ 2) := by
  let P := gramFunctional k
  have hP : ‖P‖ ≤ Fintype.card G * A := by
    refine ContinuousLinearMap.opNorm_le_bound (f := P) (by positivity) fun v => ?_
    simp only [P, gramFunctional, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Real.norm_eq_abs, Fintype.sum_prod_type]
    have hval (a b : G) : |k a b / 2 * v (a, b)| ≤ |k a b| * ‖v‖ := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (div_le_self (abs_nonneg _) (by norm_num))
        (norm_le_pi_norm v (a, b)) (abs_nonneg _) (abs_nonneg _)
    calc
      _ ≤ ∑ a, ∑ b, |k a b / 2 * v (a, b)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a, ∑ b, |k a b| * ‖v‖ := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => hval a b
      _ ≤ _ := by
        simp only [← Finset.sum_mul]
        have hsum : (∑ a, ∑ b, |k a b|) ≤ (Fintype.card G : ℝ) * A := by
          calc
            _ ≤ ∑ _a : G, A := Finset.sum_le_sum fun a _ => hk a
            _ = _ := by simp
        exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  have hf : (fun z => (∑ x, ∑ y, k x y * inner ℝ (L z x) (L z y)) / 2) =
      P ∘ fun z => localGram (L z) := by
    funext z
    simp only [P, gramFunctional, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply,
      localGram, Function.comp_apply, Fintype.sum_prod_type]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hf]
  have hd := P.hasFDerivAt.comp x (localGram_differentiableAt L x).hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  have h₁ : ‖L x‖ ≤ M * R := (L.le_opNorm x).trans (by gcongr)
  have h₂ := (P.le_opNorm (localGram (L x))).trans
    (mul_le_mul hP ((localGram_norm_le _).trans
      (pow_le_pow_left₀ (norm_nonneg _) h₁ _)) (norm_nonneg _) (by positivity))
  have h₃ : ‖P.comp (fderiv ℝ (fun x => localGram (L x)) x)‖ ≤
      (Fintype.card G : ℝ) * A * (2 * M ^ 2 * R) :=
    (ContinuousLinearMap.opNorm_comp_le P _).trans
      (mul_le_mul hP ((localGram_fderiv_norm_le L x).trans (by gcongr))
        (norm_nonneg _) (by positivity))
  have hR' := le_self_pow₀ hR (by decide : (2 : ℕ) ≠ 0)
  change ‖P (localGram (L x))‖ + _ ≤ _
  nlinarith only [h₂, h₃, mul_nonneg (by positivity : 0 ≤ (Fintype.card G : ℝ) * A * M ^ 2)
    (sub_nonneg.mpr hR')]

theorem folded_trunc_tail_bound {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (T : Periods G) (σ : ℝ) (hσ : 0 ≤ σ) {B : ℝ}
    (hsum : Summable (fun z => |spinActionKernel σ κ z - κ z|))
    (hbound : ∑' z, |spinActionKernel σ κ z - κ z| ≤ B) :
    ∀ x, (∑ y, |foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
        foldKernel T.lift T.proj (convKer κ) x y|) ≤ B := by
  have hκs : Summable (fun z => |κ z|) := by
    apply summable_of_sum_le (fun z => abs_nonneg _)
    intro S
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay S)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _)))
  have hzero (r : Lattice) (hr : r ∉ spinActionSites σ) : spinActionKernel σ κ r = 0 := by
    by_cases h : r = 0
    · subst r
      exact (hr (Finset.mem_filter.mpr ⟨spinWindow_centre _ _, by
        simpa [euclNorm] using pow_nonneg hσ 5⟩)).elim
    · simp [spinActionKernel, h, hr]
  have hks : Summable (fun k => |spinActionKernel σ κ k|) :=
    summable_of_ne_finset_zero (s := spinActionSites σ) fun k hk => by simp [hzero k hk]
  intro x
  have he (y : G) : foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
      foldKernel T.lift T.proj (convKer κ) x y =
        foldKernel T.lift T.proj (convKer (fun z => spinActionKernel σ κ z - κ z)) x y := by
    have hS₁ : Summable (fun z : Lattice => |spinActionKernel σ κ (z - T.lift x)|) :=
      (Equiv.subRight (T.lift x)).summable_iff.mpr hks
    have hS₂ : Summable (fun z : Lattice => |κ (z - T.lift x)|) :=
      (Equiv.subRight (T.lift x)).summable_iff.mpr hκs
    unfold foldKernel convKer
    exact (((hS₁.of_abs).subtype _).tsum_sub ((hS₂.of_abs).subtype _)).symm
  simp only [he]
  exact (fold_conv_row_abs T _ hsum x).trans hbound

end

end SigmaModel.SpinActionExpansion
