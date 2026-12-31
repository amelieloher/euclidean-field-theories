module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Order of two solutions with the same forcing

`compare_on` is the comparison on a finite interval `[0,T]`, for the difference of two curves; `forcedEquationCompare` follows. The energy
`E(t) = ∑ₓ ((u(t)(x) - u'(t)(x))⁺)²` satisfies `E' ≤ 2 L |X| E`: where `u(x) > u'(x)` the function `ψ = u ⊔ u'` has `u ≤ ψ` and `u(x) = ψ(x)`, so
`b(u)(x) ≤ b'(ψ)(x) ≤ b'(u')(x) + L ‖(u - u')⁺‖`. Hence `E = 0` by Grönwall's inequality.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace Phi44Eps.Proofs

namespace Forced

private theorem hasDerivAt_posPart_sq (r : ℝ) : HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_right hr.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    rw [max_eq_right (le_of_lt hs)]; norm_num
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun s => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
    rw [one_mul, norm_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self s) (abs_nonneg s)
  · rw [max_eq_left hr.le]
    have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [max_eq_left (le_of_lt hs)]

variable {X : Type*} [Fintype X]

/-- Comparison on `[0,T]`. The curves `u` and `u'` need not be differentiable; only their difference has a derivative to the right. -/
theorem compare_on {T L r : ℝ} {b b' : ℝ → (X → ℝ) → X → ℝ} {u u' : ℝ → X → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hu' : ContinuousOn u' (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun s => u s x - u' s x) (b t (u t) x - b' t (u' t) x) (Ici t) t)
    (hr : ∀ t ∈ Ico 0 T, ‖u t‖ ≤ r ∧ ‖u' t‖ ≤ r)
    (hL : ∀ t ∈ Ico 0 T, ∀ φ ψ : X → ℝ, ‖φ‖ ≤ r → ‖ψ‖ ≤ r → ‖b' t φ - b' t ψ‖ ≤ L * ‖φ - ψ‖)
    (hbb : ∀ t ∈ Ico 0 T, ∀ (φ ψ : X → ℝ) (x : X), φ ≤ ψ → φ x = ψ x → b t φ x ≤ b' t ψ x) (h0 : u 0 ≤ u' 0) :
    ∀ t ∈ Icc 0 T, u t ≤ u' t := by
  set p : ℝ → X → ℝ := fun t x => max (u t x - u' t x) 0 with hp
  have hp0 : ∀ t x, 0 ≤ p t x := fun t x => le_max_right _ _
  set E : ℝ → ℝ := fun t => ∑ x, p t x ^ 2 with hE
  have hE0 : ∀ t, 0 ≤ E t := fun t => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hEc : ContinuousOn E (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact ((((continuous_apply x).comp_continuousOn hu).sub ((continuous_apply x).comp_continuousOn hu')).sup continuousOn_const).pow 2
  have hEd : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (∑ x, 2 * p t x * (b t (u t) x - b' t (u' t) x)) (Ici t) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun x _ =>
      HasDerivAt.comp_hasDerivWithinAt (h₂ := fun s : ℝ => max s 0 ^ 2) (h := fun s => u s x - u' s x) t (hasDerivAt_posPart_sq _) (hd t ht x)
  have hbound : ∀ t ∈ Ico 0 T, ∑ x, 2 * p t x * (b t (u t) x - b' t (u' t) x) ≤ (Fintype.card X * (2 * |L|)) * E t + 0 := by
    intro t ht
    have hpn : ‖p t‖ ^ 2 ≤ E t := by
      have h1 : ‖p t‖ ≤ √(E t) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => by
        rw [Real.norm_of_nonneg (hp0 t x)]
        exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => p t x ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt (hE0 t))
    have hψ : (u t ⊔ u' t) - u' t = p t := by
      ext x
      simp only [hp, Pi.sub_apply, Pi.sup_apply]
      rw [← max_sub_sub_right, sub_self]
    have hψr : ‖u t ⊔ u' t‖ ≤ r := by
      have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr t ht).1
      refine (pi_norm_le_iff_of_nonneg hr0).2 fun x => ?_
      rcases le_total (u t x) (u' t x) with h | h
      · rw [Pi.sup_apply, sup_eq_right.2 h]; exact (norm_le_pi_norm _ x).trans (hr t ht).2
      · rw [Pi.sup_apply, sup_eq_left.2 h]; exact (norm_le_pi_norm _ x).trans (hr t ht).1
    have hterm : ∀ x, 2 * p t x * (b t (u t) x - b' t (u' t) x) ≤ 2 * |L| * E t := by
      intro x
      rcases le_or_gt (u t x) (u' t x) with h | h
      · have : p t x = 0 := max_eq_right (sub_nonpos.2 h)
        rw [this, mul_zero, zero_mul]
        have := hE0 t
        positivity
      · have h1 : b t (u t) x ≤ b' t (u t ⊔ u' t) x := hbb t ht _ _ x le_sup_left (sup_eq_left.2 h.le).symm
        have h2 : b' t (u t ⊔ u' t) x - b' t (u' t) x ≤ |L| * ‖p t‖ := by
          have h3 := hL t ht _ _ hψr (hr t ht).2
          rw [hψ] at h3
          calc _ ≤ ‖(b' t (u t ⊔ u' t) - b' t (u' t)) x‖ := le_abs_self _
            _ ≤ L * ‖p t‖ := (norm_le_pi_norm _ x).trans h3
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
        have h4 : p t x ≤ ‖p t‖ := (le_abs_self _).trans (norm_le_pi_norm (p t) x)
        calc 2 * p t x * (b t (u t) x - b' t (u' t) x) ≤ 2 * ‖p t‖ * (|L| * ‖p t‖) := by
              refine (mul_le_mul_of_nonneg_left ((sub_le_sub_right h1 _).trans h2) (mul_nonneg zero_le_two (hp0 t x))).trans ?_
              gcongr
          _ = 2 * |L| * ‖p t‖ ^ 2 := by ring
          _ ≤ 2 * |L| * E t := by gcongr
    calc _ ≤ ∑ _x : X, 2 * |L| * E t := Finset.sum_le_sum fun x _ => hterm x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  intro t ht x
  have hstart : E 0 ≤ 0 := le_of_eq <| Finset.sum_eq_zero fun x _ => by
    have : p 0 x = 0 := max_eq_right (sub_nonpos.2 (h0 x))
    rw [this]; norm_num
  have hEt := le_gronwall hEc hEd hstart hbound t ht
  rw [gronwallBound_ε0_δ0] at hEt
  have h1 : p t x ^ 2 ≤ 0 := (Finset.single_le_sum (f := fun x => p t x ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)).trans hEt
  have h2 : p t x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq h2)

end Forced

open Forced in
/-- **Order of two solutions with the same forcing.** -/
theorem forcedEquationCompare : Phi44Eps.ForcedEquation.partCompare.Stmt := by
  intro X _ b b' hb hb' hlip hbb f u u' hu hu' h0 T
  have huc : Continuous fun t : ℝ => u t.toNNReal := hu.continuous.comp continuous_real_toNNReal
  have huc' : Continuous fun t : ℝ => u' t.toNNReal := hu'.continuous.comp continuous_real_toNNReal
  obtain ⟨r, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T) huc.continuousOn
  obtain ⟨r', hr'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T) huc'.continuousOn
  obtain ⟨L, hL⟩ := hlip T (max r r')
  have key := compare_on (T := T) (L := L) (r := max r r') (b := fun t => b t.toNNReal) (b' := fun t => b' t.toNNReal) huc.continuousOn huc'.continuousOn
    (fun t ht x => by
      have h1 : Continuous fun s : ℝ => b s.toNNReal (u s.toNNReal) x :=
        (continuous_apply x).comp (hb.comp (continuous_real_toNNReal.prodMk huc))
      have h2 : Continuous fun s : ℝ => b' s.toNNReal (u' s.toNNReal) x :=
        (continuous_apply x).comp (hb'.comp (continuous_real_toNNReal.prodMk huc'))
      have h3 := ((hasDerivWithinAt_integral h1.continuousOn ht).sub (hasDerivWithinAt_integral h2.continuousOn ht)).const_add (u 0 x - u' 0 x)
      have heq : ∀ s : ℝ, 0 ≤ s → u s.toNNReal x - u' s.toNNReal x = u 0 x - u' 0 x +
          ((∫ s in (0 : ℝ)..s, b s.toNNReal (u s.toNNReal) x) - ∫ s in (0 : ℝ)..s, b' s.toNNReal (u' s.toNNReal) x) := fun s hs => by
        rw [hu.integral_eq s.toNNReal x, hu'.integral_eq s.toNNReal x, Real.coe_toNNReal _ hs]; ring
      exact h3.congr (fun s hs => heq s (ht.1.trans hs)) (heq t ht.1))
    (fun t ht => ⟨(hr t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _), (hr' t ⟨ht.1, ht.2.le⟩).trans (le_max_right _ _)⟩)
    (fun t ht => hL _ (Real.toNNReal_le_iff_le_coe.2 ht.2.le)) (fun t _ => hbb _) (by simpa using h0) T ⟨T.2, le_rfl⟩
  simpa using key

end Phi44Eps.Proofs
