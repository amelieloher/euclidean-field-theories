module

public import YMFlow.M2.Proofs.GaugeStep.Qder
public import YMFlow.Lib.Misc.Misc12

/-!
# The derivatives of the gauge maps at the directions used (l.gauge, helper)

The derivatives of `Q` at `0` in the directions `dS = (1,0)`, `dA e X = (0, X at e)` and
`dY Y = (0, Y|_S)`, link by link, and the bounds of the coefficients `K1`, `K2`, `K3`.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem fderiv_eq_iter1 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (x v : E) : fderiv ℝ f x v = iteratedFDeriv ℝ 1 f x ![v] := by
  rw [iteratedFDeriv_one_apply]
  rfl

section Eval

variable {c₁ : ℝ} (h : SUF N c₁) (t σ : ℝ) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N)
  (S : Finset (Link ℤ)) (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6)
include h hz

theorem Qs_it1 (u : ℝ × (S → Lie N)) (i : S) : iteratedFDeriv ℝ 1 (Qs t σ A φ S) 0 ![u] i =
    t⁻¹ • iteratedFDeriv ℝ 1 lnk (zs t σ A φ i) ![L1 t φ S i u] := by
  rw [Qs_iter h t σ A φ S hz one_ne_zero (by norm_num)]
  congr 2
  funext j
  fin_cases j
  rfl

theorem Qs_it2 (u v : ℝ × (S → Lie N)) (i : S) : iteratedFDeriv ℝ 2 (Qs t σ A φ S) 0 ![u, v] i =
    t⁻¹ • iteratedFDeriv ℝ 2 lnk (zs t σ A φ i) ![L1 t φ S i u, L1 t φ S i v] := by
  rw [Qs_iter h t σ A φ S hz two_ne_zero (by norm_num)]
  congr 2
  funext j
  fin_cases j <;> rfl

theorem Qs_it3 (u v w : ℝ × (S → Lie N)) (i : S) :
    iteratedFDeriv ℝ 3 (Qs t σ A φ S) 0 ![u, v, w] i =
      t⁻¹ • iteratedFDeriv ℝ 3 lnk (zs t σ A φ i) ![L1 t φ S i u, L1 t φ S i v, L1 t φ S i w] := by
  rw [Qs_iter h t σ A φ S hz three_ne_zero le_rfl]
  congr 2
  funext j
  fin_cases j <;> rfl

theorem d1S : fderiv ℝ (Qs t σ A φ S) 0 (dS S) = Lib.Misc.rT S (fun f => K1 t σ A φ f (wv t φ f)) := by
  rw [fderiv_eq_iter1]
  funext i
  rw [Qs_it1 h t σ A φ S hz, L1_dS]
  rfl

theorem d1Y (Y : Field ℤ (Lie N)) :
    fderiv ℝ (Qs t σ A φ S) 0 (dY S Y) = Lib.Misc.rT S (fun f => K1 t σ A φ f (mid t (Y f))) := by
  rw [fderiv_eq_iter1]
  funext i
  rw [Qs_it1 h t σ A φ S hz, L1_dY]
  rfl

theorem d1A (e : Link ℤ) (X : Lie N) :
    fderiv ℝ (Qs t σ A φ S) 0 (dA S e X) = atL S e (K1 t σ A φ e (mid t X)) := by
  rw [fderiv_eq_iter1]
  refine eq_atL_of _ e _ (fun i hi => ?_) (fun i hi => ?_)
  · rw [Qs_it1 h t σ A φ S hz, L1_dA, if_pos hi]
    subst hi
    rfl
  · rw [Qs_it1 h t σ A φ S hz, L1_dA, if_neg hi,
      ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 1) rfl, smul_zero]

theorem d2SY (Y : Field ℤ (Lie N)) :
    iteratedFDeriv ℝ 2 (Qs t σ A φ S) 0 ![dS S, dY S Y] =
      Lib.Misc.rT S (fun f => K2 t σ A φ f (wv t φ f) (mid t (Y f))) := by
  funext i
  rw [Qs_it2 h t σ A φ S hz, L1_dS, L1_dY]
  rfl

theorem d2SA (e : Link ℤ) (X : Lie N) :
    iteratedFDeriv ℝ 2 (Qs t σ A φ S) 0 ![dS S, dA S e X] =
      atL S e (K2 t σ A φ e (wv t φ e) (mid t X)) := by
  refine eq_atL_of _ e _ (fun i hi => ?_) (fun i hi => ?_)
  · rw [Qs_it2 h t σ A φ S hz, L1_dS, L1_dA, if_pos hi]
    subst hi
    rfl
  · rw [Qs_it2 h t σ A φ S hz, L1_dS, L1_dA, if_neg hi,
      ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) rfl, smul_zero]

theorem d2AY (e : Link ℤ) (X : Lie N) (Y : Field ℤ (Lie N)) :
    iteratedFDeriv ℝ 2 (Qs t σ A φ S) 0 ![dA S e X, dY S Y] =
      atL S e (K2 t σ A φ e (mid t X) (mid t (Y e))) := by
  refine eq_atL_of _ e _ (fun i hi => ?_) (fun i hi => ?_)
  · rw [Qs_it2 h t σ A φ S hz, L1_dA, L1_dY, if_pos hi]
    subst hi
    rfl
  · rw [Qs_it2 h t σ A φ S hz, L1_dA, L1_dY, if_neg hi,
      ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl, smul_zero]

theorem d3SAY (e : Link ℤ) (X : Lie N) (Y : Field ℤ (Lie N)) :
    iteratedFDeriv ℝ 3 (Qs t σ A φ S) 0 ![dS S, dA S e X, dY S Y] =
      atL S e (K3 t σ A φ e (wv t φ e) (mid t X) (mid t (Y e))) := by
  refine eq_atL_of _ e _ (fun i hi => ?_) (fun i hi => ?_)
  · rw [Qs_it3 h t σ A φ S hz, L1_dS, L1_dA, L1_dY, if_pos hi]
    subst hi
    rfl
  · rw [Qs_it3 h t σ A φ S hz, L1_dS, L1_dA, L1_dY, if_neg hi,
      ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 3) rfl, smul_zero]

theorem d2AA (e e' : Link ℤ) (X Y : Lie N) :
    iteratedFDeriv ℝ 2 (Qs t σ A φ S) 0 ![dA S e X, dA S e' Y] =
      atL S e (if e' = e then K2 t σ A φ e (mid t X) (mid t Y) else 0) := by
  refine eq_atL_of _ e _ (fun i hi => ?_) (fun i hi => ?_)
  · rw [Qs_it2 h t σ A φ S hz, L1_dA, L1_dA, if_pos hi]
    by_cases he : e' = e
    · rw [if_pos (hi.trans he.symm), if_pos he]
      subst hi
      rfl
    · rw [if_neg (fun h' => he (h'.symm.trans hi)), if_neg he,
        ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) rfl, smul_zero]
  · rw [Qs_it2 h t σ A φ S hz, L1_dA, L1_dA, if_neg hi,
      ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl, smul_zero]

theorem d3AAA (e e' e'' : Link ℤ) (X Y Z : Lie N) :
    iteratedFDeriv ℝ 3 (Qs t σ A φ S) 0 ![dA S e X, dA S e' Y, dA S e'' Z] =
      atL S e (if e' = e ∧ e'' = e then K3 t σ A φ e (mid t X) (mid t Y) (mid t Z) else 0) := by
  refine eq_atL_of _ e _ (fun i hi => ?_) (fun i hi => ?_)
  · rw [Qs_it3 h t σ A φ S hz, L1_dA, L1_dA, L1_dA, if_pos hi]
    by_cases he : e' = e
    · by_cases he' : e'' = e
      · rw [if_pos (hi.trans he.symm), if_pos (hi.trans he'.symm), if_pos ⟨he, he'⟩]
        subst hi
        rfl
      · rw [if_pos (show (i : Link ℤ) = e' from hi.trans he.symm),
          if_neg (show ¬ (i : Link ℤ) = e'' from fun h' => he' (h'.symm.trans hi)),
          if_neg (show ¬ (e' = e ∧ e'' = e) from fun h' => he' h'.2),
          ContinuousMultilinearMap.map_coord_zero _ (2 : Fin 3) rfl, smul_zero]
    · rw [if_neg (show ¬ (i : Link ℤ) = e' from fun h' => he (h'.symm.trans hi)),
        if_neg (show ¬ (e' = e ∧ e'' = e) from fun h' => he h'.1),
        ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 3) rfl, smul_zero]
  · rw [Qs_it3 h t σ A φ S hz, L1_dA, L1_dA, L1_dA, if_neg hi,
      ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 3) rfl, smul_zero]

end Eval

/-! ## The case `σ = 0` -/

theorem K1_mid_zero {c₁ : ℝ} (h : SUF N c₁) {t : ℝ} (ht : 0 < t) (A : Field ℤ (Lie N))
    (φ : Pt ℤ → Lie N) (f : Link ℤ) (hA : t * ‖A f‖ < c₁ / 3) (X : Lie N) :
    K1 t 0 A φ f (mid t X) = X := by
  have hb : ‖t • A f‖ < c₁ / 3 := by rw [norm_smul, Real.norm_of_nonneg ht.le]; exact hA
  have e1 : zs t 0 A φ f = ((0 : Lie N), t • A f, (0 : Lie N)) := by simp [zs]
  rw [K1, e1, ← fderiv_eq_iter1, mid, fderiv_lnk_mid h hb, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-! ## Bounds -/

theorem norm_mid {t : ℝ} (ht : 0 ≤ t) (X : Lie N) : ‖mid t X‖ = t * ‖X‖ := by
  simp only [mid, Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg ht]
  have : 0 ≤ t * ‖X‖ := by positivity
  simp [this]

theorem norm_wv_le {t : ℝ} (ht : 0 ≤ t) (φ : Pt ℤ → Lie N) (f : Link ℤ) {K : ℝ}
    (h1 : ‖φ f.1‖ ≤ K) (h2 : ‖φ f.tgt‖ ≤ K) : ‖wv t φ f‖ ≤ t * K := by
  simp only [wv, Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg ht]
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  refine max_le (by gcongr) (max_le (by positivity) (by gcongr))

section Bounds

variable {c₁ M t σ : ℝ} {A : Field ℤ (Lie N)} {φ : Pt ℤ → Lie N}
  (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M)
  (ht : 0 < t) (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6)
include hM ht hz

theorem norm_K1_le (f : Link ℤ) (U : E3 N) : ‖K1 t σ A φ f U‖ ≤ t⁻¹ * (M * ‖U‖) := by
  rw [K1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  gcongr
  refine ((iteratedFDeriv ℝ 1 lnk (zs t σ A φ f)).le_opNorm _).trans ?_
  rw [Fin.prod_univ_one]
  exact mul_le_mul_of_nonneg_right (hM _ (hz f) 1 (by norm_num)) (by positivity)

theorem norm_K2_le (f : Link ℤ) (U V : E3 N) : ‖K2 t σ A φ f U V‖ ≤ t⁻¹ * (M * (‖U‖ * ‖V‖)) := by
  rw [K2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  gcongr
  refine ((iteratedFDeriv ℝ 2 lnk (zs t σ A φ f)).le_opNorm _).trans ?_
  rw [Fin.prod_univ_two]
  exact mul_le_mul_of_nonneg_right (hM _ (hz f) 2 (by norm_num)) (by positivity)

theorem norm_K3_le (f : Link ℤ) (U V W : E3 N) :
    ‖K3 t σ A φ f U V W‖ ≤ t⁻¹ * (M * (‖U‖ * ‖V‖ * ‖W‖)) := by
  rw [K3, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  gcongr
  refine ((iteratedFDeriv ℝ 3 lnk (zs t σ A φ f)).le_opNorm _).trans ?_
  rw [Fin.prod_univ_three]
  exact mul_le_mul_of_nonneg_right (hM _ (hz f) 3 le_rfl) (by positivity)

end Bounds

end YMFlow.M2.Proofs.GaugeStep
