module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuum Hardy inequality used on line 696 of the paper. -/

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44.Proofs

private abbrev Point := Fin 4 → ℝ

private noncomputable def radiusSq (x : Point) : ℝ := ∑ i, x i ^ 2

private theorem radiusSq_nonneg (x : Point) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem integral_partial_sum_zero (H : Fin 4 → Point → ℝ)
    (hH : ∀ i, ContDiff ℝ 1 (H i)) (hs : ∀ i, HasCompactSupport (H i)) :
    (∫ x, ∑ i, fderiv ℝ (H i) x (Pi.single i 1)) = 0 := by
  let K := ⋃ i, tsupport (H i)
  have hK : IsCompact K := isCompact_iUnion fun i => hs i
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Point)).1 hK.isBounded
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let a : Point := fun _ => -R
  let b : Point := fun _ => R
  have inside (x : Point) (hx : x ∈ K) (i : Fin 4) : |x i| < R := by
    have hh : dist x (0 : Point) < R := (hr hx).trans_le (le_max_left _ _)
    rw [dist_zero_right] at hh
    exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans_lt hh
  have hbox : K ⊆ Icc a b := by
    intro x hx
    exact ⟨fun i => (abs_lt.mp (inside x hx i)).1.le,
      fun i => (abs_lt.mp (inside x hx i)).2.le⟩
  have hi (i : Fin 4) :
      Integrable (fun x => fderiv ℝ (H i) x (Pi.single i 1)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hH i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    · exact (hs i).fderiv_apply ℝ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)]
  · rw [integral_divergence_of_hasFDerivAt_off_countable' (n := 3)
      (a := a) (b := b) (fun _ => by dsimp [a, b]; linarith)
      H (fun i x => fderiv ℝ (H i) x) ∅ countable_empty
      (fun i => (hH i).continuous.continuousOn)
      (fun x _ i => ((hH i).differentiable (by norm_num) x).hasFDerivAt)
      (integrable_finsetSum _ (fun i _ => hi i)).integrableOn]
    have front (i : Fin 4) (x : Fin 3 → ℝ) : H i (Fin.insertNth i (b i) x) = 0 := by
      by_contra hn
      have hh := inside _ (mem_iUnion.2 ⟨i, subset_tsupport _ hn⟩) i
      simp [b, abs_of_pos hR] at hh
    have back (i : Fin 4) (x : Fin 3 → ℝ) : H i (Fin.insertNth i (a i) x) = 0 := by
      by_contra hn
      have hh := inside _ (mem_iUnion.2 ⟨i, subset_tsupport _ hn⟩) i
      simp [a, abs_of_pos hR] at hh
    simp [front, back]
  · intro x hx
    apply Finset.sum_eq_zero
    intro i _
    by_contra hn
    exact hx (hbox (mem_iUnion.2 ⟨i,
      tsupport_fderiv_apply_subset ℝ _ (subset_tsupport _ hn)⟩))

private theorem regularized (F : Point → ℝ) (hF : ContDiff ℝ 1 F)
    (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, F x ^ 2 / (radiusSq x + ε)) ≤
      ∫ x, ∑ i, (fderiv ℝ F x (Pi.single i 1)) ^ 2 := by
  let d := fun x => radiusSq x + ε
  have hd (x) : 0 < d x := add_pos_of_nonneg_of_pos (radiusSq_nonneg x) hε
  have hdC : ContDiff ℝ 1 d := by unfold d radiusSq; fun_prop
  let A := fun x => F x ^ 2 / d x
  have hAC : ContDiff ℝ 1 A := (hF.pow 2).div hdC fun x => (hd x).ne'
  let H := fun (i : Fin 4) (x : Point) => A x * x i
  have hHC (i) : ContDiff ℝ 1 (H i) := hAC.mul (contDiff_apply ℝ ℝ i)
  have hAs : HasCompactSupport A := by
    refine HasCompactSupport.intro hs fun x hx => ?_
    have hzero : F x = 0 := Function.notMem_support.1 (fun h => hx (subset_tsupport _ h))
    simp [A, hzero]
  have hHs (i) : HasCompactSupport (H i) := hAs.mul_right
  let E := fun x => ∑ i, (fderiv ℝ F x (Pi.single i 1)) ^ 2
  let D := fun x => ∑ i, fderiv ℝ (H i) x (Pi.single i 1)
  have hE : Integrable E := by
    apply integrable_finsetSum
    intro i _
    have hc : Continuous (fun x => fderiv ℝ F x (Pi.single i 1)) :=
      (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hs' := hs.fderiv_apply ℝ (Pi.single i 1)
    exact (hc.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using hs'.mul_right (f' := fun x => fderiv ℝ F x (Pi.single i 1)))
  have hD : Integrable D := by
    apply integrable_finsetSum
    intro i _
    have hc : Continuous (fun x => fderiv ℝ (H i) x (Pi.single i 1)) :=
      ((hHC i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.integrable_of_hasCompactSupport ((hHs i).fderiv_apply ℝ _)
  have hp (x : Point) : A x ≤ D x + E x := by
    let p := fun i : Fin 4 => fderiv ℝ F x (Pi.single i 1)
    have hdiff := (hF.differentiable (by norm_num) x).hasFDerivAt
    have hd' := (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => ((hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2))).add_const ε
    have hHe (i : Fin 4) : fderiv ℝ (H i) x (Pi.single i 1) =
        A x + 2 * F x * p i * x i / d x - 2 * (F x * x i / d x)^2 := by
      have hinv := (hasFDerivAt_inv (show d x ≠ 0 from (hd x).ne')).comp x hd'
      have hh := (((hdiff.pow 2).mul hinv).mul (hasFDerivAt_apply (𝕜 := ℝ) i x)).fderiv
      change fderiv ℝ (fun y => (F y ^ 2 * (d y)⁻¹) * y i) x = _ at hh
      have hfun : H i = fun y => (F y ^ 2 * (d y)⁻¹) * y i := by
        funext y
        exact congrArg (· * y i) (div_eq_mul_inv _ _)
      rw [hfun, hh]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, sum_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply,
        Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite,
        mul_zero, mul_one, smul_eq_mul, Nat.reduceSub, pow_one, Function.comp_apply, Pi.mul_apply,
        p, A]
      ring_nf
    have hi (i : Fin 4) : A x - 3 * (F x * x i / d x)^2 ≤
        fderiv ℝ (H i) x (Pi.single i 1) + p i ^ 2 := by
      rw [hHe, show 2 * F x * p i * x i / d x = 2 * p i * (F x * x i / d x) by ring]
      nlinarith only [sq_nonneg (p i + F x * x i / d x)]
    have hsum : ∑ i, (F x * x i / d x)^2 = A x * (radiusSq x / d x) := by
      calc
        _ = ∑ i, (F x / d x)^2 * (x i)^2 :=
          Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [← Finset.mul_sum]; dsimp [A, radiusSq]; ring
    have hr : radiusSq x / d x ≤ 1 := (div_le_one (hd x)).2 (by dsimp [d]; linarith)
    have hq : ∑ i, (F x * x i / d x)^2 ≤ A x := by
      rw [hsum]
      exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (hd x).le) hr
    have hadd := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hadd
    change A x ≤ (∑ i, fderiv ℝ (H i) x (Pi.single i 1)) + ∑ i, p i ^ 2
    let Q := ∑ i, (F x * x i / d x)^2
    change 4 * A x - 3 * Q ≤
      (∑ i, fderiv ℝ (H i) x (Pi.single i 1)) + ∑ i, p i ^ 2 at hadd
    change Q ≤ A x at hq
    linarith only [hadd, hq]
  have hb := integral_mono (hAC.continuous.integrable_of_hasCompactSupport hAs) (hD.add hE) hp
  change (∫ x, A x) ≤ (∫ x, D x + E x) at hb
  rw [integral_add hD hE, integral_partial_sum_zero H hHC hHs, zero_add] at hb
  exact hb

public theorem hardyR4 : HardyR4.Stmt := by
  intro F hF hs
  have hr (x : Point) : euclidNorm x ^ 2 = radiusSq x := Real.sq_sqrt (radiusSq_nonneg x)
  simp_rw [hr]
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  let A := fun (n : ℕ) (x : Point) => F x ^ 2 / (radiusSq x + ε n)
  let G := fun x : Point => F x ^ 2 / radiusSq x
  let E := fun x : Point => ∑ i, (fderiv ℝ F x (Pi.single i 1)) ^ 2
  have hnA (n) : 0 ≤ᵐ[volume] A n :=
    Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (by
      exact add_nonneg (radiusSq_nonneg x) (hε n).le)
  have hnG : 0 ≤ᵐ[volume] G :=
    Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (radiusSq_nonneg x)
  have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
  have hmA (n) : Continuous (A n) :=
    (hF.continuous.pow 2).div (hc.add continuous_const)
      fun x => (add_pos_of_nonneg_of_pos (radiusSq_nonneg x) (hε n)).ne'
  have hmG : Measurable G := (hF.continuous.measurable.pow_const 2).div hc.measurable
  have hE : 0 ≤ ∫ x, E x := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (n) : (∫⁻ x, ENNReal.ofReal (A n x)) ≤ ENNReal.ofReal (∫ x, E x) := by
    have hi : Integrable (A n) :=
      (hmA n).integrable_of_hasCompactSupport (by
        refine HasCompactSupport.intro hs fun x hx => ?_
        have hzero : F x = 0 := Function.notMem_support.1 (fun h => hx (subset_tsupport _ h))
        simp [A, hzero])
    rw [← ofReal_integral_eq_lintegral_ofReal hi (hnA n)]
    exact ENNReal.ofReal_le_ofReal (regularized F hF hs (hε n))
  have hlim (x : Point) :
      ENNReal.ofReal (G x) ≤ liminf (fun n => ENNReal.ofReal (A n x)) atTop := by
    by_cases hx : radiusSq x = 0
    · simp [G, hx]
    · have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hden : Tendsto (fun n => radiusSq x + ε n) atTop (𝓝 (radiusSq x)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hεlim
      have hconv : Tendsto (fun n => A n x) atTop (𝓝 (G x)) :=
        tendsto_const_nhds.div hden hx
      exact le_of_eq ((ENNReal.continuous_ofReal.tendsto _ |>.comp hconv).liminf_eq).symm
  have hle : (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (∫ x, E x) :=
    (lintegral_mono hlim).trans <|
      (lintegral_liminf_le fun n => (hmA n).measurable.ennreal_ofReal).trans <|
        liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmG.aestronglyMeasurable hnG).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnG hmG.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal hE]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end Phi44.Proofs
