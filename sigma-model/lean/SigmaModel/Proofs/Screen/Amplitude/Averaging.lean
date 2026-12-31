module

public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Defs.Screen.Profiles
import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Conditional trace bounds for ScreenAmplitude

The trace tests at L5850–L5854 control the disjoint-cell trials at L6005–L6009.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenAmplitude

open FormCalc Bg

private theorem rotCost_nonnegative {n t w : ℕ} {β r : ℝ} (hβ : 0 ≤ β)
    (E : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site t w) n) :
    0 ≤ rotCost (condLaw β E η) (β / r ^ 2) A := by
  apply Real.sInf_nonneg
  rintro c ⟨V, W, _, rfl⟩
  have hV : 0 ≤ twoFormSq (condLaw β E η) V := by
    exact integral_nonneg fun _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  exact div_nonneg (add_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (div_nonneg hβ (sq_nonneg _)) hV)) (Nat.cast_nonneg _)

private theorem rotation_le_trace {n t w : ℕ} {β r : ℝ} (hβ : 0 ≤ β)
    (E : Finset (Site t w)) (A : Fin n × Fin n) (hA : A ∈ planes n)
    (η : Config (Site t w) n) :
    rotCost (condLaw β E η) (β / r ^ 2) (planeGen A.1 A.2) ≤
      traceCost (condLaw β E η) (β / r ^ 2) := by
  let f (p : Fin n × Fin n) := rotCost (condLaw β E η) (β / r ^ 2) (planeGen p.1 p.2)
  change f A ≤ ∑ p ∈ planes n, f p
  exact Finset.single_le_sum (f := f) (fun p _ => rotCost_nonnegative hβ E _ η) hA

private theorem traceTest_moment {n t w L J j : ℕ} (hn : 3 ≤ n)
    {β : ℝ} (hβ : 0 < β) (B : ℕ → ℝ) (hj : j ≤ J) (X : Finset (Site t w)) (b : Site t w)
    (hb : b ∈ X) (hsub : square b (L ^ j) ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hM : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    let test := screenTraceTest (n := n) L (L ^ J) j β (B j) b
    Integrable test μ ∧ (∫ η, test η ∂μ) ≤ (screenTraceBound L (L ^ J) J β B X μ).toReal := by
  classical
  dsimp only
  let test := screenTraceTest (n := n) L (L ^ J) j β (B j) b
  let M := screenTraceBound L (L ^ J) J β B X μ
  have hOne : 1 ≤ M := le_sup_left
  have hLp : eLpNorm test 2 μ ^ 2 ≤ M :=
    (le_iSup₂ (f := fun (i : {i : ℕ // i ≤ J})
      (a : {a : X // square (a : Site t w) (L ^ (i : ℕ)) ⊆ X}) =>
        eLpNorm (screenTraceTest L (L ^ J) i β (B i) (a : Site t w)) 2 μ ^ 2)
      ⟨j, hj⟩ ⟨⟨b, hb⟩, hsub⟩).trans le_sup_right
  have hLpFin : eLpNorm test 2 μ ≠ ⊤ := by
    intro ht
    apply hM.ne
    have he : (⊤ : ℝ≥0∞) ≤ M := by simpa [ht] using hLp
    exact top_le_iff.mp he
  have hLog : 0 < screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) := by
    unfold screenLog
    have := le_max_left 0 (Real.log ((↑(L ^ J) : ℝ) / (L : ℝ) ^ j))
    linarith
  have hp : MemLp test 2 μ := lt_top_iff_ne_top.mpr hLpFin
  have hi := hp.integrable (by norm_num)
  have hNonneg (η : Config (Site t w) n) : 0 ≤ test η := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    unfold test screenTraceTest traceRatio traceCost
    exact div_nonneg (mul_nonneg hβ.le
      (div_nonneg (Finset.sum_nonneg fun _ _ => rotCost_nonnegative hβ.le _ _ η)
        (sub_nonneg.mpr hn'))) hLog.le
  refine ⟨hi, ?_⟩
  have hLple : eLpNorm test 2 μ ≤ M := by
    by_cases h : eLpNorm test 2 μ ≤ 1
    · exact h.trans hOne
    · exact (le_self_pow₀ (le_of_not_ge h) (by decide : (2 : ℕ) ≠ 0)).trans hLp
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (f := test) (μ := μ)).trans hLple
  rw [eLpNorm_one_eq_lintegral_enorm hi.1, ← ofReal_integral_norm_eq_lintegral_enorm hi] at h1
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg _)] at h1
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hNonneg)] using
    (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hM.ne).mpr h1

theorem subdivision_envelope (costSub : CostSub.Stmt)
    {n t w L J j : ℕ} (hn : 3 ≤ n) (hL : 0 < L) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (B : ℕ → ℝ) (hjB : 1 ≤ B j) (hj : j ≤ J)
    (X : Finset (Site t w)) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (hM : screenTraceBound L (L ^ J) J β B X μ < ⊤)
    (I : Type) [Fintype I] (E : I → Finset (Site t w)) (b : I → Site t w)
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hE : ∀ i, E i = square (b i) (L ^ j) ∧ b i ∈ X ∧ E i ⊆ X ∧ (E i).Nonempty)
    (hr : (L : ℝ) ^ j / B j ≤ s)
    (f : Site t w → ℝ) (a : I → ℝ) (hf : ∀ i, ∀ x ∈ E i, f x = a i)
    (hf₀ : ∀ x, (∀ i, x ∉ E i) → f x = 0)
    (c : ℝ) (ha : ∀ i, |a i| ≤ c)
    (A : Fin n × Fin n) (hA : A ∈ planes n) :
    ∃ P : Config (Site t w) n → ℝ, Integrable P μ ∧
      (∀ᵐ η ∂μ, ‖boxPair (𝕜 := ℝ) β s X (rotArr f fun _ => planeGen A.1 A.2) η‖ ^ 2 ≤ P η) ∧
      (∫ η, P η ∂μ) ≤ c ^ 2 * (∑ i, ((E i).card : ℝ)) *
        (((n : ℝ) - 1) * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) / β) *
        (screenTraceBound L (L ^ J) J β B X μ).toReal := by
  classical
  let M := screenTraceBound L (L ^ J) J β B X μ
  let r := (L : ℝ) ^ j / B j
  let log := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
  let N := ((n : ℝ) - 1) * log / β
  let A' := planeGen A.1 A.2
  let K (i : I) := screenTraceTest (n := n) L (L ^ J) j β (B j) (b i)
  let F (i : I) (η : Config (Site t w) n) := ∫ q, K i (glue X q η) ∂condLaw β X η
  have hlog : 0 < log := by
    dsimp [log, screenLog]
    have := le_max_left 0 (Real.log ((↑(L ^ J) : ℝ) / (L : ℝ) ^ j))
    linarith
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have htest (i : I) : Integrable (K i) μ ∧ (∫ η, K i η ∂μ) ≤ M.toReal :=
    traceTest_moment hn hβ B hj X (b i)
      (hE i).2.1 ((hE i).1 ▸ (hE i).2.2.1) μ hM
  have hF (i : I) :=
    CondLawFubini.proof n t w (by omega) β μ X hμ ℝ (K i) (htest i).1
  let P (η : Config (Site t w) n) := ∑ i, (c ^ 2 * ((E i).card : ℝ) * N) * F i η
  have hPi (i : I) : Integrable (fun η => (c ^ 2 * ((E i).card : ℝ) * N) * F i η) μ :=
    (hF i).2.1.const_mul _
  refine ⟨P, integrable_finsetSum _ fun i _ => hPi i, ?_, ?_⟩
  · have hi : ∀ᵐ η ∂μ, ∀ i, Integrable (fun q => K i (glue X q η)) (condLaw β X η) :=
      ae_all_iff.mpr fun i => (hF i).1
    filter_upwards [hi] with η hη
    have hskew : A'.transpose = -A' := by
      simp [A', planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
    let R (i : I) (q : Config X n) :=
      rotCost (condLaw β (E i) (glue X q η)) (β / r ^ 2) A'
    have hC := costSub n t w (by omega) β s hβ hs X η I E hdisj
      (fun i => ⟨(hE i).2.2.1, (hE i).2.2.2⟩) (fun _ => r) a (fun _ => ⟨hr₀, hr⟩)
      f hf hf₀ A' hskew
    refine hC.2.trans (Finset.sum_le_sum fun i _ => ?_)
    have hR : (∫ q, R i q ∂condLaw β X η) ≤ N * F i η := by
      rw [← integral_const_mul]
      apply integral_mono (hC.1 i) ((hη i).const_mul N)
      intro q
      apply (rotation_le_trace hβ.le _ A hA _).trans_eq
      rw [show E i = square (b i) (L ^ j) from (hE i).1]
      dsimp [N, K, screenTraceTest, traceRatio, A', r]
      have hnd : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hn')
      change _ = (((n : ℝ) - 1) * log / β) * (β * (_ / ((n : ℝ) - 1)) / log)
      field_simp
    have hR₀ : 0 ≤ ∫ q, R i q ∂condLaw β X η :=
      integral_nonneg (fun q => rotCost_nonnegative hβ.le (E i) A' (glue X q η))
    have ha' : a i ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs (a i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
    calc
      _ ≤ c ^ 2 * (((E i).card : ℝ) * ∫ q, R i q ∂condLaw β X η) :=
        mul_le_mul_of_nonneg_right ha' (mul_nonneg (Nat.cast_nonneg _) hR₀)
      _ ≤ c ^ 2 * (((E i).card : ℝ) * (N * F i η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  · change (∫ η, ∑ i, (c ^ 2 * ((E i).card : ℝ) * N) * F i η ∂μ) ≤
      c ^ 2 * (∑ i, ((E i).card : ℝ)) * N * M.toReal
    rw [integral_finsetSum _ (fun i _ => hPi i)]
    calc
      _ ≤ ∑ i, (c ^ 2 * ((E i).card : ℝ) * N) * M.toReal := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul, (hF i).2.2]
        exact mul_le_mul_of_nonneg_left (htest i).2 (by positivity)
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]

end SigmaModel.ScreenAmplitude
