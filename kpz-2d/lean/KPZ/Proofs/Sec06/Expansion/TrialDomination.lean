module

public import KPZ.Proofs.Sec06.Expansion.FreeIntegral
import KPZ.Proofs.Sec06.Expansion.InsertionL1
import KPZ.Proofs.Sec06.Expansion.TrialComparisonTools
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec05.Trial.Recursion

/-! Domination by the lifted free Gaussian law before and after the
profile insertions of Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Trial OneStep

private theorem abs_timeIntegral_bound {t M : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hb : ∀ r ∈ Ioc 0 t, |f r| ≤ M) :
    |∫ r in (0 : ℝ)..t, f r| ≤ M := by
  rw [intervalIntegral.integral_of_le ht,← Real.norm_eq_abs]
  have ha := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))).mono
    fun r hr => (Real.norm_eq_abs _).trans_le (hb r hr)
  have he : (volume.restrict (Ioc (0:ℝ) t)).real univ = t := by
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
      sub_zero,ENNReal.toReal_ofReal ht]
  exact (norm_integral_le_of_norm_le_const ha).trans
    (by rw [he]; exact mul_le_of_le_one_right hM ht₁)

/-- Each profile insertion costs one profile bound in both the
supremum estimate and the estimate under the Gaussian law. -/
public theorem profileTrialTest_domination (η : Mollifier) (m bmax : ℕ) :
    ∀ q : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      ∀ {s : ℝ}, 0 < s → ∀ (D : ℕ → ℝ), (∀ j, 0 < D j) → (∀ j, D j ≤ 1/8) →
      ∀ A : ℝ, 1 ≤ A → (∀ j < q, ∀ x, |periodize l (trialProfile η d (D j)) x| ≤ A) →
      ∀ {f : (Fin m → Plane) → ℝ}, Measurable f → IsPeriodicTest l f →
      ∀ U : ℝ, 0 < U → (∀ X, |f X| ≤ U) →
      ∀ τ ∈ Icc (0:ℝ) 1,
      (∀ b X, |profileTrialTest η d l s D f q τ b X| ≤ C*A^q*U) ∧
      ∀ b ≤ bmax, (∫ X, |profileTrialTest η d l s D f q τ b X| ∂freeTupleLaw (m+2*q) (s+τ)) ≤
        C*A^q*(∫ X, |f X| ∂freeTupleLaw m s) := by
  obtain ⟨_,_,hprofile⟩ := profile_multiplier_bounds η
  intro q
  induction q with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro l hl hlt d hd hd₁ s hs D hD hD₁ A hA hprof f hf hp U hU hbf τ hτ
    have hst : s ≤ s+τ := le_add_of_nonneg_right hτ.1
    have h := (freeTransfer_finite_measurable_bound hl hlt (t := s+τ) hs hf hbf).2
    have hb (b : ℕ) (X : Fin m → Plane) : |profileTrialTest η d l s D f 0 τ b X| ≤ U := by
      by_cases hb : b = 0
      · simpa only [profileTrialTest,ite_eq_left hb] using h X
      · simpa only [profileTrialTest,ite_eq_right hb,Pi.zero_apply,abs_zero] using hU.le
    refine ⟨fun b X => by simpa only [pow_zero,mul_one,one_mul] using hb b X,?_⟩
    intro b hb'
    by_cases h : b = 0
    · simpa only [profileTrialTest,ite_eq_left h,Nat.mul_zero,Nat.add_zero,pow_zero,mul_one,one_mul] using
        freeTransfer_absIntegral_le hl hlt hs hst hf hp hU hbf
    · simp only [profileTrialTest,ite_eq_right h,Pi.zero_apply,abs_zero,integral_zero,pow_zero,mul_one,one_mul]
      exact integral_nonneg fun _ => abs_nonneg _
  | succ q ih =>
    obtain ⟨B,hB,hprev⟩ := ih
    let m' := m+2*q
    let I := insertionConstant m'
    let C := 1 + I*B + I*(Nat.factorial (m'+2):ℝ)*(bmax+1)*B
    have hI : 0 ≤ I := insertionConstant_nonneg m'
    have hCB : I*B ≤ C := by dsimp only [C]; linarith only
      [show 0 ≤ I*(Nat.factorial (m'+2):ℝ)*(bmax+1)*B by positivity]
    have hCI : I*(Nat.factorial (m'+2):ℝ)*(bmax+1)*B ≤ C := by
      dsimp only [C]
      linarith only [show 0 ≤ I*B by positivity]
    have hC : 1 ≤ C := by
      dsimp only [C]
      linarith only [show 0 ≤ I*B by positivity,
        show 0 ≤ I*(Nat.factorial (m'+2):ℝ)*(bmax+1)*B by positivity]
    refine ⟨C,hC,?_⟩
    intro l hl hlt d hd hd₁ s hs D hD hD₁ A hA hprof f hf hp U hU hbf τ hτ
    let W := periodize l (trialProfile η d (D q))
    let F (r : ℝ) := profileTrialTest η d l s D f q r
    let G (b : ℕ) (p : ℝ × (Fin (m'+2) → Plane)) :=
      freeTransfer l (s+p.1) (s+τ) (insertion W (F p.1) b) p.2
    let V := B*A^q*U
    let M := I*V*A
    have hV : 0 < V := by positivity
    have hM : 0 ≤ M := by positivity
    have hW : Measurable W := (hprofile hd hd₁ (hD q) (hD₁ q) hl hlt).1
    have hWb := hprof q (Nat.lt_succ_self _)
    have hF (b : ℕ) := profile_measurable_periodic η hd hd₁ (zero_lt_one.trans_le hl) hlt s D hD hf hp q b
    have hIns (b : ℕ) := measurable_insertion_param hW (fun a => (hF a).1) b
    have hG (b : ℕ) : Measurable (G b) := by
      unfold G
      exact measurable_freeTransfer_param l (r := fun r => s+r) (t := fun _ => s+τ)
        (f := fun r => insertion W (F r) b) (measurable_const.add measurable_id) measurable_const (hIns b)
    have hprev' {r : ℝ} (hr : r ∈ Ioc 0 τ) :=
      hprev hl hlt hd hd₁ hs D hD hD₁ A hA
        (fun j hj => hprof j (hj.trans (Nat.lt_succ_self _))) hf hp U hU hbf r
        ⟨hr.1.le,hr.2.trans hτ.2⟩
    have hInsb (b : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 τ) (X) : |insertion W (F r) b X| ≤ M :=
      insertion_sup (c := b) hV.le (by positivity) (hprev' hr).1 hWb X
    have hGb (b : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 τ) (X) : |G b (r,X)| ≤ M :=
      (freeTransfer_finite_measurable_bound hl hlt (by linarith only [hs,hr.1])
        ((hIns b).comp (measurable_const.prodMk measurable_id)) (hInsb b hr)).2 X
    constructor
    · intro b X
      change |∫ r in (0:ℝ)..τ, G b (r,X)| ≤ _
      apply (abs_timeIntegral_bound hτ.1 hτ.2 hM (fun r hr => hGb b r hr X)).trans
      rw [show M = (I*B)*A^(q+1)*U by dsimp only [M,V]; rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity)) hU.le
    intro b hb
    let P := freeTupleLaw (m'+2) (s+τ)
    have hT : 0 < s+τ := by linarith only [hs,hτ.1]
    let _ : IsProbabilityMeasure P := freeTupleLaw_probability hT _
    let J := ∫ X, |f X| ∂freeTupleLaw m s
    have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
    have hpoint (r : ℝ) (hr : r ∈ Ioc 0 τ) :
        (∫ X, |G b (r,X)| ∂P) ≤ C*A^(q+1)*J := by
      have hR : 0 < s+r := by linarith only [hs,hr.1]
      have hrt : s+r ≤ s+τ := by linarith only [hr.2]
      have hh := freeTransfer_absIntegral_le hl hlt hR hrt
        ((hIns b).comp (measurable_const.prodMk measurable_id))
        (insertion_periodic (fun a => (hF a).2 r) (trialProfile η d (D q)) b)
        (show 0 < M+1 by linarith only [hM]) (fun X => (hInsb b hr X).trans (le_add_of_nonneg_right zero_le_one))
      have hi := abs_insertion_heatIntegral_le hR (show 0 ≤ A by positivity) hW hWb
        (fun a => (hF a).1.comp (measurable_const.prodMk measurable_id)) (hprev' hr).1 b
      have hsum : (∑ a ∈ Finset.range (b+1), ∫ Y, |F r a Y| ∂freeTupleLaw m' (s+r)) ≤
          (bmax+1:ℝ)*(B*A^q*J) := by
        calc
          _ ≤ ∑ _a ∈ Finset.range (b+1), B*A^q*J := by
            apply Finset.sum_le_sum
            intro a ha
            exact (hprev' hr).2 a (by have := Finset.mem_range.mp ha; omega)
          _ ≤ _ := by
            rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hb) (by positivity)
      calc
        _ ≤ _ := hh
        _ ≤ _ := hi
        _ ≤ I*A*(Nat.factorial (m'+2):ℝ)*((bmax+1)*(B*A^q*J)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (I*(Nat.factorial (m'+2):ℝ)*(bmax+1)*B)*A^(q+1)*J := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCI (by positivity)) hJ
    change (∫ X, |∫ r in (0:ℝ)..τ, G b (r,X)| ∂P) ≤ _
    have hh := timeIntegral_L1_bound P hτ.1 (hG b) measurable_zero
      (fun r hr X => ⟨hGb b r hr X,by simpa only [Pi.zero_apply,abs_zero] using hM⟩) (fun r hr => by simpa only [Pi.zero_apply,sub_zero] using hpoint r hr)
    simp only [Pi.zero_apply,intervalIntegral.integral_zero,sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_left (by positivity) hτ.2)

end KPZ.Expansion
