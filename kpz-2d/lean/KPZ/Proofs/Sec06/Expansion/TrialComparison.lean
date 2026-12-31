module

public import KPZ.Proofs.Sec06.Expansion.TrialComparisonTools
import KPZ.Proofs.Sec06.Expansion.InsertionL1
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec05.Trial.Recursion

/-! Comparison of normalized trial recursions in two finite periods,
using the common lifted free Gaussian marginals (Step 4 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Trial OneStep

private theorem abs_timeIntegral_le {t M : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hb : ∀ r ∈ Ioc 0 t, |f r| ≤ M) :
    |∫ r in (0 : ℝ)..t, f r| ≤ M := by
  rw [intervalIntegral.integral_of_le ht, ← Real.norm_eq_abs]
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) t)))
  have ha := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))).mono
    fun r hr => (Real.norm_eq_abs _).trans_le (hb r hr)
  have he : μ.real univ = t := by
    rw [measureReal_def, show μ univ = ENNReal.ofReal t by
      rw [show μ = volume.restrict (Ioc 0 t) from rfl, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Ioc, sub_zero], ENNReal.toReal_ofReal ht]
  exact (norm_integral_le_of_norm_le_const (μ := μ) ha).trans
    (by rw [he]; exact mul_le_of_le_one_right hM ht₁)

private theorem freeDifferenceIntegral_nonneg {n : ℕ} (f g : (Fin n → Plane) → ℝ)
    (s : ℝ) : 0 ≤ ∫ X, |f X-g X| ∂freeTupleLaw n s :=
  integral_nonneg fun _ => abs_nonneg _

/-- Uniform in the periods and the supplied profile bound. Each recursion level
incurs one factor of the profile bound. -/
public theorem profileTrialTest_two_periods_L1 (η : Mollifier) (n bmax : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ q : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {l L : ℝ≥0∞}, 1 ≤ l → l < ⊤ → 1 ≤ L → L < ⊤ →
      Real.sqrt 2 ≤ min l.toReal L.toReal →
      ∀ {d e : ℝ}, 0 < d → d ≤ 1 → 0 < e → e ≤ 1 →
      ∀ (D : ℕ → ℝ), (∀ j, 0 < D j) → (∀ j, D j ≤ 1/8) →
      ∀ A : ℝ, 1 ≤ A →
      (∀ j < q, ∀ x, |periodize l (trialProfile η d (D j)) x| ≤ A ∧
        |periodize L (trialProfile η e (D j)) x| ≤ A) →
      (∀ j < q, ∀ x, ‖x‖ ≤ min l.toReal L.toReal / 2 →
        periodize l (trialProfile η d (D j)) x = periodize L (trialProfile η e (D j)) x) →
      ∀ {f g : (Fin n → Plane) → ℝ}, Measurable f → Measurable g →
      IsPeriodicTest l f → IsPeriodicTest L g → ∀ U : ℝ, 0 < U →
      (∀ X, |f X| ≤ U) → (∀ X, |g X| ≤ U) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ b X, |profileTrialTest η d l 1 D f q τ b X| ≤ C * A^q * U ∧
        |profileTrialTest η e L 1 D g q τ b X| ≤ C * A^q * U) ∧
      ∀ b ≤ bmax,
        (∫ X, |profileTrialTest η d l 1 D f q τ b X -
          profileTrialTest η e L 1 D g q τ b X| ∂freeTupleLaw (n+2*q) (1+τ)) ≤
        C * A^q * ((∫ X, |f X-g X| ∂freeTupleLaw n 1) +
          U * Real.exp (-γ * (min l.toReal L.toReal)^2)) := by
  obtain ⟨c,C₀,hc,hC₀,htransfer⟩ := freeTransfer_two_periods_L1
  let γ := min c (1/128)
  have hγ : 0 < γ := lt_min hc (by norm_num)
  refine ⟨γ,hγ,?_⟩
  have hexp (z : ℝ) : Real.exp (-c*z^2) ≤ Real.exp (-γ*z^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  have hsqrt {r : ℝ} (hr : r ≤ 1) : Real.sqrt (1 + r) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by linarith only [hr])
  obtain ⟨_,_,hprofile⟩ := profile_multiplier_bounds η
  intro q
  induction q with
  | zero =>
    let C := 1 + C₀ * n
    have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
    refine ⟨C,hC,?_⟩
    intro l L hl hlt hL hLt hscale d e hd hd₁ he he₁ D hD hD₁ A hA hprof heq f g hf hg hp hq U hU hbf hbg τ hτ
    have ht : (1:ℝ) ≤ 1 + τ := le_add_of_nonneg_right hτ.1
    have h₁ := (freeTransfer_finite_measurable_bound hl hlt (t := 1+τ) zero_lt_one hf hbf).2
    have h₂ := (freeTransfer_finite_measurable_bound hL hLt (t := 1+τ) zero_lt_one hg hbg).2
    have hCU : U ≤ C * A^0 * U := by
      rw [pow_zero,mul_one]
      exact le_mul_of_one_le_left hU.le hC
    constructor
    · intro b X
      by_cases hb : b = 0
      · simpa only [profileTrialTest, ite_eq_left hb] using
          ⟨(h₁ X).trans hCU,(h₂ X).trans hCU⟩
      · simp only [profileTrialTest, ite_eq_right hb, Pi.zero_apply, abs_zero]
        exact ⟨hU.le.trans hCU,hU.le.trans hCU⟩
    intro b hbmax
    let E := ∫ X, |f X-g X| ∂freeTupleLaw n 1
    let z := min l.toReal L.toReal
    have hE : 0 ≤ E := freeDifferenceIntegral_nonneg f g 1
    by_cases hb : b = 0
    · simp only [profileTrialTest, ite_eq_left hb, pow_zero,mul_one]
      apply (htransfer hl hlt hL hLt zero_lt_one ht (by linarith only [hτ.2])
        ((hsqrt hτ.2).trans hscale) hf hg hp hq U hU hbf hbg).trans
      change E + C₀ * n * U * Real.exp (-c*z^2) ≤ C * (E + U * Real.exp (-γ*z^2))
      calc
        _ ≤ E + C₀ * n * U * Real.exp (-γ*z^2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hexp z) (by positivity)) E
        _ ≤ _ := by dsimp only [C]; nlinarith only [show 0 ≤ C₀ * n * E by positivity,
          show 0 ≤ U * Real.exp (-γ*z^2) by positivity]
    · simp only [profileTrialTest, ite_eq_right hb, Pi.zero_apply, sub_self, abs_zero, integral_zero]
      exact mul_nonneg (by positivity) (add_nonneg hE (by positivity))
  | succ q ih =>
    obtain ⟨B,hB,hprev⟩ := ih
    let m := n+2*q
    let I := insertionConstant m
    let J := (Nat.factorial (m+2) : ℝ)
    let C := 1 + I*B + I*J*(bmax+1)*B + I*B*2*(2*(m+2)) + C₀*(m+2)*I*B
    have hI : 0 ≤ I := insertionConstant_nonneg m
    have hIpos : 0 < I := by
      dsimp [I, insertionConstant]
      positivity
    have hC : 1 ≤ C := by
      dsimp only [C]
      linarith only [show 0 ≤ I*B by positivity, show 0 ≤ I*J*(bmax+1)*B by positivity,
        show 0 ≤ I*B*2*(2*(m+2)) by positivity, show 0 ≤ C₀*(m+2)*I*B by positivity]
    refine ⟨C,hC,?_⟩
    intro l L hl hlt hL hLt hscale d e hd hd₁ he he₁ D hD hD₁ A hA hprof heq f g hf hg hp hq U hU hbf hbg τ hτ
    let z := min l.toReal L.toReal
    let E := (∫ X, |f X-g X| ∂freeTupleLaw n 1) + U * Real.exp (-γ*z^2)
    let V := B * A^q * U
    let M := I * V * A
    have hV : 0 < V := by positivity
    have hM : 0 < M := by positivity
    have hE : 0 ≤ E := add_nonneg (freeDifferenceIntegral_nonneg f g 1) (by positivity)
    have hEexp : U * Real.exp (-γ*z^2) ≤ E :=
      le_add_of_nonneg_left (freeDifferenceIntegral_nonneg f g 1)
    let F (r : ℝ) := profileTrialTest η d l 1 D f q r
    let G (r : ℝ) := profileTrialTest η e L 1 D g q r
    let W := periodize l (trialProfile η d (D q))
    let W' := periodize L (trialProfile η e (D q))
    have hF (b : ℕ) := profile_measurable_periodic η hd hd₁
      (zero_lt_one.trans_le hl) hlt 1 D hD hf hp q b
    have hG (b : ℕ) := profile_measurable_periodic η he he₁
      (zero_lt_one.trans_le hL) hLt 1 D hD hg hq q b
    have hmW : Measurable W := (hprofile hd hd₁ (hD q) (hD₁ q) hl hlt).1
    have hmW' : Measurable W' := (hprofile he he₁ (hD q) (hD₁ q) hL hLt).1
    have hprev' {r : ℝ} (hr : r ∈ Icc 0 1) :=
      hprev hl hlt hL hLt hscale hd hd₁ he he₁ D hD hD₁ A hA
        (fun j hj => hprof j (hj.trans (Nat.lt_succ_self _)))
        (fun j hj => heq j (hj.trans (Nat.lt_succ_self _))) hf hg hp hq U hU hbf hbg r hr
    have hstep (b : ℕ) :
        Measurable (Function.uncurry (fun r => insertion W (F r) b)) ∧
        Measurable (Function.uncurry (fun r => insertion W' (G r) b)) :=
      ⟨measurable_insertion_param hmW (fun a => (hF a).1) b,
       measurable_insertion_param hmW' (fun a => (hG a).1) b⟩
    let H (b : ℕ) (p : ℝ × (Fin (m+2) → Plane)) :=
      freeTransfer l (1+p.1) (1+τ) (insertion W (F p.1) b) p.2
    let H' (b : ℕ) (p : ℝ × (Fin (m+2) → Plane)) :=
      freeTransfer L (1+p.1) (1+τ) (insertion W' (G p.1) b) p.2
    have hHm (b : ℕ) : Measurable (H b) :=
      measurable_freeTransfer_param l (r := fun r => 1+r) (t := fun _ => 1+τ)
        (measurable_const.add measurable_id) measurable_const (hstep b).1
    have hHm' (b : ℕ) : Measurable (H' b) :=
      measurable_freeTransfer_param L (r := fun r => 1+r) (t := fun _ => 1+τ)
        (measurable_const.add measurable_id) measurable_const (hstep b).2
    have hr₁ {r : ℝ} (hr : r ∈ Ioc 0 τ) : r ∈ Icc 0 1 :=
      ⟨hr.1.le,hr.2.trans hτ.2⟩
    have hIns (b : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 τ) (X : Fin (m+2) → Plane) :
        |insertion W (F r) b X| ≤ M ∧ |insertion W' (G r) b X| ≤ M :=
      ⟨insertion_sup (c := b) hV.le (by positivity) (fun a Y => ((hprev' (hr₁ hr)).1 a Y).1)
        (fun x => (hprof q (Nat.lt_succ_self _) x).1) X,
       insertion_sup (c := b) hV.le (by positivity) (fun a Y => ((hprev' (hr₁ hr)).1 a Y).2)
        (fun x => (hprof q (Nat.lt_succ_self _) x).2) X⟩
    have hHB (b : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 τ) (X : Fin (m+2) → Plane) :
        |H b (r,X)| ≤ M ∧ |H' b (r,X)| ≤ M := by
      have hR : 0 < 1+r := by linarith only [hr.1]
      exact ⟨(freeTransfer_finite_measurable_bound hl hlt hR
        ((hstep b).1.comp (measurable_const.prodMk measurable_id)) (fun Y => (hIns b hr Y).1)).2 X,
        (freeTransfer_finite_measurable_bound hL hLt hR
        ((hstep b).2.comp (measurable_const.prodMk measurable_id)) (fun Y => (hIns b hr Y).2)).2 X⟩
    constructor
    · intro b X
      have hh : M ≤ C * A^(q+1) * U := by
        have hCB : I*B ≤ C := by dsimp only [C]; linarith [show 0 ≤ I*J*(bmax+1)*B by positivity,
          show 0 ≤ I*B*2*(2*(m+2)) by positivity, show 0 ≤ C₀*(m+2)*I*B by positivity]
        calc
          M = (I*B) * A^(q+1) * U := by dsimp only [M,V]; rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity)) hU.le
      change |∫ r in (0:ℝ)..τ, H b (r,X)| ≤ _ ∧ |∫ r in (0:ℝ)..τ, H' b (r,X)| ≤ _
      exact ⟨(abs_timeIntegral_le hτ.1 hτ.2 hM.le
        (fun r hr => (hHB b r hr X).1)).trans hh,
        (abs_timeIntegral_le hτ.1 hτ.2 hM.le
        (fun r hr => (hHB b r hr X).2)).trans hh⟩
    intro b hb
    let μ := freeTupleLaw (m+2) (1+τ)
    let _ : IsProbabilityMeasure μ := freeTupleLaw_probability (by linarith only [hτ.1]) (m+2)
    have hrate (r : ℝ) (hr : r ∈ Ioc 0 τ) :
        Real.exp (-((z/4)^2) / (4*(1+r))) ≤ Real.exp (-γ*z^2) := by
      apply Real.exp_le_exp.mpr
      have hR : 0 < 4*(1+r) := by linarith only [hr.1]
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hR]
      have hγ' : γ ≤ 1/128 := min_le_right _ _
      have hR' : 4*(1+r) ≤ 8 := by linarith only [(hr₁ hr).2]
      calc
        γ * z^2 * (4*(1+r)) ≤ (1/128) * z^2 * 8 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hγ' (sq_nonneg z)) hR' hR.le (by positivity)
        _ = _ := by ring
    have hpoint (r : ℝ) (hr : r ∈ Ioc 0 τ) :
        (∫ X, |H b (r,X)-H' b (r,X)| ∂μ) ≤ C * A^(q+1) * E := by
      have hR : 0 < 1+r := by linarith only [hr.1]
      have hZ : 0 ≤ z/4 := div_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by norm_num)
      have hi := abs_insertion_difference_integral_le hR (show 0 ≤ A by positivity) hV.le hZ
        hmW hmW' (fun x => (hprof q (Nat.lt_succ_self _) x).1)
        (fun x => (hprof q (Nat.lt_succ_self _) x).2)
        (fun x hx => heq q (Nat.lt_succ_self _) x (hx.trans_eq (by ring)))
        (fun a => (hF a).1.comp (measurable_const.prodMk measurable_id))
        (fun a => (hG a).1.comp (measurable_const.prodMk measurable_id))
        (fun a X => ((hprev' (hr₁ hr)).1 a X).1) (fun a X => ((hprev' (hr₁ hr)).1 a X).2) b
      have hftr := htransfer hl hlt hL hLt hR (by linarith only [hr.2])
        (by linarith only [hτ.2]) ((hsqrt hτ.2).trans hscale)
        ((hstep b).1.comp (measurable_const.prodMk measurable_id))
        ((hstep b).2.comp (measurable_const.prodMk measurable_id))
        (insertion_periodic (fun a => (hF a).2 r) (trialProfile η d (D q)) b)
        (insertion_periodic (fun a => (hG a).2 r) (trialProfile η e (D q)) b)
        M hM (fun X => (hIns b hr X).1) (fun X => (hIns b hr X).2)
      have hsum : (∑ a ∈ Finset.range (b+1), ∫ X, |F r a X-G r a X| ∂freeTupleLaw m (1+r)) ≤
          (bmax+1 : ℝ) * (B * A^q * E) := by
        calc
          _ ≤ ∑ _a ∈ Finset.range (b+1), B * A^q * E := by
            apply Finset.sum_le_sum
            intro a ha
            exact (hprev' (hr₁ hr)).2 a (by have := Finset.mem_range.mp ha; omega)
          _ ≤ _ := by
            rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hb) (by positivity)
      have hterm₁ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ I*A*J by positivity)
      have hterm₂ := mul_le_mul_of_nonneg_left (hrate r hr)
        (show 0 ≤ I*V*(2*A)*(2*(m+2)) by positivity)
      have hterm₃ := mul_le_mul_of_nonneg_left (hexp z)
        (show 0 ≤ C₀*(m+2)*M by positivity)
      have href : (∫ X, |H b (r,X)-H' b (r,X)| ∂μ) ≤
          (∫ X, |insertion W (F r) b X-insertion W' (G r) b X| ∂freeTupleLaw (m+2) (1+r)) +
          C₀*(m+2)*M*Real.exp (-c*z^2) := by
        rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_add]
        exact hftr
      have hins : (∫ X, |insertion W (F r) b X-insertion W' (G r) b X| ∂freeTupleLaw (m+2) (1+r)) ≤
          I*A*J*(∑ a ∈ Finset.range (b+1), ∫ X, |F r a X-G r a X| ∂freeTupleLaw m (1+r)) +
          I*V*(2*A)*(2*(m+2))*Real.exp (-((z/4)^2)/(4*(1+r))) := hi
      calc
        _ ≤ _ := href
        _ ≤ _ := add_le_add_left hins _
        _ ≤ _ := add_le_add (add_le_add hterm₁ hterm₂) hterm₃
        _ ≤ _ := by
          have htail₂ := mul_le_mul_of_nonneg_left hEexp
            (show 0 ≤ I*B*2*(2*(m+2))*A^(q+1) by positivity)
          have htail₃ := mul_le_mul_of_nonneg_left hEexp
            (show 0 ≤ C₀*(m+2)*I*B*A^(q+1) by positivity)
          dsimp only [M,V,C]
          rw [pow_succ] at htail₂ htail₃
          rw [show A ^ (q+1) = A^q*A from pow_succ _ _]
          nlinarith only [htail₂,htail₃,show 0 ≤ (1+I*B)* (A^q*A) * E by positivity]
    change (∫ X, |(∫ r in (0:ℝ)..τ, H b (r,X)) - ∫ r in (0:ℝ)..τ, H' b (r,X)| ∂μ) ≤ _
    exact (timeIntegral_L1_bound μ hτ.1 (hHm b) (hHm' b) (hHB b) hpoint).trans
      (mul_le_of_le_one_left (by positivity) hτ.2)

end KPZ.Expansion
