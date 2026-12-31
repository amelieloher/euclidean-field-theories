module

public import KPZ.Proofs.Sec06.Expansion.CenteredFree
public import KPZ.Proofs.Sec06.Expansion.CenteredInsertion
import KPZ.Proofs.Sec06.Expansion.HeightDegree
import KPZ.Proofs.Sec06.Expansion.TrialComparisonTools
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec05.Trial.Recursion
import KPZ.Proofs.Sec05.Trial.Insertion

/-! Centred order through the time-integrated trial insertions
(Step 5 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open OneStep Trial

private theorem centered_timeIntegral {m q : ℕ} {μ : Fin m → Measure Plane}
    {t : ℝ} (ht : 0 ≤ t) {G : ℝ → (Fin m → Plane) → ℝ}
    (hG : Measurable (Function.uncurry G)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r ∈ Ioc 0 t, ∀ X, |G r X| ≤ C)
    (h : ∀ r ∈ Ioc 0 t, CenteredOrder μ q (G r)) :
    CenteredOrder μ q (fun X => ∫ r in (0:ℝ)..t, G r X) := by
  let P := volume.restrict (Ioc (0:ℝ) t)
  let F (r : ℝ) (X : Fin m → Plane) := (Ioc (0:ℝ) t).indicator (fun r => G r X) r
  have hm : Measurable (Function.uncurry F) := by
    change Measurable ((Prod.fst ⁻¹' Ioc (0:ℝ) t).indicator (Function.uncurry G))
    exact hG.indicator (measurable_fst measurableSet_Ioc)
  have he (X : Fin m → Plane) : (∫ r in (0:ℝ)..t, G r X) = ∫ r, F r X ∂P := by
    rw [intervalIntegral.integral_of_le ht]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr =>
      (indicator_of_mem hr (fun r => G r X)).symm)
  simp_rw [he]
  exact CenteredOrder.integral (C := C) P
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
      simpa only [F,indicator_of_mem hr] using h r hr)
    hm (fun r X => by by_cases hr : r ∈ Ioc (0:ℝ) t <;> simp [F,hr,hC]; exact hb r hr X)

/-- An iterated profile trial loses at most `2*q-c` centred coordinates
at formal height degree `c ≤ 2*q`. -/
public theorem profileTrialTest_centered (η : Mollifier) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {d s : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hs : 0 < s)
    (D : ℕ → ℝ) (hD : ∀ j, 0 < D j) (hD₁ : ∀ j, D j ≤ 1/8)
    {m e : ℕ} {f : (Fin m → Plane) → ℝ}
    (hf : BoundedCentered (fun _ => torusFreePositionLaw l s) e f)
    (hp : IsPeriodicTest l f) {L : ℝ} (hL : 0 ≤ L) :
    ∀ q, ∃ U : ℝ, 0 ≤ U ∧
      (∀ t ∈ Icc 0 L, ∀ b X, |profileTrialTest η d l s D f q t b X| ≤ U) ∧
      ∀ t ∈ Icc 0 L, ∀ c ≤ 2*q,
        BoundedCentered (fun _ => torusFreePositionLaw l (s+t)) (e-(2*q-c))
          (profileTrialTest η d l s D f q t c) := by
  obtain ⟨A,hA,hW⟩ := profile_multiplier_bounds η
  intro q
  induction q with
  | zero =>
    obtain ⟨U,hU⟩ := hf.2.1
    have hU₀ : 0 ≤ U := (abs_nonneg (f 0)).trans (hU 0)
    refine ⟨U,hU₀,?_,?_⟩
    · intro t ht b X
      by_cases hb : b = 0
      · simpa only [profileTrialTest,ite_eq_left hb] using
          (freeTransfer_finite_measurable_bound hl hlt (t := s+t) hs hf.1 hU).2 X
      · simpa only [profileTrialTest,ite_eq_right hb,Pi.zero_apply,abs_zero] using hU₀
    · intro t ht c hc
      have he : c = 0 := by omega
      subst c
      simp only [profileTrialTest,ite_true,mul_zero,Nat.sub_zero]
      exact
        freeTransfer_centered hl hlt hs (le_add_of_nonneg_right ht.1) hf
  | succ q ih =>
    obtain ⟨U,hU,hprev,hi⟩ := ih
    let W := periodize l (trialProfile η d (D q))
    let F (r : ℝ) := profileTrialTest η d l s D f q r
    let V := A/(D q)^2
    let C := insertionConstant (m+2*q)*U*V
    have hV : 0 ≤ V := by positivity
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg (insertionConstant_nonneg _) hU) hV
    have hWm : Measurable W := (hW hd hd₁ (hD q) (hD₁ q) hl hlt).1
    have hWb (x) : |W x| ≤ V := by
      obtain ⟨hx,hy⟩ := (hW hd hd₁ (hD q) (hD₁ q) hl hlt).2.1 x
      exact (abs_of_nonneg hx).trans_le hy
    have hF (b : ℕ) := profile_measurable_periodic η hd hd₁ (zero_lt_one.trans_le hl)
      hlt s D hD hf.1 hp q b
    have hIns (b : ℕ) := measurable_insertion_param hWm (fun a => (hF a).1) b
    let G (t : ℝ) (b : ℕ) (r : ℝ) (X : Fin (m+2*q+2) → Plane) :=
      freeTransfer l (s+r) (s+t) (insertion W (F r) b) X
    have hG (t : ℝ) (b : ℕ) : Measurable (Function.uncurry (G t b)) :=
      measurable_freeTransfer_param l (r := fun r => s+r) (t := fun _ => s+t)
        (f := fun r => insertion W (F r) b) (measurable_const.add measurable_id)
        measurable_const (hIns b)
    have hGb (t : ℝ) (ht : t ∈ Icc 0 L) (b : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 t) (X) :
        |G t b r X| ≤ C := by
      have hR : 0 < s+r := by linarith only [hs,hr.1]
      have hInsb (Y) : |insertion W (F r) b Y| ≤ C :=
        insertion_sup (c := b) hU hV (hprev r ⟨hr.1.le,hr.2.trans ht.2⟩) hWb Y
      exact (freeTransfer_finite_measurable_bound hl hlt (t := s+t) hR
        ((hIns b).comp (measurable_const.prodMk measurable_id))
        hInsb).2 X
    have hbound (t : ℝ) (ht : t ∈ Icc 0 L) (b : ℕ) (X) :
        |profileTrialTest η d l s D f (q+1) t b X| ≤ L*C := by
      change |∫ r in (0:ℝ)..t, G t b r X| ≤ L*C
      rw [intervalIntegral.integral_of_le ht.1,← Real.norm_eq_abs]
      have hnorm := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
        fun r hr => (Real.norm_eq_abs _).trans_le (hGb t ht b r hr X)
      refine (norm_integral_le_of_norm_le_const hnorm).trans ?_
      rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
        ENNReal.toReal_ofReal ht.1,mul_comm C]
      exact mul_le_mul_of_nonneg_right ht.2 hC
    refine ⟨L*C,mul_nonneg hL hC,hbound,?_⟩
    intro t ht b hb
    let p := e-(2*(q+1)-b)
    have hmeas : Measurable (profileTrialTest η d l s D f (q+1) t b) := (profile_measurable_periodic η hd hd₁ (zero_lt_one.trans_le hl)
      hlt s D hD hf.1 hp (q+1) b).1.comp (measurable_const.prodMk measurable_id)
    refine ⟨hmeas,⟨L*C,hbound t ht b⟩,?_⟩
    change CenteredOrder _ p (fun X => ∫ r in (0:ℝ)..t, G t b r X)
    apply centered_timeIntegral ht.1 (hG t b) hC (hGb t ht b)
    intro r hr
    by_cases hpos : p = 0
    · intro S hS
      omega
    have hR : 0 < s+r := by linarith only [hs,hr.1]
    have hrt : s+r ≤ s+t := by linarith only [hr.2]
    have hIr (c B : ℕ) (hc : c ≤ 2*q → B ≤ e-(2*q-c)) :
        BoundedCentered (fun _ => torusFreePositionLaw l (s+r)) B (F r c) := by
      by_cases h : c ≤ 2*q
      · exact (hi r ⟨hr.1.le,hr.2.trans ht.2⟩ c h).mono (hc h)
      · rw [show F r c = 0 from profileTrialTest_eq_zero_of_degree η d l s D f q c (by omega) r]
        exact BoundedCentered.zero
    refine (freeTransfer_centered hl hlt hR hrt (q := p) (f := insertion W (F r) b) ?_).2.2
    unfold insertion
    apply insertionJet_centered _ hWm hWb
    · exact hIr b (p+2) (by intro; dsimp only [p] at *; omega)
    · split
      · exact hIr (b-1) (p+1) (by intro; dsimp only [p] at *; omega)
      · exact BoundedCentered.zero
    · split
      · exact hIr (b-2) p (by intro; dsimp only [p] at *; omega)
      · exact BoundedCentered.zero

end KPZ.Expansion
