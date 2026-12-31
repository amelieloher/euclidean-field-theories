module

public import KPZ.Proofs.Sec06.Expansion.CenteredTrial
public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.CenteredScaling
import KPZ.Proofs.Sec06.Expansion.IntervalComparison
import KPZ.Proofs.Sec06.Expansion.HeightCancellation
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec06.Expansion.ControlledRows
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec06.OneStep.WeightedProfile

/-! Centred tests through the chain of smoothing intervals (Step 5 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion
open OneStep Trial

private theorem centered_intervalTerm (η : Mollifier) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {d s S : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hs : 0 < s)
    (hδ : 1 ≤ S-s) (hl' : 1 ≤ l.toReal/Real.sqrt (S-s))
    (D : ℕ → ℝ) (hD : ∀ i, 0 < D i) (hD₁ : ∀ i, D i ≤ 1/8)
    {m e : ℕ} (a : ℕ) (q : Fin (a+1)) {f : (Fin m → Plane) → ℝ}
    (hf : BoundedCentered (fun _ => torusFreePositionLaw l s) e f) (hp : IsPeriodicTest l f) :
    BoundedCentered (fun _ => torusFreePositionLaw l S) (e-2*a)
      (intervalTrialTerm η d l s S D a f q) ∧ IsPeriodicTest l (intervalTrialTerm η d l s S D a f q) := by
  let δ := S-s
  let z := Real.sqrt δ
  let L := ENNReal.ofReal (l.toReal/z)
  have hδ₀ : 0 < δ := zero_lt_one.trans_le hδ
  have hS : 0 < S := by linarith
  have hz : 0 < z := Real.sqrt_pos.mpr hδ₀
  have hz₁ : 1 ≤ z := by dsimp only [z]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ
  have hzsq : z^2 = δ := Real.sq_sqrt hδ₀.le
  have hτ : S/z^2 = s/δ+1 := by rw [hzsq]; dsimp only [δ]; field_simp; ring
  have hd' : d/z ≤ 1 := (div_le_self hd.le hz₁).trans hd₁
  have hL : 1 ≤ L := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hl'
  have hlEq : L = l / ENNReal.ofReal z := normalizedPeriod hlt hz
  let g (X : Fin m → Plane) := f (z • X)
  have hg : BoundedCentered (fun _ => torusFreePositionLaw L (s/δ)) e g := by
    refine BoundedCentered.map (fun _ => (fun x : Plane => z • x))
      (fun _ => (continuous_const_smul z).measurable) ?_
    rw [← hzsq,torusFreePositionLaw_unscale hl hlt hz hs]
    exact hf
  have hgp : IsPeriodicTest L g := by rw [hlEq]; exact periodic_test_rescale hz hp
  obtain ⟨_,_,_,hc⟩ := profileTrialTest_centered η hL ENNReal.ofReal_lt_top
    (div_pos hd hz) hd' (div_pos hs hδ₀) D hD hD₁ hg hgp zero_le_one q
  let R := profileTrialTest η (d/z) L (s/δ) D g q 1 0
  let u : Fin (m+2*q.val) ↪ Fin (m+2*a) := ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  have hR : BoundedCentered (fun _ => torusFreePositionLaw l S) (e-2*a)
      (fun X => R (z⁻¹ • X)) := by
    refine BoundedCentered.map (fun _ => (fun x : Plane => z⁻¹ • x))
      (fun _ => (continuous_const_smul z⁻¹).measurable) ?_
    rw [torusFreePositionLaw_rescale hl hlt hz hS,hτ]
    exact (hc 1 (right_mem_Icc.mpr zero_le_one) 0 (Nat.zero_le _)).mono (by omega)
  have hper : IsPeriodicTest (l / ENNReal.ofReal z) R := hlEq ▸
    (profile_measurable_periodic η (div_pos hd hz) hd' (zero_lt_one.trans_le hL)
      ENNReal.ofReal_lt_top (s/δ) D hD hg.1 hgp q 0).2 1
  exact ⟨hR.select (μ := fun _ => torusFreePositionLaw l S) u,fun β hβ X =>
    periodic_test_unscale hz hper (β ∘ u) (fun i => hβ (u i)) (X ∘ u)⟩

public theorem centered_normalize {l : ℝ≥0∞} {m q : ℕ} {μ : Fin m → Measure Plane}
    {f : (Fin m → Plane) → ℝ} (hf : BoundedCentered μ q f) (hp : IsPeriodicTest l f)
    (ν : PositionMeasures m) (h : ∀ g ∈ unitTests l m, CenteredOrder μ q g → integrateSigned ν g = 0) :
    integrateSigned ν f = 0 := by
  obtain ⟨U,hU⟩ := hf.2.1
  let M := U+1
  have hM : 0 < M := by dsimp [M]; linarith [(abs_nonneg _).trans (hU 0)]
  have he := hf.const_mul M⁻¹
  have hb (X) : |M⁻¹ * f X| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hM),← div_eq_inv_mul,div_le_one₀ hM]
    exact (hU _).trans (le_add_of_nonneg_right zero_le_one)
  have hh := h _ ⟨he.1,fun β hβ X => congrArg (M⁻¹ * ·) (hp β hβ X),hb⟩ he.2.2
  rw [integrateSigned_test_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hM.ne')

public theorem centered_sum_measures {m : ℕ} {ι : Type*} (s : Finset ι) (V : ι → PositionMeasures m)
    {f : (Fin m → Plane) → ℝ} (hf : Measurable f) (hB : ∀ X, |f X| ≤ 1) :
    integrateSigned (∑ i ∈ s, V i) f = ∑ i ∈ s, integrateSigned (V i) f :=
  VectorMeasure.integral_finsetSum_vectorMeasure
    (fun i _ => OneStep.signedIntegrable_bdd (V i) hf hB)

public theorem PolynomialData.interval_centered {η : Mollifier} {K n N n₀ n₁ n₂ r₁ r₂ : ℕ}
    {A : ℝ} {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ} {d T : ℝ} {l : ℝ≥0∞}
    {P : ℕ → PositionMeasures (n₀+n₁+n₂)}
    (D : PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hT : T ∈ Icc 0 1) (hN : 1 ≤ N) (hα : ∀ m q, 3 ≤ αs m q) :
    ∀ p i m j, p+i = N → m+2*j ≤ n+2*K → j ≤ K →
      ∀ f ∈ unitTests l m, CenteredOrder (fun _ => torusFreePositionLaw l (smoothingSchedule l T i))
        (2*j+1) f → integrateSigned (intervalCoefficient D.intervalMap
          (freePositions l (smoothingSchedule l T N)) i p m j) f = 0 := by
  let t (i : ℕ) := smoothingSchedule l T i
  have ht (i : ℕ) : 1 ≤ t i := (terminalSchedule_bounds hl hlt hT i).1
  have ht₀ (i) := zero_lt_one.trans_le (ht i)
  intro p
  induction p with
  | zero =>
    intro i m j hi hm hj f hf hc
    have hi' : i = N := by omega
    subst i
    rw [intervalCoefficient]
    split
    · rw [integrate_freePositions hl hlt (ht₀ N),torusFreeTuple_product l (ht₀ N)]
      let _ := torusFreePositionLaw_probability l (ht₀ N)
      exact hc ∅ (by simp) _ (fun _ _ => rfl)
    · exact VectorMeasure.integral_zero_vectorMeasure
  | succ p ih =>
    intro i m j hi hm hj f hf hc
    rw [intervalCoefficient,centered_sum_measures _ _ hf.1 hf.2.2]
    refine Finset.sum_eq_zero fun a ha => ?_
    have haj := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hν := D.interval_projected hl hlt (ht₀ N) p (i+1) (m+2*a) (j-a)
      (by omega) (by omega) (by omega)
    rw [((D.interval i m (by omega) (by omega) a (by omega)).2 _ hν).2 f hf]
    refine Finset.sum_eq_zero fun q _ => ?_
    let s := t i
    let S := t (i+1)
    let δ := S-s
    let z := Real.sqrt δ
    have hl₁ : 1 ≤ l.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
    have hδeq : δ = min s (l.toReal^2) := by
      change (s + min s (l.toReal^2))-s = _
      ring
    have hδ : 1 ≤ δ := by rw [hδeq]; exact le_min (ht i) (one_le_pow₀ hl₁)
    have hz : 1 ≤ z := by dsimp only [z]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ
    have hzL : z ≤ l.toReal := (Real.sqrt_le_iff).mpr
      ⟨ENNReal.toReal_nonneg,hδeq ▸ min_le_right _ _⟩
    have hside : 1 ≤ l.toReal/z := (le_div_iff₀ (zero_lt_one.trans_le hz)).mpr
      (by simpa only [one_mul] using hzL)
    obtain ⟨h,hp⟩ := centered_intervalTerm η hl hlt hd hd₁ (ht₀ i) (S := S) hδ hside
      (fun q => Real.exp (-(αs m q*N))) (fun _ => Real.exp_pos _)
      (fun q => oneStep_cutoff_le (hα m q) hN) a q
      (show BoundedCentered _ _ f from ⟨hf.1,⟨1,hf.2.2⟩,hc⟩) hf.2.1
    exact mul_eq_zero_of_right _ (centered_normalize (h.mono (by omega : 2*(j-a)+1 ≤ 2*j+1-2*a))
      hp _ (ih (i+1) (m+2*a) (j-a) (by omega) (by omega) (by omega)))

end KPZ.Expansion
