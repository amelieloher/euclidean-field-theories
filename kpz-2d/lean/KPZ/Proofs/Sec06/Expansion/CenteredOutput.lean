module

public import KPZ.Proofs.Sec06.Expansion.CenteredInterval
public import KPZ.Proofs.Sec06.Expansion.CenteredBlocks
import KPZ.Proofs.Sec06.Expansion.HeightDegree
import KPZ.Proofs.Sec06.Expansion.HeightCancellation
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec06.Expansion.VariationTests
import KPZ.Proofs.Sec06.Expansion.ControlledRows
import KPZ.Proofs.Sec06.OneStep.WeightedProfile
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! Counting the surviving centred factors of the two future rows (Step 5 of the proof of Theorem
6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion
open Futures Trial OneStep Foundations

private theorem centered_profile (η : Mollifier) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {d T : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hT : T ∈ Icc 0 1)
    (D : ℕ → ℝ) (hD : ∀ i, 0 < D i) (hD₁ : ∀ i, D i ≤ 1/8)
    {m e : ℕ} (q r : ℕ) {f : (Fin m → Plane) → ℝ} (hf : f ∈ unitTests l m)
    (hc : CenteredOrder (fun _ => torusFreePositionLaw l 1) e f) :
    BoundedCentered (fun _ => torusFreePositionLaw l (1+T)) (e+r-2*q)
      (profileTrialTest η d l 1 D f q T r) := by
  by_cases hr : r ≤ 2*q
  · obtain ⟨_,_,_,h⟩ := profileTrialTest_centered η hl hlt hd hd₁ one_pos D hD hD₁
      (show BoundedCentered _ _ f from ⟨hf.1,⟨1,hf.2.2⟩,hc⟩) hf.2.1 zero_le_one q
    exact (h T hT r hr).mono (by omega)
  · rw [profileTrialTest_eq_zero_of_degree η d l 1 D f q r (by omega) T]
    exact BoundedCentered.zero

private theorem centered_output (η : Mollifier) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {d T : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hT : T ∈ Icc 0 1)
    (D₁ D₂ : ℕ → ℝ) (hD₁ : ∀ i, 0 < D₁ i ∧ D₁ i ≤ 1/8) (hD₂ : ∀ i, 0 < D₂ i ∧ D₂ i ≤ 1/8)
    {n₀ n₁ n₂ e₀ e₁ e₂ : ℕ} (r₁ r₂ a : ℕ) (b : ℕ → ℕ → ℕ → ℝ)
    {f₀ : (Fin n₀ → Plane) → ℝ} {f₁ : (Fin n₁ → Plane) → ℝ} {f₂ : (Fin n₂ → Plane) → ℝ}
    (h₀ : f₀ ∈ unitTests l n₀) (h₁ : f₁ ∈ unitTests l n₁) (h₂ : f₂ ∈ unitTests l n₂)
    (hc₀ : CenteredOrder (fun _ => torusFreePositionLaw l (1+T)) e₀ f₀)
    (hc₁ : CenteredOrder (fun _ => torusFreePositionLaw l 1) e₁ f₁)
    (hc₂ : CenteredOrder (fun _ => torusFreePositionLaw l 1) e₂ f₂) :
    BoundedCentered (fun _ => torusFreePositionLaw l (1+T)) (e₀+e₁+e₂+r₁+r₂-2*a)
      (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b (blockTest f₀ f₁ f₂)) := by
  unfold futureCoefficientRow
  apply BoundedCentered.const_mul
  refine BoundedCentered.sum _ fun q₁ _ => BoundedCentered.sum _ fun q₂ _ => ?_
  by_cases h : q₁+q₂ ≤ a
  · simp only [dite_eq_left h]
    apply BoundedCentered.const_mul
    have hu₁ (i) : D₁ i ∈ Ioc (0:ℝ) 1 := ⟨(hD₁ i).1,(hD₁ i).2.trans (by norm_num)⟩
    have hu₂ (i) : D₂ i ∈ Ioc (0:ℝ) 1 := ⟨(hD₂ i).1,(hD₂ i).2.trans (by norm_num)⟩
    have hF := centered_profile η hl hlt hd hd₁ hT D₁ (fun i => (hD₁ i).1)
      (fun i => (hD₁ i).2) q₁ r₁ h₁ hc₁
    have hG := centered_profile η hl hlt hd hd₁ hT D₂ (fun i => (hD₂ i).1)
      (fun i => (hD₂ i).2) q₂ r₂ h₂ hc₂
    have hH := centered_blocks (torusFreePositionLaw l (1+T))
      (show n₀+(n₁+2*q₁)+(n₂+2*q₂) ≤ n₀+n₁+n₂+2*a by omega)
      (show BoundedCentered _ _ f₀ from ⟨h₀.1,⟨1,h₀.2.2⟩,hc₀⟩) hF hG
    rw [show futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h (blockTest f₀ f₁ f₂) = _
      from funext (futureProfileRow_blockTest η hd hd₁ (zero_lt_one.trans_le hl) hlt D₁ D₂
        hu₁ hu₂ hT.1 h h₁ h₂ (f₀ := f₀) (r₁ := r₁) (r₂ := r₂))]
    have he : n₀+(n₁+2*q₁) = n₀+n₁+2*q₁ := by omega
    have heq : block (m := n₀+n₁+n₂+2*a) (n := n₂+2*q₂) (o := n₀+n₁+2*q₁) (by omega) =
        block (o := n₀+(n₁+2*q₁)) (by omega) := by
      funext X i
      exact congrArg X (Fin.ext (congrArg (· + i.val) he.symm))
    rw [heq]
    exact hH.mono (by omega)
  · simp only [dite_eq_right h]
    exact BoundedCentered.zero

private theorem centered_project {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {m q : ℕ} {s : ℝ} {f : (Fin m → Plane) → ℝ}
    (hf : BoundedCentered (fun _ => torusFreePositionLaw l s) q f)
    (ν : PositionMeasures m) (hν : IsProjectedMeasure l ν)
    (h : ∀ g ∈ unitTests l m, CenteredOrder (fun _ => torusFreePositionLaw l s) q g →
      integrateSigned ν g = 0) : integrateSigned ν f = 0 := by
  obtain ⟨U,hU⟩ := hf.2.1
  let M := U+1
  have hM : 0 < M := by dsimp [M]; linarith [(abs_nonneg _).trans (hU 0)]
  have he := hf.const_mul M⁻¹
  have hb (X) : |M⁻¹ * f X| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hM),← div_eq_inv_mul,div_le_one₀ hM]
    exact (hU _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hg,hg'⟩ := projected_unitTest hl hlt he.1 hb
  have hm : Measurable (torusRepresentative l) :=
    (measurable_pi_apply (0 : Fin 1)).comp
      ((torusPositionProjection_measurable l 1).comp (measurable_pi_iff.mpr fun _ => measurable_id))
  have hid : (torusFreePositionLaw l s).map (torusRepresentative l) = torusFreePositionLaw l s := by
    unfold torusFreePositionLaw
    rw [Measure.map_map hm hm]
    exact congrArg (fun g => (freePositionLaw s).map g) (funext fun x =>
      congrFun (torusPositionProjection_idempotent (ENNReal.toReal_pos
        (zero_lt_one.trans_le hl).ne' hlt.ne).ne' (fun _ : Fin 1 => x)) 0)
  have hc := BoundedCentered.map (μ := fun _ : Fin m => torusFreePositionLaw l s)
    (q := q) (f := fun X => M⁻¹ * f X) (fun _ => torusRepresentative l) (fun _ => hm)
    (by rw [hid]; exact he)
  have hh := h _ hg hc.2.2
  rw [hg' ν hν,integrateSigned_test_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hM.ne')

public theorem PolynomialData.blocks_zero {η : Mollifier} {K n N n₀ n₁ n₂ r₁ r₂ : ℕ}
    {A : ℝ} {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ} {d T : ℝ} {l : ℝ≥0∞}
    {P : ℕ → PositionMeasures (n₀+n₁+n₂)}
    (D : PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hT : T ∈ Icc 0 1) (hN : 1 ≤ N) (hm : n₀+n₁+n₂ ≤ n)
    (hs : ∀ m q, 3 ≤ αs m q) (ho : ∀ m r q, 3 ≤ αo m r q)
    {j e₀ e₁ e₂ : ℕ} (hj : j ≤ K)
    {f₀ : (Fin n₀ → Plane) → ℝ} {f₁ : (Fin n₁ → Plane) → ℝ} {f₂ : (Fin n₂ → Plane) → ℝ}
    (h₀ : f₀ ∈ unitTests l n₀) (h₁ : f₁ ∈ unitTests l n₁) (h₂ : f₂ ∈ unitTests l n₂)
    (hc₀ : CenteredOrder (fun _ => torusFreePositionLaw l (1+T)) e₀ f₀)
    (hc₁ : CenteredOrder (fun _ => torusFreePositionLaw l 1) e₁ f₁)
    (hc₂ : CenteredOrder (fun _ => torusFreePositionLaw l 1) e₂ f₂)
    (hdeg : 2*j < e₀+e₁+e₂+r₁+r₂) : integrateSigned (P j) (blockTest f₀ f₁ f₂) = 0 := by
  have hf := blockTest_unit h₀ h₁ h₂
  rw [D.polynomial,observationPolynomialCoefficient,centered_sum_measures _ _ hf.1 hf.2.2]
  refine Finset.sum_eq_zero fun a ha => ?_
  have haj := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hν := D.interval_projected hl hlt (zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT N).1)
    N 0 (n₀+n₁+n₂+2*a) (j-a) (by omega) (by omega) (by omega)
  rw [((D.output a (haj.trans hj)).2 _ hν).2 _ hf]
  let J (m r q : ℕ) := Real.exp (-(αo m r q*N))
  have hJ (m r q) : 0 < J m r q ∧ J m r q ≤ 1/8 :=
    ⟨Real.exp_pos _,oneStep_cutoff_le (ho m r q) hN⟩
  have hh := centered_output η hl hlt hd hd₁ hT (J n₁ r₁) (J n₂ r₂) (hJ _ _) (hJ _ _)
    r₁ r₂ a D.outputScalar h₀ h₁ h₂ hc₀ hc₁ hc₂
  exact centered_project hl hlt (hh.mono (by omega : 2*(j-a)+1 ≤ e₀+e₁+e₂+r₁+r₂-2*a)) _ hν
    (D.interval_centered hl hlt hd hd₁ hT hN hs N 0 _ (j-a) (by omega) (by omega) (by omega))

end KPZ.Expansion
