module

public import SigmaModel.Proofs.Loc.PinUpper.Chart
public import SigmaModel.Proofs.Loc.PinUpper.Tail

/-! Comparison of the short-chord mass with the pinned cap integral (L3157–L3168). -/

public section

open MeasureTheory Set Matrix
open scoped Matrix ENNReal

namespace SigmaModel.LocPinUpperAux

open DriftTorus

private theorem cap_integral {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 0 < n) (o : X) (e : Sph n) {M : Matrix X X ℝ}
    (hM : M.PosSemidef) (hA : (Bg.pinnedMatrix M o).PosDef) {b : ℝ} (hb : 0 < b)
    (hsmall : 4 * ((n - 1 : ℕ) : ℝ) * (Bg.pinnedMatrix M o)⁻¹.trace ≤ b) :
    let A := Bg.pinnedMatrix M o
    let f := fun q : Config X n =>
      if ∀ x, ‖(q x : Amb n) - (q o : Amb n)‖ ≤ 1 / 2 then
        ENNReal.ofReal (Real.exp (-b * (∑ x, ∑ y, M x y * inner ℝ
          (q x : Amb n) (q y : Amb n)) / 2))
      else 0
    (∫⁻ q, f q ∂productUnif X n) ≤ ENNReal.ofReal (Real.exp (
      2 * ((n - 1 : ℕ) : ℝ) * A⁻¹.trace / b +
      ((n - 1 : ℕ) : ℝ) / 2 *
        ((Fintype.card (FreeSites o) : ℝ) * Real.log (2 * Real.pi / b) - Real.log A.det) -
      (Fintype.card (FreeSites o) : ℝ) * Real.log (locSphereArea n))) := by
  classical
  intro A f
  have hf : Measurable f := by
    unfold f
    apply Measurable.ite
    · simpa only [Set.ofPred_forall] using (MeasurableSet.iInter fun x : X =>
        measurableSet_le (f := fun q : Config X n => ‖(q x : Amb n) - (q o : Amb n)‖)
          (by fun_prop) measurable_const (g := fun _ => (1 / 2 : ℝ)))
    · fun_prop
    · exact measurable_const
  have hr (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config X n) : f (rotConfig g q) = f q := by
    simp only [f, rotConfig, rotSpin, Subtype.coe_mk, ← map_sub g,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]
  rw [lintegral_pin hn o e hf hr]
  refine (le_of_eq ?_).trans (pinned_cap_integral hn o e hM hA hb hsmall)
  apply lintegral_congr
  intro q
  have ho : insertPin o e q o = e := by simp [insertPin]
  have he : (∀ x, ‖(insertPin o e q x : Amb n) - (insertPin o e q o : Amb n)‖ ≤ 1 / 2) ↔
      ∀ x : FreeSites o, ‖(q x : Amb n) - (e : Amb n)‖ ≤ 1 / 2 := by
    rw [ho]
    constructor
    · intro h x
      simpa only [insertPin, dite_eq_left x.property] using h x.val
    · intro h x
      by_cases hx : x ≠ o
      · simpa only [insertPin, dite_eq_left hx] using h ⟨x, hx⟩
      · simp [insertPin, show x = o by simpa using hx]
  dsimp only [f]
  by_cases h : ∀ x : FreeSites o, ‖(q x : Amb n) - (e : Amb n)‖ ≤ 1 / 2
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h (he.mp hh)), ite_eq_right h]

/-- A small excluded probability contributes at most twice its bound to the logarithm.
The quadratic majorant is integrated by pinning at the specified site. -/
theorem log_upper_of_good {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 0 < n) (o : X) (e : Sph n) {M : Matrix X X ℝ}
    (hM : M.PosSemidef) (hA : (Bg.pinnedMatrix M o).PosDef) {b Z E : ℝ}
    (hb : 2 ≤ b) (hZ : 0 < Z)
    (hsmall : 4 * ((n - 1 : ℕ) : ℝ) * (Bg.pinnedMatrix M o)⁻¹.trace ≤ b)
    {d : Config X n → ℝ}
    {B : Set (Config X n)} (hB : MeasurableSet B)
    [IsProbabilityMeasure ((productUnif X n).withDensity fun q => ENNReal.ofReal (d q))]
    (hbad : ((productUnif X n).withDensity fun q => ENNReal.ofReal (d q)) Bᶜ ≤
      ENNReal.ofReal b⁻¹)
    (hclose : ∀ q ∈ B, ∀ x, ‖(q x : Amb n) - (q o : Amb n)‖ ≤ 1 / 2)
    (hpoint : ∀ q ∈ B, Z * d q ≤ Real.exp (E - b *
      (∑ x, ∑ y, M x y * inner ℝ (q x : Amb n) (q y : Amb n)) / 2)) :
    let A := Bg.pinnedMatrix M o
    Real.log Z ≤ E + 2 * b⁻¹ + 2 * ((n - 1 : ℕ) : ℝ) * A⁻¹.trace / b +
      ((n - 1 : ℕ) : ℝ) / 2 *
        ((Fintype.card (FreeSites o) : ℝ) * Real.log (2 * Real.pi / b) - Real.log A.det) -
      (Fintype.card (FreeSites o) : ℝ) * Real.log (locSphereArea n) := by
  classical
  intro A
  let ρ := productUnif X n
  let μ := ρ.withDensity fun q => ENNReal.ofReal (d q)
  have hb0 : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
  have hl : ENNReal.ofReal (1 - b⁻¹) ≤ μ B := by
    have he := measure_add_measure_compl (μ := μ) hB
    rw [measure_univ] at he
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    have h' := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add (measure_ne_top μ B) (measure_ne_top μ Bᶜ), ENNReal.toReal_one] at h'
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ B)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let f := fun q : Config X n =>
    if ∀ x, ‖(q x : Amb n) - (q o : Amb n)‖ ≤ 1 / 2 then
      ENNReal.ofReal (Real.exp (-b * (∑ x, ∑ y, M x y *
        inner ℝ (q x : Amb n) (q y : Amb n)) / 2))
    else 0
  let Q := 2 * ((n - 1 : ℕ) : ℝ) * A⁻¹.trace / b +
      ((n - 1 : ℕ) : ℝ) / 2 *
        ((Fintype.card (FreeSites o) : ℝ) * Real.log (2 * Real.pi / b) - Real.log A.det) -
      (Fintype.card (FreeSites o) : ℝ) * Real.log (locSphereArea n)
  have hcap : (∫⁻ q, f q ∂ρ) ≤ ENNReal.ofReal (Real.exp Q) :=
    cap_integral hn o e hM hA hb0 hsmall
  have hgood : ENNReal.ofReal Z * μ B ≤ ENNReal.ofReal (Real.exp E) *
      (∫⁻ q, f q ∂ρ) := by
    rw [show μ B = ∫⁻ q in B, ENNReal.ofReal (d q) ∂ρ from withDensity_apply _ hB,
      ← lintegral_indicator hB]
    rw [← lintegral_const_mul', ← lintegral_const_mul']
    · apply lintegral_mono
      intro q
      dsimp only
      by_cases hq : q ∈ B
      · rw [indicator_of_mem hq, ← ENNReal.ofReal_mul hZ.le]
        unfold f
        rw [ite_eq_left (hclose q hq), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        have h := hpoint q hq
        convert h using 1; ring_nf
      · simp [indicator_of_notMem hq]
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have hfinal : Z * (1 - b⁻¹) ≤ Real.exp (E + Q) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
    rw [ENNReal.ofReal_mul hZ.le, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (hgood.trans (mul_le_mul_of_nonneg_left hcap (by positivity)))
  have hpos : 0 < 1 - b⁻¹ := by linarith
  have hlog := Real.log_le_log (mul_pos hZ hpos) hfinal
  rw [Real.log_mul hZ.ne' hpos.ne', Real.log_exp] at hlog
  have hcorr : -Real.log (1 - b⁻¹) ≤ 2 * b⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    refine h.trans ?_
    rw [inv_eq_one_div (1 - b⁻¹), div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith [mul_nonneg (inv_nonneg.mpr hb0.le) (show 0 ≤ 1 - 2 * b⁻¹ by linarith)]
  dsimp [Q] at hlog
  linarith

end SigmaModel.LocPinUpperAux
