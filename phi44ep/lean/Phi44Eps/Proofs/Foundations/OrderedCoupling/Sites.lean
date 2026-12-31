module

public import Mathlib.MeasureTheory.Constructions.Pi
import Phi44Eps.Proofs.Foundations.FKG.FourFunctions
import Phi44Eps.Proofs.Foundations.OrderedCoupling.Quantile

/-!
# Ordered couplings, site by site

The main step for `OrderedCoupling.Stmt` (paper `paper/phi44eps.tex`, line 6119). Positive weights `w h` on `ℝⁿ` satisfy `w h φ * w h' ψ ≤ w h (φ ⊓ ψ) * w h' (φ ⊔ ψ)` for `h ≤ h'`.
By the four functions theorem the distribution function of the first spin decreases in `h`, so its quantile increases. Given the first spin `x`, the other spins have the
weights `w h (x, ·)`, which satisfy the same condition in the parameter `(h, x)`. So the coupling is built by induction on `n`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

/-- The weight is at most a product of functions of one spin with finite integrals and finite values. -/
@[expose] def SpinDominated (ρ : Measure ℝ) {n : ℕ} (w : (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  ∃ (C : ℝ≥0∞) (G : ℝ → ℝ≥0∞), C ≠ ⊤ ∧ Measurable G ∧ (∀ x, G x ≠ ⊤) ∧ ∫⁻ x, G x ∂ρ ≠ ⊤ ∧ ∀ φ, w φ ≤ C * ∏ i, G (φ i)

private theorem measurable_consPair (n : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

private theorem lintegral_pi_succ (ρ : Measure ℝ) [SigmaFinite ρ] {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ φ, f φ ∂Measure.pi (fun _ => ρ) = ∫⁻ x, ∫⁻ z, f (Fin.cons x z) ∂Measure.pi (fun _ => ρ) ∂ρ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have he : MeasurePreserving e (ρ.prod (Measure.pi fun _ => ρ)) (Measure.pi fun _ => ρ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) 0).symm
  have heval (x : ℝ) (z : Fin n → ℝ) : e (x, z) = Fin.cons x z := by
    simp [e, Fin.insertNthEquiv]
  rw [← he.lintegral_comp hf, lintegral_prod (fun p => f (e p)) (hf.comp e.measurable).aemeasurable]
  simp only [heval]

private theorem lintegral_pi_prod (ρ : Measure ℝ) [SigmaFinite ρ] {G : ℝ → ℝ≥0∞} (hG : Measurable G) (n : ℕ) :
    ∫⁻ φ : Fin n → ℝ, ∏ i, G (φ i) ∂Measure.pi (fun _ => ρ) = (∫⁻ x, G x ∂ρ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : Measurable fun z : Fin n → ℝ => ∏ i, G (z i) := by fun_prop
    rw [lintegral_pi_succ ρ (by fun_prop)]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [lintegral_const_mul _ hm, ih]
    rw [lintegral_mul_const _ hG, pow_succ']

private theorem SpinDominated.lintegral_ne_top {ρ : Measure ℝ} [SigmaFinite ρ] {n : ℕ} {w : (Fin n → ℝ) → ℝ≥0∞} (hw : SpinDominated ρ w) :
    ∫⁻ φ, w φ ∂Measure.pi (fun _ => ρ) ≠ ⊤ := by
  obtain ⟨C, G, hC, hG, -, hi, hle⟩ := hw
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul _ (by fun_prop), lintegral_pi_prod ρ hG]
  exact ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hi)

private theorem SpinDominated.cons {ρ : Measure ℝ} {n : ℕ} {w : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hw : SpinDominated ρ w) (x : ℝ) :
    SpinDominated ρ fun z : Fin n → ℝ => w (Fin.cons x z) := by
  obtain ⟨C, G, hC, hG, hG', hi, hle⟩ := hw
  refine ⟨C * G x, G, ENNReal.mul_ne_top hC (hG' x), hG, hG', hi, fun z => (hle _).trans_eq ?_⟩
  rw [Fin.prod_univ_succ, Fin.cons_zero, mul_assoc]
  simp only [Fin.cons_succ]

private theorem lintegral_pi_ne_zero {ρ : Measure ℝ} [SigmaFinite ρ] (hρ : ρ ≠ 0) {n : ℕ} {w : (Fin n → ℝ) → ℝ≥0∞} (hm : Measurable w)
    (hw : ∀ φ, w φ ≠ 0) : ∫⁻ φ, w φ ∂Measure.pi (fun _ => ρ) ≠ 0 := by
  intro h
  rw [lintegral_eq_zero_iff hm] at h
  have h' : ∀ᵐ _φ ∂Measure.pi (fun _ : Fin n => ρ), False := h.mono fun φ hφ => hw φ hφ
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, ← Measure.measure_univ_eq_zero, Measure.pi_univ, Finset.prod_eq_zero_iff] at h'
  obtain ⟨_, _, h0⟩ := h'
  exact hρ (Measure.measure_univ_eq_zero.mp h0)

/-- **The ordered coupling on `ℝⁿ`**, for a family of positive weights that satisfy the condition of the four functions theorem for every ordered pair of parameters. -/
theorem exists_orderedCoupling_fin (ρ : Measure ℝ) [SigmaFinite ρ] (hρ : ρ ≠ 0) (n : ℕ) :
    ∀ (H : Type) [Preorder H] [MeasurableSpace H] (w : H → (Fin n → ℝ) → ℝ≥0∞), Measurable (fun p : H × (Fin n → ℝ) => w p.1 p.2) →
      (∀ h φ, w h φ ≠ 0) → (∀ h, SpinDominated ρ (w h)) → (∀ h h', h ≤ h' → ∀ φ ψ, w h φ * w h' ψ ≤ w h (φ ⊓ ψ) * w h' (φ ⊔ ψ)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : H → Ω → Fin n → ℝ), IsProbabilityMeasure P ∧
        Measurable (fun p : H × Ω => T p.1 p.2) ∧
        (∀ h (f : (Fin n → ℝ) → ℝ≥0∞), Measurable f →
          (∫⁻ ω, f (T h ω) ∂P) * ∫⁻ φ, w h φ ∂Measure.pi (fun _ => ρ) = ∫⁻ φ, f φ * w h φ ∂Measure.pi (fun _ => ρ)) ∧
        ∀ ω h h', h ≤ h' → T h ω ≤ T h' ω := by
  induction n with
  | zero =>
    intro H _ _ w _ _ _ _
    refine ⟨Unit, inferInstance, Measure.dirac (), fun _ _ => isEmptyElim, inferInstance, measurable_const, fun h f _ => ?_, fun _ _ _ _ => le_rfl⟩
    rw [Measure.pi_of_empty (fun _ : Fin 0 => ρ) isEmptyElim]
    simp only [lintegral_dirac]
  | succ n ih =>
    intro H _ _ w hm h0 hd hs
    have hmh (h : H) : Measurable (w h) := hm.comp measurable_prodMk_left
    -- the weight of the other spins, with the first spin as a parameter
    have hm' : Measurable fun p : (H × ℝ) × (Fin n → ℝ) => w p.1.1 (Fin.cons p.1.2 p.2) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_consPair n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    obtain ⟨Ω, _, P, T, hP, hTm, hTl, hTo⟩ := ih (H × ℝ) (fun p z => w p.1 (Fin.cons p.2 z)) hm' (fun p z => h0 _ _) (fun p => (hd p.1).cons p.2) (by
      rintro ⟨h, x⟩ ⟨h', x'⟩ ⟨hh, hx⟩ z z'
      have hx : x ≤ x' := hx
      have e1 : (Fin.cons x z ⊓ Fin.cons x' z' : Fin (n + 1) → ℝ) = Fin.cons x (z ⊓ z') := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Pi.inf_apply, Fin.cons_zero, inf_eq_left.mpr hx]
        · simp only [Pi.inf_apply, Fin.cons_succ]
      have e2 : (Fin.cons x z ⊔ Fin.cons x' z' : Fin (n + 1) → ℝ) = Fin.cons x' (z ⊔ z') := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Pi.sup_apply, Fin.cons_zero, sup_eq_right.mpr hx]
        · simp only [Pi.sup_apply, Fin.cons_succ]
      simpa only [e1, e2] using hs h h' hh (Fin.cons x z) (Fin.cons x' z'))
    -- the law of the first spin
    let m (h : H) (x : ℝ) : ℝ≥0∞ := ∫⁻ z, w h (Fin.cons x z) ∂Measure.pi (fun _ => ρ)
    let Z (h : H) : ℝ≥0∞ := ∫⁻ φ, w h φ ∂Measure.pi (fun _ => ρ)
    have hmm : Measurable fun p : H × ℝ => m p.1 p.2 := hm'.lintegral_prod_right'
    have hmmh (h : H) : Measurable (m h) := hmm.comp measurable_prodMk_left
    have hZm : Measurable Z := hm.lintegral_prod_right'
    have hZ (h : H) : Z h = ∫⁻ x, m h x ∂ρ := lintegral_pi_succ ρ (hmh h)
    have hZ0 (h : H) : Z h ≠ 0 := lintegral_pi_ne_zero hρ (hmh h) (h0 h)
    have hZt (h : H) : Z h ≠ ⊤ := (hd h).lintegral_ne_top
    let κ (h : H) : Measure ℝ := (Z h)⁻¹ • ρ.withDensity (m h)
    have hκ (h : H) : IsProbabilityMeasure (κ h) := ⟨by
      rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hZ, smul_eq_mul, ENNReal.inv_mul_cancel (hZ0 h) (hZt h)]⟩
    have hκI (h : H) (x : ℝ) : κ h (Iic x) = (Z h)⁻¹ * ∫⁻ y in Iic x, m h y ∂ρ := by
      rw [Measure.smul_apply, withDensity_apply _ measurableSet_Iic, smul_eq_mul]
    have hκm (x : ℝ) : Measurable fun h => κ h (Iic x) := by
      simp only [hκI]
      exact hZm.inv.mul hmm.lintegral_prod_right'
    -- its distribution function decreases in the parameter, by the four functions theorem
    have hI (h : H) (x : ℝ) : ∫⁻ y in Iic x, m h y ∂ρ = ∫⁻ φ, (Iic x).indicator 1 (φ 0) * w h φ ∂Measure.pi (fun _ => ρ) := by
      have hi : Measurable ((Iic x).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iic
      rw [lintegral_pi_succ ρ (f := fun φ => (Iic x).indicator 1 (φ 0) * w h φ) ((hi.comp (measurable_pi_apply 0)).mul (hmh h)), ← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr fun y => ?_
      simp only [Fin.cons_zero]
      rw [lintegral_const_mul (f := fun z => w h (Fin.cons y z)) _ ((hmh h).comp ((measurable_consPair n).comp measurable_prodMk_left))]
      by_cases hy : y ∈ Iic x
      · simp only [indicator_of_mem hy, Pi.one_apply, one_mul, m]
      · simp only [indicator_of_notMem hy, zero_mul]
    have hκa (h h' : H) (hh : h ≤ h') (x : ℝ) : κ h' (Iic x) ≤ κ h (Iic x) := by
      have hi : Measurable fun φ : Fin (n + 1) → ℝ => (Iic x).indicator (1 : ℝ → ℝ≥0∞) (φ 0) :=
        (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply 0)
      have key := productFourFunctions (Fin (n + 1)) (fun _ => ρ) (w h) (fun φ => (Iic x).indicator 1 (φ 0) * w h' φ)
        (fun φ => (Iic x).indicator 1 (φ 0) * w h φ) (w h') (hmh h) (hi.mul (hmh h')) (hi.mul (hmh h)) (hmh h') (by
          intro φ ψ
          by_cases hψ : ψ 0 ∈ Iic x
          · have hφ : (φ ⊓ ψ) 0 ∈ Iic x := le_trans (inf_le_right : φ 0 ⊓ ψ 0 ≤ ψ 0) hψ
            simpa only [indicator_of_mem hψ, indicator_of_mem hφ, Pi.one_apply, one_mul] using hs h h' hh φ ψ
          · simp only [indicator_of_notMem hψ, zero_mul, mul_zero, zero_le])
      rw [← hI, ← hI] at key
      change Z h * _ ≤ _ * Z h' at key
      rw [hκI, hκI, mul_comm, ← div_eq_mul_inv, mul_comm, ← div_eq_mul_inv,
        ENNReal.div_le_iff_le_mul (Or.inl (hZ0 h')) (Or.inl (hZt h')), ← ENNReal.mul_div_right_comm,
        ENNReal.le_div_iff_mul_le (Or.inl (hZ0 h)) (Or.inl (hZt h)), mul_comm]
      exact key
    obtain ⟨q, hqm, hql, hqo⟩ := exists_monotone_quantile κ hκm hκa
    have hqh (h : H) : Measurable (q h) := hqm.comp measurable_prodMk_left
    have hTm' : Measurable fun p : H × ℝ × Ω => T (p.1, q p.1 p.2.1) p.2.2 :=
      hTm.comp ((measurable_fst.prodMk (hqm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd))
    have hSm : Measurable fun p : H × ℝ × Ω => (Fin.cons (q p.1 p.2.1) (T (p.1, q p.1 p.2.1) p.2.2) : Fin (n + 1) → ℝ) :=
      (measurable_consPair n).comp ((hqm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk hTm')
    refine ⟨ℝ × Ω, inferInstance, unifLaw.prod P, fun h ω => Fin.cons (q h ω.1) (T (h, q h ω.1) ω.2), inferInstance, hSm, fun h f hf => ?_,
      fun ω h h' hh => ?_⟩
    · have hΦ : Measurable fun x => ∫⁻ ω, f (Fin.cons x (T (h, x) ω)) ∂P := by
        refine Measurable.lintegral_prod_right' (f := fun p : ℝ × Ω => f (Fin.cons p.1 (T (h, p.1) p.2))) ?_
        exact hf.comp ((measurable_consPair n).comp (measurable_fst.prodMk
          (hTm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))))
      have hsplit : ∫⁻ ω : ℝ × Ω, f (Fin.cons (q h ω.1) (T (h, q h ω.1) ω.2)) ∂unifLaw.prod P =
          ∫⁻ u, ∫⁻ ω, f (Fin.cons (q h u) (T (h, q h u) ω)) ∂P ∂unifLaw :=
        lintegral_prod _ (hf.comp (hSm.comp measurable_prodMk_left)).aemeasurable
      rw [hsplit, ← lintegral_map (μ := unifLaw) hΦ (hqh h), hql,
        lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (hmmh h) hΦ, smul_eq_mul, mul_comm, ← mul_assoc]
      change Z h * _ * _ = _
      rw [ENNReal.mul_inv_cancel (hZ0 h) (hZt h), one_mul, lintegral_pi_succ ρ (f := fun φ => f φ * w h φ) (hf.mul (hmh h))]
      refine lintegral_congr fun x => ?_
      rw [Pi.mul_apply, mul_comm]
      exact hTl (h, x) (fun z => f (Fin.cons x z)) (hf.comp ((measurable_consPair n).comp measurable_prodMk_left))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hqo ω.1 h h' hh
      · simpa only [Fin.cons_succ] using hTo ω.2 (h, q h ω.1) (h', q h' ω.1) ⟨hh, hqo ω.1 h h' hh⟩ j

end Phi44Eps.Proofs
