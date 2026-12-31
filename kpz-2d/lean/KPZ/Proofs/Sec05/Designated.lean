module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Energy
public import KPZ.Statements.Sec05.Kernel
import KPZ.Proofs.Sec05.Designated.Outgoing
import KPZ.Proofs.Sec05.Designated.Incoming
import KPZ.Proofs.Sec05.Kernel.RateIntegral
import KPZ.Proofs.Foundations.Flow.Killing.Transfer
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
# Designated pairs in the maximiser energy estimate

Step 3 of the proof of Proposition 5.10.
The kernel estimate gives an endpoint weight at each end. The
outgoing integral yields a product of marked contacts, whose incoming
average is controlled by the prescribed energy tails.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

open Designated

private theorem endpointWeight_eq {η : Mollifier} {l : ℝ≥0∞} {u₀ d v T : ℝ}
    (hw : WeakCoupling η u₀ d v) (hT : T ≤ 1) {n : ℕ} (X : Fin n → Plane) :
    endpointWeight η l d v (Real.sqrt T) X =
      ENNReal.ofReal (Kernel.endpointFactors η d v l T X) := by
  let f (i j : Fin n) := factor η d v (Real.sqrt T) (torusNorm l (X i - X j))
  have hf (i j : Fin n) : 0 ≤ f i j :=
    factor_nonneg hw (Real.sqrt_le_one.mpr hT) (torusNorm l (X i - X j))
  change _ = ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j)
  have hprod (i : Fin n) :
      ENNReal.ofReal (∏ j ∈ Finset.Ioi i, f i j) =
        ∏ j ∈ Finset.Ioi i, ENNReal.ofReal (f i j) :=
    ENNReal.ofReal_prod_of_nonneg fun j _ => hf i j
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => hf i j)]
  simp only [hprod]
  unfold endpointWeight edges
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]

private theorem designated_test_bounded (η : Mollifier) {l : ℝ≥0∞} {D : ℝ}
    (hl : 1 ≤ l) (hD : 0 < D) (hD₁ : D ≤ 1) (q : ℕ) (X : Fin (q * 2) → Plane) :
    |designatedPairs η l D q X| ≤ rescale D η.autocorr 0 ^ q := by
  rw [abs_of_nonneg (designatedPairs_nonneg η l D q X)]
  unfold designatedPairs
  calc
    _ ≤ ∏ _ : Fin q, rescale D η.autocorr 0 := by
      apply Finset.prod_le_prod₀
      · intro a _
        exact (resolvent_periodize_autocorr_bounds η hD (zero_lt_one.trans_le hl)
          ((ENNReal.ofReal_le_one.mpr hD₁).trans hl) _).1
      · intro a _
        exact (resolvent_periodize_autocorr_bounds η hD (zero_lt_one.trans_le hl)
          ((ENNReal.ofReal_le_one.mpr hD₁).trans hl) _).2
    _ = _ := by simp

private theorem transfer_designated_nonneg (η : Mollifier) {l : ℝ≥0∞} {d v T D : ℝ}
    (hl : 0 < l) (hlt : l < ⊤) (hT : 0 < T) (q : ℕ) (Z : Fin (q * 2) → Plane) :
    0 ≤ attractedTransfer η d v l 1 (1 + T) (designatedPairs η l D q) Z := by
  have ht := lt_add_of_pos_right (1 : ℝ) hT
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  rw [attractedTransfer, ite_eq_left ht]
  apply integral_nonneg
  intro X
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Foundations.Killing.torusHeat_pos hL one_pos X).le
      (Foundations.Killing.torusHeat_pos hL (one_pos.trans ht) Z).le))
    (designatedPairs_nonneg η l D q X)

private theorem transfer_designated_integrable (η : Mollifier) {l : ℝ≥0∞} {u₀ d v T D : ℝ}
    (hl : 1 ≤ l) (hlt : l < ⊤) (hw : WeakCoupling η u₀ d v)
    (hT : 0 < T) (hD : 0 < D) (hD₁ : D ≤ 1) (q : ℕ)
    (A : Measure Plane) [IsProbabilityMeasure A] :
    Integrable (attractedTransfer η d v l 1 (1 + T) (designatedPairs η l D q))
      (Measure.pi (fun _ => A)) := by
  have hl₀ := zero_lt_one.trans_le hl
  have ht := lt_add_of_pos_right (1 : ℝ) hT
  have hdl := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  have hf := measurable_designatedPairs η hl₀ hD q
  have hm : Measurable (attractedTransfer η d v l 1 (1 + T) (designatedPairs η l D q)) := by
    let g (Z : Fin (q * 2) → Plane) := (1 + T, Z)
    have hg : Measurable g := measurable_const.prodMk measurable_id
    exact (Foundations.Killing.measurable_attracted_apply (v := v) η hw.d_pos hl₀ 1 hf).comp hg
  let C := Real.exp ((q * 2 : ℕ) * ((q * 2 : ℕ) - 1 : ℝ) / 2 * pairPotential η d v 0 * (1 + T - 1)) *
    rescale D η.autocorr 0 ^ q
  refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun Z => ?_)
  rw [Real.norm_eq_abs]
  exact (Foundations.Killing.attracted_integrable_bound η hw.d_pos hw.v_pos.le hl₀ hlt hdl one_pos ht
    hf (designated_test_bounded η hl hD hD₁ q) Z).2

private theorem exists_transfer_bound (h : KernelCloseFactors.Stmt) (η : Mollifier)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 2 * Real.pi ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ {l : ℝ≥0∞} {d v T D : ℝ}, 1 ≤ l → l < ⊤ →
        WeakCoupling η u₀ d v → d ≤ D → D ≤ Real.sqrt T → T ≤ 1 →
        ∀ Z : Fin (q * 2) → Plane,
          ENNReal.ofReal (attractedTransfer η d v l 1 (1 + T) (designatedPairs η l D q) Z) ≤
            B * pairScale η d v T D ^ q *
              (endpointWeight η l d v (Real.sqrt T) Z * markProduct (q := q) l T Z) := by
  have hn : 2 ≤ q * 2 := by omega
  obtain ⟨u, C, hu, hkernel⟩ := h η (q * 2) hn
  obtain ⟨B, hB, hfree⟩ := exists_outgoing_bound η q hq
  let C₀ := max 1 C
  have hC₀ : 0 ≤ C₀ := zero_le_one.trans (le_max_left _ _)
  let u₀ := min u (2 * Real.pi)
  refine ⟨u₀, lt_min hu (by positivity), min_le_right _ _, ENNReal.ofReal C₀ * B,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB, ?_⟩
  intro l d v T D hl hlt hw hdD hDT hT₁ Z
  let F := designatedPairs η l D q
  let S := 1 + T
  let μ : Measure (Fin (q * 2) → Plane) := volume.restrict (cellPi l (q * 2))
  let r := Real.sqrt T
  let P (X : Fin (q * 2) → Plane) := ∏ i, ENNReal.ofReal (transferDensity l 1 S (Z i) (X i))
  have hD := hw.d_pos.trans_le hdD
  have hT := Real.sqrt_pos.mp (hD.trans_le hDT)
  have ht : 1 < S := lt_add_of_pos_right 1 hT
  have hr := Real.sqrt_le_one.mpr hT₁
  have hD₁ := hDT.trans hr
  have hT₂ : d ^ 2 ≤ T := (pow_le_pow_left₀ hw.d_pos.le (hdD.trans hDT) 2).trans_eq (Real.sq_sqrt hT.le)
  have hl₀ := zero_lt_one.trans_le hl
  have hL := ENNReal.toReal_pos hl₀.ne' hlt.ne
  have hw' : WeakCoupling η u d v := ⟨hw.d_pos, hw.d_le_one, hw.v_pos, hw.below_pole,
    hw.coupling_pos, hw.coupling_le.trans (min_le_left _ _)⟩
  have hw'' : WeakCoupling η (2 * Real.pi) d v := ⟨hw.d_pos, hw.d_le_one, hw.v_pos, hw.below_pole,
    hw.coupling_pos, hw.coupling_le.trans (min_le_right _ _)⟩
  have hgap : S - 1 = T := by dsimp only [S]; ring
  let K (X : Fin (q * 2) → Plane) := (attractedKernel η d v l (S - 1) Z X).toReal *
    (torusHeat l 1 X / torusHeat l S Z) * F X
  have hK (X : Fin (q * 2) → Plane) : 0 ≤ K X := mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Foundations.Killing.torusHeat_pos hL one_pos X).le
      (Foundations.Killing.torusHeat_pos hL (one_pos.trans ht) Z).le))
    (designatedPairs_nonneg η l D q X)
  have hKi : Integrable K μ :=
    (Foundations.Killing.attracted_integrable_bound η hw.d_pos hw.v_pos.le hl₀ hlt
      ((ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl) one_pos ht
      (measurable_designatedPairs η hl₀ hD q) (designated_test_bounded η hl hD hD₁ q) Z).1
  have hP : Measurable P := by
    refine Finset.measurable_prod _ fun i _ => ?_
    let g (X : Fin (q * 2) → Plane) : (ℝ × ℝ) × (Plane × Plane) := ((1, S), (Z i, X i))
    have hg : Measurable g := measurable_const.prodMk
      (measurable_const.prodMk (measurable_pi_apply i))
    let f (p : (ℝ × ℝ) × (Plane × Plane)) := transferDensity l p.1.1 p.1.2 p.2.1 p.2.2
    have hf : Measurable f := KPZ.Foundations.Killing.measurable_transferDensity l
    change Measurable (ENNReal.ofReal ∘ (f ∘ g))
    exact (hf.comp hg).ennreal_ofReal
  have hbound (X : Fin (q * 2) → Plane) :
      ENNReal.ofReal (K X) ≤ (ENNReal.ofReal C₀ * endpointWeight η l d v r Z) *
        (testWeight η l d v T D X * P X) := by
    let V := Kernel.endpointFactors η d v l T Z * Kernel.endpointFactors η d v l T X
    have hV : 0 ≤ V := mul_nonneg (Kernel.endpointFactors_pos l hw hT₁ Z).le
      (Kernel.endpointFactors_pos l hw hT₁ X).le
    have hheat := Foundations.Killing.torusHeat_pos hL hT (X - Z)
    have h := hkernel d v hw' l hl hlt T hT₂ hT₁ Z X
    rw [← Kernel.endpointFactors_mul] at h
    have hb : (attractedKernel η d v l T Z X).toReal ≤ C₀ * torusHeat l T (X - Z) * V := by
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hC₀ hheat.le) hV) (h.trans ?_)
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hheat.le) hV)
    have hratio : 0 ≤ torusHeat l 1 X / torusHeat l S Z :=
      div_nonneg (Foundations.Killing.torusHeat_pos hL one_pos X).le
        (Foundations.Killing.torusHeat_pos hL (one_pos.trans ht) Z).le
    have hf := designatedPairs_nonneg η l D q X
    have he : P X = ENNReal.ofReal (torusHeat l T (X - Z) * (torusHeat l 1 X / torusHeat l S Z)) := by
      unfold P
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        KPZ.Foundations.Killing.transferDensity_nonneg one_pos ht _ _),
        Foundations.Killing.free_density_eq, hgap]
    calc
      _ ≤ ENNReal.ofReal ((C₀ * torusHeat l T (X - Z) * V) *
          (torusHeat l 1 X / torusHeat l S Z) * F X) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [K]
        rw [hgap]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hratio) hf
      _ = _ := by
        unfold testWeight
        rw [endpointWeight_eq hw hT₁ Z, endpointWeight_eq hw hT₁ X, he,
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hC₀ hheat.le) hV) hratio),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC₀ hheat.le) hV),
          ENNReal.ofReal_mul (mul_nonneg hC₀ hheat.le), ENNReal.ofReal_mul hC₀,
          ENNReal.ofReal_mul hheat.le]
        unfold V F
        rw [ENNReal.ofReal_mul (Kernel.endpointFactors_pos l hw hT₁ Z).le]
        ac_rfl
  rw [attractedTransfer, ite_eq_left ht, ofReal_integral_eq_lintegral_ofReal hKi (ae_of_all _ hK)]
  calc
    _ ≤ ∫⁻ X, (ENNReal.ofReal C₀ * endpointWeight η l d v r Z) * (testWeight η l d v T D X * P X) ∂μ :=
      lintegral_mono hbound
    _ ≤ _ := by
      have hm : Measurable (fun X => testWeight η l d v T D X * P X) :=
        (measurable_testWeight η hl₀ hD q).mul hP
      rw [lintegral_const_mul _ hm]
      exact (mul_le_mul_right (hfree hl hlt hw'' hdD hDT hT₁ Z) _).trans_eq (by ac_rfl)

/-- Proposition 5.10, Step 3, assuming the close-factor kernel bound. -/
public theorem designatedPairs_holds_of (h : KernelCloseFactors.Stmt) : DesignatedPairs.Stmt := by
  intro η p hp q hq
  have hq₀ : 2 ≤ q := by
    by_contra! h
    have hh : (q : ℝ) < 2 := by exact_mod_cast h
    linarith
  obtain ⟨u₀, hu₀, hu₀', B₁, hB₁, htransfer⟩ := exists_transfer_bound h η q hq₀
  obtain ⟨B₂, hB₂, hincoming⟩ := exists_incoming_bound η hp hq
  let B := B₁ * B₂
  have hB := ENNReal.mul_lt_top hB₁ hB₂
  refine ⟨u₀, B.toReal, hu₀, ?_⟩
  intro d v hw l hl hlt T D hT₁ hdD hDT Ω _ P _ A hA hAp M htail
  dsimp only
  let r := Real.sqrt T
  let Γ := gammaFactor η d v
  let S := 1 + T
  let F := designatedPairs η l D q
  let L := attractedTransfer η d v l 1 S F
  have hD := hw.d_pos.trans_le hdD
  have hT := Real.sqrt_pos.mp (hD.trans_le hDT)
  have hr := Real.sqrt_le_one.mpr hT₁
  have hl₀ := zero_lt_one.trans_le hl
  have hr₂ : r ^ 2 = T := Real.sq_sqrt hT.le
  have hΓ := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr)
  have hΓD := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw (hDT.trans hr))
  have hw' : WeakCoupling η (2 * Real.pi) d v := ⟨hw.d_pos, hw.d_le_one, hw.v_pos,
    hw.below_pole, hw.coupling_pos, hw.coupling_le.trans hu₀'⟩
  let E := {ω | A ω univ = 1}
  have hE : MeasurableSet E := measurableSet_eq_fun
    ((Measure.measurable_coe MeasurableSet.univ).comp hA) measurable_const
  let A' := E.piecewise A (fun _ => Measure.dirac (0 : Plane))
  have hA' : Measurable A' := hA.piecewise hE measurable_const
  have hA'p (ω : Ω) : IsProbabilityMeasure (A' ω) := by
    by_cases hω : ω ∈ E
    · rw [show A' ω = A ω from piecewise_eq_of_mem E A _ hω]
      exact ⟨hω⟩
    · rw [show A' ω = Measure.dirac 0 from piecewise_eq_of_notMem E A _ hω]
      infer_instance
  have hae : A =ᵐ[P] A' := hAp.mono fun ω hω => (piecewise_eq_of_mem E A _ hω.measure_univ).symm
  have htail' (s K : ℝ) (hds : d ≤ s) (hs : s ≤ 1) (hK : 0 < K) :
      P {ω | K * Γ s < pairDensity η l s (A' ω)} ≤ ENNReal.ofReal (M / K ^ p) := by
    rw [measure_congr (show {ω | K * Γ s < pairDensity η l s (A' ω)} =ᵐ[P]
      {ω | K * Γ s < pairDensity η l s (A ω)} from hae.mono fun ω hω => by
        simp only [mem_ofPred_eq, hω])]
    exact htail s K hds hs hK
  let b := pairScale η d v T D
  let C := B₁ * b ^ q
  have hconst (ω : Ω) :
      ENNReal.ofReal (∫ Z, L Z ∂Measure.pi (fun _ => A' ω)) ≤
        C * ∫⁻ Z, endpointWeight η l d v r Z * markProduct (q := q) l T Z ∂Measure.pi (fun _ => A' ω) := by
    let : IsProbabilityMeasure (A' ω) := hA'p ω
    have hi := transfer_designated_integrable η hl hlt hw hT hD (hDT.trans hr) q (A' ω)
    have hm : Measurable (fun Z : Fin (q * 2) → Plane => endpointWeight η l d v r Z * markProduct (q := q) l T Z) :=
      (measurable_endpointWeight η l d v r _).mul (measurable_markProduct l T q)
    change ENNReal.ofReal (∫ Z, L Z ∂Measure.pi (fun _ => A' ω)) ≤ _
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (transfer_designated_nonneg η hl₀ hlt hT q)), ← lintegral_const_mul _ hm]
    exact lintegral_mono (htransfer hl hlt hw hdD hDT hT₁)
  have hbound := hincoming hl hlt hw' (hdD.trans hDT) hr P A' hA' hA'p M htail'
  change (∫⁻ ω, ∫⁻ Z, endpointWeight η l d v r Z * markProduct (q := q) l (r ^ 2) Z
    ∂Measure.pi (fun _ => A' ω) ∂P) ≤
      B₂ * ENNReal.ofReal M * ENNReal.ofReal (r ^ 2 * Γ r) ^ p at hbound
  rw [hr₂] at hbound
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (∫ Z, L Z ∂Measure.pi (fun _ => A' ω)) ∂P :=
      lintegral_congr_ae (hae.mono fun _ hω =>
        congrArg (fun μ : Measure Plane => ENNReal.ofReal (∫ Z, L Z ∂Measure.pi (fun _ => μ))) hω)
    _ ≤ ∫⁻ ω, C * (∫⁻ Z, endpointWeight η l d v r Z * markProduct (q := q) l T Z ∂Measure.pi (fun _ => A' ω)) ∂P :=
      lintegral_mono hconst
    _ ≤ C * (B₂ * ENNReal.ofReal M * ENNReal.ofReal (T * Γ r) ^ p) := by
      rw [lintegral_const_mul' _ _ (by unfold C b pairScale; exact
        (ENNReal.mul_lt_top hB₁ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne)]
      exact mul_le_mul_right hbound _
    _ = _ := by
      have hb : 0 ≤ Γ D / (T * Γ r) := div_nonneg hΓD.le (mul_nonneg hT.le hΓ.le)
      have hs : 0 ≤ T * Γ r := mul_nonneg hT.le hΓ.le
      change C * (B₂ * ENNReal.ofReal M * ENNReal.ofReal (T * Γ r) ^ p) =
        ENNReal.ofReal (B.toReal * (Γ D / (T * Γ r)) ^ q * M * (T * Γ r) ^ p)
      rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hs _),
        ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hb _)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB.ne,
        ENNReal.ofReal_pow hb, ← ENNReal.ofReal_rpow_of_pos (mul_pos hT hΓ)]
      unfold C b pairScale Γ r
      ac_rfl

end KPZ
