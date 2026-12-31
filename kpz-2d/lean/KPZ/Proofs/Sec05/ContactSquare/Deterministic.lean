module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.ContactSquare.TransferIdentity
public import KPZ.Proofs.Sec05.ContactSquare.Far
import KPZ.Proofs.Sec05.ContactSquare.Integrability
import KPZ.Proofs.Sec05.ContactSquare.IntegrateBounds
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Common.Cell

/-!
# Signed bound at a fixed incoming configuration

The exceptional and separated estimates in Step 2 of the proof of Proposition 5.13 yield
a deterministic bound with one product of incoming factors. The random
input is needed only to average that product.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.ContactSquare

private theorem integrate_near_density {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hw : WeakCoupling η (2 * Real.pi) d v) {m N : ℕ} (e : ContactLabels m ≃ Fin N)
    (he : ∀ j : Fin 2, e (.inl j) < e (.inr (.inl j)))
    {B : ℝ} (hB : 0 ≤ B) {p q : Plane}
    (hzL : ∀ j : Fin 2, 2 * ‖(![p, q] : Fin 2 → Plane) j‖ < l.toReal)
    (hz₁ : ∀ j : Fin 2, ‖(![p, q] : Fin 2 → Plane) j‖ ≤ 1)
    {χ : Plane → ℝ} (hχ : ∀ x, ‖x‖ ≤ 1 → gammaFactor η d v ‖x‖ ≤ χ x)
    (g : (Fin N → Plane) → ℝ) (hg : ∀ Y, |g Y| ≤ 1)
    (W : (Fin N → Plane) → ℝ) (hW₀ : ∀ Y, 0 ≤ W Y)
    (hW : ∀ Y, W Y ≤ B * endpointFactors η d v l Y)
    {μ : Measure (Fin (2 + m) → Plane)} {V : Set (Fin (2 + m) → Plane)} {A : ℝ}
    (hJ :
      let J (y : Fin (2 + m) → Plane) :=
        ∏ u ∈ otherPairs e, gammaFactor η d v
          (min (torusNorm l (contactPositions e y ![p, q] u.1 - contactPositions e y ![p, q] u.2)) 1)
      Integrable J μ ∧ ∫ y in V, J y ∂μ ≤ A)
    (hHm : Measurable (fun y => g (contactPositions e y ![p, q]) *
      W (contactPositions e y ![p, q]) / (χ p * χ q))) :
    (∫ y in V, |g (contactPositions e y ![p, q]) * W (contactPositions e y ![p, q]) /
      (χ p * χ q)| ∂μ) ≤ B * A := by
  let z : Fin 2 → Plane := ![p, q]
  let J (y : Fin (2 + m) → Plane) :=
    ∏ u ∈ otherPairs e, gammaFactor η d v
      (min (torusNorm l (contactPositions e y z u.1 - contactPositions e y z u.2)) 1)
  let H (y : Fin (2 + m) → Plane) :=
    g (contactPositions e y z) * W (contactPositions e y z) / (χ p * χ q)
  obtain ⟨hJi, hJb⟩ : Integrable J μ ∧ ∫ y in V, J y ∂μ ≤ A := hJ
  have hχp := (KPZ.one_le_gammaFactor hw (hz₁ 0)).trans (hχ p (hz₁ 0))
  have hχq := (KPZ.one_le_gammaFactor hw (hz₁ 1)).trans (hχ q (hz₁ 1))
  have hpos : 0 < χ p * χ q := mul_pos (zero_lt_one.trans_le hχp) (zero_lt_one.trans_le hχq)
  have hbound (y : Fin (2 + m) → Plane) : |H y| ≤ B * J y := by
    let Y := contactPositions e y z
    have hh := endpointFactors_eq_contacts (η := η) (d := d) (v := v) (l := l) e he y z (fun j => (hzL j).le) hz₁
    change endpointFactors η d v l Y = gammaFactor η d v ‖p‖ * gammaFactor η d v ‖q‖ * J y at hh
    change |g Y * W Y / (χ p * χ q)| ≤ _
    rw [abs_div, abs_of_pos hpos, abs_mul, abs_of_nonneg (hW₀ Y)]
    have hΓ := mul_le_mul (hχ p (hz₁ 0)) (hχ q (hz₁ 1))
      (zero_le_one.trans (KPZ.one_le_gammaFactor hw (hz₁ 1))) (zero_le_one.trans hχp)
    have hJ₀ : 0 ≤ J y := Finset.prod_nonneg fun _ _ => zero_le_one.trans
      (KPZ.one_le_gammaFactor hw (min_le_right _ _))
    apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ W Y := mul_le_of_le_one_left (hW₀ Y) (hg Y)
      _ ≤ _ := hW Y
      _ = B * (gammaFactor η d v ‖p‖ * gammaFactor η d v ‖q‖ * J y) := by rw [hh]
      _ ≤ B * ((χ p * χ q) * J y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΓ hJ₀) hB
      _ = _ := by ring
  have hHi : IntegrableOn (fun y => |H y|) V μ := by
    apply (hJi.restrict.const_mul B).mono'
    · exact (continuous_abs.measurable.comp hHm).aestronglyMeasurable
    · exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, abs_abs] using hbound y
  calc
    _ ≤ ∫ y in V, B * J y ∂μ := integral_mono hHi (hJi.restrict.const_mul _) hbound
    _ ≤ B * A := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hJb hB

private theorem fixed_incoming_measurable (hFK : Foundations.FeynmanKacRegularity.Stmt)
    {η : Mollifier} {d v S t : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤)
    (ht : 0 < t) (hSt : t < S) {n : ℕ} (Z : Fin n → Plane) :
    Measurable (weightedKernel η d v l S t Z) := by
  have hm : Measurable (fun Y : Fin n → Plane => (Z, Y)) :=
    measurable_const.prodMk measurable_id
  have hw : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      weightedKernel η d v l S t p.1 p.2) :=
    weightedKernel_measurable hFK hd hl hlt ht hSt n
  change Measurable ((fun p : (Fin n → Plane) × (Fin n → Plane) =>
    weightedKernel η d v l S t p.1 p.2) ∘ (fun Y : Fin n → Plane => (Z, Y)))
  exact hw.comp hm

public theorem deterministic_contact_square
    (hK : KernelCloseFactors.Stmt) (h₂ : TwoContacts.Stmt)
    (hFK : Foundations.FeynmanKacRegularity.Stmt) (η : Mollifier) (n : ℕ) :
    let k := n + 2
    let N := k + k
    let m := n + n
    ∃ u₀ ω C : ℝ, 0 < u₀ ∧ 0 < ω ∧ 0 ≤ C ∧
    ∀ d v, WeakCoupling η u₀ d v →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {s T r ρ R D : ℝ},
    1 ≤ s → (s ≤ 2 ∨ l = 1) → T ≤ 1 → r ^ 2 ≤ T / 2 → d ^ 2 ≤ T / 2 → d ≤ r →
    0 < ρ → ρ ≤ r → r ≤ 1 / 16 → 1 ≤ R → r * R ≤ 1 →
    2 * d ≤ D → D ≤ 1 / 8 → 9 / 8 * D < ρ → 2 * (9 / 8 * D) < 1 →
    ∀ (g : (Fin k → Plane) → ℝ) {L : ℝ}, 0 ≤ L → ContDiff ℝ 1 g → IsPeriodicTest l g →
    (∀ X, |g X| ≤ 1) → (∀ X, ‖fderiv ℝ g X‖ ≤ L) →
    (∀ X, g X ≠ 0 → ∀ i, torusNorm l (X i) ≤ R - ρ / 2) →
    ∀ Z : Fin N → Plane,
    |attractedTransfer η d v l s (s + T) (tensorSquare (multiplierChange η d v l D g)) Z| ≤
      C * referenceCoupling η d v ^ 2 * T⁻¹ ^ N * endpointFactors η d v l Z * R ^ (2 * (2 + m)) *
        (r + (1 + |Real.log r|) ^ (otherPairs (tensorContactLabels n)).card *
          ((ρ / r) ^ ω + (2 * L + 1 + R) * ρ)) := by
  intro k N m
  have hN : 2 ≤ N := by dsimp only [N, k]; omega
  let e := tensorContactLabels n
  have he := tensorContactLabels_ordered n
  obtain ⟨uP, huP, hprofile⟩ := exists_contact_square_profile η
  obtain ⟨uF, ω, CF, huF, hω, hCF, hfar⟩ := far_density_oscillation hK hFK h₂ η m N hN
  obtain ⟨uK, CK, huK, hCK, hkernel⟩ := weightedKernel_bound hK η N hN
  obtain ⟨CN, hCN, hnear⟩ := near_other_endpoint_factors η e he
  let C₀ := max (CK * CN) (CF * (4 * Real.pi) ^ (2 + m))
  have hC₀ : 0 ≤ C₀ := (mul_nonneg hCK hCN).trans (le_max_left _ _)
  refine ⟨min (2 * Real.pi) (min uP (min uF uK)), ω, 4 * C₀,
    lt_min (by positivity) (lt_min huP (lt_min huF huK)), hω, by positivity, ?_⟩
  intro d v hw l hl hlt s T r ρ R D hs hs₂ hT₁ hrT hdT hdr hρ hρr hr₁ hR hrR hdD hD₁ hρD hDsmall
    g L hL hg hpG hg₀ hg' hgs Z
  have hr := hρ.trans_le hρr
  have hT : 0 < T := by nlinarith [sq_pos_of_pos hr]
  have hl₀ := zero_lt_one.trans_le hl
  have hLreal : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  have hwP : WeakCoupling η uP d v :=
    { hw with coupling_le := hw.coupling_le.trans ((min_le_right _ _).trans (min_le_left _ _)) }
  have hwK : WeakCoupling η uK d v :=
    { hw with coupling_le := hw.coupling_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) }
  have hwF : WeakCoupling η uF d v :=
    { hw with coupling_le := hw.coupling_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) }
  have hw' : WeakCoupling η (2 * Real.pi) d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
  obtain ⟨χ, hχ, hχ', hfi, hf₀, hfabs⟩ := hprofile d v D hwP hdD hD₁
  have hχ₁ (x : Plane) (hx : ‖x‖ ≤ 1) : 1 ≤ χ x :=
    (KPZ.one_le_gammaFactor hw' hx).trans (hχ' x hx)
  let W := weightedKernel η d v l (s + T) T Z
  let f := fun z => planarDelta η d v D z * χ z
  let ν := (volume : Measure Plane).restrict (cell l)
  let μ := centerConfigMeasure l R (2 + m)
  let V := nearCenters l r (2 + m)
  let X (p : (Fin (2 + m) → Plane) × Plane × Plane) := contactPositions e p.1 ![p.2.1, p.2.2]
  let H (p : (Fin (2 + m) → Plane) × Plane × Plane) :=
    tensorSquare g (X p) * W (X p) / (χ p.2.1 * χ p.2.2)
  let WZ := endpointFactors η d v l Z
  have hWZ : 0 ≤ WZ := endpointFactors_nonneg hwK l Z
  have hW (X : Fin N → Plane) := hkernel hwK hl hlt (by linarith : d ^ 2 ≤ T) hT₁
    (show 1 ≤ s + T - T by linarith) Z X
  have hWnn (Y) : 0 ≤ W Y := (hW Y).2.1
  obtain ⟨J, hJ, hJ'⟩ := endpointFactors_bounded hwK l N
  let M := CK * T⁻¹ ^ N * (WZ * J)
  have hWM (Y) : |W Y| ≤ M := by
    rw [abs_of_nonneg (hWnn Y)]
    exact (hW Y).2.2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ' Y) hWZ) (by positivity))
  have hSt : T < s + T := by linarith only [hs]
  have hWm : Measurable W := fixed_incoming_measurable hFK hw.d_pos hl₀ hlt hT hSt Z
  obtain ⟨hHm, hHI, hEq⟩ := tensor_transfer_contact_integral hl hlt hw.d_pos hdD hDsmall
    g hg.continuous hpG hg₀ hρD (zero_lt_one.trans_le hR) hgs χ hχ.contDiff.continuous hχ₁ W
    hWm (weightedKernel_periodic_end η d v l (s + T) T Z) hWM hfi
  have hcellZero (z : Plane) (hz : z ∉ cell l) : f z = 0 := by
    by_cases h : 9 / 8 * D < ‖z‖
    · simp [f, planarDelta_vanishes η hw.d_pos hdD h]
    · exfalso
      exact hz (mem_cell_of_short hlt (by linarith [le_of_not_gt h]))
  have hνf : Integrable f ν := hfi.restrict
  have hfν₀ : (∫ z, f z ∂ν) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hcellZero).trans hf₀
  have hfνabs : (∫ z, |f z| ∂ν) ≤ 2 * referenceCoupling η d v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hcellZero z hz, abs_zero])).trans_le hfabs
  have hshort (z : Plane) (hz : f z ≠ 0) : ‖z‖ ≤ 9 / 8 * D := by
    by_contra! h
    exact hz (by simp [f, planarDelta_vanishes η hw.d_pos hdD h])
  let A := CK * T⁻¹ ^ N * WZ * (CN * R ^ (2 * (2 + m)) * r)
  have hBase : 0 ≤ CK * T⁻¹ ^ N * WZ := by positivity
  have hnear' (p q : Plane) (hp : f p ≠ 0) (hq : f q ≠ 0) :
      (∫ y in V, |H (y, p, q)| ∂μ) ≤ A := by
    let z : Fin 2 → Plane := ![p, q]
    have hz (j : Fin 2) : ‖z j‖ ≤ 9 / 8 * D := by
      fin_cases j
      · exact hshort p hp
      · exact hshort q hq
    have hm : Measurable (fun y : Fin (2 + m) → Plane => (y, p, q)) :=
      measurable_id.prodMk measurable_const
    have hHy : Measurable (fun y : Fin (2 + m) → Plane => H (y, p, q)) := hHm.comp hm
    have hWb (Y) : W Y ≤ (CK * T⁻¹ ^ N * WZ) * endpointFactors η d v l Y :=
      (hW Y).2.2.trans_eq (mul_assoc _ _ _).symm
    exact integrate_near_density hw' e he hBase (fun j => by linarith only [hz j, hDsmall, hLreal])
      (fun j => by linarith only [hz j, hDsmall]) hχ' (tensorSquare g) (tensorSquare_abs_le hg₀)
      W hWnn hWb (hnear hw' hl hR hr z) hHy
  let Pow := (1 + |Real.log r|) ^ (otherPairs e).card
  let Err := (ρ / r) ^ ω + (2 * L + 1 + R) * ρ
  let E := CF * T⁻¹ ^ N * WZ * Pow * Err
  have hE : 0 ≤ E := by dsimp only [E, Pow, Err]; positivity
  let K (y : Fin (2 + m) → Plane) := H (y, 0, 0)
  have hAE : ∀ᵐ y ∂μ.restrict Vᶜ, ∀ j, torusNorm l (y j) ≤ R := by
    have hs : MeasurableSet (univ.pi fun _ : Fin (2 + m) => {y : Plane | torusNorm l y ≤ R}) := by
      exact MeasurableSet.univ_pi fun _ => measurableSet_le
        (Metric.continuous_infDist_pt (lattice l)).measurable measurable_const
    have hμ : ∀ᵐ y ∂μ, ∀ j, torusNorm l (y j) ≤ R := by
      rw [show μ = _ from centerConfigMeasure_eq_restrict l R (2 + m)]
      exact (ae_restrict_mem hs).mono fun y hy j => hy j (mem_univ j)
    exact ae_mono Measure.restrict_le_self hμ
  have hfar' : ∀ᵐ y ∂μ.restrict Vᶜ, ∀ p q, f p ≠ 0 → f q ≠ 0 → |H (y, p, q) - K y| ≤ E := by
    filter_upwards [hAE, ae_restrict_mem (measurableSet_nearCenters l r (2 + m)).compl] with y hy hV p q hp hq
    have hsep (i j) (hij : i ≠ j) : 10 * r < torusNorm l (y i - y j) :=
      lt_of_not_ge (fun hh => hV ⟨i, j, hij, hh⟩)
    let zz : Fin 2 → Plane := ![p, q]
    have hzz (j) : ‖zz j‖ < ρ := by
      fin_cases j
      · exact (hshort p hp).trans_lt hρD
      · exact (hshort q hq).trans_lt hρD
    have hzz₀ : (![0, 0] : Fin 2 → Plane) = 0 := by
      funext j
      fin_cases j <;> rfl
    have hh := hfar d v hwF χ hχ hχ' hl hlt e he Z hs hs₂ hT₁ hrT hdT hdr hρ hρr hr₁ hR hrR y hy hsep
      (tensorSquare g) (by positivity : 0 ≤ 2 * L) (tensorSquare_abs_le hg₀)
      (tensorSquare_lipschitz hg hg₀ hg') zz hzz
    have hpz : zz 0 = p := rfl
    have hqz : zz 1 = q := rfl
    simpa only [H, K, X, hzz₀, W, E, Pow, Err, WZ, hpz, hqz, zz] using hh
  let : IsFiniteMeasure μ := centerConfigMeasure_finite hl₀ (zero_lt_one.trans_le hR) _
  let : IsFiniteMeasure ν :=
    ⟨(Measure.restrict_apply_univ _).trans_lt ((measure_mono
      (KPZ.cell_subset_ball hl₀ hlt)).trans_lt (isCompact_closedBall _ _).measure_lt_top)⟩
  have hI := integrate_near_far μ ν (measurableSet_nearCenters l r (2 + m)) hνf hfν₀ hHm hHI hE hnear' K hfar'
  have hu : 0 ≤ referenceCoupling η d v := hw.coupling_pos.le
  have hmass := centerConfigMeasure_mass_le hl₀ (zero_lt_one.trans_le hR) (2 + m)
  have htotal : A + E * μ.real univ ≤ C₀ * T⁻¹ ^ N * WZ * R ^ (2 * (2 + m)) * (r + Pow * Err) := by
    have ha : A ≤ C₀ * T⁻¹ ^ N * WZ * R ^ (2 * (2 + m)) * r := by
      dsimp only [A]
      have hC : CK * CN ≤ C₀ := le_max_left _ _
      calc
        _ = (CK * CN) * T⁻¹ ^ N * WZ * R ^ (2 * (2 + m)) * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (by positivity)) hWZ) (by positivity)) hr.le
    have hE' : E * μ.real univ ≤ C₀ * T⁻¹ ^ N * WZ * R ^ (2 * (2 + m)) * (Pow * Err) := by
      have hC : CF * (4 * Real.pi) ^ (2 + m) ≤ C₀ := le_max_right _ _
      calc
        _ ≤ E * ((4 * Real.pi) ^ (2 + m) * R ^ (2 * (2 + m))) :=
          mul_le_mul_of_nonneg_left hmass hE
        _ = (CF * (4 * Real.pi) ^ (2 + m)) * T⁻¹ ^ N * WZ * R ^ (2 * (2 + m)) *
              (Pow * Err) := by unfold E; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (by positivity)) hWZ) (by positivity))
          (by dsimp only [Pow, Err]; positivity)
    rw [mul_add]
    exact add_le_add ha hE'
  have htransfer : attractedTransfer η d v l s (s + T)
      (tensorSquare (multiplierChange η d v l D g)) Z =
      ∫ y, ∫ p, f p.1 * f p.2 * H (y, p) ∂ν.prod ν ∂μ := by
    unfold attractedTransfer
    rw [ite_eq_left (by linarith : s < s + T), show s + T - s = T by ring]
    rw [← hEq]
    simp only [W, weightedKernel, add_sub_cancel_right]
  rw [htransfer]
  refine hI.trans ?_
  calc
    _ ≤ (C₀ * T⁻¹ ^ N * WZ * R ^ (2 * (2 + m)) * (r + Pow * Err)) *
        ((2 * referenceCoupling η d v) ^ 2) :=
      mul_le_mul htotal (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hfνabs 2)
        (sq_nonneg _) (by unfold Pow Err; positivity)
    _ = _ := by dsimp only [WZ, Pow, Err]; ring

end KPZ.ContactSquare
