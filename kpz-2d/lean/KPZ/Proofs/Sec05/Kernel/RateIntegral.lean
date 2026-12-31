module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Kernel.ErrorIntegral
public import KPZ.Proofs.Sec05.Kernel.PairIntegral
import KPZ.Proofs.Sec05.Kernel.Lifts

/-!
# Integrating the form bound over both halves

The first half contributes one factor for each initial pair. Reversing the centre
and width gives the same estimate at the terminal configuration, as in
Step 3 of the proof of Proposition 5.6.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Kernel

@[expose] public noncomputable def endpointFactors (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (T : ℝ) {n : ℕ} (Z : Fin n → Plane) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, gammaFactor η d v (min (torusNorm l (Z i - Z j)) (Real.sqrt T)) /
    gammaFactor η d v (Real.sqrt T)

public theorem endpointFactors_pos {η : Mollifier} {u₀ d v T : ℝ} (l : ℝ≥0∞)
    (hw : WeakCoupling η u₀ d v) (hT : T ≤ 1) {n : ℕ} (Z : Fin n → Plane) :
    0 < endpointFactors η d v l T Z := by
  have ht := Real.sqrt_le_one.mpr hT
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    div_pos (zero_lt_one.trans_le (one_le_gammaFactor hw ((min_le_right _ _).trans ht)))
      (zero_lt_one.trans_le (one_le_gammaFactor hw ht))

private theorem log_endpointFactors {η : Mollifier} {u₀ d v T : ℝ} (l : ℝ≥0∞)
    (hw : WeakCoupling η u₀ d v) (hT : T ≤ 1) {n : ℕ} (Z : Fin n → Plane) :
    Real.log (endpointFactors η d v l T Z) =
      ∑ i, ∑ j ∈ Finset.Ioi i,
        Real.log (gammaFactor η d v (min (torusNorm l (Z i - Z j)) (Real.sqrt T)) /
          gammaFactor η d v (Real.sqrt T)) := by
  have ht := Real.sqrt_le_one.mpr hT
  have hγ (i j : Fin n) : 0 < gammaFactor η d v (min (torusNorm l (Z i - Z j)) (Real.sqrt T)) /
      gammaFactor η d v (Real.sqrt T) :=
    div_pos (zero_lt_one.trans_le (one_le_gammaFactor hw ((min_le_right _ _).trans ht)))
      (zero_lt_one.trans_le (one_le_gammaFactor hw ht))
  unfold endpointFactors
  rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j _ => hγ i j).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_prod fun j _ => (hγ i j).ne'

public theorem endpointFactors_lift (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (T : ℝ)
    {n : ℕ} (Z : Fin n → Plane) (β : Fin n → lattice l) :
    endpointFactors η d v l T (fun i => Z i + (β i : Plane)) = endpointFactors η d v l T Z := by
  unfold endpointFactors
  simp_rw [torusNorm_pair_lift Z β]

public theorem endpointFactors_mul (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (T : ℝ)
    {n : ℕ} (Z X : Fin n → Plane) :
    endpointFactors η d v l T Z * endpointFactors η d v l T X =
      ∏ i, ∏ j ∈ Finset.Ioi i,
        gammaFactor η d v (min (torusNorm l (Z i - Z j)) (Real.sqrt T)) *
        gammaFactor η d v (min (torusNorm l (X i - X j)) (Real.sqrt T)) /
        gammaFactor η d v (Real.sqrt T) ^ 2 := by
  unfold endpointFactors
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [div_mul_div_comm, sq]

@[expose] public noncomputable def leadingRate (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (r : ℝ) (z : Plane) : ℝ :=
  referenceCoupling η (d / r) v / (2 * Real.pi) * periodicGaussSum l r z / (2 * r ^ 2)

@[expose] public noncomputable def formErrorRate (η : Mollifier) (d v C r : ℝ) : ℝ :=
  let ur := referenceCoupling η (d / r) v
  (C * ur ^ 2 + C * ur * d ^ 2 / r ^ 2) / (2 * r ^ 2)

private theorem centre_pair {n : ℕ} {T : ℝ} (Z X : Fin n → Plane) (s : ℝ) (i j : Fin n) :
    centre T Z X s i - centre T Z X s j =
      (Z i - Z j) + s • (T⁻¹ • ((X - Z) i - (X - Z) j)) := by
  change (Z i + (s / T) • (X - Z) i) - (Z j + (s / T) • (X - Z) j) = _
  rw [smul_smul, ← div_eq_mul_inv, smul_sub]
  abel

private theorem exists_half_rate_bound (n : ℕ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η : Mollifier} {u₀ d v T : ℝ} {l : ℝ≥0∞},
      1 ≤ l.toReal → WeakCoupling η u₀ d v → d ^ 2 ≤ T → T ≤ 1 →
      (∀ r ∈ Icc d 1, WeakCoupling η u₀ (d / r) v ∧
        referenceCoupling η (d / r) v * gammaFactor η d v r = referenceCoupling η d v) →
      ∀ (Z X : Fin n → Plane) (D : ℝ → ℝ), IntegrableOn D (Ioc 0 (T / 2)) →
      (∀ s ∈ Ioc 0 (T / 2), width T s < d → D s ≤ B * v / d ^ 2) →
      (∀ s ∈ Ioc 0 (T / 2), d ≤ width T s →
        D s ≤ (∑ i, ∑ j ∈ Finset.Ioi i,
          leadingRate η d v l (width T s) (centre T Z X s i - centre T Z X s j)) +
          formErrorRate η d v C (width T s)) →
      (∫ s in Ioc 0 (T / 2), D s) ≤ K * referenceCoupling η d v +
        Real.log (endpointFactors η d v l T Z) := by
  obtain ⟨P, hP, hPx⟩ := exists_pair_envelope
  let L : ℝ := ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, P
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP
  refine ⟨L + (2 * B + C * (4 * Real.pi + 2)), by positivity, ?_⟩
  intro η u₀ d v T l hl hw hdT hT₁ hscale Z X D hDi hsmall hlarge
  let u := referenceCoupling η d v
  let I := Ioc (0 : ℝ) (T / 2)
  have hT : 0 < T := (sq_pos_of_pos hw.d_pos).trans_le hdT
  have hQ (i j : Fin n) := hPx hl hw hdT hT₁ hscale (Z i - Z j)
    (T⁻¹ • ((X - Z) i - (X - Z) j))
  choose E hEi hEn hEp hEv using hQ
  obtain ⟨F, hFi, hFn, hFs, hFl, hFv⟩ := exists_error_envelope hw hdT hT₁ hB hC hscale
  have hrate (s : ℝ) (hs : s ∈ I) :
      D s ≤ (∑ i, ∑ j ∈ Finset.Ioi i, E i j s) + F s := by
    rcases lt_or_ge (width T s) d with h | h
    · exact (hsmall s hs h).trans ((hFs s hs h).trans (le_add_of_nonneg_left
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hEn i j s hs)))
    · apply (hlarge s hs h).trans
      refine add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
        (hFl s hs h)
      rw [centre_pair]
      exact hEp i j s hs h
  have hSi : IntegrableOn (fun s => ∑ i, ∑ j ∈ Finset.Ioi i, E i j s) I :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hEi i j))
  have hS : (∫ s in I, ∑ i, ∑ j ∈ Finset.Ioi i, E i j s) ≤ L * u +
      Real.log (endpointFactors η d v l T Z) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hEi i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hEi _ j)]
    rw [log_endpointFactors l hw hT₁]
    unfold L
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEv i j
  calc
    (∫ s in I, D s) ≤ ∫ s in I, (∑ i, ∑ j ∈ Finset.Ioi i, E i j s) + F s :=
      setIntegral_mono_on hDi (hSi.add hFi) measurableSet_Ioc hrate
    _ = _ := integral_add hSi hFi
    _ ≤ (L * u + Real.log (endpointFactors η d v l T Z)) + (2 * B + C * (4 * Real.pi + 2)) * u :=
      add_le_add hS hFv
    _ = _ := by ring

/-- Integrating the growth rate gives the logarithms of the two endpoint factors.
The remaining constant depends on the number of particles and the two form constants. -/
public theorem exists_bridge_rate_bound (n : ℕ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η : Mollifier} {u₀ d v T : ℝ} {l : ℝ≥0∞},
      1 ≤ l.toReal → WeakCoupling η u₀ d v → d ^ 2 ≤ T → T ≤ 1 →
      (∀ r ∈ Icc d 1, WeakCoupling η u₀ (d / r) v ∧
        referenceCoupling η (d / r) v * gammaFactor η d v r = referenceCoupling η d v) →
      ∀ (Z X : Fin n → Plane) (D : ℝ → ℝ), IntervalIntegrable D volume 0 T →
      (∀ s ∈ Ioo 0 T, width T s < d → D s ≤ B * v / d ^ 2) →
      (∀ s ∈ Ioo 0 T, d ≤ width T s →
        D s ≤ (∑ i, ∑ j ∈ Finset.Ioi i,
          leadingRate η d v l (width T s) (centre T Z X s i - centre T Z X s j)) +
          formErrorRate η d v C (width T s)) →
      (∫ s in (0 : ℝ)..T, D s) ≤ K * referenceCoupling η d v +
        Real.log (endpointFactors η d v l T Z) + Real.log (endpointFactors η d v l T X) := by
  obtain ⟨K, hK, h⟩ := exists_half_rate_bound n hB hC
  refine ⟨2 * K, by positivity, ?_⟩
  intro η u₀ d v T l hl hw hdT hT₁ hscale Z X D hi hsmall hlarge
  have hT := (sq_pos_of_pos hw.d_pos).trans_le hdT
  have hhalf : 0 < T / 2 := half_pos hT
  have hhalfT : T / 2 < T := half_lt_self hT
  let I := Ioc (0 : ℝ) (T / 2)
  have hsub : I ⊆ Ioo 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt hhalfT⟩
  have hI : Icc (T / 2) T ⊆ Icc 0 T := Icc_subset_Icc_left hhalf.le
  have hi₀ : IntegrableOn D I := hi.1.mono_set (Ioc_subset_Ioc_right hhalfT.le)
  have hi₁ : IntervalIntegrable D volume (T / 2) T := by
    apply hi.mono_set
    simpa only [uIcc_of_le hT.le, uIcc_of_le hhalfT.le] using hI
  have hivi : IntervalIntegrable (fun s => D (T - s)) volume 0 (T / 2) := by
    convert hi₁.symm.comp_sub_left T using 1 <;> ring
  have hrev (s : ℝ) (hs : s ∈ I) : T - s ∈ Ioo 0 T := by
    exact ⟨sub_pos.mpr (hsub hs).2, sub_lt_self _ hs.1⟩
  have h₀ := h hl hw hdT hT₁ hscale Z X D hi₀
    (fun s hs => hsmall s (hsub hs)) (fun s hs => hlarge s (hsub hs))
  have h₁ := h hl hw hdT hT₁ hscale X Z (fun s => D (T - s)) hivi.1
    (fun s hs hsd => hsmall (T - s) (hrev s hs) (by rwa [width_reverse]))
    (by
      intro s hs hsd
      have hh := hlarge (T - s) (hrev s hs) (by rwa [width_reverse])
      simp only [width_reverse, centre_reverse hT.ne'] at hh
      exact hh)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf.le).2 hi₀) hi₁]
  rw [intervalIntegral.integral_of_le hhalf.le]
  have hrev_eq : (∫ s in I, D (T - s)) = ∫ s in (T / 2)..T, D s := by
    rw [← intervalIntegral.integral_of_le hhalf.le, intervalIntegral.integral_comp_sub_left,
      sub_zero, show T - T / 2 = T / 2 by ring]
  rw [← hrev_eq]
  exact (add_le_add h₀ h₁).trans_eq (by ring)

end KPZ.Kernel
