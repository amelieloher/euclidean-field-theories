module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Designated.IncomingContact
public import KPZ.Proofs.Sec05.Designated.MixedCap
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Sec05.Kernel.Coupling

/-!
# Annealed estimate of the marked incoming weight

This proves the incoming estimates in Step 3 of the proof of Proposition 5.10.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

/-- Gaussian marks for all designated incoming pairs, averaged over
the lifts. -/
@[expose] public noncomputable def markProduct (l : ℝ≥0∞) (T : ℝ) {q : ℕ}
    (Z : Fin (q * 2) → Plane) : ℝ≥0∞ :=
  ∏ a : Fin q, mark l T (Z (finProdFinEquiv (a, 0)), Z (finProdFinEquiv (a, 1)))

public theorem measurable_markProduct (l : ℝ≥0∞) (T : ℝ) (q : ℕ) :
    Measurable (markProduct (q := q) l T) := by
  unfold markProduct
  refine Finset.measurable_prod _ fun i _ => (measurable_mark l T).comp ?_
  exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)

private theorem incoming_by_caps (η : Mollifier) {l : ℝ≥0∞} {d v r : ℝ}
    (hw : WeakCoupling η (2 * Real.pi) d v) (hdr : d ≤ r) (hr : r ≤ 1) {q : ℕ}
    (hq : 2 ≤ q) (A : Measure Plane) [IsProbabilityMeasure A]
    {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) (hf₁ : ∀ w, f w ≤ 1)
    {X : ℝ≥0∞} (hX : (∫⁻ w, f w ∂A.prod A) ≤ X) (hX₁ : X ≤ 1)
    (Y : ℕ → ℝ≥0∞)
    (hY : ∀ j, d ≤ dyadic r j →
      A.prod A {w | torusNorm l (w.1 - w.2) ≤ dyadic r j} ≤ Y j) :
    let k := (edges (q * 2)).card
    (∫⁻ W, endpointWeight η l d v r (assemble W) * (∏ a : Fin q, f (W a))
      ∂Measure.pi (fun _ => A.prod A)) ≤
      (1 + k) * X ^ q +
        k * ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ k * ((if d ≤ dyadic r j then Y j else 0) * X ^ (q - 2)) := by
  classical
  let I := edges (q * 2)
  let k := I.card
  let μ := Measure.pi (fun _ : Fin q => A.prod A)
  let g (W : Fin q → Plane × Plane) := ∏ a : Fin q, f (W a)
  have hg : Measurable g := Finset.measurable_prod _ fun i _ => (hf.comp (measurable_pi_apply i))
  have hgI : (∫⁻ W, g W ∂μ) ≤ X ^ q := by
    unfold μ g
    rw [Foundations.FeynmanKac.lintegral_fin_prod _ (fun _ => hf)]
    exact (Finset.prod_le_prod fun _ _ => hX).trans_eq (by simp)
  let b (ij : Fin (q * 2) × Fin (q * 2)) (j : ℕ) (W : Fin q → Plane × Plane) :=
    ((2 : ℝ≥0∞) + j) ^ k *
      contact d r (fun W => torusNorm l (assemble W ij.1 - assemble W ij.2)) j W
  have hb (ij : Fin (q * 2) × Fin (q * 2)) (j : ℕ) : Measurable (b ij j) := by
    let s (W : Fin q → Plane × Plane) := assemble W ij.1 - assemble W ij.2
    have hm : Measurable (assemble (q := q) (E := Plane)) := measurable_assemble
    have hs : Measurable s := by
      change Measurable ((fun X : Fin (q * 2) → Plane => X ij.1 - X ij.2) ∘ assemble)
      exact ((measurable_pi_apply ij.1).sub (measurable_pi_apply ij.2)).comp hm
    have h : Measurable (fun W => torusNorm l (s W)) :=
      (Metric.continuous_infDist_pt (lattice l)).measurable.comp hs
    exact (measurable_contact h j).const_mul _
  have hedge (ij : Fin (q * 2) × Fin (q * 2)) (hij : ij ∈ I) (j : ℕ) :
      (∫⁻ W, b ij j W * g W ∂μ) ≤
        ((2 : ℝ≥0∞) + j) ^ k * ((if d ≤ dyadic r j then Y j else 0) * X ^ (q - 2)) := by
    let s (W : Fin q → Plane × Plane) := torusNorm l (assemble W ij.1 - assemble W ij.2)
    have hm : Measurable (assemble (q := q) (E := Plane)) := measurable_assemble
    have hds : Measurable (fun W => assemble W ij.1 - assemble W ij.2) :=
      ((measurable_pi_apply ij.1).sub (measurable_pi_apply ij.2)).comp hm
    have hs : Measurable s := (Metric.continuous_infDist_pt (lattice l)).measurable.comp hds
    have he : (fun W => b ij j W * g W) =
        (fun W => ((2 : ℝ≥0∞) + j) ^ k * (contact d r s j W * g W)) :=
      funext fun _ => mul_assoc _ _ _
    have hmg : Measurable (fun W => contact d r s j W * g W) := (measurable_contact hs j).mul hg
    rw [he, lintegral_const_mul _ hmg]
    apply mul_le_mul_right
    by_cases h : d ≤ dyadic r j
    · have heq : contact d r s j = {W | s W ≤ dyadic r j}.indicator 1 := by
        unfold contact
        simp only [h, true_and]
      rw [ite_eq_left h, heq]
      exact marked_close_le A hf hf₁ hX (hY j h) hij hq hX₁
    · have heq : contact d r s j = 0 := by
        unfold contact
        simp only [h, false_and, ofPred_false, indicator_empty, Pi.zero_def]
      rw [ite_eq_right h, heq, zero_mul]
      simp
  change _ ≤ (1 + k) * X ^ q + k * _
  calc
    _ ≤ ∫⁻ W, (1 + ∑ ij ∈ I, (1 + ∑' j, b ij j W)) * g W ∂μ := by
      apply lintegral_mono
      intro W
      apply mul_le_mul_left
      refine (prod_le_one_add_sum_pow I _ le_rfl).trans (add_le_add le_rfl ?_)
      exact Finset.sum_le_sum fun ij _ => by
        let s (W : Fin q → Plane × Plane) := torusNorm l (assemble W ij.1 - assemble W ij.2)
        have he (j : ℕ) : contact d r id j (s W) = contact d r s j W := by
          by_cases h : d ≤ dyadic r j ∧ s W ≤ dyadic r j
          · have h₁ : s W ∈ {x | d ≤ dyadic r j ∧ id x ≤ dyadic r j} := h
            have h₂ : W ∈ {x | d ≤ dyadic r j ∧ s x ≤ dyadic r j} := h
            unfold contact
            rw [indicator_of_mem h₁, indicator_of_mem h₂]
            rfl
          · have h₁ : s W ∉ {x | d ≤ dyadic r j ∧ id x ≤ dyadic r j} := h
            have h₂ : W ∉ {x | d ≤ dyadic r j ∧ s x ≤ dyadic r j} := h
            unfold contact
            rw [indicator_of_notMem h₁, indicator_of_notMem h₂]
        change ENNReal.ofReal (factor η d v r (s W)) ^ k ≤
          1 + ∑' j, ((2 : ℝ≥0∞) + j) ^ k * contact d r s j W
        simpa only [he] using (factor_pow_le_contacts (s := s W) hw hdr hr k)
    _ = (1 + k) * (∫⁻ W, g W ∂μ) + ∑ ij ∈ I, ∑' j, ∫⁻ W, b ij j W * g W ∂μ := by
      have he (W : Fin q → Plane × Plane) :
          (1 + ∑ ij ∈ I, (1 + ∑' j, b ij j W)) * g W =
            (1 + k) * g W + ∑ ij ∈ I, ∑' j, b ij j W * g W := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← add_assoc,
          add_mul, Finset.sum_mul]
        simp_rw [ENNReal.tsum_mul_right]
        rfl
      simp only [he]
      have hmb (ij : Fin (q * 2) × Fin (q * 2)) (j : ℕ) :
          Measurable (fun W => b ij j W * g W) := (hb ij j).mul hg
      rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg,
        lintegral_finsetSum _ (fun ij _ => Measurable.tsum (hmb ij))]
      congr 1
      exact Finset.sum_congr rfl fun ij _ => lintegral_tsum (fun j => (hmb ij j).aemeasurable)
    _ ≤ _ := by
      apply add_le_add (mul_le_mul_right hgI _)
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun ij hi => ENNReal.tsum_le_tsum (hedge ij hi)

/-- Uniform annealed bound for the incoming endpoint weight and marks. -/
public theorem exists_incoming_bound (η : Mollifier) {p : ℝ} (hp : 1 ≤ p) {q : ℕ}
    (hq : p + 2 < q) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {l : ℝ≥0∞} {d v r : ℝ}, 1 ≤ l → l < ⊤ →
      WeakCoupling η (2 * Real.pi) d v → d ≤ r → r ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (A : Ω → Measure Plane), Measurable A → (∀ ω, IsProbabilityMeasure (A ω)) →
      ∀ M : ℝ, (∀ h K : ℝ, d ≤ h → h ≤ 1 → 0 < K →
        P {ω | K * gammaFactor η d v h < pairDensity η l h (A ω)} ≤ ENNReal.ofReal (M / K ^ p)) →
      (∫⁻ ω, ∫⁻ Z, endpointWeight η l d v r Z * markProduct l (r ^ 2) (q := q) Z
        ∂Measure.pi (fun _ => A ω) ∂P) ≤
        B * ENNReal.ofReal M * ENNReal.ofReal (r ^ 2 * gammaFactor η d v r) ^ p := by
  obtain ⟨C, hC, hcap⟩ := exists_contact_cap η
  let k := q - 2
  let s : ℝ := (k : ℝ) + 1
  let m := (edges (q * 2)).card
  let e := p / s
  have hq₀ : 2 ≤ q := by
    by_contra! h
    have hh : (q : ℝ) < 2 := by exact_mod_cast h
    linarith
  have hq₁ : 0 < k := by
    have hh : (2 : ℝ) < q := by linarith
    have hq' : 2 < q := by exact_mod_cast hh
    exact Nat.sub_pos_of_lt hq'
  have hk : (k : ℝ) = (q : ℝ) - 2 := by simp only [k, Nat.cast_sub hq₀, Nat.cast_ofNat]
  have hps : p < s := by dsimp only [s]; linarith
  have hs : 0 < s := (zero_lt_one.trans_le hp).trans hps
  have he : 0 < e := div_pos (zero_lt_one.trans_le hp) hs
  let G := ENNReal.ofReal (1 / (1 - p / s))
  let J := ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ m * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ e
  have hJ : J < ⊤ := dyadic_series_finite _ he
  let B : ℝ≥0∞ := (1 + m + m * J) * G * ENNReal.ofReal C ^ p
  have hB : B < ⊤ := by
    unfold B G
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.natCast_lt_top _⟩,
        ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hJ⟩) ENNReal.ofReal_lt_top)
      ((ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp) ENNReal.ofReal_ne_top))
  refine ⟨B, hB, ?_⟩
  intro l d v r hl hlt hw hdr hr Ω _ P A hA hAp M htail
  let Γ := gammaFactor η d v
  let a := r ^ 2 * Γ r
  let U := (G * ENNReal.ofReal M) * ENNReal.ofReal (C * a) ^ p
  let X (ω : Ω) := ENNReal.ofReal (cap η C l r (A ω))
  let Y (j : ℕ) (ω : Ω) := if d ≤ dyadic r j then
    ENNReal.ofReal (cap η C l (dyadic r j) (A ω)) else 0
  have hl₀ := zero_lt_one.trans_le hl
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl₀.ne' hlt.ne
  have hr₀ := hw.d_pos.trans_le hdr
  have hr₂ : 0 < r ^ 2 := by positivity
  have hΓ := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr)
  have ha : 0 < a := mul_pos hr₂ hΓ
  have hm (r' : ℝ) (hr' : 0 < r') :
      Measurable (fun ω => ENNReal.ofReal (cap η C l r' (A ω))) :=
    (measurable_const.min ((measurable_pairDensity hA hAp η hl₀ hr').const_mul _)).ennreal_ofReal
  have hX : Measurable X := hm _ hr₀
  have hX₁ (ω : Ω) : X ω ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (cap_le_one η C l r _)
  have hY (j : ℕ) : Measurable (Y j) := by
    by_cases hj : d ≤ dyadic r j
    · simpa only [Y, ite_eq_left hj] using hm _ (hw.d_pos.trans_le hj)
    · simpa only [Y, ite_eq_right hj] using (measurable_const : Measurable fun _ : Ω => (0 : ℝ≥0∞))
  have hcast (x : ℝ≥0∞) : x ^ s = x ^ (k + 1) := by
    have hsN : s = ((k + 1 : ℕ) : ℝ) := by unfold s; push_cast; rfl
    rw [hsN, ENNReal.rpow_natCast]
  have hXm : (∫⁻ ω, X ω ^ (k + 1) ∂P) ≤ U := by
    have h := cap_moment P hA hAp hl₀ hw hdr hr hC (zero_le_one.trans hp) hps (htail r · hdr hr ·)
    simp_rw [hcast] at h
    exact h
  have hYmix (j : ℕ) : (∫⁻ ω, Y j ω * X ω ^ k ∂P) ≤
      U * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ e := by
    let h := dyadic r j
    let w := ENNReal.ofReal ((1 / 2 : ℝ) ^ j)
    by_cases hd : d ≤ h
    · have hhr : h ≤ r := dyadic_le hr₀.le _
      have hYpow : (∫⁻ ω, Y j ω ^ (k + 1) ∂P) ≤ U * w ^ p := by
        have hbound := cap_moment P hA hAp hl₀ hw hd (hhr.trans hr) hC (zero_le_one.trans hp)
          hps (fun K hK => htail h K hd (hhr.trans hr) hK)
        simp_rw [hcast] at hbound
        have hy (ω : Ω) : Y j ω = ENNReal.ofReal (cap η C l h (A ω)) := ite_eq_left hd
        simp only [hy]
        refine hbound.trans ?_
        change G * ENNReal.ofReal M * ENNReal.ofReal (C * (h ^ 2 * Γ h)) ^ p ≤ _
        have hh : ENNReal.ofReal (C * (h ^ 2 * Γ h)) ≤ ENNReal.ofReal (C * a) * w := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC.le ha.le)]
          apply ENNReal.ofReal_le_ofReal
          have hd' : h / r = (1 / 2 : ℝ) ^ j := by unfold h dyadic; field_simp
          have hb := area_gamma_le hw hd hhr hr
          rw [hd'] at hb
          exact (mul_le_mul_of_nonneg_left hb hC.le).trans_eq (by ring)
        refine (mul_le_mul_right (ENNReal.rpow_le_rpow hh (zero_le_one.trans hp)) _).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp), ← mul_assoc]
      exact mixed_moment P hX (hY j) hq₁ (R := ENNReal.ofReal (C * a)) hXm hYpow
    · have heq : ∀ ω, Y j ω = 0 := fun _ => ite_eq_right hd
      simp only [heq, zero_mul, lintegral_zero, zero_le]
  have hXq : (∫⁻ ω, X ω ^ q ∂P) ≤ U := by
    refine (lintegral_mono fun ω => pow_le_pow_right_of_le_one' (hX₁ ω) ?_).trans hXm
    dsimp only [k]
    omega
  have hf₁ (w : Plane × Plane) : mark l (r ^ 2) w ≤ 1 := mark_le_one hL.ne' hr₂ w
  have hcond (ω : Ω) :
      (∫⁻ Z, endpointWeight η l d v r Z * markProduct l (r ^ 2) (q := q) Z
        ∂Measure.pi (fun _ => A ω)) ≤
        (1 + m) * X ω ^ q + m * ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ m * (Y j ω * X ω ^ k) := by
    let : IsProbabilityMeasure (A ω) := hAp ω
    have hF : Measurable (fun Z : Fin (q * 2) → Plane => endpointWeight η l d v r Z *
        markProduct l (r ^ 2) Z) :=
      (measurable_endpointWeight η l d v r _).mul (measurable_markProduct l (r ^ 2) q)
    rw [← (measurePreserving_assemble (fun _ : Fin (q * 2) => A ω)).lintegral_comp hF]
    have hfprod (W : Fin q → Plane × Plane) :
        markProduct l (r ^ 2) (assemble W) = ∏ a, mark l (r ^ 2) (W a) := by
      simp only [markProduct, assemble_zero, assemble_one]
    simp only [hfprod]
    have hx := (hcap hl hlt hr₀ hr (A ω)).2
    exact incoming_by_caps η hw hdr hr hq₀ (A ω) (measurable_mark l (r ^ 2)) hf₁ hx (hX₁ ω)
      (fun j => ENNReal.ofReal (cap η C l (dyadic r j) (A ω)))
      (fun j hj => (hcap hl hlt (hw.d_pos.trans_le hj) ((dyadic_le hr₀.le _).trans hr) (A ω)).1)
  have hmeas (j : ℕ) : Measurable (fun ω => ((2 : ℝ≥0∞) + j) ^ m * (Y j ω * X ω ^ k)) :=
    ((hY j).mul (hX.pow_const k)).const_mul _
  calc
    _ ≤ ∫⁻ ω, (1 + m) * X ω ^ q + m * ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ m * (Y j ω * X ω ^ k) ∂P :=
      lintegral_mono hcond
    _ ≤ (1 + m) * U + m * (U * J) := by
      rw [lintegral_add_left ((hX.pow_const q).const_mul _), lintegral_const_mul _ (hX.pow_const q),
        lintegral_const_mul _ (Measurable.tsum hmeas), lintegral_tsum (fun j => (hmeas j).aemeasurable)]
      refine add_le_add (mul_le_mul_right hXq _) (mul_le_mul_right ?_ _)
      change _ ≤ U * ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ m * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ e
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro j
      have hm' : Measurable (fun ω => Y j ω * X ω ^ k) := (hY j).mul (hX.pow_const k)
      rw [lintegral_const_mul _ hm']
      exact (mul_le_mul_right (hYmix j) _).trans_eq (by ac_rfl)
    _ = _ := by
      change _ = B * ENNReal.ofReal M * ENNReal.ofReal a ^ p
      unfold U B
      rw [ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp)]
      ring

end KPZ.Designated
