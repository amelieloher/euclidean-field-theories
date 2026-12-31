module

public import KPZ.Proofs.Foundations.Flow.Value.Insertion
public import KPZ.Proofs.Foundations.Flow.Value.Normalization
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.FeynmanKac.Measurability

/-!
# Substitution of the value variables in the interpolation drift

The powers in the proof of Lemma 5.2 cancel the path mass factors,
leaving the weighted drift with the two derivatives of the value test.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Value

variable {n : ℕ} {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

@[expose] def sourceInsertion (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (F B : (Fin n → Path) → ℝ) (t : ℝ) (X : Fin n → Path) : ℝ :=
  -B X + internalPairs (torusPotential η d v l) (evalPositions t X) * F X

@[expose] def pathDrift (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (μ : Measure Path) (G : ℝ → ℝ) (θ : ℝ) (F B : (Fin n → Path) → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  let Φ := normalizedTest n G
  let M := massAt η d v ξ t μ ω
  let Q := pairAt η d v ξ t μ μ ω
  let Λ := Measure.pi fun _ : Fin n => μ
  let A := testAt η d v ξ t Λ F ω
  Φ (fun _ => M) * testAt η d v ξ t Λ (sourceInsertion η d v l F B t) ω +
    fderiv ℝ Φ (fun _ => M) (Pi.single 0 1) * crossAt η d v ξ t Λ μ F ω +
    (iteratedFDeriv ℝ 2 Φ (fun _ => M) ![Pi.single 0 1, Pi.single 0 1] * Q) / 2 * A -
      (θ * Q / M^2) * (Φ (fun _ => M) * A)

@[expose] def valueDriftIntegrand (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (m : Measure Plane)
    (G : ℝ → ℝ) (θ y : ℝ) (g b : (Fin n → Plane) → ℝ) (X : Fin n → Plane) : ℝ :=
  G y * (-b X + internalPairs (torusPotential η d v l) X * g X) +
    (deriv G y - n * G y) * (∑ i, ∫ z, torusPotential η d v l (X i - z) ∂m) * g X +
    (iteratedDeriv 2 G y - (2 * n + 1) * deriv G y + n * (n + 1) * G y) / 2 *
      pairing η d v l m m * g X -
    θ * pairing η d v l m m * G y * g X

private theorem combine_valueDrift (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G)
    (θ y Q A B C : ℝ) :
    let Φ := normalizedTest n G
    let c := Real.exp y
    let M : Fin 1 → ℝ := fun _ => c
    Φ M * (c^n * B) + fderiv ℝ Φ M (Pi.single 0 1) * (c^(n+1) * C) +
      (iteratedFDeriv ℝ 2 Φ M ![Pi.single 0 1, Pi.single 0 1] * (c^2 * Q)) / 2 * (c^n * A) -
      (θ * (c^2 * Q) / c^2) * (Φ M * (c^n * A)) =
    G y * B + (deriv G y - n * G y) * C +
      (iteratedDeriv 2 G y - (2*n+1) * deriv G y + n * (n+1) * G y) / 2 * Q * A -
      θ * Q * G y * A := by
  dsimp only
  obtain ⟨h0,h1,h2⟩ := normalizedTest_at_exp n hG y
  let c := Real.exp y
  let m : Fin 1 → ℝ := fun _ => c
  let Φ := normalizedTest n G
  have hc : c ≠ 0 := Real.exp_ne_zero y
  have he (z : ℝ) : θ * (c^2 * z) / c^2 = θ * z := by field_simp
  have hs : iteratedFDeriv ℝ 2 Φ m ![Pi.single 0 1, Pi.single 0 1] * (c^2 * Q) / 2 * (c^n * A) =
      (iteratedFDeriv ℝ 2 Φ m ![Pi.single 0 1, Pi.single 0 1] * c^(n+2)) / 2 * Q * A := by
    rw [pow_add]
    ring
  change Φ m * (c^n * B) + fderiv ℝ Φ m (Pi.single 0 1) * (c^(n+1) * C) + _ -
    (θ * (c^2 * Q) / c^2) * (Φ m * (c^n * A)) = _
  change Φ m * c^n = _ at h0
  change fderiv ℝ Φ m (Pi.single 0 1) * c^(n+1) = _ at h1
  change iteratedFDeriv ℝ 2 Φ m ![Pi.single 0 1, Pi.single 0 1] * c^(n+2) = _ at h2
  rw [hs, he, ← mul_assoc (Φ m), ← mul_assoc (fderiv ℝ Φ m (Pi.single 0 1)),
    ← mul_assoc (Φ m), h0, h1, h2, ← mul_assoc]

theorem pathDrift_substitution (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsWhiteNoise l ξ P) {t T S : ℝ} (ht : 0 < t) (htT : t < T) (hTS : T < S)
    {h H : Height} (hh : IsPeriodic l h) (hH : IsPeriodic l H)
    {ω : Ω} (y : ℝ) (hmap : (weightedPathMeasure (endpointBridge S h 0) t ω η d v ξ).map
      (fun X => X t) = ENNReal.ofReal (Real.exp y) • maximiser (S-t) H 0)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G) (θ : ℝ)
    {gT g : (Fin n → Plane) → ℝ} {b : ℝ → (Fin n → Plane) → ℝ}
    (hgT : Measurable gT) (hg : Measurable g) (hb : Measurable (Function.uncurry b))
    (hgTp : IsPeriodicTest l gT) (hbp : ∀ r ∈ Ioc t T, IsPeriodicTest l (b r))
    {C : ℝ} (hGT : ∀ z, |gT z| ≤ C) (hgB : ∀ z, |g z| ≤ C)
    (hbB : ∀ r ∈ Icc t T, ∀ z, |b r z| ≤ C)
    (hMild : ∀ z, g z = freeTransfer l (S-T) (S-t) gT z +
      ∫ r in t..T, freeTransfer l (S-r) (S-t) (b r) z) :
    let F := mildPathTest T gT b t
    let B := fun X => b t (evalPositions t X)
    let μ := endpointBridge S h 0
    let m := maximiser (S-t) H 0
    pathDrift η d v ξ μ G θ F B t ω =
      ∫ Z, valueDriftIntegrand η d v l m G θ y g (b t) Z ∂Measure.pi (fun _ : Fin n => m) := by
  let c := Real.exp y
  let μ := endpointBridge S h 0
  let m := maximiser (S-t) H 0
  let p := Measure.pi fun _ : Fin n => m
  let w := torusPotential η d v l
  let F := mildPathTest T gT b t
  let B := fun X => b t (evalPositions t X)
  let Λ := Measure.pi fun _ : Fin n => μ
  let Λ' : Measure (Fin n → Path) := Measure.pi fun _ : Fin n => weightedPathMeasure μ t ω η d v ξ
  have hc : 0 < c := Real.exp_pos _
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let := periodicMaximiser_probability (ht.trans (htT.trans hTS)) hl hlt hh 0
  let := endpointBridge_probability (ht.trans (htT.trans hTS)) hl hlt hh 0
  let := periodicMaximiser_probability (sub_pos.mpr (htT.trans hTS)) hl hlt hH 0
  let := Measure.smul_finite m (ENNReal.ofReal_ne_top (r := c))
  let := weightedPathMeasure_finite hmap
  let Cw := v * rescale d η.autocorr 0
  have hwB (z : Plane) : 0 ≤ w z ∧ w z ≤ Cw :=
    moments_periodized_pairPotential_bounds η hd hv hl hdl z
  have hw : Measurable w := (moments_continuous_periodized_pairPotential η hd hl).measurable
  have hW := measurable_valueWeight (η := η) hd hv hl hξ t ω
  have hM : massAt η d v ξ t μ ω = c := by
    rw [massAt]
    have he := endpointIntegral hW (fun _ => Real.exp_nonneg _) hc.le hmap
      (f := fun _ => 1) measurable_const
    simpa [μ, c] using he
  have hP : pairAt η d v ξ t μ μ ω = c^2 * pairing η d v l m m := by
    rw [pairAt, pairing]
    simpa only [pow_two] using endpointPair hW (fun _ => Real.exp_nonneg _) hc.le hc.le hmap hmap hw
  have hread {k : (Fin n → Plane) → ℝ} (hk : Measurable k) (hkp : IsPeriodicTest l k)
      (hk0 : ∀ z, 0 ≤ k z) {L : ℝ} (hL : ∀ z, |k z| ≤ L) :
      testAt η d v ξ t Λ (fun X => k (evalPositions t X) * F X) ω =
        c^n * ∫ z, k z * g z ∂p := by
    rw [testAt_as_weighted_integral hW]
    exact mild_integral_readout hd hv hl hlt hξ ht htT hTS hH hc.le hmap hk hgT hb
      hkp hgTp hbp hk0 hL hGT (fun r hr => hbB r ⟨hr.1.le, hr.2⟩) hMild
  have hA : testAt η d v ξ t Λ F ω = c^n * ∫ Z, g Z ∂p := by
    simpa only [one_mul] using hread (k := fun _ => 1) measurable_const (fun _ _ _ => rfl)
      (fun _ => zero_le_one) (L := 1) (fun _ => by norm_num)
  have hV : testAt η d v ξ t Λ (fun X => internalPairs w (evalPositions t X) * F X) ω =
      c^n * ∫ Z, internalPairs w Z * g Z ∂p :=
    hread (measurable_internalPairs hw) (internalPairs_periodic (pairPotential η d v))
      (internalPairs_nonneg fun z => (hwB z).1) (internalPairs_bound hwB)
  have hC : crossAt η d v ξ t Λ μ F ω =
      c^(n+1) * ∫ Z, (∑ i, ∫ z, w (Z i - z) ∂m) * g Z ∂p := by
    apply crossAt_readout hc.le hmap hW hg hgB hw hwB
    intro z
    have hk : Measurable (externalPairs (n := n) w z) :=
      (measurable_externalPairs (n := n) hw).comp (f := fun X => (X,z)) measurable_prodMk_right
    exact hread (k := externalPairs w z) hk
      (externalPairs_periodic (pairPotential η d v) z)
      (externalPairs_nonneg (fun z => (hwB z).1) z) (externalPairs_bound hwB z)
  have hBt : Measurable (b t) := hb.comp measurable_prodMk_left
  have hF : Measurable F := by
    have hB : Measurable (fun p : (Fin n → Path) × ℝ => b p.2 (evalPositions p.2 p.1)) :=
      hb.comp (measurable_snd.prodMk (measurable_evalPositions_joint.comp measurable_swap))
    have hb' : Measurable (fun X => ∫ r in t..T, b r (evalPositions r X)) :=
      FeynmanKac.measurable_intervalIntegral hB measurable_const measurable_const
    exact (hgT.comp (measurable_evalPositions T)).add hb' 
  have hFB (X : Fin n → Path) : |F X| ≤ C + C*(T-t) := by
    apply (abs_add_le ..).trans
    apply add_le_add (hGT _)
    have hB := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r => b r (evalPositions r X)) (a := t) (b := T) (C := C) (by
        intro r hr
        simp only [uIoc_of_le htT.le] at hr
        simpa only [Real.norm_eq_abs] using hbB r ⟨hr.1.le, hr.2⟩ _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htT.le)] using hB
  have hi {A : Type} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
      {f : A → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
      Integrable f ν := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun z => by
        simpa only [Real.norm_eq_abs] using hC z)
  have hSource : testAt η d v ξ t Λ (sourceInsertion η d v l F B t) ω =
      c^n * ∫ Z, -b t Z + internalPairs w Z * g Z ∂p := by
    have hbi : Integrable B Λ' :=
      hi (f := B) (hBt.comp (measurable_evalPositions t)) (fun X => hbB t ⟨le_rfl, htT.le⟩ _)
    have hFi : Integrable (fun X => internalPairs w (evalPositions t X) * F X) Λ' :=
      hi (((measurable_internalPairs hw).comp (measurable_evalPositions t)).mul hF)
        (C := n*(n*Cw) * (C + C*(T-t))) (fun X => by
          rw [abs_mul]
          exact mul_le_mul (internalPairs_bound hwB _) (hFB _) (abs_nonneg _)
            ((abs_nonneg _).trans (internalPairs_bound hwB (evalPositions t X))))
    have hbi' : Integrable (b t) p := hi hBt (fun X => hbB t ⟨le_rfl, htT.le⟩ _)
    have hg' : Integrable (fun X => internalPairs w X * g X) p :=
      hi ((measurable_internalPairs hw).mul hg) (C := n*(n*Cw)*C) (fun X => by
        rw [abs_mul]
        exact mul_le_mul (internalPairs_bound hwB _) (hgB _) (abs_nonneg _)
          ((abs_nonneg _).trans (internalPairs_bound hwB X)))
    rw [testAt_as_weighted_integral hW]
    change (∫ X, -B X + internalPairs w (evalPositions t X) * F X ∂Λ') = _
    have hbiNeg : Integrable (fun X => -B X) Λ' := hbi.neg
    have hbiNeg' : Integrable (fun Z => -b t Z) p := hbi'.neg
    have hbEq : (∫ X, B X ∂Λ') = c^n * ∫ Z, b t Z ∂p :=
      weighted_integral_endpoint hc.le hmap hBt
    have hVEq : (∫ X, internalPairs w (evalPositions t X) * F X ∂Λ') =
        c^n * ∫ Z, internalPairs w Z * g Z ∂p := by
      rw [← testAt_as_weighted_integral hW]
      exact hV
    rw [integral_add hbiNeg hFi, integral_add hbiNeg' hg', integral_neg, integral_neg,
      hbEq, hVEq]
    ring
  dsimp only
  change pathDrift η d v ξ μ G θ F B t ω = _
  rw [pathDrift, hM, hP, hSource, hA, hC]
  let J := pairing η d v l m m
  let X₁ := ∫ Z, g Z ∂p
  let X₂ := ∫ Z, -b t Z + internalPairs w Z * g Z ∂p
  let X₃ := ∫ Z, (∑ i, ∫ z, w (Z i - z) ∂m) * g Z ∂p
  rw [combine_valueDrift n hG θ y J X₁ X₂ X₃]
  have hConv : Measurable (fun Z : Fin n → Plane => ∑ i, ∫ z, w (Z i - z) ∂m) := by
    apply Finset.measurable_sum
    intro i _
    have hi : Measurable (fun p : (Fin n → Plane) × Plane => w (p.1 i - p.2)) :=
      hw.comp (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd)
    exact (hi.stronglyMeasurable.integral_prod_right' (ν := m)).measurable
  have hConvB (Z : Fin n → Plane) : |∑ i, ∫ z, w (Z i - z) ∂m| ≤ n * Cw := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    have hb (i : Fin n) : ‖∫ z, w (Z i - z) ∂m‖ ≤ Cw := by
      have hh := norm_integral_le_of_norm_le_const (f := fun z => w (Z i - z)) (μ := m)
        (C := Cw) (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hwB _).1]; exact (hwB _).2)
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hh
    exact (Finset.sum_le_sum fun i _ => hb i).trans_eq (by simp)
  have hI₁ : Integrable g p := hi hg hgB
  have hI₂ : Integrable (fun Z => -b t Z + internalPairs w Z * g Z) p :=
    (hi hBt (fun Z => hbB t ⟨le_rfl, htT.le⟩ Z)).neg.add
      (hi ((measurable_internalPairs hw).mul hg) (C := n*(n*Cw)*C) (fun Z => by
        rw [abs_mul]
        exact mul_le_mul (internalPairs_bound hwB _) (hgB _) (abs_nonneg _)
          ((abs_nonneg _).trans (internalPairs_bound hwB Z))))
  have hI₃ : Integrable (fun Z => (∑ i, ∫ z, w (Z i - z) ∂m) * g Z) p :=
    hi (hConv.mul hg) (C := n*Cw*C) (fun Z => by
      rw [abs_mul]
      exact mul_le_mul (hConvB _) (hgB _) (abs_nonneg _) ((abs_nonneg _).trans (hConvB Z)))
  let v₀ := G y
  let v₁ := deriv G y - n * G y
  let v₂ := (iteratedDeriv 2 G y - (2*n+1) * deriv G y + n*(n+1)*G y) / 2 * J
  let v₃ := θ * J * G y
  have he (Z : Fin n → Plane) : valueDriftIntegrand η d v l m G θ y g (b t) Z =
      v₀ * (-b t Z + internalPairs w Z * g Z) +
        v₁ * ((∑ i, ∫ z, w (Z i - z) ∂m) * g Z) + v₂ * g Z - v₃ * g Z := by
    dsimp only [valueDriftIntegrand, v₀, v₁, v₂, v₃, J, w]
    ring
  change _ = ∫ Z, valueDriftIntegrand η d v l m G θ y g (b t) Z ∂p
  simp_rw [he]
  have hi₀ : Integrable (fun Z => v₀ * (-b t Z + internalPairs w Z * g Z)) p := hI₂.const_mul v₀
  have hi₁ : Integrable (fun Z => v₁ * ((∑ i, ∫ z, w (Z i - z) ∂m) * g Z)) p := hI₃.const_mul v₁
  have hi₂ : Integrable (fun Z => v₂ * g Z) p := hI₁.const_mul v₂
  have hi₃ : Integrable (fun Z => v₃ * g Z) p := hI₁.const_mul v₃
  have hi₀₁ : Integrable (fun Z => v₀ * (-b t Z + internalPairs w Z * g Z) +
      v₁ * ((∑ i, ∫ z, w (Z i - z) ∂m) * g Z)) p := hi₀.add hi₁
  have hi₀₁₂ : Integrable (fun Z => v₀ * (-b t Z + internalPairs w Z * g Z) +
      v₁ * ((∑ i, ∫ z, w (Z i - z) ∂m) * g Z) + v₂*g Z) p := hi₀₁.add hi₂
  rw [integral_sub hi₀₁₂ hi₃, integral_add hi₀₁ hi₂, integral_add hi₀ hi₁]
  simp only [integral_const_mul, v₀, v₁, v₂, v₃, X₁, X₂, X₃]

end KPZ.Foundations.Value
