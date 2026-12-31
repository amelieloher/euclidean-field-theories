module

public import KPZ.Proofs.Sec05.Gauss.WeightedSource
import KPZ.Proofs.Sec05.Gauss.DiskGaussianBounds
import KPZ.Proofs.Sec05.Gauss.DiskReference
import KPZ.Proofs.Sec05.Gauss.FormMassBounds
import KPZ.Proofs.Sec05.Gauss.FormReduction
import KPZ.Proofs.Sec05.Gauss.MixedForm

/-!
The four steps of Lemma 5.5 on smooth tests in the scaled Euclidean
configuration space.
-/

open Filter MeasureTheory ProbabilityTheory Laplacian
open scoped ENNReal ContDiff

namespace KPZ

private theorem gauss_config_half_dim (n : ℕ) :
    (Module.finrank ℝ (GaussianConfigSpace n) : ℝ) / 2 = n := by
  have H := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Plane)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (GaussianConfigSpace n) = Module.finrank ℝ (Fin n → Plane) at H
  rw [H, Module.finrank_pi_fintype]
  simp [Plane]

/-- Compact-test form estimate in the coordinates of the disk product. -/
public theorem gauss_scaled_form {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    ∃ u₀ C : ℝ, 0 < u₀ ∧ 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → 2 ≤ l.toReal →
      ∀ (η : Mollifier) {h v : ℝ}, 0 < h → h ≤ 1 → 0 < v →
      v ≤ referenceCoupling η h v → referenceCoupling η h v ≤ u₀ →
      ∀ {χ : Plane → ℝ}, IsDiskProfile η h v χ →
      (∫ z, pairPotential η h v z * χ z) = referenceCoupling η h v →
      (∀ z : Plane, ‖z‖ ≤ h → gammaFactor η h v h ≤ χ z ∧
        χ z ≤ (1 + K * v) * gammaFactor η h v h) →
      (∀ z : Plane, ‖z‖ ≤ 1 → ‖z‖ * ‖gradient χ z‖ ≤ K * referenceCoupling η h v * χ z) →
      ∀ (c : GaussPair n → Plane) (f : GaussianConfigSpace n → ℝ),
      ContDiff ℝ 1 f → HasCompactSupport f →
      let u := referenceCoupling η h v
      let V (x : GaussianConfigSpace n) := ∑ e : GaussPair n, gaussScaledPairPotential η h v l c e x
      (-(∫ x, (‖gradient f x‖ ^ 2 - 2 * V x * f x ^ 2) ∂stdGaussian (GaussianConfigSpace n))) ≤
        (2 * u * (∑ e : GaussPair n, periodize l (heatKernel 2) (c e)) + C * u ^ 2 + C * u * h ^ 2) *
          ∫ x, f x ^ 2 ∂stdGaussian (GaussianConfigSpace n) := by
  classical
  let X := GaussianConfigSpace n
  let μ := stdGaussian X
  let N := (Fintype.card (GaussPair n) : ℝ)
  let d := (Module.finrank ℝ X : ℝ) / 2
  have hd : 1 ≤ d := by dsimp only [d, X]; rw [gauss_config_half_dim]; exact_mod_cast (show 1 ≤ n by omega)
  have hd₀ := zero_le_one.trans hd
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let δ := 8 / Real.pi ^ 2
  let κ := δ / (2 * (d + δ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  obtain ⟨P, hP, hProd⟩ := gauss_disk_product_estimates K hK
  obtain ⟨J, hJ, hContact⟩ := gauss_weighted_contacts n
  have hJ₀ := zero_le_one.trans hJ
  obtain ⟨B, hB, hGauss⟩ := gauss_disk_gaussian_bounds n (show 0 ≤ 1 + K by positivity)
  obtain ⟨A₀, hA₀, hSource⟩ := gauss_weighted_source_mass n (show 0 ≤ 1 + K by positivity)
  let R := (6 * J + (2 * N + 3 * J)) * P
  let L := Real.sqrt B * Real.sqrt (2 + 2 * (1 + d) ^ 2) + R * Real.sqrt B
  let C₀ := 2 * N * A₀ + (N + 1) * P * B
  let C := C₀ + L ^ 2 / κ
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 2 * N * A₀ ≤ C₀ := le_add_of_nonneg_right (by positivity)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let u₀ := min 1 (min (1 / (16 * (1 + J * P))) (κ / (1 + (d + 1) * R)))
  have hu₀ : 0 < u₀ := by dsimp only [u₀]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨u₀, C, hu₀, hC, ?_⟩
  intro l hl₀ hl η h v hh hh₁ hv hvu huSmall χ hχ huMass hinner hgrad c f hf hfc
  let u := referenceCoupling η h v
  have hu : 0 < u := hv.trans_le hvu
  have hu₁ : u ≤ 1 := huSmall.trans (min_le_left _ _)
  let a := P * u
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hJa : J * a ≤ 1 / 16 := by
    have H := huSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpos : 0 < 16 * (1 + J * P) := by positivity
    have H' := (le_div_iff₀ hpos).1 H
    change J * (P * u) ≤ _
    nlinarith only [H', hu.le]
  have ha₁ : a ≤ 1 := by
    have H := (le_mul_of_one_le_right ha hJ).trans (mul_comm J a ▸ hJa)
    linarith only [H]
  have hRu : (d + 1) * (R * u) ≤ κ := by
    have H := huSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 1 + (d + 1) * R := by positivity
    have H' := (le_div_iff₀ hpos).1 H
    linarith only [H', hu.le]
  have hψ (z : Plane) := (gauss_profileCorrection_bound hh hh₁ hv hK hvu hu₁ hχ hinner z).1
  have hψb (z : Plane) := (gauss_profileCorrection_bound hh hh₁ hv hK hvu hu₁ hχ hinner z).2
  have hχ₀ (z : Plane) (hz : ‖z‖ ≤ 1) : 0 ≤ χ z :=
    zero_le_one.trans (gauss_disk_profile_log_bound hh hh₁ hv hK hvu hu₁ hχ hinner z hz).1
  obtain ⟨ε, hε, hProd'⟩ := hProd hh hh₁ hv hvu hu₁ hχ hinner hgrad
  obtain ⟨hM, hProdB⟩ := hProd' n hl c
  let M := gaussDiskProduct l χ c
  let V (x : X) := ∑ e : GaussPair n, gaussScaledPairPotential η h v l c e x
  let A := gaussDiskResidual M V
  let t (x : X) := ∑ e : GaussPair n, gaussPairWeight l ε c e x
  let S (x : X) := 1 + t x
  let W := gaussMixedWeight l ε c
  have hM₀ (x : X) : 1 ≤ M x := (hProdB x).1
  have ht (x : X) : 0 ≤ t x := Finset.sum_nonneg fun _ _ => gauss_periodicContactWeight_nonneg l hε _
  have hDM (x : X) : ‖gradient M x‖ ≤ a * M x * t x := (hProdB x).2.2.1
  have hM₂ : ContDiff ℝ 2 M := (contDiff_infty.mp hM) 2
  have hM₁ : ContDiff ℝ 1 M := (contDiff_infty.mp hM) 1
  obtain ⟨hVc, hAc, hSc, hWc, hpos, hEq, hAb', H, hH, hMb, hVb, hAb, hSb, hWb, hDb, hTb⟩ :=
    gauss_disk_coefficients hl η hh hh₁ hv.le hε ha hχ.contDiff c hM hM₀ hDM
      (fun x => by
        have H' := (hProdB x).2.2.2
        change |Δ M x + 2 * V x * M x| ≤ ((N * P) * u + (P * u) ^ 2 * W x) * M x at H'
        rwa [mul_assoc N P u] at H')
  have hmass (p : X → ℝ) (hp : GaussBoundedTest p) :
      let g (x : X) := gaussWave X x * p x
      let D := gaussOscillatorEnergy M g
      ((∫ x, M x ^ 2 * g x ^ 2) - (∫ x, g x ^ 2) ≤ (R * u) * D) ∧
        (∫ x, M x ^ 2 * |A x| * g x ^ 2) ≤ (R * u) * D := by
    dsimp only
    let g (x : X) := gaussWave X x * p x
    have hg := hp.form_test
    have hcontact := hContact hl hε c ha hJa hH hM₁
      (fun x => zero_le_one.trans (hM₀ x)) hMb hTb hDM hg.smooth hg.value hg.deriv
    obtain ⟨_, hA', hB'⟩ := gauss_form_mass_bounds hJ hN ha ha₁ hJa hM.continuous hM₀ hMb
      hAc hAb hSc hSb hWc hWb (fun x => (hpos x).2.1) hg
      (fun x => ((hProdB x).2.1).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (mul_nonneg ha (zero_le_one.trans (hM₀ x)))))
      hAb' (gauss_free_mass hp hd) hcontact
    let D := gaussOscillatorEnergy M g
    have hD : 0 ≤ D := integral_nonneg fun _ => by positivity
    have hR₁ : (6 * J) * a ≤ R * u := by
      dsimp only [R, a]
      have HH := mul_nonneg (show 0 ≤ 2 * N + 3 * J by positivity) (mul_nonneg hP hu.le)
      linarith only [HH]
    have hR₂ : (2 * N + 3 * J) * a ≤ R * u := by
      dsimp only [R, a]
      have HH := mul_nonneg (show 0 ≤ 6 * J by positivity) (mul_nonneg hP hu.le)
      linarith only [HH]
    exact ⟨hA'.trans (mul_le_mul_of_nonneg_right hR₁ hD),
      hB'.trans (mul_le_mul_of_nonneg_right hR₂ hD)⟩
  obtain ⟨hG₀, hG₁, hG₂⟩ := hGauss hl₀ hl hh hu hu₁ hε hχ.contDiff hψ hψb c
  have hφb : gaussOscillatorEnergy M (gaussWave X) ≤ B := by
    rw [gauss_weighted_wave_energy]
    have HH := mul_le_mul_of_nonneg_left hG₀.2 (by norm_num : 0 ≤ (1 / 2 : ℝ))
    linarith only [HH, hB]
  have hOne : GaussBoundedTest (fun _ : X => 1) :=
    ⟨contDiff_const, 1, zero_le_one, fun _ => norm_one.le, fun _ => by simp⟩
  have hAφ :
      (∫ x, M x ^ 2 * |A x| * gaussWave X x ^ 2) ≤ R * u * B := by
    have H' := (hmass _ hOne).2
    simp only [mul_one] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left hφb (mul_nonneg hR hu.le))
  let G := ∑ e : GaussPair n, periodize l (heatKernel 2) (c e)
  have hG : 0 ≤ G := Finset.sum_nonneg fun e _ => tsum_nonneg fun _ => by
    unfold heatKernel
    positivity
  have hVM : (∫ x, V x * M x ∂μ) ≤ u * G + (N * A₀) * u ^ 2 + (N * A₀) * u * h ^ 2 := by
    let F (e : GaussPair n) (x : X) := gaussScaledPairPotential η h v l c e x * M x
    have H' (e : GaussPair n) := hSource hl₀ hl η hh hh₁ hv.le hu hu₁ hχ hχ₀ hψ hψb huMass c e
    have hsplit (x : X) : V x * M x = ∑ e, F e x := Finset.sum_mul _ _ _
    simp_rw [hsplit]
    rw [integral_finsetSum _ (fun e _ => (H' e).1)]
    have HS := Finset.sum_le_sum (s := Finset.univ) (fun e (_ : e ∈ Finset.univ) => (H' e).2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.card_univ] at HS
    exact HS.trans_eq (by dsimp only [G, N]; ring)
  let ref := 2 * u * G + C₀ * u ^ 2 + C₀ * u * h ^ 2
  have href : 0 ≤ ref := by dsimp only [ref]; positivity
  have hRef : -gaussOscillatorForm M A (gaussWave X) (gaussWave X) ≤ ref := by
    have H' := gauss_disk_reference hH hB ha ha₁ hN hu.le hM₂ hAc hVc hM₀ hMb hVb hAb hDb
      ht (fun x => (hpos x).2.1) hDM hAb' hEq hG₂
    have H'' := mul_le_mul_of_nonneg_left hVM (by norm_num : 0 ≤ (2 : ℝ))
    have H''' := mul_le_mul_of_nonneg_right hC₁ (mul_nonneg hu.le (sq_nonneg h))
    change 2 * N * A₀ * (u * h ^ 2) ≤ C₀ * (u * h ^ 2) at H'''
    dsimp only [ref, C₀, a] at H' H''' ⊢
    linarith only [H', H'', H''']
  have hF := gauss_form_from_projection hM₂ hM₀ hMb hAc hAb hVc hf hfc hEq hu.le hL hκ href hRef
    (fun p hp hmean => gauss_oscillator_coercive hM.continuous hMb hM₀ hAc hAb hp hmean
      ⟨mul_nonneg hR hu.le, hRu, (hmass p hp).1, (hmass p hp).2⟩)
    (fun p hp _ => gauss_oscillator_mixed hM.continuous hMb hM₀ hAc hAb hp hd hB hR hB hu.le
      hG₁.1 hG₁.2 hAφ (hmass p hp).2)
  change _ ≤ (2 * u * G + C * u ^ 2 + C * u * h ^ 2) * ∫ x, f x ^ 2 ∂μ
  refine hF.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
  have H' : 0 ≤ (L ^ 2 / κ) * u * h ^ 2 := by positivity
  dsimp only [C, ref]
  linarith only [H']

end KPZ
