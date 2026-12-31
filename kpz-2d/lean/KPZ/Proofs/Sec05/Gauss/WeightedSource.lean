module

public import KPZ.Proofs.Sec05.Gauss.Source
public import KPZ.Proofs.Sec05.Gauss.ProductEnvelope
import KPZ.Proofs.Sec05.Gauss.BoundedFactors

/-!
The other pair factors change the mass of one source by at most order
(u^2). The integration variable for each of their logarithmic moments
is an endpoint outside the source pair.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ContDiff

namespace KPZ

/-- Step 4 with the product of all pair factors under the source integral. -/
public theorem gauss_weighted_source_mass (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → 2 ≤ l.toReal →
      ∀ (η : Mollifier) {h v u : ℝ}, 0 < h → h ≤ 1 → 0 ≤ v →
      0 < u → u ≤ 1 → ∀ {χ : Plane → ℝ}, IsDiskProfile η h v χ →
      (∀ z, ‖z‖ ≤ 1 → 0 ≤ χ z) →
      (∀ z, 0 ≤ gaussProfileCorrection χ z) →
      (∀ z : Plane, ‖z‖ ≤ 1 / 2 → gaussProfileCorrection χ z ≤
        K * u * (1 + Real.log (1 / max ‖z‖ h))) →
      (∫ z, pairPotential η h v z * χ z) = u →
      ∀ (c : GaussPair n → Plane) (e : GaussPair n),
        let μ := stdGaussian (GaussianConfigSpace n)
        let f := fun x => gaussScaledPairPotential η h v l c e x * gaussDiskProduct l χ c x
        Integrable f μ ∧ (∫ x, f x ∂μ) ≤ u * periodize l (heatKernel 2) (c e) + C * u ^ 2 + C * u * h ^ 2 := by
  classical
  let N := Fintype.card (GaussPair n)
  obtain ⟨B, hB, hB'⟩ := gauss_product_envelope_moments n hK (N + 1) (by omega)
  obtain ⟨D, hD, hD'⟩ := gauss_pair_source_mass
  obtain ⟨H, hH, hH'⟩ := gauss_periodized_heat_bound (s := 2) (by norm_num)
  let C := (N : ℝ) * B * (H + D) + D
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro l hl₀ hl η h v u hh hh₁ hv hu hu₁ χ hχ hχ₀ hψ hψb huMass c e
  let μ := stdGaussian (GaussianConfigSpace n)
  let S := (Finset.univ : Finset (GaussPair n)).erase e
  let Z := gaussFactorEnvelope l u χ c S
  let V := gaussScaledPairPotential η h v l c
  let F := gaussPairFactor l χ c
  let A (x : GaussianConfigSpace n) := V e x * F e x
  let P (x : GaussianConfigSpace n) := ∏ f ∈ S, F f x
  have hS : S.card ≤ N := Finset.card_le_univ _
  obtain ⟨_, _, hV⟩ := gauss_scaled_pair_properties hl η hh hh₁ hv c
  have hF := gauss_periodicFactor_smooth_pos hl hχ.contDiff hψ e.1.1 e.1.2 (c e)
  have hA : Measurable A := ((hV e).1.mul hF.1.continuous).measurable
  have hA₀ (x : GaussianConfigSpace n) : 0 ≤ A x :=
    mul_nonneg ((hV e).2 x).1 (zero_le_one.trans (hF.2 x))
  obtain ⟨hi, hI⟩ := hD' hl₀ hl η hh hh₁ hv hχ hχ₀ hu.le huMass c e
  have hfree (f : GaussPair n) (hf : f ∈ S) :
      ∃ k : Fin n, (k = f.1.1 ∨ k = f.1.2) ∧ ∀ X y,
        A (toLp 2 (Function.update X k y)) = A (toLp 2 X) := by
    obtain ⟨k, hk, hk₁, hk₂⟩ := gauss_pair_free_endpoint (Finset.mem_erase.mp hf).1.symm
    refine ⟨k, hk, fun X y => ?_⟩
    simp only [A, V, F, gaussScaledPairPotential, gaussPairFactor, gaussPeriodicFactor,
      gaussPairDisplacement_apply, Function.update_of_ne (Ne.symm hk₁),
      Function.update_of_ne (Ne.symm hk₂)]
  obtain ⟨hj, hJ⟩ := hB' hl₀ hl hh hu hχ.contDiff hψ hψb c S hA hA₀ hfree hi
  obtain ⟨_, hp⟩ := gauss_product_envelope l hu hu₁ hχ.contDiff hψ c S
  have hP (x : GaussianConfigSpace n) : P x ≤ 1 + u * (N : ℝ) * Z x ^ (N + 1) := by
    obtain ⟨hZ, _, _, hE⟩ := hp x
    have H₁ : (S.card : ℝ) ≤ N := by exact_mod_cast hS
    have H₂ := pow_le_pow_right₀ hZ (hS.trans (Nat.le_succ N))
    have HB := mul_le_mul (mul_le_mul_of_nonneg_left H₁ hu.le) H₂
      (pow_nonneg (zero_le_one.trans hZ) _) (mul_nonneg hu.le (Nat.cast_nonneg N))
    change P x - 1 ≤ u * (S.card : ℝ) * Z x ^ S.card at hE
    have HB' : u * (S.card : ℝ) * Z x ^ S.card ≤ u * (N : ℝ) * Z x ^ (N + 1) := HB
    exact sub_le_iff_le_add'.mp (hE.trans HB')
  have hMp (x : GaussianConfigSpace n) : gaussDiskProduct l χ c x = F e x * P x := by
    exact (Finset.mul_prod_erase Finset.univ (fun f => F f x) (Finset.mem_univ e)).symm
  have hf (x : GaussianConfigSpace n) :
      V e x * gaussDiskProduct l χ c x = A x * P x := by rw [hMp]; dsimp only [A]; ring
  have hmajor (x : GaussianConfigSpace n) :
      A x * P x ≤ A x + (u * (N : ℝ)) * (A x * Z x ^ (N + 1)) := by
    exact (mul_le_mul_of_nonneg_left (hP x) (hA₀ x)).trans_eq (by ring)
  have hm : Integrable (fun x => A x + (u * (N : ℝ)) * (A x * Z x ^ (N + 1))) μ :=
    hi.add (hj.const_mul _)
  have h₀ (x : GaussianConfigSpace n) : 0 ≤ V e x * gaussDiskProduct l χ c x := by
    rw [hf]
    exact mul_nonneg (hA₀ _) (zero_le_one.trans (hp x).2.1)
  have hM : Continuous (gaussDiskProduct l χ c) :=
    continuous_finsetProd _ fun f _ => (gauss_periodicFactor_smooth_pos hl hχ.contDiff hψ
      f.1.1 f.1.2 (c f)).1.continuous
  have hFint : Integrable (fun x => V e x * gaussDiskProduct l χ c x) μ :=
    hm.mono' ((hV e).1.mul hM).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h₀ x), hf]
      exact hmajor x)
  refine ⟨hFint, ?_⟩
  have hbound' (x : GaussianConfigSpace n) :
      V e x * gaussDiskProduct l χ c x ≤ A x + (u * (N : ℝ)) * (A x * Z x ^ (N + 1)) :=
    (hf x).trans_le (hmajor x)
  have hbound := integral_mono hFint hm hbound'
  change (∫ x, V e x * gaussDiskProduct l χ c x ∂μ) ≤
    ∫ x, A x + (u * (N : ℝ)) * (A x * Z x ^ (N + 1)) ∂μ at hbound
  rw [integral_add hi (hj.const_mul (u * (N : ℝ))), integral_const_mul] at hbound
  have hI' : (∫ x, A x ∂μ) ≤ u * (H + D) := by
    refine hI.trans (mul_le_mul_of_nonneg_left (add_le_add (hH' l hl₀ (c e)).2 ?_) hu.le)
    exact mul_le_of_le_one_right hD (pow_le_one₀ hh.le hh₁)
  have hterm : (u * (N : ℝ)) * (∫ x, A x * Z x ^ (N + 1) ∂μ) ≤
      ((N : ℝ) * B * (H + D)) * u ^ 2 := by
    exact (mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left hI' hB))
      (mul_nonneg hu.le (Nat.cast_nonneg N))).trans_eq (by ring)
  have Hfinal := add_le_add hI hterm
  exact hbound.trans (Hfinal.trans (by
    dsimp only [C]
    have h₁ := mul_nonneg hD (sq_nonneg u)
    have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hB)
      (add_nonneg hH hD)) (mul_nonneg hu.le (sq_nonneg h))
    nlinarith only [h₁, h₂]))

end KPZ
