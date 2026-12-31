module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Moments.Kernel
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S1112.Moments.Weighted
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# Removing the cutoff from the second moments

For functions `f, q ≥ 0` the second moment `E[Φ_R(f)Φ_R(q)]` of the critical field is at least that with the cutoff `r = ℓR`, and the difference is at most `C_a ℓ^{-(3-α)/2}`. This is Lemma 11.1
(paper `paper/phi44eps.tex`, line 3772) for the covariance. It follows from Lemma 5.2 (line 809): `G - G_r ≤ G_r D_r G`. Here `(D_r G q^R)(u) ≤ C_a r^{-(3+α)/2}` for every `u`, by the infrared bound for the two functions
`D_r(u,·)` and `q^R`; the sum of `G_r` over a row is `χ_r ≤ C r^α`, and `∑ f^R ≤ C_a R^{(3-α)/2}`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ScalingFour

open ScalingMoments

variable {ε a R : ℝ} {μ : Measure Field}

private theorem integral_linear_mul (hμ : HasExpMoments μ) (T S : Finset Site) (t s : Site → ℝ) :
    Integrable (fun φ => linearSum T t φ * linearSum S s φ) μ ∧ ∫ φ, linearSum T t φ * linearSum S s φ ∂μ = ∑ x ∈ T, ∑ y ∈ S, t x * pairMoment μ x y * s y := by
  have hi (x y : Site) : Integrable (fun φ : Field => t x * (φ x * φ y) * s y) μ :=
    ((((GrowingSource.isLocal_apply x).mul (GrowingSource.isLocal_apply y)).integrable hμ).const_mul _).mul_const _
  have e (φ : Field) : linearSum T t φ * linearSum S s φ = ∑ x ∈ T, ∑ y ∈ S, t x * (φ x * φ y) * s y := by
    rw [linearSum, linearSum, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, ?_⟩
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, integral_const_mul, pairMoment]

/-- `(D_r G q^R)(u) ≤ C_a r^{-(3+α)/2}`, for the finite parts of the sum. -/
private theorem exists_row_le : ∃ C : ℝ → ℝ, (∀ a, 0 ≤ C a) ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → ∀ (a : ℝ) (q : Space → ℝ), SupportedInCube a q → (∀ x, |q x| ≤ a) →
    ∀ R r : ℝ, 1 ≤ R → 1 ≤ r → ∀ (u : Site) (T : Finset Site),
      ∑ v ∈ T, ∑ y ∈ testBox a R, cutKernel ε r (u - v) * pairMoment (criticalLaw ε g) v y * unitSource ε R q y ≤ C a * r ^ (-((3 + alphaExp ε) / 2)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_cut_green_cut_le
  obtain ⟨C₂, H₂⟩ := exists_secondMoment_le
  obtain ⟨C₃, H₃⟩ := infraredBoundLattice
  refine ⟨fun a => C₁ + |C₂ a| * a ^ 2, fun a => by positivity, fun ε hε g hg a q hq hM R r hR hr u T => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hgb := (susceptibilityThresholdDivergence ε hε g hg).1
  have hE : HasExpMoments (criticalLaw ε g) := (absQuadratic_le hε hgb le_rfl ∅ 0).1
  rw [← (integral_linear_mul hE T (testBox a R) (fun v => cutKernel ε r (u - v)) (unitSource ε R q)).2]
  set X := linearSum T fun v => cutKernel ε r (u - v)
  set Y := linearSum (testBox a R) (unitSource ε R q)
  have hX : ∫ φ, X φ * X φ ∂criticalLaw ε g ≤ C₁ * r ^ (-3 - alphaExp ε) := by
    refine le_trans (le_of_eq ?_) (((H₃ ε hε g _ hgb (Or.inl le_rfl)).2.1 T fun v => cutKernel ε r (u - v)).trans (H₁ ε hε r hr u T))
    exact integral_congr_ae (ae_of_all _ fun φ => (sq (X φ)).symm)
  have hY : ∫ φ, Y φ * Y φ ∂criticalLaw ε g ≤ |C₂ a| * a ^ 2 := by
    refine le_trans (le_of_eq ?_) ((H₂ ε hε a a q hq hM g hg R hR).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg a)))
    exact integral_congr_ae (ae_of_all _ fun φ => by simp only [rescaledField_eq hq hR, sq, Y])
  have iX : Integrable (fun φ => X φ * X φ) (criticalLaw ε g) := (integral_linear_mul hE T T _ _).1
  have iY : Integrable (fun φ => Y φ * Y φ) (criticalLaw ε g) := (integral_linear_mul hE _ _ _ _).1
  have iXY : Integrable (fun φ => X φ * Y φ) (criticalLaw ε g) := (integral_linear_mul hE _ _ _ _).1
  set κ := r ^ ((3 + alphaExp ε) / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have e1 : κ * r ^ (-3 - alphaExp ε) = κ⁻¹ := by
    rw [hκ, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0]
    congr 1
    ring
  have h1 : ∫ φ, X φ * Y φ ∂criticalLaw ε g ≤ ∫ φ, (κ * (X φ * X φ) + κ⁻¹ * (Y φ * Y φ)) ∂criticalLaw ε g := by
    refine integral_mono iXY ((iX.const_mul κ).add (iY.const_mul κ⁻¹)) fun φ => ?_
    have h2 : κ * (X φ * X φ) + κ⁻¹ * (Y φ * Y φ) - X φ * Y φ = κ⁻¹ * ((κ * X φ - Y φ / 2) ^ 2 + 3 / 4 * Y φ ^ 2) := by
      field_simp
      ring
    have h3 : 0 ≤ κ⁻¹ * ((κ * X φ - Y φ / 2) ^ 2 + 3 / 4 * Y φ ^ 2) := by positivity
    dsimp only
    linarith
  rw [integral_add (iX.const_mul κ) (iY.const_mul κ⁻¹), integral_const_mul, integral_const_mul] at h1
  rw [Real.rpow_neg hr0.le, ← hκ]
  calc _ ≤ _ := h1
    _ ≤ κ * (C₁ * r ^ (-3 - alphaExp ε)) + κ⁻¹ * (|C₂ a| * a ^ 2) := by gcongr
    _ = C₁ * (κ * r ^ (-3 - alphaExp ε)) + κ⁻¹ * (|C₂ a| * a ^ 2) := by ring
    _ = _ := by rw [e1]; ring

/-- The second moments of averages of nonnegative functions, with and without the cutoff `ℓR`. -/
theorem exists_secondMoment_sub_le : ∃ (C : ℝ → ℝ) (R₀ ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ (a : ℝ) (f q : Space → ℝ),
    SupportedInCube a f → SupportedInCube a q → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ q x) → (∀ x, |f x| ≤ a) → (∀ x, |q x| ≤ a) → ∀ R ℓ : ℝ, 1 ≤ R → 1 ≤ ℓ → R₀ ≤ ℓ * R →
      ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalCutLaw ε g (ℓ * R) 0 ≤ ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε g ∧
      ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε g - ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalCutLaw ε g (ℓ * R) 0 ≤
        C a * ℓ ^ (-((3 - alphaExp ε) / 2)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_row_le
  obtain ⟨C₂, R₀, ε₀, hC₂, hR₀, hε₀, H₂⟩ := exists_cutSusceptibility_le
  obtain ⟨C₃, hC₃, H₃⟩ := exists_cutKernel_le
  refine ⟨fun a => 27 * max a 1 ^ 3 * a * C₂ * C₁ a, R₀, min ε₀ (1 / 5), by positivity, fun ε h0 h1 g hg a f q hf hq hf0 hq0 hMf hMq R ℓ hR hℓ hr => ?_⟩
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (h1.trans_le (min_le_right _ _)).le⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  have hr1 : 1 ≤ ℓ * R := one_le_mul_of_one_le_of_one_le hℓ hR
  set r := ℓ * R with hrdef
  have hr0 : 0 < r := one_pos.trans_le hr1
  set lam := criticalMass ε g with hlam
  have hgb : IsFerroParam g (-lam) := (susceptibilityThresholdDivergence ε hε g hg).1
  have hJ : IsInteractionKernel (interactionKernel ε lam 0) := by simpa [cutKernelTop] using LatticeChain.isInteractionKernel_free hε lam
  have hJ' : IsInteractionKernel (interactionKernel ε lam (cutKernel ε r)) := LatticeChain.isInteractionKernel_cut hε lam hr0
  have hD (w : Site) : interactionKernel ε lam 0 w - interactionKernel ε lam (cutKernel ε r) w = cutKernel ε r w := by
    simp only [interactionKernel, Pi.zero_apply]
    ring
  have hD0 : ∀ w, 0 ≤ cutKernel ε r w := (H₃ ε hε r hr1).1
  have hE : HasExpMoments (criticalLaw ε g) := (absQuadratic_le hε hgb le_rfl ∅ 0).1
  have hE' : HasExpMoments (criticalCutLaw ε g r 0) := Sources.hasExpMoments_freeState (freeStateInequalities g (-lam) _ hgb hJ').1
  set S := testBox a R
  set t := unitSource ε R f
  set s := unitSource ε R q
  have ht (x : Site) : 0 ≤ t x := mul_nonneg (Real.rpow_nonneg hR0.le _) (hf0 _)
  have hs (x : Site) : 0 ≤ s x := mul_nonneg (Real.rpow_nonneg hR0.le _) (hq0 _)
  simp only [rescaledField_eq hf hR, rescaledField_eq hq hR]
  rw [(integral_linear_mul hE S S t s).2, (integral_linear_mul hE' S S t s).2]
  let G : Site → Site → ℝ := pairMoment (criticalLaw ε g)
  let G' : Site → Site → ℝ := pairMoment (criticalCutLaw ε g r 0)
  have hcmp (x y : Site) : 0 ≤ G x y - G' x y ∧ ENNReal.ofReal (G x y - G' x y) ≤
      ∑' u : Site, ∑' v : Site, ENNReal.ofReal (G' x u) * ENNReal.ofReal (cutKernel ε r (u - v)) * ENNReal.ofReal (G v y) := by
    have h := (freeStateComparison g (-lam) _ _ hgb hJ hJ' fun w => sub_nonneg.1 ((hD0 w).trans_eq (hD w).symm)).2.2 x y
    simp only [hD] at h
    exact h
  have hG0 (x y : Site) : 0 ≤ G x y := Sources.pairMoment_freeState_nonneg hgb hJ x y
  refine ⟨sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_nonneg.1 (hcmp x y).1) (ht x)) (hs y), ?_⟩
  have e0 : ∑ x ∈ S, ∑ y ∈ S, t x * G x y * s y - ∑ x ∈ S, ∑ y ∈ S, t x * G' x y * s y = ∑ x ∈ S, ∑ y ∈ S, t x * (G x y - G' x y) * s y := by
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  set B := C₁ a * r ^ (-((3 + alphaExp ε) / 2)) with hB
  have hB0 : 0 ≤ B := mul_nonneg (hC₁ a) (by positivity)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hMf 0)
  have hrow (u : Site) : ∑' v : Site, ∑ y ∈ S, ENNReal.ofReal (cutKernel ε r (u - v)) * ENNReal.ofReal (G v y) * ENNReal.ofReal (s y) ≤ ENNReal.ofReal B := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    have h := H₁ ε hε g hg a q hq hMq R r hR hr1 u T
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hD0 _) (hG0 v y)) (hs y)]
    refine sum_congr rfl fun v _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (mul_nonneg (hD0 _) (hG0 v y)) (hs y)]
    exact sum_congr rfl fun y _ => by rw [ENNReal.ofReal_mul (mul_nonneg (hD0 _) (hG0 v y)), ENNReal.ofReal_mul (hD0 _)]
  have hχ (x : Site) : ∑' u : Site, ENNReal.ofReal (G' x u) ≤ ENNReal.ofReal (C₂ * r ^ alphaExp ε) := by
    refine le_trans (le_of_eq ?_) (H₂ ε h0 (h1.trans_le (min_le_left _ _)) g hg r hr)
    have e (u : Site) : G' x u = twoPoint (criticalCutLaw ε g r 0) (u - x) := Sources.pairMoment_freeState_eq hgb hJ' x u
    simp only [e]
    exact (Equiv.subRight x).tsum_eq fun u => ENNReal.ofReal (twoPoint (criticalCutLaw ε g r 0) u)
  have hx (x : Site) : ∑ y ∈ S, ENNReal.ofReal (G x y - G' x y) * ENNReal.ofReal (s y) ≤ ENNReal.ofReal (C₂ * r ^ alphaExp ε) * ENNReal.ofReal B := by
    calc ∑ y ∈ S, ENNReal.ofReal (G x y - G' x y) * ENNReal.ofReal (s y)
        ≤ ∑ y ∈ S, (∑' u : Site, ∑' v : Site, ENNReal.ofReal (G' x u) * ENNReal.ofReal (cutKernel ε r (u - v)) * ENNReal.ofReal (G v y)) * ENNReal.ofReal (s y) :=
          sum_le_sum fun y _ => mul_le_mul_left (hcmp x y).2 _
      _ = ∑' u : Site, ENNReal.ofReal (G' x u) * ∑' v : Site, ∑ y ∈ S, ENNReal.ofReal (cutKernel ε r (u - v)) * ENNReal.ofReal (G v y) * ENNReal.ofReal (s y) := by
          simp only [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_sum]
          rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          refine tsum_congr fun u => ?_
          rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact tsum_congr fun v => sum_congr rfl fun y _ => by ring
      _ ≤ ∑' u : Site, ENNReal.ofReal (G' x u) * ENNReal.ofReal B := ENNReal.tsum_le_tsum fun u => mul_le_mul_right (hrow u) _
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul_left (hχ x) _
  have hsum : ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ S, t x * (G x y - G' x y) * s y) ≤ ENNReal.ofReal ((∑ x ∈ S, t x) * (C₂ * r ^ alphaExp ε * B)) := by
    have hn (x y : Site) : 0 ≤ t x * (G x y - G' x y) * s y := mul_nonneg (mul_nonneg (ht x) (hcmp x y).1) (hs y)
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sum_nonneg fun y _ => hn x y, sum_mul, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (ht x) (by positivity)]
    refine sum_le_sum fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => hn x y, ENNReal.ofReal_mul (ht x), ENNReal.ofReal_mul (by positivity : 0 ≤ C₂ * r ^ alphaExp ε)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (hx x) _)
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [ENNReal.ofReal_mul (mul_nonneg (ht x) (hcmp x y).1), ENNReal.ofReal_mul (ht x), mul_assoc]
  have hts : ∑ x ∈ S, t x ≤ 27 * max a 1 ^ 3 * a * R ^ ((3 - alphaExp ε) / 2) :=
    (sum_le_sum fun x _ => le_abs_self (t x)).trans (sum_abs_unitSource_le hMf hR)
  have hK : 0 ≤ C₂ * r ^ alphaExp ε * B := by positivity
  rw [e0]
  refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sum_nonneg fun x _ => ht x) hK)).1 hsum).trans ((mul_le_mul_of_nonneg_right hts hK).trans (le_of_eq ?_))
  have e1 : r ^ alphaExp ε * r ^ (-((3 + alphaExp ε) / 2)) = ℓ ^ (-((3 - alphaExp ε) / 2)) * R ^ (-((3 - alphaExp ε) / 2)) := by
    rw [← Real.rpow_add hr0, ← Real.mul_rpow hℓ0.le hR0.le, ← hrdef]
    congr 1
    ring
  have e2 : R ^ ((3 - alphaExp ε) / 2) * R ^ (-((3 - alphaExp ε) / 2)) = 1 := by rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
  calc _ = 27 * max a 1 ^ 3 * a * C₂ * C₁ a * (R ^ ((3 - alphaExp ε) / 2) * (r ^ alphaExp ε * r ^ (-((3 + alphaExp ε) / 2)))) := by rw [hB]; ring
    _ = 27 * max a 1 ^ 3 * a * C₂ * C₁ a * ((R ^ ((3 - alphaExp ε) / 2) * R ^ (-((3 - alphaExp ε) / 2))) * ℓ ^ (-((3 - alphaExp ε) / 2))) := by rw [e1]; ring
    _ = _ := by rw [e2, one_mul]

end Phi44Eps.Proofs.ScalingFour
