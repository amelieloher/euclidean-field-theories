module

public import KPZ.Proofs.Sec05.Gauss.BoundedFactors
import KPZ.Proofs.Sec05.Gauss.Calculus

/-!
The form coefficients associated with a regularized disk product.
The finite bounds at fixed parameters permit Gaussian integration by parts
and the extension of the weighted contact inequalities.
-/

open Filter MeasureTheory Laplacian
open scoped ENNReal ContDiff

namespace KPZ

/-- The residual of the disk product normalized by the product itself. -/
@[expose] public noncomputable def gaussDiskResidual {n : ℕ}
    (M V : GaussianConfigSpace n → ℝ) (x : GaussianConfigSpace n) : ℝ :=
  (Δ M x + 2 * V x * M x) / M x

/-- Smoothness and fixed-parameter bounds for the coefficients of the
configuration oscillator form. -/
public theorem gauss_disk_coefficients {n : ℕ} {l : ℝ≥0∞} (hl : 2 ≤ l.toReal)
    (η : Mollifier) {h v ε a : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hv : 0 ≤ v) (hε : 0 < ε)
    (ha : 0 ≤ a) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (c : GaussPair n → Plane) :
    let M := gaussDiskProduct l χ c
    let V (x : GaussianConfigSpace n) := ∑ e : GaussPair n, gaussScaledPairPotential η h v l c e x
    let A := gaussDiskResidual M V
    let t (x : GaussianConfigSpace n) := ∑ e : GaussPair n, gaussPairWeight l ε c e x
    let S (x : GaussianConfigSpace n) := 1 + t x
    let W := gaussMixedWeight l ε c
    let N := (Fintype.card (GaussPair n) : ℝ)
    ContDiff ℝ ∞ M → (∀ x, 1 ≤ M x) → (∀ x, ‖gradient M x‖ ≤ a * M x * t x) →
    (∀ x, |Δ M x + 2 * V x * M x| ≤ (N * a + a ^ 2 * W x) * M x) →
    Continuous V ∧ Continuous A ∧ Continuous S ∧ Continuous W ∧
      (∀ x, 0 ≤ t x ∧ 0 ≤ W x ∧ 0 ≤ V x) ∧
      (∀ x, Δ M x + 2 * V x * M x = A x * M x) ∧
      (∀ x, |A x| ≤ N * a + a ^ 2 * W x) ∧
      ∃ H : ℝ, 0 ≤ H ∧ (∀ x, ‖M x‖ ≤ H) ∧ (∀ x, ‖V x‖ ≤ H) ∧
        (∀ x, ‖A x‖ ≤ H) ∧ (∀ x, ‖S x‖ ≤ H) ∧ (∀ x, ‖W x‖ ≤ H) ∧
        (∀ x, ‖gradient M x‖ ≤ H) ∧ ∀ e x, ‖gaussPairWeight l ε c e x‖ ≤ H := by
  classical
  dsimp only
  intro hM hM₀ hDM hres
  let X := GaussianConfigSpace n
  let M := gaussDiskProduct l χ c
  let V (x : X) := ∑ e : GaussPair n, gaussScaledPairPotential η h v l c e x
  let A := gaussDiskResidual M V
  let t (x : X) := ∑ e : GaussPair n, gaussPairWeight l ε c e x
  let S (x : X) := 1 + t x
  let W := gaussMixedWeight l ε c
  let N := (Fintype.card (GaussPair n) : ℝ)
  let J := ((Finset.univ : Finset (GaussPair n)).offDiag.card : ℝ)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  obtain ⟨B, hB, hMb, hTb⟩ := gauss_disk_product_bounded hl hε hχ c
  obtain ⟨D, hD, hVD⟩ := gauss_scaled_pair_properties hl η hh hh₁ hv c
  have hVc : Continuous V := continuous_finsetSum _ fun e _ => (hVD e).1
  have hTc (e : GaussPair n) : Continuous (gaussPairWeight l ε c e) :=
    (gauss_periodicContactWeight_smooth hl hε).continuous.comp
      ((gaussPairDisplacement e.1.1 e.1.2).continuous.sub continuous_const)
  have hSc : Continuous S := continuous_const.add (continuous_finsetSum _ fun e _ => hTc e)
  have hWc : Continuous W := continuous_finsetSum _ fun p _ => (hTc p.1).mul (hTc p.2)
  have ht₀ (x : X) : 0 ≤ t x := Finset.sum_nonneg fun _ _ => gauss_periodicContactWeight_nonneg l hε _
  have hW₀ (x : X) : 0 ≤ W x := Finset.sum_nonneg fun p _ => mul_nonneg
    (gauss_periodicContactWeight_nonneg l hε _) (gauss_periodicContactWeight_nonneg l hε _)
  have hV₀ (x : X) : 0 ≤ V x := Finset.sum_nonneg fun e _ => ((hVD e).2 x).1
  have hLap : Continuous (Δ M) := by
    let b := stdOrthonormalBasis ℝ X
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis M b]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_eval_const ![b i, b i]).comp (hM.continuous_iteratedFDeriv (by simp))
  have hMpos (x : X) : 0 < M x := zero_lt_one.trans_le (hM₀ x)
  have hAc : Continuous A := (hLap.add ((continuous_const.mul hVc).mul hM.continuous)).div
    hM.continuous (fun x => (hMpos x).ne')
  have hEq (x : X) : Δ M x + 2 * V x * M x = A x * M x :=
    (div_mul_cancel₀ _ (hMpos x).ne').symm
  have hAb (x : X) : |A x| ≤ N * a + a ^ 2 * W x := by
    change |(Δ M x + 2 * V x * M x) / M x| ≤ _
    rw [abs_div, abs_of_nonneg (hMpos x).le, div_le_iff₀ (hMpos x)]
    exact hres x
  have hSum (F : GaussPair n → ℝ) {K : ℝ} (hf : ∀ i, ‖F i‖ ≤ K) :
      ‖∑ i, F i‖ ≤ N * K := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (g := fun _ => K) (fun i (_ : i ∈ Finset.univ) => hf i)
  have hT (x : X) : t x ≤ N * B := (Real.norm_of_nonneg (ht₀ x)).symm.trans_le
    (hSum (fun e => gaussPairWeight l ε c e x) (fun e => hTb e x))
  have hVb (x : X) : ‖V x‖ ≤ N * D := hSum _ (fun e => ((hVD e).2 x).2)
  have hWb (x : X) : ‖W x‖ ≤ J * B ^ 2 := by
    let I := (Finset.univ : Finset (GaussPair n)).offDiag
    let F (p : GaussPair n × GaussPair n) := gaussPairWeight l ε c p.1 x * gaussPairWeight l ε c p.2 x
    change ‖∑ p ∈ I, F p‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    have H (p : GaussPair n × GaussPair n) : ‖F p‖ ≤ B ^ 2 := by
      dsimp only [F]
      rw [norm_mul, sq]
      exact mul_le_mul (hTb p.1 x) (hTb p.2 x) (norm_nonneg _) hB
    simpa only [Finset.sum_const, nsmul_eq_mul, J, I] using
      Finset.sum_le_sum (s := I) (g := fun _ => B ^ 2) (fun p _ => H p)
  have hAb' (x : X) : ‖A x‖ ≤ N * a + a ^ 2 * (J * B ^ 2) := by
    rw [Real.norm_eq_abs]
    refine (hAb x).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _)
    exact (Real.norm_of_nonneg (hW₀ x)).symm.trans_le (hWb x)
  have hSb (x : X) : ‖S x‖ ≤ 1 + N * B := by
    change ‖1 + t x‖ ≤ _
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (ht₀ x))]
    exact add_le_add_right (hT x) _
  have hDb (x : X) : ‖gradient M x‖ ≤ a * B * (N * B) := by
    have H := (Real.norm_of_nonneg (hMpos x).le).symm.trans_le (hMb x)
    exact (hDM x).trans (mul_le_mul (mul_le_mul_of_nonneg_left H ha) (hT x) (ht₀ x)
      (mul_nonneg ha hB))
  let H := B + N * D + (N * a + a ^ 2 * (J * B ^ 2)) + (1 + N * B) + J * B ^ 2 + a * B * (N * B)
  have hH₁ : 0 ≤ N * D := by positivity
  have hH₂ : 0 ≤ N * a + a ^ 2 * (J * B ^ 2) := by positivity
  have hH₃ : 0 ≤ 1 + N * B := by positivity
  have hH₄ : 0 ≤ J * B ^ 2 := by positivity
  have hH₅ : 0 ≤ a * B * (N * B) := by positivity
  refine ⟨hVc, hAc, hSc, hWc, fun x => ⟨ht₀ x, hW₀ x, hV₀ x⟩, hEq, hAb, H, ?_, ?_⟩
  · dsimp only [H]
    linarith
  · refine ⟨fun x => (hMb x).trans ?_, fun x => (hVb x).trans ?_,
      fun x => (hAb' x).trans ?_, fun x => (hSb x).trans ?_, fun x => (hWb x).trans ?_,
      fun x => (hDb x).trans ?_, fun e x => (hTb e x).trans ?_⟩ <;> dsimp only [H] <;> linarith

end KPZ
