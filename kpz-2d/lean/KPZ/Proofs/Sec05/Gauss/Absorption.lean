module

public import KPZ.Proofs.Sec05.Gauss.OscillatorForm
public import KPZ.Proofs.Sec05.Gauss.SingleContact
import KPZ.Proofs.Sec05.Gauss.EnergyClosure
import KPZ.Proofs.Sec05.Gauss.DivergenceIntegral

/-!
The one-contact and mixed-contact bounds for weighted oscillator tests.
The first bound also controls the change of mass caused by multiplying by the
disk product.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_deriv_norm {f : E → ℝ} (x : E) :
    ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  rw [← toDual_gradient, (InnerProductSpace.toDual ℝ E).norm_map]

private theorem gauss_extended_contact {B : E → E} {W M g : E → ℝ} {K A H : ℝ}
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hH : 0 ≤ H) (hB : ContDiff ℝ 1 B)
    (hW : Continuous W) (hWb : ∀ x, ‖W x‖ ≤ H)
    (hM : ContDiff ℝ 1 M) (hM₀ : ∀ x, 0 ≤ M x) (hMb : ∀ x, ‖M x‖ ≤ H)
    (hg : ContDiff ℝ 1 g) (hg₀ : Integrable (fun x => g x ^ 2))
    (hg₁ : Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2))
    (hdiv : ∀ x, W x / 2 - A ≤ gaussDivergence B x)
    (hBsq : ∀ x, ‖B x‖ ^ 2 ≤ K * W x)
    (hBM : ∀ x, ‖B x‖ * ‖fderiv ℝ M x‖ ≤ (1 / 16 : ℝ) * W x * M x) :
    (∫ x, W x * (M x ^ 2 * g x ^ 2)) ≤
      (4 * A) * (∫ x, M x ^ 2 * g x ^ 2) + (32 * K) * (∫ x, M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2) := by
  let W₁ (x : E) := W x * M x ^ 2
  let A₁ (x : E) := (4 * A) * M x ^ 2
  let K₁ (x : E) := (32 * K) * M x ^ 2
  let L := (H + 4 * A + 32 * K) * H ^ 2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hW₁ (x : E) : ‖W₁ x‖ ≤ L := by
    change ‖W x * M x ^ 2‖ ≤ L
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hMb _) 2) (by positivity) (by positivity)
    exact (hWb x).trans (by linarith)
  have hA₁ (x : E) : ‖A₁ x‖ ≤ L := by
    change ‖(4 * A) * M x ^ 2‖ ≤ L
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * A)]
    apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (hMb _) 2) (by positivity) (by positivity)
    linarith
  have hK₁ (x : E) : ‖K₁ x‖ ≤ L := by
    change ‖(32 * K) * M x ^ 2‖ ≤ L
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ 32 * K)]
    apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (hMb _) 2) (by positivity) (by positivity)
    linarith
  have H' := gauss_energy_estimate_extend (hW.mul (hM.continuous.pow 2))
    (continuous_const.mul (hM.continuous.pow 2)) (continuous_const.mul (hM.continuous.pow 2))
    hL hW₁ hA₁ hK₁ hg hg₀ hg₁
  have he (f : E → ℝ) : (∫ x, W₁ x * f x ^ 2) = ∫ x, W x * (M x ^ 2 * f x ^ 2) := by
    simp only [W₁, mul_assoc]
  have hae (f : E → ℝ) : (∫ x, A₁ x * f x ^ 2) = (4 * A) * ∫ x, M x ^ 2 * f x ^ 2 := by
    simp only [A₁, mul_assoc, integral_const_mul]
  have hke (f : E → ℝ) : (∫ x, K₁ x * ‖fderiv ℝ f x‖ ^ 2) =
      (32 * K) * ∫ x, M x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
    simp only [K₁, mul_assoc, integral_const_mul]
  rw [← he, ← hae, ← hke]
  refine H' fun f hf hc => ?_
  change (∫ x, W₁ x * f x ^ 2) ≤ (∫ x, A₁ x * f x ^ 2) + ∫ x, K₁ x * ‖fderiv ℝ f x‖ ^ 2
  rw [he, hae, hke]
  exact gauss_contact_absorption hK hB hW hM hM₀ hf hc hdiv hBsq hBM

private theorem gauss_sum_single_fields (n : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l.toReal → ∀ {ε : ℝ}, 0 < ε →
      ∀ c : GaussPair n → Plane, ∃ B : GaussianConfigSpace n → GaussianConfigSpace n,
        ContDiff ℝ ∞ B ∧ ∀ x,
          let t := ∑ e : GaussPair n, gaussPairWeight l ε c e x
          (1 + t) / 2 - C ≤ gaussDivergence B x ∧
          ‖B x‖ ^ 2 ≤ K * (1 + t) ∧ ‖B x‖ * t ≤ K * (1 + t) := by
  classical
  obtain ⟨C, hC, hfield⟩ := gauss_single_contact_field n
  let N := (Fintype.card (GaussPair n) : ℝ)
  let K := 1 + N ^ 2 + N
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hK : 1 ≤ K := by dsimp only [K]; nlinarith
  refine ⟨(1 + N * C) / 2, K, by positivity, hK, ?_⟩
  intro l hl ε hε c
  choose B hB hbd using hfield hl hε c
  let G (x : GaussianConfigSpace n) := ∑ e : GaussPair n, B e x
  let V (x : GaussianConfigSpace n) := (1 / 2 : ℝ) • G x
  have hg : ContDiff ℝ ∞ G := ContDiff.sum fun e _ => hB e
  refine ⟨V, (contDiff_const (c := (1 / 2 : ℝ))).smul hg, fun x => ?_⟩
  dsimp only
  let t := ∑ e : GaussPair n, gaussPairWeight l ε c e x
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => gauss_periodicContactWeight_nonneg l hε _
  have hx : gaussDivergence G x = ∑ e : GaussPair n, gaussDivergence (B e) x := by
    unfold G gaussDivergence
    have H (e : GaussPair n) (_ : e ∈ Finset.univ) : DifferentiableAt ℝ (B e) x :=
      (hB e).differentiable (by simp) x
    rw [fderiv_fun_sum H, ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hV : gaussDivergence V x = (1 / 2) * gaussDivergence G x := by
    unfold V
    rw [gauss_divergence_smul (hg.differentiable (by simp) x) (differentiableAt_const (1 / 2 : ℝ)),
      fderiv_const_apply, zero_apply, add_zero]
  have hG := (norm_sum_le Finset.univ (fun e => B e x)).trans
    (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun e _ => (hbd e x).1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hG
  have hn : ‖V x‖ ≤ N := by
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hG
  change (1 + t) / 2 - (1 + N * C) / 2 ≤ gaussDivergence V x ∧
    ‖V x‖ ^ 2 ≤ K * (1 + t) ∧ ‖V x‖ * t ≤ K * (1 + t)
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, hx]
    have H := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => (hbd e x).2)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at H
    change t - N * C ≤ _ at H
    linarith only [H]
  · have H := pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact H.trans ((show N ^ 2 ≤ K by dsimp only [K]; nlinarith).trans
      (le_mul_of_one_le_right (zero_le_one.trans hK) (by linarith)))
  · exact (mul_le_mul_of_nonneg_right hn ht).trans (mul_le_mul
      (show N ≤ K by dsimp only [K]; nlinarith) (by linarith) ht (zero_le_one.trans hK))

/-- Uniform contact estimates for the weighted mass and kinetic energy. -/
public theorem gauss_weighted_contacts (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l.toReal → ∀ {ε : ℝ}, 0 < ε →
      ∀ c : GaussPair n → Plane, ∀ {M g : GaussianConfigSpace n → ℝ} {a H : ℝ},
      0 ≤ a → K * a ≤ 1 / 16 → 0 ≤ H →
      ContDiff ℝ 1 M → (∀ x, 0 ≤ M x) → (∀ x, ‖M x‖ ≤ H) →
      (∀ e x, ‖gaussPairWeight l ε c e x‖ ≤ H) →
      (∀ x, ‖gradient M x‖ ≤ a * M x * ∑ e : GaussPair n, gaussPairWeight l ε c e x) →
      ContDiff ℝ 1 g → Integrable (fun x => g x ^ 2) →
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) →
      let S (x : GaussianConfigSpace n) := 1 + ∑ e : GaussPair n, gaussPairWeight l ε c e x
      ∀ W ∈ ({S, gaussMixedWeight l ε c} : Set (GaussianConfigSpace n → ℝ)),
        (∫ x, W x * (M x ^ 2 * g x ^ 2)) ≤
          K * ((∫ x, M x ^ 2 * g x ^ 2) + (∫ x, M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2)) := by
  classical
  obtain ⟨A₁, K₁, hA₁, hK₁, hF₁⟩ := gauss_sum_single_fields n
  obtain ⟨A₂, K₂, hA₂, hK₂, hF₂⟩ := gauss_mixed_contact_field n
  let K := 4 * (A₁ + A₂) + 32 * (K₁ + K₂)
  have hK₁₀ := zero_le_one.trans hK₁
  have hK₂₀ := zero_le_one.trans hK₂
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro l hl ε hε c M g a H ha hKa hH hM hM₀ hMb hTb hDM hg hg₀ hg₁
  let T (e : GaussPair n) := gaussPairWeight l ε c e
  let t (x : GaussianConfigSpace n) := ∑ e : GaussPair n, T e x
  let S (x : GaussianConfigSpace n) := 1 + t x
  have hT (e : GaussPair n) : Continuous (T e) :=
    (gauss_periodicContactWeight_smooth hl hε).continuous.comp
      ((gaussPairDisplacement e.1.1 e.1.2).continuous.sub (continuous_const (y := c e)))
  have hS : Continuous S := continuous_const.add (continuous_finsetSum _ fun e _ => hT e)
  have hW : Continuous (gaussMixedWeight l ε c) := by
    rw [show gaussMixedWeight l ε c = fun x => ∑ p ∈ (Finset.univ : Finset (GaussPair n)).offDiag,
      T p.1 x * T p.2 x from rfl]
    exact continuous_finsetSum _ fun p _ => (hT p.1).mul (hT p.2)
  have hSb (x : GaussianConfigSpace n) : ‖S x‖ ≤ 1 + (Fintype.card (GaussPair n) : ℝ) * H := by
    refine (norm_add_le _ _).trans (add_le_add (by norm_num : ‖(1 : ℝ)‖ ≤ 1) ?_)
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (g := fun _ => H) (fun e (_ : e ∈ Finset.univ) => hTb e x)
  let I := (Finset.univ : Finset (GaussPair n)).offDiag
  have hWb (x : GaussianConfigSpace n) : ‖gaussMixedWeight l ε c x‖ ≤ (I.card : ℝ) * H ^ 2 := by
    change ‖∑ p ∈ I, T p.1 x * T p.2 x‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    have hh := Finset.sum_le_sum (s := I) (f := fun p => ‖T p.1 x * T p.2 x‖) (g := fun _ => H ^ 2) fun p _ => by
      rw [norm_mul, sq]
      exact mul_le_mul (hTb p.1 x) (hTb p.2 x) (norm_nonneg _) hH
    simpa only [Finset.sum_const, nsmul_eq_mul] using hh
  let L := H + (1 + (Fintype.card (GaussPair n) : ℝ) * H) + (I.card : ℝ) * H ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hMb' (x : GaussianConfigSpace n) : ‖M x‖ ≤ L :=
    (hMb x).trans (by dsimp only [L]; linarith only [
      show 0 ≤ (1 + (Fintype.card (GaussPair n) : ℝ) * H) by positivity,
      show 0 ≤ (I.card : ℝ) * H ^ 2 by positivity])
  have general {W : GaussianConfigSpace n → ℝ} {A J : ℝ}
      (hA : 0 ≤ A) (hJ : 1 ≤ J) (hA' : 4 * A ≤ K) (hJ' : 32 * J ≤ K)
      (hJ'' : J ≤ K) (hW₀ : ∀ x, 0 ≤ W x) (hWc : Continuous W)
      (hWb : ∀ x, ‖W x‖ ≤ L)
      (hex : ∃ B : GaussianConfigSpace n → GaussianConfigSpace n, ContDiff ℝ ∞ B ∧
        ∀ x, W x / 2 - A ≤ gaussDivergence B x ∧
          ‖B x‖ ^ 2 ≤ J * W x ∧ ‖B x‖ * t x ≤ J * W x) :
      (∫ x, W x * (M x ^ 2 * g x ^ 2)) ≤
        K * ((∫ x, M x ^ 2 * g x ^ 2) + (∫ x, M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2)) := by
    obtain ⟨B, hB, hBd⟩ := hex
    have hBM (x : GaussianConfigSpace n) :
        ‖B x‖ * ‖fderiv ℝ M x‖ ≤ (1 / 16 : ℝ) * W x * M x := by
      rw [gauss_deriv_norm]
      refine (mul_le_mul_of_nonneg_left (hDM x) (norm_nonneg _)).trans ?_
      calc
        ‖B x‖ * (a * M x * t x) = a * (‖B x‖ * t x) * M x := by ring
        _ ≤ a * (J * W x) * M x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hBd x).2.2 ha) (hM₀ x)
        _ ≤ (1 / 16 : ℝ) * W x * M x := by
          rw [← mul_assoc, mul_comm a J]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hJ'' ha).trans hKa) (hW₀ x)) (hM₀ x)
    have h := gauss_extended_contact hJ hA hL ((contDiff_infty.mp hB) 1) hWc hWb
      hM hM₀ hMb' hg hg₀ hg₁ (fun x => (hBd x).1) (fun x => (hBd x).2.1) hBM
    refine h.trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hA' (integral_nonneg fun _ => by positivity))
      (mul_le_mul_of_nonneg_right hJ' (integral_nonneg fun _ => by positivity))
  dsimp only
  intro W hmem
  change W = S ∨ W = gaussMixedWeight l ε c at hmem
  rcases hmem with rfl | rfl
  · exact general hA₁ hK₁ (by dsimp only [K]; linarith) (by dsimp only [K]; linarith)
      (by dsimp only [K]; linarith) (fun x => add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ => gauss_periodicContactWeight_nonneg l hε _))
      hS (fun x => (hSb x).trans (by dsimp only [L]; linarith only [hH, show 0 ≤ (I.card : ℝ) * H ^ 2 by positivity])) (hF₁ hl hε c)
  · exact general hA₂ hK₂ (by dsimp only [K]; linarith) (by dsimp only [K]; linarith)
      (by dsimp only [K]; linarith) (fun x => by
        change 0 ≤ ∑ p ∈ I, T p.1 x * T p.2 x
        exact Finset.sum_nonneg fun _ _ => mul_nonneg
          (gauss_periodicContactWeight_nonneg l hε _) (gauss_periodicContactWeight_nonneg l hε _))
      hW (fun x => (hWb x).trans (by dsimp only [L]; linarith only [hH, show 0 ≤ 1 + (Fintype.card (GaussPair n) : ℝ) * H by positivity])) (hF₂ hl hε c)

end KPZ
