module

public import KPZ.Proofs.Sec05.Gauss.RegularizedFactor
public import KPZ.Proofs.Sec05.Gauss.ContactAssembly
import KPZ.Proofs.Sec05.Gauss.ProductRule

/-!
The product of periodic disk factors in Step 1, with its pointwise
first- and second-derivative bounds.
-/

open Filter MeasureTheory Metric Laplacian
open scoped ENNReal ContDiff Topology

namespace KPZ

/-- The factor associated with one ordered representative of a pair. -/
@[expose] public noncomputable def gaussPairFactor {n : ℕ} (l : ℝ≥0∞) (χ : Plane → ℝ)
    (c : GaussPair n → Plane) (e : GaussPair n) : GaussianConfigSpace n → ℝ :=
  gaussPeriodicFactor l χ e.1.1 e.1.2 (c e)

/-- Product of the disk factors. -/
@[expose] public noncomputable def gaussDiskProduct {n : ℕ} (l : ℝ≥0∞) (χ : Plane → ℝ)
    (c : GaussPair n → Plane) (x : GaussianConfigSpace n) : ℝ :=
  ∏ e : GaussPair n, gaussPairFactor l χ c e x

/-- One scaled interaction in relative coordinates. -/
@[expose] public noncomputable def gaussScaledPairPotential {n : ℕ} (η : Mollifier) (h v : ℝ)
    (l : ℝ≥0∞) (c : GaussPair n → Plane) (e : GaussPair n) (x : GaussianConfigSpace n) : ℝ :=
  periodize l (pairPotential η h v) (gaussPairDisplacement e.1.1 e.1.2 x - c e)

private theorem gauss_finset_prod_sub_one_le {I : Type*} [DecidableEq I]
    (S : Finset I) (H T : I → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hH : ∀ i, 1 ≤ H i) (hT : ∀ i, 0 ≤ T i) (hR : ∀ i, H i - 1 ≤ a * T i) :
    (∏ i ∈ S, H i) - 1 ≤ a * (∏ i ∈ S, H i) * ∑ i ∈ S, T i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    let M := ∏ j ∈ S, H j
    let W := ∑ j ∈ S, T j
    have hM : 0 ≤ M := Finset.prod_nonneg fun j _ => zero_le_one.trans (hH j)
    have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => hT j
    change H i * M - 1 ≤ a * (H i * M) * (T i + W)
    have h1 := mul_le_mul_of_nonneg_right (hR i) hM
    have h2 := mul_le_mul_of_nonneg_right (hH i) (mul_nonneg ha hM)
    have h3 := mul_le_mul_of_nonneg_right h2 (hT i)
    have h4 := mul_le_mul_of_nonneg_right h2 hW
    change M - 1 ≤ a * M * W at ih
    nlinarith only [ih, h1, h3, h4]

private theorem gauss_grad_prod_bound {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq I]
    (S : Finset I) (H : I → E → ℝ) (T : I → ℝ) {a : ℝ} (x : E)
    (hd : ∀ i ∈ S, DifferentiableAt ℝ (H i) x) (hH : ∀ i, 0 ≤ H i x)
    (hgr : ∀ i ∈ S, ‖gradient (H i) x‖ ≤ a * H i x * T i) :
    ‖gradient (fun y => ∏ i ∈ S, H i y) x‖ ≤ a * (∏ i ∈ S, H i x) * ∑ i ∈ S, T i := by
  rw [gauss_gradient_prod S H x hd, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  let P := ∏ j ∈ S.erase i, H j x
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => hH j
  change ‖P • gradient (H i) x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hP, ← S.mul_prod_erase (fun i => H i x) hi]
  exact (mul_le_mul_of_nonneg_left (hgr i hi) hP).trans_eq (by ring)

/-- Uniform pointwise control of the product after regularizing the contacts. -/
public theorem gauss_disk_product_estimates (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : Mollifier} {h v : ℝ} {χ : Plane → ℝ},
      0 < h → h ≤ 1 → 0 < v →
      v ≤ referenceCoupling η h v → referenceCoupling η h v ≤ 1 →
      IsDiskProfile η h v χ →
      (∀ z : Plane, ‖z‖ ≤ h → gammaFactor η h v h ≤ χ z ∧
        χ z ≤ (1 + K * v) * gammaFactor η h v h) →
      (∀ z : Plane, ‖z‖ ≤ 1 →
        ‖z‖ * ‖gradient χ z‖ ≤ K * referenceCoupling η h v * χ z) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) {l : ℝ≥0∞}, 2 ≤ l.toReal → ∀ c : GaussPair n → Plane,
        let u := referenceCoupling η h v
        let M := gaussDiskProduct l χ c
        let W := gaussMixedWeight l ε c
        ContDiff ℝ ∞ M ∧ ∀ x : GaussianConfigSpace n,
          let t := ∑ e : GaussPair n, gaussPairWeight l ε c e x
          let V := ∑ e : GaussPair n, gaussScaledPairPotential η h v l c e x
          1 ≤ M x ∧ M x - 1 ≤ C * u * M x * t ∧
          ‖gradient M x‖ ≤ C * u * M x * t ∧
          |Δ M x + 2 * V * M x| ≤
            ((Fintype.card (GaussPair n) : ℝ) * C * u + (C * u) ^ 2 * W x) * M x := by
  classical
  obtain ⟨A, hA, hA'⟩ := gauss_pairFactor_regularized K hK
  obtain ⟨B, hB, hB'⟩ := gauss_profile_residual K hK
  let C := A + 2 * B
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro η h v χ hh hh₁ hv hvu hu₁ hχ hi hg
  let u := referenceCoupling η h v
  have hu : 0 < u := hv.trans_le hvu
  obtain ⟨ε, hε, hεA⟩ := hA' hh hh₁ hv hvu hu₁ hχ hi hg
  refine ⟨ε, hε, ?_⟩
  intro n l hl c
  let H := gaussPairFactor l χ c
  let M := gaussDiskProduct l χ c
  let T (x : GaussianConfigSpace n) (e : GaussPair n) := gaussPairWeight l ε c e x
  let V := gaussScaledPairPotential η h v l c
  have hH₁ (e : GaussPair n) : ContDiff ℝ ∞ (H e) ∧ ∀ x, 1 ≤ H e x :=
    gauss_periodicFactor_smooth_pos hl hχ.contDiff
      (fun z => (gauss_profileCorrection_bound hh hh₁ hv hK hvu hu₁ hχ hi z).1)
      e.1.1 e.1.2 (c e)
  have hC : A ≤ C := by dsimp only [C]; linarith only [hB]
  have hC' : 2 * B ≤ C := by dsimp only [C]; linarith only [hA]
  have hT (x : GaussianConfigSpace n) (e : GaussPair n) : 0 ≤ T x e :=
    gauss_periodicContactWeight_nonneg l hε _
  have hH (x : GaussianConfigSpace n) (e : GaussPair n) : 0 ≤ H e x :=
    zero_le_one.trans ((hH₁ e).2 x)
  have hA₁ (x : GaussianConfigSpace n) (e : GaussPair n) :
      H e x - 1 ≤ C * u * T x e :=
    (hεA n hl e.1.1 e.1.2 (c e) x).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hu.le) (hT x e))
  have hA₂ (x : GaussianConfigSpace n) (e : GaussPair n) :
      ‖gradient (H e) x‖ ≤ C * u * H e x * T x e :=
    (hεA n hl e.1.1 e.1.2 (c e) x).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hu.le) (hH x e)) (hT x e))
  have hE (x : GaussianConfigSpace n) (e : GaussPair n) :
      |Δ (H e) x + 2 * V e x * H e x| ≤ (C * u) * H e x := by
    refine (gauss_periodicFactor_residual hl hh hh₁ hχ.contDiff
      (mul_nonneg hB hu.le) (hB' hh hh₁ hv hvu hu₁ hχ hi hg) (ne_of_lt e.2) (c e) x).trans ?_
    have h₀ : 0 ≤ C * u := by dsimp only [C]; positivity
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hC' hu.le).trans (le_mul_of_one_le_right h₀ ((hH₁ e).2 x))
  refine ⟨contDiff_prod (fun e _ => (hH₁ e).1), fun x => ?_⟩
  dsimp only
  refine ⟨Finset.one_le_prod₀ (fun e _ => (hH₁ e).2 x), ?_, ?_, ?_⟩
  · exact gauss_finset_prod_sub_one_le Finset.univ (fun e => H e x) (T x)
      (mul_nonneg (by dsimp only [C]; positivity) hu.le) (fun e => (hH₁ e).2 x)
      (hT x) (hA₁ x)
  · exact gauss_grad_prod_bound Finset.univ H (T x) x
      (fun e _ => (hH₁ e).1.differentiable (by simp) x) (hH x) (fun e _ => hA₂ x e)
  · have Hres := gauss_product_residual_bound Finset.univ H V (T x) x
      (b := C * u) (mul_nonneg (by dsimp only [C]; positivity) hu.le)
      (fun e => (contDiff_infty.mp (hH₁ e).1) 2) (hH x) (hT x) (hE x)
      (fun e => by rw [mul_right_comm]; exact hA₂ x e)
    rw [← gauss_mixedWeight_eq_sum l ε c x] at Hres
    simp only [Finset.card_univ] at Hres
    change |Δ (fun y => ∏ i : GaussPair n, H i y) x + 2 * (∑ e, V e x) * M x| ≤
      ((Fintype.card (GaussPair n) : ℝ) * C * u + (C * u) ^ 2 * gaussMixedWeight l ε c x) * M x
    rw [mul_assoc (↑(Fintype.card (GaussPair n)) : ℝ) C u]
    exact Hres

end KPZ
