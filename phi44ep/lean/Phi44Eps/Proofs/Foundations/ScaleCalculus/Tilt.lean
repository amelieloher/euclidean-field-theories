module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Growth
public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Root
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.Partition.Family
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Ito
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Smooth
import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The law of an observation as a tilted Gaussian law

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881 and Lemma 9.7(i)). Let `V_t[F](k) = ∫ F(φ,k) exp(½⟨φ,J_tφ⟩ + ⟨k,φ⟩)` (`tilt`), an unnormalised mean for the
base `(t,k)`. If `B` is the root of `D_{s,R}`, then the mean of `F(φ,h_s)` for the base `(R,k)` is `∫ V_s[F](k + B w) / V_R[1](k)` (`integral_pairLaw`): the square is completed for each `φ`.
The covariance may be zero, so the case `s = R` is included.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

/-! ### Functions of the field and of an observation -/

section General

variable {X : Type*} [Fintype X]

/-- `F(φ,η)` is measurable and at most `C exp(C ∑(1 + φ²) + δ|η|²)`, for every `δ > 0`. -/
@[expose] def Good (F : (X → ℝ) × (X → ℝ) → ℝ) : Prop :=
  Measurable F ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |F p| ≤ C * Real.exp (C * quadWeight p.1 + δ * ‖p.2‖ ^ 2)

theorem Good.mul {F G : (X → ℝ) × (X → ℝ) → ℝ} (hF : Good F) (hG : Good G) : Good fun p => F p * G p := by
  refine ⟨hF.1.mul hG.1, fun δ hδ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hF.2 (δ / 2) (half_pos hδ)
  obtain ⟨D, hD0, hD⟩ := hG.2 (δ / 2) (half_pos hδ)
  refine ⟨C * D + C + D, by positivity, fun p => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hC p) (hD p) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  have hq := quadWeight_nonneg p.1
  have h1 : 0 ≤ C * D := mul_nonneg hC0 hD0
  refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  nlinarith [mul_nonneg h1 hq]

/-- Functions that grow at most exponentially. -/
theorem good_of_expGrowth {F : (X → ℝ) × (X → ℝ) → ℝ} (hm : Measurable F) {C : ℝ} (hF : ∀ p, |F p| ≤ C * Real.exp (C * ‖p‖)) : Good F := by
  have h0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hF 0)) (Real.exp_pos _)
  refine ⟨hm, fun δ hδ => ⟨C * Real.exp (C ^ 2 / (4 * δ)) + C, by positivity, fun p => (hF p).trans ?_⟩⟩
  have h1 : ‖p.1‖ ≤ quadWeight p.1 := (pi_norm_le_iff_of_nonneg (quadWeight_nonneg _)).mpr fun x => abs_apply_le_quadWeight p.1 x
  have h2 : C * ‖p.2‖ ≤ C ^ 2 / (4 * δ) + δ * ‖p.2‖ ^ 2 := by
    have e : C ^ 2 / (4 * δ) + δ * ‖p.2‖ ^ 2 - C * ‖p.2‖ = δ * (‖p.2‖ - C / (2 * δ)) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg hδ.le (sq_nonneg (‖p.2‖ - C / (2 * δ)))]
  have h3 : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ := max_le (by linarith [norm_nonneg p.2]) (by linarith [norm_nonneg p.1])
  have h4 : C * ‖p‖ ≤ C ^ 2 / (4 * δ) + (C * quadWeight p.1 + δ * ‖p.2‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h3 h0
    have := mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hE : 0 ≤ C * Real.exp (C ^ 2 / (4 * δ)) := by positivity
  calc C * Real.exp (C * ‖p‖) ≤ C * Real.exp (C ^ 2 / (4 * δ) + (C * quadWeight p.1 + δ * ‖p.2‖ ^ 2)) := by gcongr
    _ = C * Real.exp (C ^ 2 / (4 * δ)) * Real.exp (C * quadWeight p.1 + δ * ‖p.2‖ ^ 2) := by rw [Real.exp_add, mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hE (quadWeight_nonneg p.1)])) (Real.exp_pos _).le (by positivity)

/-- A function of the observation alone. -/
theorem good_snd {G : (X → ℝ) → ℝ} (hG : Measurable G) (sG : Small (univ : Set Unit) fun _ => G) : Good fun p : (X → ℝ) × (X → ℝ) => G p.2 := by
  refine ⟨hG.comp measurable_snd, fun δ hδ => ?_⟩
  obtain ⟨C, h0, hC⟩ := sG δ hδ
  refine ⟨C, h0, fun p => (hC () (mem_univ _) p.2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0)⟩
  linarith [mul_nonneg h0 (quadWeight_nonneg p.1)]

theorem good_one : Good fun _ : (X → ℝ) × (X → ℝ) => (1 : ℝ) := good_snd (G := fun _ => 1) measurable_const (Small.const 1)

theorem continuous_exponent (J : Matrix X X ℝ) : Continuous fun p : (X → ℝ) × (X → ℝ) => ferroExponent J p.2 p.1 := by
  unfold ferroExponent
  fun_prop

/-- The exponential weight. -/
theorem good_exp (J : Matrix X X ℝ) : Good fun p : (X → ℝ) × (X → ℝ) => Real.exp (ferroExponent J p.2 p.1) := by
  refine ⟨(continuous_exponent J).rexp.measurable, fun δ hδ => ?_⟩
  set n : ℝ := Fintype.card X + 1 with hn
  have hn0 : 0 < n := by positivity
  set K := (∑ x, ∑ y, |J x y|) + ∑ _x : X, |(0 : ℝ)|
  set a := δ / n with ha
  have ha0 : 0 < a := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨K + (4 * a)⁻¹ + 1, by positivity, fun p => ?_⟩
  have hq := quadWeight_nonneg p.1
  have h1 : ferroExponent J p.2 p.1 = ferroExponent J 0 p.1 + ∑ x, p.2 x * p.1 x := by simp [ferroExponent]
  have h2 : ferroExponent J 0 p.1 ≤ K * quadWeight p.1 := (le_abs_self _).trans (abs_ferroExponent_le J 0 p.1)
  have h3 : ∑ x, p.2 x * p.1 x ≤ δ * ‖p.2‖ ^ 2 + (4 * a)⁻¹ * quadWeight p.1 := by
    have e (x : X) : p.2 x * p.1 x ≤ a * ‖p.2‖ ^ 2 + (4 * a)⁻¹ * (1 + p.1 x ^ 2) := by
      have e1 : p.2 x ^ 2 ≤ ‖p.2‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm p.2 x) 2
      have e2 : a * p.2 x ^ 2 + (4 * a)⁻¹ * p.1 x ^ 2 - p.2 x * p.1 x = a * (p.2 x - p.1 x / (2 * a)) ^ 2 := by
        field_simp
        ring
      have e3 : 0 ≤ (4 * a)⁻¹ := by positivity
      nlinarith [mul_nonneg ha0.le (sq_nonneg (p.2 x - p.1 x / (2 * a))), mul_le_mul_of_nonneg_left e1 ha0.le]
    refine (Finset.sum_le_sum fun x _ => e x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _
    rw [ha, ← mul_div_assoc, div_le_iff₀ hn0, hn]
    nlinarith
  rw [Real.abs_exp, h1]
  refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [(by positivity : 0 ≤ (4 * a)⁻¹)]))
  nlinarith

variable {g : ℝ≥0∞} {b : ℝ}

private theorem sigmaFinite_ref (g : ℝ≥0∞) (b : ℝ) : SigmaFinite (ferroRef g b X) := by
  unfold ferroRef
  infer_instance

/-- The integral over the field of a function of the class. -/
theorem Good.integral (hg : 0 < g) {F : (X → ℝ) × (X → ℝ) → ℝ} (hF : Good F) :
    (∀ k, Integrable (fun φ => F (φ, k)) (ferroRef g b X)) ∧ Measurable (fun k => ∫ φ, F (φ, k) ∂ferroRef g b X) ∧
      Small (univ : Set Unit) fun _ k => ∫ φ, F (φ, k) ∂ferroRef g b X := by
  have hfin := sigmaFinite_ref (X := X) g b
  refine ⟨fun k => ?_, ?_, fun δ hδ => ?_⟩
  · obtain ⟨C, -, hC⟩ := hF.2 1 one_pos
    have hm : Measurable fun φ => F (φ, k) := hF.1.comp measurable_prodMk_right
    refine ((integrable_exp_quadWeight hg b C).const_mul (C * Real.exp (1 * ‖k‖ ^ 2))).mono' hm.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs]
    refine (hC (φ, k)).trans_eq ?_
    simp only [Real.exp_add]
    ring
  · exact (hF.1.stronglyMeasurable.integral_prod_left' (μ := ferroRef g b X)).measurable
  · obtain ⟨C, h0, hC⟩ := hF.2 δ hδ
    have hI : 0 ≤ ∫ φ, Real.exp (C * quadWeight φ) ∂ferroRef g b X := integral_nonneg fun _ => (Real.exp_pos _).le
    refine ⟨C * ∫ φ, Real.exp (C * quadWeight φ) ∂ferroRef g b X, by positivity, fun _ _ k => ?_⟩
    have e : ∫ φ, C * Real.exp (δ * ‖k‖ ^ 2) * Real.exp (C * quadWeight φ) ∂ferroRef g b X = (C * ∫ φ, Real.exp (C * quadWeight φ) ∂ferroRef g b X) * Real.exp (δ * ‖k‖ ^ 2) := by
      rw [integral_const_mul]
      ring
    rw [← e]
    change ‖∫ φ, F (φ, k) ∂ferroRef g b X‖ ≤ _
    refine norm_integral_le_of_norm_le ((integrable_exp_quadWeight hg b C).const_mul _) (ae_of_all _ fun φ => (hC (φ, k)).trans_eq ?_)
    simp only [Real.exp_add]
    ring

/-- A function of the class at `(φ, k + Aφ + Bw)` has a bound that is integrable for the field and the noise. -/
theorem Good.bound {F : (X → ℝ) × (X → ℝ) → ℝ} (hF : Good F) (A B : Matrix X X ℝ) (k : X → ℝ) :
    ∃ (D : ℝ) (f : (X → ℝ) → ℝ), Integrable f (stdG X) ∧ ∀ φ w, |F (φ, k + A *ᵥ φ + B *ᵥ w)| ≤ Real.exp (D * quadWeight φ) * f w := by
  obtain ⟨c, hc, hi⟩ := exists_integrable_exp_sq X
  obtain ⟨M, hM⟩ := MatBdd.const B
  obtain ⟨L, hL⟩ := MatBdd.const A
  set δ := c / (3 * (M ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, h0, hC⟩ := hF.2 δ hδ0
  refine ⟨C + 3 * δ * L ^ 2, fun w => C * Real.exp (3 * δ * ‖k‖ ^ 2) * Real.exp (c * ‖w‖ ^ 2), hi.const_mul _, fun φ w => (hC _).trans ?_⟩
  have h1 : ‖k + A *ᵥ φ + B *ᵥ w‖ ≤ ‖k‖ + L * ‖φ‖ + M * ‖w‖ := (norm_add₃_le).trans (add_le_add (add_le_add_right (hL.2 () (mem_univ _) φ) _) (hM.2 () (mem_univ _) w))
  have h2 : ‖k + A *ᵥ φ + B *ᵥ w‖ ^ 2 ≤ 3 * ‖k‖ ^ 2 + 3 * (L ^ 2 * ‖φ‖ ^ 2) + 3 * (M ^ 2 * ‖w‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖k‖ - L * ‖φ‖), sq_nonneg (‖k‖ - M * ‖w‖), sq_nonneg (L * ‖φ‖ - M * ‖w‖)]
  have h3 : ‖φ‖ ^ 2 ≤ quadWeight φ := by
    have hs : ‖φ‖ ≤ √(quadWeight φ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => Real.abs_le_sqrt (by
      have := Finset.single_le_sum (f := fun x => 1 + φ x ^ 2) (fun y _ => by positivity) (Finset.mem_univ x)
      exact (by linarith : φ x ^ 2 ≤ 1 + φ x ^ 2).trans this)
    exact (Real.le_sqrt (norm_nonneg _) (quadWeight_nonneg φ)).1 hs
  have h4 : δ * (3 * (M ^ 2 * ‖w‖ ^ 2)) ≤ c * ‖w‖ ^ 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ c * ‖w‖ ^ 2 := by positivity
    nlinarith
  have h5 : C * quadWeight φ + δ * ‖k + A *ᵥ φ + B *ᵥ w‖ ^ 2 ≤ (C + 3 * δ * L ^ 2) * quadWeight φ + (3 * δ * ‖k‖ ^ 2 + c * ‖w‖ ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left h2 hδ0.le
    have a2 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * δ * L ^ 2)
    nlinarith
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) h0).trans_eq ?_
  rw [Real.exp_add, Real.exp_add]
  ring

private theorem exponent_shift (J S B : Matrix X X ℝ) (hS : B * Bᵀ = S) (k φ w : X → ℝ) :
    ferroExponent (J - S) (k + B *ᵥ w) φ = ferroExponent J k φ + ((Bᵀ *ᵥ φ) ⬝ᵥ w - ((Bᵀ *ᵥ φ) ⬝ᵥ (Bᵀ *ᵥ φ)) / 2) := by
  have h1 : ferroExponent (J - S) (k + B *ᵥ w) φ = ferroExponent J k φ + ((B *ᵥ w) ⬝ᵥ φ - (φ ⬝ᵥ (S *ᵥ φ)) / 2) := by
    have e : ∑ x, ∑ y, S x y * φ x * φ y = φ ⬝ᵥ (S *ᵥ φ) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [ferroExponent, Matrix.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, e]
    simp only [dotProduct]
    ring
  rw [h1, ← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec φ B, ← Matrix.mulVec_transpose, dotProduct_comm (B *ᵥ w) φ, Matrix.dotProduct_mulVec φ B w, ← Matrix.mulVec_transpose]

/-- The unnormalised mean of `F(φ,k)` for the source `k`. -/
@[expose] noncomputable def tilt (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (F : (X → ℝ) × (X → ℝ) → ℝ) (k : X → ℝ) : ℝ :=
  ∫ φ, F (φ, k) * Real.exp (ferroExponent J k φ) ∂ferroRef g b X

/-- The square is completed, and the integrals are exchanged. -/
theorem integral_tilt_shift (hg : 0 < g) {F : (X → ℝ) × (X → ℝ) → ℝ} (hF : Good F) {J S B : Matrix X X ℝ} (hS : B * Bᵀ = S) (k : X → ℝ) :
    ∫ w, tilt g b (J - S) F (k + B *ᵥ w) ∂stdG X = ∫ φ, (∫ w, F (φ, k + S *ᵥ φ + B *ᵥ w) ∂stdG X) * Real.exp (ferroExponent J k φ) ∂ferroRef g b X := by
  have hG := hF.mul (good_exp (J - S))
  have hfin := sigmaFinite_ref (X := X) g b
  obtain ⟨D, f, hf, hb⟩ := hG.bound 0 B k
  have mk : Measurable fun p : (X → ℝ) × (X → ℝ) => (p.2, k + B *ᵥ p.1) := measurable_snd.prodMk ((measurable_mulVec B).comp measurable_fst |>.const_add k)
  have hi : Integrable (Function.uncurry fun (w φ : X → ℝ) => F (φ, k + B *ᵥ w) * Real.exp (ferroExponent (J - S) (k + B *ᵥ w) φ)) ((stdG X).prod (ferroRef g b X)) := by
    refine (hf.mul_prod (integrable_exp_quadWeight hg b D)).mono' (hG.1.comp mk).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have := hb p.2 p.1
    simp only [Matrix.zero_mulVec, add_zero] at this
    exact this.trans_eq (mul_comm _ _)
  unfold tilt
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  have h := stdG_shift (Bᵀ *ᵥ φ) fun w => F (φ, k + B *ᵥ w)
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hS] at h
  simp only [exponent_shift J S B hS, Real.exp_add]
  calc _ = ∫ w, F (φ, k + B *ᵥ w) * Real.exp ((Bᵀ *ᵥ φ) ⬝ᵥ w - ((Bᵀ *ᵥ φ) ⬝ᵥ (Bᵀ *ᵥ φ)) / 2) * Real.exp (ferroExponent J k φ) ∂stdG X :=
        integral_congr_ae (ae_of_all _ fun w => by ring)
    _ = _ := by
        rw [integral_mul_const, ← h]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun w => by simp only [add_assoc, add_comm (B *ᵥ w)])

/-! ### The lower bound of the partition function -/

theorem tilt_one_pos (hg : 0 < g) (J : Matrix X X ℝ) (k : X → ℝ) : 0 < tilt g b J (fun _ => 1) k := by
  simpa only [tilt, one_mul] using integral_exp_ferroExponent_pos hg b J k

/-- `Z(k) ≥ Z(0)`: the reference measure is even. -/
theorem tilt_one_ge (hg : 0 < g) (J : Matrix X X ℝ) (k : X → ℝ) : tilt g b J (fun _ => 1) 0 ≤ tilt g b J (fun _ => 1) k := by
  simp only [tilt, one_mul]
  have hi (k : X → ℝ) := integrable_exp_ferroExponent hg b J k
  have hp : MeasurePreserving (fun φ : X → ℝ => -φ) (ferroRef g b X) (ferroRef g b X) :=
    measurePreserving_pi _ _ fun x => ⟨measurable_neg, isEvenSpin_singleSpin (X := X) g b x⟩
  have h1 : ∫ φ, Real.exp (ferroExponent J k (-φ)) ∂ferroRef g b X = ∫ φ, Real.exp (ferroExponent J k φ) ∂ferroRef g b X :=
    hp.integral_comp (MeasurableEquiv.neg (X → ℝ)).measurableEmbedding fun φ => Real.exp (ferroExponent J k φ)
  have hi' : Integrable (fun φ => Real.exp (ferroExponent J k (-φ))) (ferroRef g b X) := hp.integrable_comp_of_integrable (hi k)
  have h2 : ∫ φ, 2 * Real.exp (ferroExponent J 0 φ) ∂ferroRef g b X ≤ ∫ φ, (Real.exp (ferroExponent J k φ) + Real.exp (ferroExponent J k (-φ))) ∂ferroRef g b X := by
    refine integral_mono ((hi 0).const_mul 2) ((hi k).add hi') fun φ => ?_
    have e1 : ferroExponent J k φ = ferroExponent J 0 φ + ∑ x, k x * φ x := by simp [ferroExponent]
    have e2 : ferroExponent J k (-φ) = ferroExponent J 0 φ - ∑ x, k x * φ x := by simp [ferroExponent, sub_eq_add_neg]
    simp only [e1, e2, sub_eq_add_neg, Real.exp_add]
    have h3 := Real.add_one_le_exp (∑ x, k x * φ x)
    have h4 := Real.add_one_le_exp (-∑ x, k x * φ x)
    nlinarith [Real.exp_pos (ferroExponent J 0 φ)]
  rw [integral_const_mul, integral_add (hi k) hi', h1] at h2
  linarith

end General

/-! ### The laws of the paper -/

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The matrix `J_t = -(A + λ + D_t)`, `0 < t ≤ ∞`. -/
@[expose] noncomputable def cutMatrix (ε lam : ℝ) (t : ℝ≥0∞) : Matrix (TorusSite N) (TorusSite N) ℝ := torusMatrix N ε lam (torusCutKernelTop N ε t)

theorem cutMatrix_sub {ε lam s : ℝ} (hs : 0 < s) (R : ℝ≥0∞) : cutMatrix N ε lam R - torusWindowMatrix N ε s R = cutMatrix N ε lam (.ofReal s) := by
  ext x y
  have h : torusCutKernelTop N ε (.ofReal s) = torusCutKernel N ε s := by simp [torusCutKernelTop, ENNReal.toReal_ofReal hs.le]
  simp only [cutMatrix, torusMatrix, Matrix.sub_apply, torusWindowMatrix, torusWindowKernel, h]
  ring

/-- The unnormalised means belong to the class `Small`. -/
theorem tilt_data {X : Type*} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) {F : (X → ℝ) × (X → ℝ) → ℝ} (hF : Good F) :
    Measurable (tilt g b J F) ∧ Small (univ : Set Unit) fun _ => tilt g b J F := ((hF.mul (good_exp J)).integral (b := b) hg).2

/-- The partition functions are Gaussian means of each other. -/
theorem integral_tilt_one {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {g : ℝ≥0∞} (hg : 0 < g) (lam : ℝ) {s : ℝ} (hs : 0 < s) {R : ℝ≥0∞} (hR : ENNReal.ofReal s ≤ R) (k : TorusField N) :
    ∫ w, tilt g (-lam) (cutMatrix N ε lam (.ofReal s)) (fun _ => 1) (k + windowRoot N ε s R *ᵥ w) ∂stdG (TorusSite N) = tilt g (-lam) (cutMatrix N ε lam R) (fun _ => 1) k := by
  rw [← cutMatrix_sub hs R, integral_tilt_shift hg good_one (windowRoot_mul hε hε1 hs hR) k]
  simp [tilt]

/-- **The law of the field and of one observation**: the mean of `F(φ,h_s)` for the base `(R,k)`. -/
theorem integral_pairLaw {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {g : ℝ≥0∞} (hg : 0 < g) (lam : ℝ) {s : ℝ} (hs : 0 < s) {R : ℝ≥0∞} (hR : ENNReal.ofReal s ≤ R) (k : TorusField N)
    {F : TorusField N × TorusField N → ℝ} (hF : Good F) :
    Integrable F (torusObsPairLaw N ε g lam s R k) ∧ ∫ p, F p ∂torusObsPairLaw N ε g lam s R k =
      (tilt g (-lam) (cutMatrix N ε lam R) (fun _ => 1) k)⁻¹ * ∫ w, tilt g (-lam) (cutMatrix N ε lam (.ofReal s)) F (k + windowRoot N ε s R *ᵥ w) ∂stdG (TorusSite N) := by
  set S := torusWindowMatrix N ε s R with hSdef
  set B := windowRoot N ε s R with hBdef
  have hS : B * Bᵀ = S := windowRoot_mul hε hε1 hs hR
  have hμ : IsProbabilityMeasure (torusCutLawTop N ε g lam R k) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hl : centredGaussian S = (stdG (TorusSite N)).map fun w => B *ᵥ w := centredGaussian_eq_map_root hS
  have mshift : Measurable fun p : TorusField N × TorusField N => (p.1, k + S *ᵥ p.1 + p.2) :=
    (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, k + S *ᵥ p.1 + p.2)).measurable
  have mB : Measurable fun p : TorusField N × TorusField N => (p.1, B *ᵥ p.2) := measurable_fst.prodMk ((measurable_mulVec B).comp measurable_snd)
  -- the pair law as an image of the field and the standard noise
  have hlaw : torusObsPairLaw N ε g lam s R k = ((torusCutLawTop N ε g lam R k).prod (stdG (TorusSite N))).map fun p => (p.1, k + S *ᵥ p.1 + B *ᵥ p.2) := by
    have h1 : (torusCutLawTop N ε g lam R k).prod ((stdG (TorusSite N)).map fun w => B *ᵥ w) =
        ((torusCutLawTop N ε g lam R k).prod (stdG (TorusSite N))).map fun p => (p.1, B *ᵥ p.2) := by
      have h := Measure.map_prod_map (torusCutLawTop N ε g lam R k) (stdG (TorusSite N)) measurable_id (measurable_mulVec B)
      rw [Measure.map_id] at h
      exact h
    rw [torusObsPairLaw, ← hSdef, hl, h1, Measure.map_map mshift mB]
    rfl
  have mall : Measurable fun p : TorusField N × TorusField N => (p.1, k + S *ᵥ p.1 + B *ᵥ p.2) := mshift.comp mB
  obtain ⟨D, f, hf, hb⟩ := hF.bound S B k
  have hq : Partition.QuadBounded fun φ : TorusField N => Real.exp (D * quadWeight φ) := by
    refine ⟨by fun_prop, |D| + 1, fun φ => ?_⟩
    rw [Real.abs_exp]
    refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg D]))
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (quadWeight_nonneg φ)
  have hi : Integrable (fun p : TorusField N × TorusField N => F (p.1, k + S *ᵥ p.1 + B *ᵥ p.2)) ((torusCutLawTop N ε g lam R k).prod (stdG (TorusSite N))) :=
    ((Partition.integrable_ferroLaw_of_quadBounded hg (-lam) hq (cutMatrix N ε lam R) k).mul_prod hf).mono' (hF.1.comp mall).aestronglyMeasurable (ae_of_all _ fun p => hb p.1 p.2)
  refine ⟨?_, ?_⟩
  · rw [hlaw, integrable_map_measure hF.1.aestronglyMeasurable mall.aemeasurable]
    exact hi
  · rw [hlaw, integral_map mall.aemeasurable hF.1.aestronglyMeasurable, integral_prod _ hi, torusCutLawTop, torusLaw, integral_ferroLaw hg, ← cutMatrix_sub hs R,
      integral_tilt_shift hg hF hS k, tilt, div_eq_inv_mul]
    simp only [one_mul]
    rfl

/-- **The law of one observation** as a tilted Gaussian law. -/
theorem integral_obsLaw {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {g : ℝ≥0∞} (hg : 0 < g) (lam : ℝ) {s : ℝ} (hs : 0 < s) {R : ℝ≥0∞} (hR : ENNReal.ofReal s ≤ R) (k : TorusField N)
    {G : TorusField N → ℝ} (hG : Measurable G) (sG : Small (univ : Set Unit) fun _ => G) :
    Integrable G (torusObsLaw N ε g lam s R k) ∧ ∫ p, G p ∂torusObsLaw N ε g lam s R k =
      (tilt g (-lam) (cutMatrix N ε lam R) (fun _ => 1) k)⁻¹ *
        ∫ w, G (k + windowRoot N ε s R *ᵥ w) * tilt g (-lam) (cutMatrix N ε lam (.ofReal s)) (fun _ => 1) (k + windowRoot N ε s R *ᵥ w) ∂stdG (TorusSite N) := by
  obtain ⟨h1, h2⟩ := integral_pairLaw (N := N) hε hε1 hg lam hs hR k (good_snd hG sG)
  refine ⟨?_, ?_⟩
  · rw [torusObsLaw, integrable_map_measure hG.aestronglyMeasurable measurable_snd.aemeasurable]
    exact h1
  · rw [torusObsLaw, integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable, h2]
    simp only [tilt, one_mul, integral_const_mul]

end Phi44Eps.Proofs.Scale
