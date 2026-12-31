module

public import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Functions that grow more slowly than every Gaussian grows

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881). The partition function `Z_r(k)` grows faster than every exponential of `|k|`, but it is at most
`C_δ e^{δ|k|²}` for every `δ > 0`. This class (`Small`, uniform in a parameter) is closed under sums, products and Gaussian means, and its functions are integrable for every Gaussian law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix MatrixOrder Topology

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

variable {X T : Type*} [Fintype X]

/-- `u_t`, `t ∈ I`, is at most `C_δ e^{δ|k|²}` for every `δ > 0`, uniformly in `t`. -/
@[expose] def Small (I : Set T) (u : T → (X → ℝ) → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ∀ k, |u t k| ≤ C * Real.exp (δ * ‖k‖ ^ 2)

namespace Small

variable {I : Set T} {u v : T → (X → ℝ) → ℝ}

theorem mono {J : Set T} (h : Small I u) (hJ : J ⊆ I) : Small J u := fun δ hδ =>
  let ⟨C, h0, hC⟩ := h δ hδ
  ⟨C, h0, fun t ht => hC t (hJ ht)⟩

theorem of_le (h : Small I u) (hv : ∀ t ∈ I, ∀ k, |v t k| ≤ |u t k|) : Small I v := fun δ hδ =>
  let ⟨C, h0, hC⟩ := h δ hδ
  ⟨C, h0, fun t ht k => (hv t ht k).trans (hC t ht k)⟩

theorem congr (h : Small I u) (hv : ∀ t ∈ I, ∀ k, v t k = u t k) : Small I v := h.of_le fun t ht k => by rw [hv t ht k]

theorem comp {S : Type*} {J : Set S} (h : Small I u) (e : S → T) (he : ∀ s ∈ J, e s ∈ I) : Small J fun s => u (e s) := fun δ hδ =>
  let ⟨C, h0, hC⟩ := h δ hδ
  ⟨C, h0, fun s hs => hC (e s) (he s hs)⟩

theorem bdd {a : T → ℝ} {A : ℝ} (ha : ∀ t ∈ I, |a t| ≤ A) : Small I fun t (_ : X → ℝ) => a t := fun δ hδ => by
  refine ⟨max A 0, le_max_right _ _, fun t ht k => ((ha t ht).trans (le_max_left _ _)).trans (le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (by positivity)))⟩

theorem const (c : ℝ) : Small I fun _ (_ : X → ℝ) => c := bdd (A := |c|) fun _ _ => le_rfl

theorem add (hu : Small I u) (hv : Small I v) : Small I fun t k => u t k + v t k := fun δ hδ => by
  obtain ⟨C, h0, hC⟩ := hu δ hδ
  obtain ⟨D, h1, hD⟩ := hv δ hδ
  refine ⟨C + D, add_nonneg h0 h1, fun t ht k => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC t ht k) (hD t ht k)

theorem mul (hu : Small I u) (hv : Small I v) : Small I fun t k => u t k * v t k := fun δ hδ => by
  obtain ⟨C, h0, hC⟩ := hu (δ / 2) (half_pos hδ)
  obtain ⟨D, h1, hD⟩ := hv (δ / 2) (half_pos hδ)
  refine ⟨C * D, mul_nonneg h0 h1, fun t ht k => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hC t ht k) (hD t ht k) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

theorem neg (hu : Small I u) : Small I fun t k => -u t k := hu.of_le fun _ _ _ => by rw [abs_neg]

theorem sub (hu : Small I u) (hv : Small I v) : Small I fun t k => u t k - v t k := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem abs (hu : Small I u) : Small I fun t k => |u t k| := hu.of_le fun _ _ _ => by rw [abs_abs]

theorem pow (hu : Small I u) (n : ℕ) : Small I fun t k => u t k ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hu

theorem sum {ι : Type*} (s : Finset ι) {w : ι → T → (X → ℝ) → ℝ} (h : ∀ i ∈ s, Small I (w i)) : Small I fun t k => ∑ i ∈ s, w i t k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem norm : Small I fun _ (k : X → ℝ) => ‖k‖ := fun δ hδ => by
  refine ⟨1 + δ⁻¹, by positivity, fun _ _ k => ?_⟩
  have h1 := Real.add_one_le_exp (δ * ‖k‖ ^ 2)
  have h2 : 1 ≤ Real.exp (δ * ‖k‖ ^ 2) := Real.one_le_exp (by positivity)
  have h3 : δ⁻¹ * (δ * ‖k‖ ^ 2) = ‖k‖ ^ 2 := by field_simp
  have h4 : δ⁻¹ * (δ * ‖k‖ ^ 2 + 1) ≤ δ⁻¹ * Real.exp (δ * ‖k‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : 0 < δ⁻¹ := by positivity
  rw [abs_norm, add_mul, one_mul]
  nlinarith [sq_nonneg (‖k‖ - 1)]

theorem coord (x : X) : Small I fun _ (k : X → ℝ) => k x := norm.of_le fun _ _ k => by
  rw [abs_norm]
  exact norm_le_pi_norm k x

/-- A function of polynomial growth of a function of the class. -/
theorem poly (hu : Small I u) {q : ℝ → ℝ} {C : ℝ} {p : ℕ} (hq : ∀ x, |q x| ≤ C * (1 + |x|) ^ p) : Small I fun t k => q (u t k) :=
  ((const C).mul (((const 1).add hu.abs).pow p)).of_le fun _ _ _ => (hq _).trans (le_abs_self _)

end Small

/-! ### Matrices that are bounded uniformly -/

/-- `|B_t w| ≤ M |w|` for `t ∈ I`. -/
@[expose] def MatBdd (I : Set T) (B : T → Matrix X X ℝ) (M : ℝ) : Prop := 0 ≤ M ∧ ∀ t ∈ I, ∀ w, ‖B t *ᵥ w‖ ≤ M * ‖w‖

theorem matBdd_of_entries {I : Set T} {B : T → Matrix X X ℝ} (h : ∀ x y, ∃ K, ∀ t ∈ I, |B t x y| ≤ K) : ∃ M, MatBdd I B M := by
  choose K hK using h
  refine ⟨∑ x, ∑ y, |K x y|, by positivity, fun t ht w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_⟩
  rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  have h1 : ∑ y, |K x y| ≤ ∑ x, ∑ y, |K x y| := Finset.single_le_sum (f := fun x => ∑ y, |K x y|) (fun _ _ => by positivity) (Finset.mem_univ x)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [abs_mul]
  exact mul_le_mul ((hK x y t ht).trans (le_abs_self _)) (norm_le_pi_norm w y) (abs_nonneg _) (abs_nonneg _)

theorem matBdd_of_continuousOn [TopologicalSpace T] {I : Set T} (hI : IsCompact I) {B : T → Matrix X X ℝ} (h : ∀ x y, ContinuousOn (fun t => B t x y) I) :
    ∃ M, MatBdd I B M :=
  matBdd_of_entries fun x y => hI.exists_bound_of_continuousOn (h x y)

/-- The function of the noise `w ↦ u_t(k + B_t w)`, for bounded `k`. -/
theorem Small.shift {I : Set T} {u : T → (X → ℝ) → ℝ} (hu : Small I u) {B : T → Matrix X X ℝ} {M : ℝ} (hB : MatBdd I B M) (K : ℝ) :
    Small {p : T × (X → ℝ) | p.1 ∈ I ∧ ‖p.2‖ ≤ K} fun p w => u p.1 (p.2 + B p.1 *ᵥ w) := fun δ hδ => by
  obtain ⟨C, h0, hC⟩ := hu (δ / (2 * (M ^ 2 + 1))) (by positivity)
  refine ⟨C * Real.exp (δ * K ^ 2), by positivity, fun p hp w => (hC _ hp.1 _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
  have hK : 0 ≤ K := (norm_nonneg _).trans hp.2
  have h1 : ‖p.2 + B p.1 *ᵥ w‖ ^ 2 ≤ 2 * K ^ 2 + 2 * (M ^ 2 * ‖w‖ ^ 2) := by
    have h2 : ‖p.2 + B p.1 *ᵥ w‖ ≤ K + M * ‖w‖ := (norm_add_le _ _).trans (add_le_add hp.2 (hB.2 _ hp.1 w))
    nlinarith [norm_nonneg (p.2 + B p.1 *ᵥ w), sq_nonneg (K - M * ‖w‖)]
  have h3 : δ / (2 * (M ^ 2 + 1)) * (2 * K ^ 2 + 2 * (M ^ 2 * ‖w‖ ^ 2)) ≤ δ * K ^ 2 + δ * ‖w‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have a1 : 0 ≤ δ * K ^ 2 * M ^ 2 := by positivity
    have a2 : 0 ≤ δ * ‖w‖ ^ 2 := by positivity
    nlinarith
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3

/-! ### Integrals for the standard law -/

theorem exists_integrable_exp_sq (X : Type*) [Fintype X] : ∃ c : ℝ, 0 < c ∧ Integrable (fun w : X → ℝ => Real.exp (c * ‖w‖ ^ 2)) (stdG X) := by
  classical
  have h := ObsEnergy.isGaussian_centredGaussian (1 : Matrix X X ℝ)
  simp only [centredGaussian_eq_map, CFC.sqrt_one, Matrix.one_mulVec, Measure.map_id'] at h
  exact h.exists_integrable_exp_sq

/-- A family of the class has one integrable bound. -/
theorem Small.bound {I : Set T} {u : T → (X → ℝ) → ℝ} (hu : Small I u) : ∃ g : (X → ℝ) → ℝ, Integrable g (stdG X) ∧ ∀ t ∈ I, ∀ w, |u t w| ≤ g w := by
  obtain ⟨c, hc, hi⟩ := exists_integrable_exp_sq X
  obtain ⟨C, -, hC⟩ := hu c hc
  exact ⟨_, hi.const_mul C, hC⟩

theorem Small.integrable {I : Set T} {u : T → (X → ℝ) → ℝ} (hu : Small I u) {t : T} (ht : t ∈ I) (hm : AEStronglyMeasurable (u t) (stdG X)) :
    Integrable (u t) (stdG X) :=
  let ⟨_, hg, hb⟩ := hu.bound
  hg.mono' hm (ae_of_all _ (hb t ht))

theorem Small.integrable_shift {I : Set T} {u : T → (X → ℝ) → ℝ} (hu : Small I u) {B : T → Matrix X X ℝ} {M : ℝ} (hB : MatBdd I B M) {t : T} (ht : t ∈ I)
    (hm : Measurable (u t)) (k : X → ℝ) : Integrable (fun w => u t (k + B t *ᵥ w)) (stdG X) :=
  (hu.shift hB ‖k‖).integrable (t := (t, k)) ⟨ht, le_rfl⟩ (hm.comp ((measurable_mulVec (B t)).const_add k)).aestronglyMeasurable

/-- The Gaussian means `∫ u_t(k + B_t w)` belong to the class. -/
theorem Small.mean {I : Set T} {u : T → (X → ℝ) → ℝ} (hu : Small I u) {B : T → Matrix X X ℝ} {M : ℝ} (hB : MatBdd I B M) :
    Small I fun t k => ∫ w, u t (k + B t *ᵥ w) ∂stdG X := fun δ hδ => by
  obtain ⟨c, hc, hi⟩ := exists_integrable_exp_sq X
  set η := min (δ / 2) (c / (2 * (M ^ 2 + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨C, h0, hC⟩ := hu η hη0
  have hI : 0 ≤ ∫ w : X → ℝ, Real.exp (c * ‖w‖ ^ 2) ∂stdG X := integral_nonneg fun w => (Real.exp_pos _).le
  refine ⟨C * ∫ w : X → ℝ, Real.exp (c * ‖w‖ ^ 2) ∂stdG X, mul_nonneg h0 hI, fun t ht k => ?_⟩
  have hE : ∫ w : X → ℝ, C * Real.exp (δ * ‖k‖ ^ 2) * Real.exp (c * ‖w‖ ^ 2) ∂stdG X =
      (C * ∫ w : X → ℝ, Real.exp (c * ‖w‖ ^ 2) ∂stdG X) * Real.exp (δ * ‖k‖ ^ 2) := by
    rw [integral_const_mul]
    ring
  rw [← hE]
  change ‖∫ w, u t (k + B t *ᵥ w) ∂stdG X‖ ≤ _
  refine norm_integral_le_of_norm_le (hi.const_mul (C * Real.exp (δ * ‖k‖ ^ 2))) (ae_of_all _ fun w => ?_)
  refine (hC t ht _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
  have h1 : ‖k + B t *ᵥ w‖ ^ 2 ≤ 2 * ‖k‖ ^ 2 + 2 * (M ^ 2 * ‖w‖ ^ 2) := by
    have h2 : ‖k + B t *ᵥ w‖ ≤ ‖k‖ + M * ‖w‖ := (norm_add_le _ _).trans (add_le_add_right (hB.2 _ ht w) _)
    nlinarith [norm_nonneg (k + B t *ᵥ w), sq_nonneg (‖k‖ - M * ‖w‖)]
  have h3 : η * (2 * ‖k‖ ^ 2) ≤ δ * ‖k‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (δ / 2) (c / (2 * (M ^ 2 + 1)))) (by positivity : 0 ≤ 2 * ‖k‖ ^ 2)
    linarith
  have h4 : η * (2 * (M ^ 2 * ‖w‖ ^ 2)) ≤ c * ‖w‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (c / (2 * (M ^ 2 + 1)))) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ c * ‖w‖ ^ 2 := by positivity
    nlinarith
  calc η * ‖k + B t *ᵥ w‖ ^ 2 ≤ η * (2 * ‖k‖ ^ 2 + 2 * (M ^ 2 * ‖w‖ ^ 2)) := mul_le_mul_of_nonneg_left h1 hη0.le
    _ ≤ _ := by linarith

/-- **Continuity of Gaussian means** in the function, the point and the root of the covariance. -/
theorem continuousOn_mean [TopologicalSpace T] [FirstCountableTopology T] {I : Set T} {u : T → (X → ℝ) → ℝ} (hu : Small I u)
    (hc : ContinuousOn (Function.uncurry u) (I ×ˢ univ)) {B : T → Matrix X X ℝ} {M : ℝ} (hB : MatBdd I B M) (hBc : ∀ x y, ContinuousOn (fun t => B t x y) I) :
    ContinuousOn (fun p : T × (X → ℝ) => ∫ w, u p.1 (p.2 + B p.1 *ᵥ w) ∂stdG X) (I ×ˢ univ) := by
  rintro ⟨t₀, k₀⟩ ⟨ht₀, -⟩
  obtain ⟨g, hg, hb⟩ := (hu.shift hB (‖k₀‖ + 1)).bound
  have hs (t : T) (ht : t ∈ I) : Continuous (u t) :=
    continuousOn_univ.1 (hc.comp (f := fun k : X → ℝ => (t, k)) (by fun_prop) fun k _ => ⟨ht, mem_univ _⟩)
  have hmem : ∀ᶠ p : T × (X → ℝ) in 𝓝[I ×ˢ univ] (t₀, k₀), p.1 ∈ I ∧ ‖p.2‖ ≤ ‖k₀‖ + 1 := by
    have h1 : ∀ᶠ p : T × (X → ℝ) in 𝓝 (t₀, k₀), ‖p.2‖ < ‖k₀‖ + 1 := (continuous_snd.norm.tendsto (t₀, k₀)).eventually (gt_mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with p hp h using ⟨hp.1, h.le⟩
  refine continuousWithinAt_of_dominated (hmem.mono fun p hp => ?_) (hmem.mono fun p hp => ae_of_all _ (hb p hp)) hg (ae_of_all _ fun w => ?_)
  · exact ((hs p.1 hp.1).comp (continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id))).aestronglyMeasurable
  · have h1 : ContinuousWithinAt (fun p : T × (X → ℝ) => (p.1, p.2 + B p.1 *ᵥ w)) (I ×ˢ univ) (t₀, k₀) := by
      refine continuousWithinAt_fst.prodMk (continuousWithinAt_snd.add (continuousWithinAt_pi.2 fun x => ?_))
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finsetSum _ fun y _ => Tendsto.mul_const _ ?_
      exact ContinuousWithinAt.comp (g := fun t => B t x y) (f := Prod.fst) (t := I) (x := (t₀, k₀)) (hBc x y t₀ ht₀) continuousWithinAt_fst fun p hp => hp.1
    exact ContinuousWithinAt.comp (g := Function.uncurry u) (f := fun p : T × (X → ℝ) => (p.1, p.2 + B p.1 *ᵥ w)) (t := I ×ˢ univ) (hc _ ⟨ht₀, mem_univ _⟩) h1
      fun p hp => ⟨hp.1, mem_univ _⟩

end Phi44Eps.Proofs.Scale
