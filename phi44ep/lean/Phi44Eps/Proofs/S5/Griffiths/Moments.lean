module

public import Phi44Eps.Statements.S5.FieldStatements
public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.Ginibre.Griffiths
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The inequalities of Griffiths and nonnegative fields

Paper `paper/phi44eps.tex`, lines 780–799 (the first two claims of Lemma 5.1) and line 958. The signs come from the inequalities of Griffiths for even single-spin measures,
in a field `h ≥ 0`.

* `griffithsInequalities_ferroLaw`: the moments and the covariances of products are nonnegative.
* `spinMoment_mono_matrix_field`: the moments increase with `J` and `h`. Along the segment from `(J, h)` to `(J', h')` the derivative of a moment is a sum of covariances
  of products, with nonnegative coefficients. For `g = ∞` nothing is assumed on the diagonal, since `φ(x)² = b` there.
* `spinMoment_top_rescale`: in the Ising model the parameter `c²b` is the parameter `b` with the matrix `c²J`, the field `ch` and the spins multiplied by `c`. This gives
  the monotonicity in `b`. The entries of `c²J` on the diagonal may be smaller than those of `J`; so the diagonal must be free in the step before.
* `correlationInequalitiesGriffiths`, `nonnegativeField`: the targets.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X]

/-! ### Products of spins -/

private theorem expBounded_spin (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  linarith [Real.add_one_le_exp (1 * ∑ y, |φ y|)]

private theorem expBounded_spinProd {ι : Type*} (s : Finset ι) (x : ι → X) : ExpBounded fun φ : X → ℝ => ∏ i ∈ s, φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expBounded_const (X := X) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact expBounded_mul (expBounded_spin _) ih

private theorem memLp_two_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {F : (X → ℝ) → ℝ} (hF : Continuous F)
    (hb : ExpBounded F) : MemLp F 2 (ferroLaw g b J h) := by
  rw [memLp_two_iff_integrable_sq hF.aestronglyMeasurable]
  simp_rw [pow_two]
  exact integrable_ferroLaw hg b J h (hF.mul hF) (expBounded_mul hb hb)

private theorem expMoments_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : HasExpMoments (ferroLaw g b J h) := by
  refine ⟨isProbabilityMeasure_ferroLaw hg b J h, fun s C => integrable_ferroLaw hg b J h (by fun_prop) ⟨|C| + 1, fun φ => ?_⟩⟩
  have hs : ∑ x ∈ s, |φ x| ≤ ∑ x, |φ x| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ => abs_nonneg _
  have h0 : 0 ≤ ∑ x ∈ s, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  rw [Real.abs_exp]
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg C]))
  calc C * ∑ x ∈ s, |φ x| ≤ |C| * ∑ x ∈ s, |φ x| := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ (|C| + 1) * ∑ x, |φ x| := mul_le_mul (by linarith) hs h0 (by positivity)

/-! ### Signs of moments and covariances -/

/-- The inequalities of Griffiths for a finite ferromagnet in a field `h ≥ 0`. -/
theorem griffithsInequalities_ferroLaw {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} {h : X → ℝ}
    (hJ : IsFerromagnetic J) (hh : ∀ x, 0 ≤ h x) : GriffithsInequalities (ferroLaw g b J h) := by
  intro m n x y
  have hm : HasSpinMoments (fun _ : X => singleSpin g b) J h := fun k z =>
    integrable_mul_exp_ferroExponent hg b J h (by fun_prop) (expBounded_spinProd Finset.univ z)
  obtain ⟨h1, h2⟩ := evenSpinGriffiths X (fun _ => singleSpin g b) J h (isEvenSpin_singleSpin g b) hJ hh hm m n x y
  have hZ := integral_exp_ferroExponent_pos hg b J h
  refine ⟨?_, ?_⟩
  · rw [spinMoment, integral_ferroLaw hg]
    exact div_nonneg h1 hZ.le
  · rw [covariance_ferroLaw hg b J h (by fun_prop) (expBounded_spinProd _ x) (by fun_prop) (expBounded_spinProd _ y),
      integral_ferroLaw hg, integral_ferroLaw hg, integral_ferroLaw hg, div_mul_div_comm, sub_nonneg, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
    simp only [one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 hZ.le
    unfold ferroRef at h3 ⊢
    linarith

/-- In the Ising model `φ(x)² = b` almost surely. -/
private theorem sq_spin_ae_eq {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    (fun φ : X → ℝ => φ x * φ x) =ᵐ[ferroLaw ⊤ b J h] fun _ => b := by
  have h1 : ∀ᵐ s ∂singleSpin ⊤ b, s * s = b := by
    rw [singleSpin_top, ae_add_measure_iff]
    constructor <;> rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))] <;> simp [Real.mul_self_sqrt hb.le]
  have h2 : ∀ᵐ φ ∂ferroRef ⊤ b X, φ x * φ x = b := (Measure.tendsto_eval_ae_ae (μ := fun _ : X => singleSpin ⊤ b) (i := x)).eventually h1
  rw [ferroLaw, ferroMeasure_eq]
  exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_eq h2

private theorem covariance_eq_zero_of_ae_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : Ω → ℝ} {c : ℝ}
    (hG : G =ᵐ[μ] fun _ => c) : cov[F, G; μ] = 0 := by
  rw [← covariance_const_right (X := F) (μ := μ) c, covariance, covariance, integral_congr_ae hG]
  exact integral_congr_ae (hG.mono fun ω hω => by simp only [hω])

/-- The covariance of a product of spins with `½⟨φ,Dφ⟩ + ⟨k,φ⟩` is nonnegative for `D ≥ 0` and `k ≥ 0`. For `g = ∞` the diagonal of `D` is free. -/
private theorem covariance_ferroExponent_nonneg {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J D : Matrix X X ℝ}
    {h k : X → ℝ} (hJ : IsFerromagnetic J) (hh : ∀ x, 0 ≤ h x) (hD : ∀ x y, x ≠ y → 0 ≤ D x y) (hD' : g ≠ ⊤ → ∀ x, 0 ≤ D x x)
    (hk : ∀ x, 0 ≤ k x) {m : ℕ} (z : Fin m → X) :
    0 ≤ cov[fun φ => ∏ i, φ (z i), ferroExponent D k; ferroLaw g b J h] := by
  have hg := hgb.1
  have hP := isProbabilityMeasure_ferroLaw hg b J h
  have hG := griffithsInequalities_ferroLaw hg b hJ hh
  have hF : MemLp (fun φ : X → ℝ => ∏ i, φ (z i)) 2 (ferroLaw g b J h) :=
    memLp_two_ferroLaw hg b J h (by fun_prop) (expBounded_spinProd _ z)
  have hL1 : ∀ x, MemLp (fun φ : X → ℝ => k x * φ x) 2 (ferroLaw g b J h) := fun x =>
    (memLp_two_ferroLaw hg b J h (continuous_apply x) (expBounded_spin x)).const_mul _
  have hL2 : ∀ x y, MemLp (fun φ : X → ℝ => D x y / 2 * (φ x * φ y)) 2 (ferroLaw g b J h) := fun x y =>
    (memLp_two_ferroLaw hg b J h (by fun_prop) (expBounded_mul (expBounded_spin x) (expBounded_spin y))).const_mul _
  have hE : ferroExponent D k = (fun φ : X → ℝ => ∑ x, ∑ y, D x y / 2 * (φ x * φ y)) + fun φ => ∑ x, k x * φ x := by
    funext φ
    simp only [ferroExponent, Pi.add_apply, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hE, covariance_add_right hF (memLp_finsetSum _ fun x _ => memLp_finsetSum _ fun y _ => hL2 x y) (memLp_finsetSum _ fun x _ => hL1 x),
    covariance_fun_sum_right (fun x => memLp_finsetSum _ fun y _ => hL2 x y) hF, covariance_fun_sum_right hL1 hF]
  refine add_nonneg (Finset.sum_nonneg fun x _ => ?_) (Finset.sum_nonneg fun x _ => ?_)
  · rw [covariance_fun_sum_right (hL2 x) hF]
    refine Finset.sum_nonneg fun y _ => ?_
    rw [covariance_const_mul_right]
    have h2 : 0 ≤ cov[fun φ => ∏ i, φ (z i), fun φ => φ x * φ y; ferroLaw g b J h] := by
      simpa [Fin.prod_univ_two] using (hG m 2 z ![x, y]).2
    by_cases hxy : x = y
    · subst hxy
      by_cases htop : g = ⊤
      · subst htop
        rw [covariance_eq_zero_of_ae_const (sq_spin_ae_eq (hgb.2 rfl) J h x), mul_zero]
      · exact mul_nonneg (div_nonneg (hD' htop x) zero_le_two) h2
    · exact mul_nonneg (div_nonneg (hD x y hxy) zero_le_two) h2
  · rw [covariance_const_mul_right]
    have h1 : 0 ≤ cov[fun φ => ∏ i, φ (z i), fun φ => φ x; ferroLaw g b J h] := by
      simpa using (hG m 1 z ![x]).2
    exact mul_nonneg (hk x) h1

/-! ### Monotonicity -/

/-- The moments increase with the matrix and the field, at fixed `b`. For `g = ∞` the diagonals of `J` and `J'` are arbitrary. -/
theorem spinMoment_mono_matrix_field {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J J' : Matrix X X ℝ} {h h' : X → ℝ}
    (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hh : ∀ x, 0 ≤ h x) (hle : ∀ x y, x ≠ y → J x y ≤ J' x y)
    (hdiag : g ≠ ⊤ → ∀ x, J x x ≤ J' x x) (hhh : ∀ x, h x ≤ h' x) {m : ℕ} (z : Fin m → X) :
    spinMoment (ferroLaw g b J h) Finset.univ z ≤ spinMoment (ferroLaw g b J' h') Finset.univ z := by
  let A : ℝ → Matrix X X ℝ := fun s => J + s • (J' - J)
  let k : ℝ → X → ℝ := fun s => h + s • (h' - h)
  let f : ℝ → ℝ := fun s => ∫ φ, ∏ i, φ (z i) ∂ferroLaw g b (A s) (k s)
  have hd : ∀ s, HasDerivAt f (cov[fun φ => ∏ i, φ (z i), ferroExponent (J' - J) (h' - h); ferroLaw g b (A s) (k s)]) s := fun s =>
    ferroLawDerivative X g b A k (J' - J) (h' - h) s hgb
      (fun x y => by simpa [A] using ((hasDerivAt_id s).mul_const ((J' - J) x y)).const_add (J x y))
      (fun x => by simpa [k] using ((hasDerivAt_id s).mul_const ((h' - h) x)).const_add (h x))
      _ (by fun_prop) (expBounded_spinProd _ z)
  have hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsFerromagnetic (A s) := fun s hs => by
    refine ⟨hJ.1.add ((hJ'.1.sub hJ.1).smul s), fun x y hxy => ?_⟩
    have := mul_nonneg hs.1 (sub_nonneg.mpr (hle x y hxy))
    simpa [A] using add_nonneg (hJ.2 x y hxy) this
  have hk : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ k s x := fun s hs x => by
    simpa [k] using add_nonneg (hh x) (mul_nonneg hs.1 (sub_nonneg.mpr (hhh x)))
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hd s).deriv]
    exact covariance_ferroExponent_nonneg hgb (hA s hs') (hk s hs') (fun x y hxy => sub_nonneg.mpr (hle x y hxy))
      (fun hg x => sub_nonneg.mpr (hdiag hg x)) (fun x => sub_nonneg.mpr (hhh x)) z
  have key := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [f, A, k, spinMoment] using key

/-- For `g < ∞` the law does not read `b`. -/
private theorem ferroLaw_congr_param {g : ℝ≥0∞} (hg : g ≠ ⊤) (b b' : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ferroLaw g b J h = ferroLaw g b' J h := by
  simp [ferroLaw, ferroPartition, ferroMeasure, singleSpin, hg]

private theorem ferroRef_top_rescale {c : ℝ} (hc : 0 ≤ c) (b : ℝ) : ferroRef ⊤ (c ^ 2 * b) X = (ferroRef ⊤ b X).map fun φ x => c * φ x := by
  have h1 : (singleSpin ⊤ b).map (fun s => c * s) = singleSpin ⊤ (c ^ 2 * b) := by
    have hm : Measurable fun s : ℝ => c * s := by fun_prop
    rw [singleSpin_top, singleSpin_top, Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc, mul_neg]
  have h2 : ∀ _ : X, SigmaFinite ((singleSpin ⊤ b).map fun s => c * s) := fun _ => h1 ▸ inferInstance
  unfold ferroRef
  rw [Measure.pi_map_pi (μ := fun _ : X => singleSpin ⊤ b) (f := fun _ s => c * s) (hμ := h2) fun _ => by fun_prop]
  simp only [h1]

private theorem ferroExponent_rescale (c : ℝ) (J : Matrix X X ℝ) (h φ : X → ℝ) :
    ferroExponent J h (fun x => c * φ x) = ferroExponent (c ^ 2 • J) (c • h) φ := by
  simp only [ferroExponent, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · exact Finset.sum_congr rfl fun x _ => by ring

/-- The Ising model with the parameter `c²b` is the one with `b`, the matrix `c²J`, the field `ch` and the spins multiplied by `c`. -/
theorem spinMoment_top_rescale {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {m : ℕ} (z : Fin m → X) :
    spinMoment (ferroLaw ⊤ (c ^ 2 * b) J h) Finset.univ z = c ^ m * spinMoment (ferroLaw ⊤ b (c ^ 2 • J) (c • h)) Finset.univ z := by
  have hm : AEMeasurable (fun (φ : X → ℝ) x => c * φ x) (ferroRef ⊤ b X) :=
    (show Continuous fun (φ : X → ℝ) x => c * φ x by fun_prop).aemeasurable
  have hcE := (continuous_ferroExponent J h).rexp
  rw [spinMoment, spinMoment, integral_ferroLaw ENNReal.zero_lt_top, integral_ferroLaw ENNReal.zero_lt_top, ferroRef_top_rescale hc,
    integral_map hm (by fun_prop), integral_map hm hcE.aestronglyMeasurable, ← mul_div_assoc, ← integral_const_mul]
  simp only [ferroExponent_rescale, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- The moments of a finite ferromagnet in a field `h ≥ 0` increase with `b`, `J` and `h`. -/
theorem spinMoment_mono {X : Type} [Fintype X] {g : ℝ≥0∞} {b b' : ℝ} (hgb : IsFerroParam g b) {J J' : Matrix X X ℝ} {h h' : X → ℝ}
    (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hh : ∀ x, 0 ≤ h x) (hbb : b ≤ b') (hle : ∀ x y, J x y ≤ J' x y)
    (hhh : ∀ x, h x ≤ h' x) {m : ℕ} (z : Fin m → X) :
    spinMoment (ferroLaw g b J h) Finset.univ z ≤ spinMoment (ferroLaw g b' J' h') Finset.univ z := by
  by_cases hg : g = ⊤
  · subst hg
    have hb : 0 < b := hgb.2 rfl
    have hgb' : IsFerroParam ⊤ b' := ⟨hgb.1, fun _ => hb.trans_le hbb⟩
    refine le_trans ?_ (spinMoment_mono_matrix_field hgb' hJ hJ' hh (fun x y _ => hle x y) (fun _ x => hle x x) hhh z)
    set c : ℝ := √(b' / b) with hc
    have hc1 : 1 ≤ c := Real.one_le_sqrt.mpr ((one_le_div hb).mpr hbb)
    have hc0 : 0 ≤ c := zero_le_one.trans hc1
    have hcb : c ^ 2 * b = b' := by
      rw [hc, Real.sq_sqrt (div_nonneg (hb.le.trans hbb) hb.le), div_mul_cancel₀ _ hb.ne']
    have hJc : IsFerromagnetic (c ^ 2 • J) := ⟨hJ.1.smul _, fun x y hxy => mul_nonneg (sq_nonneg c) (hJ.2 x y hxy)⟩
    have hhc : ∀ x, 0 ≤ (c • h) x := fun x => mul_nonneg hc0 (hh x)
    rw [← hcb, spinMoment_top_rescale hc0]
    refine le_trans ?_ (le_mul_of_one_le_left (griffithsInequalities_ferroLaw hgb.1 b hJc hhc m m z z).1 (one_le_pow₀ hc1))
    exact spinMoment_mono_matrix_field hgb hJ hJc hh (fun x y hxy => le_mul_of_one_le_left (hJ.2 x y hxy) (one_le_pow₀ hc1))
      (fun hne => absurd rfl hne) (fun x => le_mul_of_one_le_left (hh x) hc1) z
  · rw [ferroLaw_congr_param hg b' b]
    exact spinMoment_mono_matrix_field hgb hJ hJ' hh (fun x y _ => hle x y) (fun _ x => hle x x) hhh z

/-! ### The targets -/

/-- **Lemma 5.1**, part 1: at zero field the moments are nonnegative and increase with the interaction, and products of spins are positively correlated. -/
theorem correlationInequalitiesGriffiths : Phi44Eps.CorrelationInequalities.partGriffiths.Stmt := fun _ _ _ =>
  ⟨fun b J hgb hJ => ⟨expMoments_ferroLaw hgb.1 b J 0, griffithsInequalities_ferroLaw hgb.1 b hJ fun _ => le_rfl⟩,
    fun _ x _ _ _ _ hgb hJ hJ' hbb hle => spinMoment_mono hgb hJ hJ' (fun _ => le_rfl) hbb hle (fun _ => le_rfl) x⟩

/-- **Nonnegative fields** (line 958): the same in a field `h ≥ 0`, and the moments increase with `h` too. -/
theorem nonnegativeField : Phi44Eps.NonnegativeField.Stmt := fun _ _ _ b J h hgb hJ hh =>
  ⟨expMoments_ferroLaw hgb.1 b J h, griffithsInequalities_ferroLaw hgb.1 b hJ hh,
    fun _ _ _ hJ' hbb hle hhh _ x => spinMoment_mono hgb hJ hJ' hh hbb hle hhh x⟩

end Phi44Eps.Proofs
