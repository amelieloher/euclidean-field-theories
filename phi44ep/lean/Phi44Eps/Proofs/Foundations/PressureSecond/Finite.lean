module

public import Phi44Eps.Proofs.Foundations.Pressure.Partition
public import Phi44Eps.Proofs.Foundations.PressureSecond.Covariance
public import Phi44Eps.Defs.P1a.Thermodynamics
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Limits.Rows
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The second derivative of the logarithm of the partition function in a finite set

Paper `paper/phi44eps.tex`, lines 324–328. For `g < ∞` the exponent contains `-½λ∑φ²`, so `(log Z)'' = ¼ var(∑φ²)`. For `g = ∞` put `φ = √b σ`; then the exponent is `½ b ⟨σ,J₀σ⟩` with `J₀ = -A`, and
`(log Z)'' = ¼ var(⟨σ,J₀σ⟩) = ¼ b⁻² var(⟨φ,J₀φ⟩)`. Both cases have the form `¼ c ∑ K(x-y) K(u-v) cov(φ(x)φ(y), φ(u)φ(v))` with the kernel `K = slopeKernel ε g` and the number `c = slopeCoef g λ`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PressureSecond

/-- The kernel `K` of the quadratic form that is the derivative of the exponent in the mass, up to the factor `-½` and, for signs, the size of the spins. -/
@[expose] noncomputable def slopeKernel (ε : ℝ) (g : ℝ≥0∞) : Site → ℝ :=
  open Classical in if g = ⊤ then cutInteraction ε 0 ⊤ else fun x => if x = 0 then 1 else 0

/-- `1` for `g < ∞`, and `b⁻²` for the Ising model with `b = -λ`. -/
@[expose] noncomputable def slopeCoef (g : ℝ≥0∞) (lam : ℝ) : ℝ := open Classical in if g = ⊤ then (lam ^ 2)⁻¹ else 1

section General

variable {X : Type} [Fintype X]

private theorem ferroExponent_eq (M : Matrix X X ℝ) (φ : X → ℝ) :
    ferroExponent (-M) 0 φ = ∑ x, ∑ y, -(M x y / 2) * (φ x * φ y) := by
  simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sum_div, Matrix.neg_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The variance of a quadratic form. -/
private theorem covariance_ferroExponent {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (M : Matrix X X ℝ) :
    cov[ferroExponent (-M) 0, ferroExponent (-M) 0; μ] = 1 / 4 * ∑ x, ∑ y, ∑ u, ∑ v, M x y * M u v * pairCov μ x y u v := by
  have hP := hμ.1
  have hL (x y : X) : MemLp (fun φ : X → ℝ => -(M x y / 2) * (φ x * φ y)) 2 μ := by
    have h := FreeInequalities.memLp_prod hμ univ ![x, y]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h.const_mul _
  have hL' (x : X) : MemLp (fun φ : X → ℝ => ∑ y, -(M x y / 2) * (φ x * φ y)) 2 μ := memLp_finsetSum _ fun y _ => hL x y
  have e : ferroExponent (-M) 0 = fun φ => ∑ x, ∑ y, -(M x y / 2) * (φ x * φ y) := funext (ferroExponent_eq M)
  rw [e, covariance_fun_sum_fun_sum hL' hL', mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h1 (u : X) : cov[fun φ : X → ℝ => ∑ y, -(M x y / 2) * (φ x * φ y), fun φ => ∑ v, -(M u v / 2) * (φ u * φ v); μ] =
      ∑ y, ∑ v, 1 / 4 * (M x y * M u v * pairCov μ x y u v) := by
    rw [covariance_fun_sum_fun_sum (hL x) (hL u)]
    refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_mul_mul hμ]
    ring
  simp only [h1, mul_sum]
  exact sum_comm

/-- The first two derivatives of `log Z` along a line of matrices with the slope `-M`. -/
private theorem hasDerivAt_log_partition {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : ℝ → Matrix X X ℝ} {M : Matrix X X ℝ}
    (hJ : ∀ s x y, HasDerivAt (fun s => J s x y) (-M x y) s) {s : ℝ} (hF : IsFerromagnetic (J s)) :
    HasDerivAt (fun s => Real.log (ferroPartition g b (J s) 0).toReal) (∫ φ, ferroExponent (-M) 0 φ ∂ferroLaw g b (J s) 0) s ∧
    HasDerivAt (fun s => ∫ φ, ferroExponent (-M) 0 φ ∂ferroLaw g b (J s) 0)
      (1 / 4 * ∑ x, ∑ y, ∑ u, ∑ v, M x y * M u v * pairCov (ferroLaw g b (J s) 0) x y u v) s := by
  have hg := hgb.1
  have hh (x : X) : HasDerivAt (fun _ : ℝ => (0 : X → ℝ) x) ((0 : X → ℝ) x) s := hasDerivAt_const _ _
  constructor
  · have h1 := hasDerivAt_integral_mul_exp hg b (h := fun _ => 0) (J' := -M) (hJ s) hh (F := fun _ => 1) continuous_const (expBounded_const 1)
    simp only [one_mul] at h1
    have h2 := h1.log (integral_exp_ferroExponent_pos hg b (J s) 0).ne'
    rw [integral_ferroLaw hg]
    refine h2.congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [ferroPartition_eq_ofReal hg, ENNReal.toReal_ofReal (integral_exp_ferroExponent_pos hg b (J r) 0).le]
  · have h1 := ferroLawDerivative X g b J (fun _ => 0) (-M) 0 s hgb (hJ s) hh _ (continuous_ferroExponent (-M) 0) (expBounded_ferroExponent (-M) 0)
    rwa [covariance_ferroExponent ((correlationInequalitiesGriffiths X g).1 b _ hgb hF).1] at h1

/-! ### Signs: the size of the spins, and the diagonal -/

private theorem ferroRef_rescale {c : ℝ} (hc : 0 ≤ c) : ferroRef ⊤ (c ^ 2) X = (ferroRef ⊤ 1 X).map fun φ x => c * φ x := by
  have h1 : (singleSpin ⊤ 1).map (fun s => c * s) = singleSpin ⊤ (c ^ 2) := by
    have hm : Measurable fun s : ℝ => c * s := by fun_prop
    rw [singleSpin_top, singleSpin_top, Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm, Real.sqrt_one, Real.sqrt_sq hc, mul_neg, mul_one]
  have h2 : ∀ _ : X, SigmaFinite ((singleSpin ⊤ 1).map fun s => c * s) := fun _ => h1 ▸ inferInstance
  unfold ferroRef
  rw [Measure.pi_map_pi (μ := fun _ : X => singleSpin ⊤ 1) (f := fun _ s => c * s) (hμ := h2) fun _ => by fun_prop]
  simp only [h1]

private theorem ferroPartition_top {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) : ferroPartition ⊤ b J 0 = ferroPartition ⊤ 1 (b • J) 0 := by
  have hs := Real.sq_sqrt hb.le
  have hm : AEMeasurable (fun (φ : X → ℝ) x => √b * φ x) (ferroRef ⊤ 1 X) := (show Continuous fun (φ : X → ℝ) x => √b * φ x by fun_prop).aemeasurable
  rw [ferroPartition_eq_ofReal ENNReal.zero_lt_top, ferroPartition_eq_ofReal ENNReal.zero_lt_top]
  conv_lhs => rw [← hs]
  rw [ferroRef_rescale (Real.sqrt_nonneg b), integral_map hm (continuous_ferroExponent J 0).rexp.aestronglyMeasurable]
  congr 2
  funext φ
  congr 1
  simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  calc J x y * (√b * φ x) * (√b * φ y) = √b ^ 2 * J x y * φ x * φ y := by ring
    _ = _ := by rw [hs]

private theorem pairCov_top {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (x y u v : X) :
    pairCov (ferroLaw ⊤ 1 (b • J) 0) x y u v = (b ^ 2)⁻¹ * pairCov (ferroLaw ⊤ b J 0) x y u v := by
  have hs := Real.sq_sqrt hb.le
  have h {m : ℕ} (z : Fin m → X) := spinMoment_top_rescale (Real.sqrt_nonneg b) 1 J 0 z
  simp only [mul_one, hs, smul_zero] at h
  have h4 : √b ^ 4 = b ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hs]
  rw [pairCov, pairCov, h, h, h, h4, hs]
  field_simp

/-- The law of signs does not read the diagonal of the matrix. -/
private theorem pairCov_top_congr {b : ℝ} (hb : 0 < b) {J J' : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (h : ∀ x y, x ≠ y → J x y = J' x y)
    (x y u v : X) : pairCov (ferroLaw ⊤ b J 0) x y u v = pairCov (ferroLaw ⊤ b J' 0) x y u v := by
  have hgb : IsFerroParam ⊤ b := ⟨ENNReal.zero_lt_top, fun _ => hb⟩
  have e {m : ℕ} (z : Fin m → X) : spinMoment (ferroLaw ⊤ b J 0) univ z = spinMoment (ferroLaw ⊤ b J' 0) univ z :=
    le_antisymm
      (spinMoment_mono_matrix_field hgb hJ hJ' (fun _ => le_rfl) (fun x y hxy => (h x y hxy).le) (fun h => absurd rfl h) (fun _ => le_rfl) z)
      (spinMoment_mono_matrix_field hgb hJ' hJ (fun _ => le_rfl) (fun x y hxy => (h x y hxy).ge) (fun h => absurd rfl h) (fun _ => le_rfl) z)
  rw [pairCov, pairCov, e, e, e]

/-- For `g < ∞` nothing reads `b`. -/
private theorem ferroPartition_congr {g : ℝ≥0∞} (hg : g ≠ ⊤) (b b' : ℝ) (J : Matrix X X ℝ) : ferroPartition g b J 0 = ferroPartition g b' J 0 := by
  simp [ferroPartition, ferroMeasure, singleSpin, hg]

private theorem ferroLaw_congr {g : ℝ≥0∞} (hg : g ≠ ⊤) (b b' : ℝ) (J : Matrix X X ℝ) : ferroLaw g b J 0 = ferroLaw g b' J 0 := by
  simp [ferroLaw, ferroPartition, ferroMeasure, singleSpin, hg]

end General

/-! ### The interaction of the paper -/

/-- **The second derivative of `log Z` in a finite set** is `¼ c ∑ K(x-y) K(u-v) cov(φ(x)φ(y), φ(u)φ(v))`. -/
theorem exists_hasDerivAt_logPartition {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} (Λ : Finset Site) :
    ∃ F' : ℝ → ℝ, ∀ lam, IsFerroParam g (-lam) →
      HasDerivAt (fun l => Pressure.logPartition g (-l) (pressureKernel ε g l 0) 0 Λ) (F' lam) lam ∧
      HasDerivAt F' (slopeCoef g lam / 4 * ∑ x : Λ, ∑ y : Λ, ∑ u : Λ, ∑ v : Λ,
        slopeKernel ε g (x - y) * slopeKernel ε g (u - v) * pairCov (cutBoxLaw ε g lam ⊤ Λ) x y u v) lam := by
  classical
  have hF (l : ℝ) : IsFerromagnetic (kernelMatrix (cutInteraction ε l ⊤) Λ) :=
    isFerromagnetic_kernelMatrix (Limits.isInteractionKernel_cutInteraction hε l ENNReal.zero_lt_top) Λ
  have hK (l : ℝ) : interactionKernel ε l 0 = cutInteraction ε l ⊤ := by simp [cutInteraction, cutKernelTop]
  simp only [cutBoxLaw, pairCov_boxLaw_coe]
  by_cases hg : g = ⊤
  · subst hg
    set J₀ := kernelMatrix (cutInteraction ε 0 ⊤) Λ with hJ₀
    have hJ (s : ℝ) (x y : Λ) : HasDerivAt (fun s : ℝ => ((-s) • J₀) x y) (-J₀ x y) s := by
      simpa using (hasDerivAt_neg s).mul_const (J₀ x y)
    refine ⟨fun l => ∫ φ, ferroExponent (-J₀) 0 φ ∂ferroLaw ⊤ 1 ((-l) • J₀) 0, fun lam hgb => ?_⟩
    have hb := hgb.2 rfl
    have hfm : IsFerromagnetic ((-lam) • J₀) := ⟨(hF 0).1.smul _, fun x y hxy => mul_nonneg hb.le ((hF 0).2 x y hxy)⟩
    obtain ⟨h1, h2⟩ := hasDerivAt_log_partition (g := ⊤) (b := 1) ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩ hJ hfm
    refine ⟨h1.congr_of_eventuallyEq ?_, h2.congr_deriv ?_⟩
    · filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds (neg_pos.1 hb)] with l hl
      have h3 := ferroPartition_top (neg_pos.2 hl) J₀
      simp only [Pressure.logPartition, pressureKernel, ite_true, hK]
      rw [← h3]
      rfl
    · have hoff (x y : Λ) (hxy : x ≠ y) : J₀ x y = kernelMatrix (cutInteraction ε lam ⊤) Λ x y := by
        have h0 : (x : Site) - y ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
        simp only [hJ₀, kernelMatrix, Limits.cutInteraction_add ε lam, h0, ite_false, sub_zero]
      simp only [pairCov_top hb, slopeCoef, slopeKernel, ite_true, mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [pairCov_top_congr hb (hF 0) (hF lam) hoff]
      simp only [hJ₀, kernelMatrix, neg_sq]
      ring
  · set M : Matrix Λ Λ ℝ := kernelMatrix (slopeKernel ε g) Λ with hM
    have hJ (s : ℝ) (x y : Λ) : HasDerivAt (fun s : ℝ => kernelMatrix (cutInteraction ε s ⊤) Λ x y) (-M x y) s := by
      have e : (fun s : ℝ => kernelMatrix (cutInteraction ε s ⊤) Λ x y) = fun s => cutInteraction ε 0 ⊤ (x - y) - if (x : Site) - y = 0 then s else 0 :=
        funext fun s => Limits.cutInteraction_add ε s ⊤ _
      rw [e]
      simp only [hM, kernelMatrix, slopeKernel, hg, ite_false]
      split_ifs
      · exact (hasDerivAt_id s).const_sub _
      · simpa using hasDerivAt_const s (cutInteraction ε 0 ⊤ (x - y) - 0)
    refine ⟨fun l => ∫ φ, ferroExponent (-M) 0 φ ∂ferroLaw g 0 (kernelMatrix (cutInteraction ε l ⊤) Λ) 0, fun lam hgb => ?_⟩
    obtain ⟨h1, h2⟩ := hasDerivAt_log_partition (g := g) (b := 0) ⟨hgb.1, fun h => absurd h hg⟩ hJ (hF lam)
    refine ⟨h1.congr_of_eventuallyEq (.of_forall fun l => ?_), h2.congr_deriv ?_⟩
    · simp only [Pressure.logPartition, pressureKernel, hg, ite_false, hK]
      rw [← ferroPartition_congr hg (-l) 0]
      rfl
    · rw [ferroLaw_congr hg 0 (-lam)]
      simp only [slopeCoef, hg, ite_false]
      rfl

end Phi44Eps.Proofs.PressureSecond
