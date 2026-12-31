module

public import KPZ.Proofs.Foundations.Flow.Existence.Data
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The KPZ drift and its time-integrable spatial derivatives

The formula is that of Section 2. Coordinate directions of an
orthonormal basis express its Laplacian and squared gradient, allowing
the product rule to bound its derivatives by the smoothing envelopes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Laplacian

namespace KPZ.Foundations.FlowExistence

private noncomputable def axis : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun _ _

private noncomputable def directionalDeriv (a : Plane) (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x a

private theorem partial_smooth (a : Plane) {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (directionalDeriv a f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_norm (i : Fin 2) {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ j (directionalDeriv (axis i) f) x‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  have H := norm_iteratedFDeriv_clm_apply_const (c := axis i) (x := x)
    (n := j) (hf.fderiv_right (by simp) : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f)).contDiffAt (by simp)
  rwa [axis.orthonormal.norm_eq_one i, one_mul, norm_iteratedFDeriv_fderiv] at H

private theorem partial_twice (a : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Plane) :
    directionalDeriv a (directionalDeriv a f) x = iteratedFDeriv ℝ 2 f x ![a, a] := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    hf.differentiable_iteratedFDeriv (by simp) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [directionalDeriv, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  congr 2

/-- The spatial drift of the integrated KPZ equation. -/
@[expose] public noncomputable def kpzDrift (c : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  ((Δ f) x + ‖fderiv ℝ f x‖ ^ 2 - c) / 2

private theorem drift_sum (c : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    kpzDrift c f = fun x =>
      (∑ i, (directionalDeriv (axis i) (directionalDeriv (axis i) f) x +
        directionalDeriv (axis i) f x * directionalDeriv (axis i) f x)) * (2 : ℝ)⁻¹ - c / 2 := by
  funext x
  rw [kpzDrift, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f axis,
    axis.norm_dual, Finset.sum_add_distrib]
  simp_rw [partial_twice _ hf]
  simp only [directionalDeriv, pow_two]
  ring

public theorem kpzDrift_smooth (c : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (kpzDrift c f) := by
  rw [drift_sum c hf]
  exact ((ContDiff.sum (s := Finset.univ) fun i _ =>
    (partial_smooth _ (partial_smooth _ hf)).add
      ((partial_smooth _ hf).mul (partial_smooth _ hf))).mul contDiff_const).sub contDiff_const

public theorem kpzDrift_periodic (c : ℝ) {l : ℝ≥0∞} {f : Plane → ℝ} (hf : IsPeriodic l f) :
    IsPeriodic l (kpzDrift c f) := by
  intro a ha x
  have hs : (fun y => f (y + a)) = f := funext (hf a ha)
  have he (j : ℕ) : iteratedFDeriv ℝ j f (x + a) = iteratedFDeriv ℝ j f x := by
    rw [← iteratedFDeriv_comp_add_right, hs]
  have hg : fderiv ℝ f (x + a) = fderiv ℝ f x := by
    ext z
    have hz := congrFun (congrArg DFunLike.coe (he 1)) (fun _ => z)
    simpa only [iteratedFDeriv_one_apply] using hz
  simp only [kpzDrift, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f axis,
    hg, he 2]

/-- A Borel process of smooth height sections has a Borel drift with values in continuous maps. -/
public theorem measurable_kpzDrift {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Height}
    (hm : Measurable U) (hs : ∀ ω, ContDiff ℝ (⊤ : ℕ∞) (U ω)) (c : ℝ) :
    Measurable (fun ω => (⟨kpzDrift c (U ω), (kpzDrift_smooth c (hs ω)).continuous⟩ : Height)) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  have hmj (j : ℕ) (z : Fin j → Plane) :
      Measurable (fun ω => iteratedFDeriv ℝ j (U ω) x z) := by
    simp_rw [← spatialJet_apply j (hs _) x]
    exact (continuous_eval_const z).measurable.comp
      ((ContinuousMap.measurable_eval x).comp ((measurable_spatialJet j).comp hm))
  change Measurable (fun ω => kpzDrift c (U ω) x)
  simp only [kpzDrift, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ axis,
    axis.norm_dual]
  have hgrad (i : Fin 2) : Measurable (fun ω => fderiv ℝ (U ω) x (axis i)) := by
    simpa only [iteratedFDeriv_one_apply] using hmj 1 (fun _ => axis i)
  exact (((Finset.measurable_sum _ fun i _ => hmj 2 ![axis i, axis i]).add
    (Finset.measurable_sum _ fun i _ => (hgrad i).pow_const 2)).sub_const c).div_const 2

private theorem norm_iteratedFDeriv_drift_le (c : ℝ) {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) (x : Plane) {A : ℝ} (hA : 1 ≤ A)
    (hb : ∀ k, 1 ≤ k → k ≤ j + 2 → ‖iteratedFDeriv ℝ k f x‖ ≤ A) :
    ‖iteratedFDeriv ℝ j (kpzDrift c f) x‖ ≤
      (1 + ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * A ^ 2 + |c / 2| := by
  let D (i : Fin 2) := directionalDeriv (axis i) f
  let E (i : Fin 2) := directionalDeriv (axis i) (D i)
  let G (i : Fin 2) (z : Plane) := E i z + D i z * D i z
  have hD (i) : ContDiff ℝ (⊤ : ℕ∞) (D i) := partial_smooth _ hf
  have hE (i) : ContDiff ℝ (⊤ : ℕ∞) (E i) := partial_smooth _ (hD i)
  have hG (i) : ContDiff ℝ (⊤ : ℕ∞) (G i) := (hE i).add ((hD i).mul (hD i))
  have hs := ContDiff.sum (s := Finset.univ) fun i _ => hG i
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have h₁ (i) : ‖iteratedFDeriv ℝ j (E i) x‖ ≤ A ^ 2 :=
    (((partial_norm i (hD i) j x).trans (partial_norm i hf (j + 1) x)).trans
      (hb (j + 2) (by omega) le_rfl)).trans (by nlinarith only [hA, sq_nonneg (A - 1)])
  have h₂ (i) : ‖iteratedFDeriv ℝ j (fun z => D i z * D i z) x‖ ≤
      (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * A ^ 2 := by
    refine (norm_iteratedFDeriv_mul_le (hD i) (hD i) x (by simp)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left ((partial_norm i hf k x).trans (hb _ (by omega) (by omega))) (by positivity))
      ((partial_norm i hf (j - k) x).trans (hb _ (by omega) (by omega)))
      (norm_nonneg _) (mul_nonneg (by positivity) hA0)
  have hform : kpzDrift c f = (fun z => (2 : ℝ)⁻¹ • ∑ i, G i z) - fun _ => c / 2 := by
    funext z
    rw [drift_sum c hf]
    exact congrArg (fun w : ℝ => w - c / 2) (mul_comm _ _)
  rw [hform, iteratedFDeriv_sub ((hs.const_smul _).of_le (by simp)) contDiff_const]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · change ‖iteratedFDeriv ℝ j ((2 : ℝ)⁻¹ • (fun z => ∑ i, G i z)) x‖ ≤ _
    have hsj : ContDiff ℝ j (fun z => ∑ i, G i z) := hs.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply hsj.contDiffAt, norm_smul,
      norm_inv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hG i).of_le (by simp)).contDiffAt)]
    let M := (1 + ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * A ^ 2
    have hc (i : Fin 2) : ‖iteratedFDeriv ℝ j (G i) x‖ ≤ M := by
      change ‖iteratedFDeriv ℝ j (E i + fun z => D i z * D i z) x‖ ≤ _
      rw [iteratedFDeriv_add ((hE i).of_le (by simp)) (((hD i).mul (hD i)).of_le (by simp))]
      exact (norm_add_le _ _).trans (by simpa only [M, add_mul, one_mul] using add_le_add (h₁ i) (h₂ i))
    have hsum : ‖∑ i, iteratedFDeriv ℝ j (G i) x‖ ≤ 2 * M := by
      rw [Fin.sum_univ_two]
      exact (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (hc 0) (hc 1))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  · cases j with
    | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, abs_nonneg]

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {s : ℝ} {h : Ω → Height}

public theorem ae_drift_envelopes (h2 : FlowSmoothing.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    (U : InteriorFlow (l := l) P (fun q ω => flow η d v ξ s q (h ω) ω) s)
    {r t : ℝ} (hr : s < r) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ j, ∃ B : ℝ → ℝ, Integrable B (volume.restrict (Icc r t)) ∧
      ∀ᵐ q ∂(volume.restrict (Icc r t)), ∀ x,
        ‖iteratedFDeriv ℝ j (kpzDrift c (U.height (q, ω))) x‖ ≤ B q := by
  let μ : Measure ℝ := volume.restrict (Icc r t)
  have he (k : ℕ) :
      ∀ᵐ ω ∂P, (∫⁻ q, jetSup (k + 1) (U.height (q, ω)) ^ 2 ∂μ) < ⊤ :=
    ae_integrable_jetSup h2 h3 hd hv hdl hlt hξ hper U hr (by omega) 2
  filter_upwards [ae_all_iff.2 he] with ω hω j
  let a (k : ℕ) (q : ℝ) := jetSup (k + 1) (U.height (q, ω)) ^ 2
  let J := Finset.range (j + 2)
  let M := 1 + ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)
  let C (q : ℝ) : ℝ := 1 + ∑ k ∈ J, (a k q).toReal
  let B (q : ℝ) : ℝ := M * C q + |c / 2|
  have hm (k : ℕ) : Measurable (a k) :=
    ((measurable_jetSup (k + 1)).comp
      (U.measurable_height.comp (measurable_id.prodMk measurable_const))).pow_const _
  have hC : Integrable C μ :=
    (integrable_const 1).add (integrable_finsetSum J fun k _ =>
      integrable_toReal_of_lintegral_ne_top (hm k).aemeasurable (hω k).ne)
  refine ⟨B, (hC.const_mul M).add (integrable_const _), ?_⟩
  have ha (k : ℕ) : ∀ᵐ q ∂μ, a k q < ⊤ := ae_lt_top (hm k) (hω k).ne
  filter_upwards [ae_all_iff.2 ha] with q hfin x
  have hC₁ : 1 ≤ C q := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hC₀ : 0 ≤ C q := zero_le_one.trans hC₁
  have hsqrt : (Real.sqrt (C q)) ^ 2 = C q := Real.sq_sqrt hC₀
  have hA : 1 ≤ Real.sqrt (C q) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hC₁
  have hdom (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j + 2) :
      ‖iteratedFDeriv ℝ k (U.height (q, ω)) x‖ ≤ Real.sqrt (C q) := by
    obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [← spatialJet_apply (k + 1) (U.smooth (q, ω))]
    apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
    rw [← sq, ← sq, hsqrt]
    have hle : ‖spatialJet (k + 1) (U.height (q, ω)) x‖ₑ ^ 2 ≤ a k q :=
      pow_le_pow_left' (enorm_spatialJet_le (k + 1) _ _) 2
    have H := ENNReal.toReal_mono (hfin k).ne hle
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at H
    exact H.trans ((Finset.single_le_sum (f := fun k => (a k q).toReal)
      (fun i _ => ENNReal.toReal_nonneg) (Finset.mem_range.mpr (by omega : k < j + 2))).trans
      (le_add_of_nonneg_left zero_le_one))
  simpa only [hsqrt] using norm_iteratedFDeriv_drift_le c (U.smooth (q, ω)) j x hA hdom

end KPZ.Foundations.FlowExistence
