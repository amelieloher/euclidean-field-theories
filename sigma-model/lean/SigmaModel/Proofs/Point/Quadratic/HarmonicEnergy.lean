module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Identities
public import SigmaModel.Proofs.Bg.Sphere.Calculus.GradientRotation
public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Defs.Spin.Amplitude

/-! One-site harmonic energy for the closed gradient, as used at L7748 and L7800. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.PointQuadratic

open Bg

private noncomputable def harmonicTest {ι : Type*} [DecidableEq ι] {n l : ℕ}
    (H : Amb n → Tensor n l) (hH : ContDiff ℝ (⊤ : ℕ∞) H) (x : ι) (i : Fin l → Fin n) :
    LocalFun ι n where
  sites := {x}
  toFun u := (H (u ⟨x, Finset.mem_singleton_self x⟩) i : ℝ)
  smooth := Complex.ofRealCLM.contDiff.comp
    ((show Tensor n l →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp
      (hH.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({x} : Finset ι) => Amb n)
        ⟨x, Finset.mem_singleton_self x⟩).contDiff))

private theorem harmonicTest_rot {ι : Type*} [DecidableEq ι] {n l : ℕ}
    (H : Amb n → Tensor n l) (hH : ContDiff ℝ (⊤ : ℕ∞) H) (x : ι) (i : Fin l → Fin n)
    (q : Config ι n) (a : RotPlane n) :
    let F := harmonicTest H hH x i
    let z : F.sites := ⟨x, Finset.mem_singleton_self x⟩
    rotDeriv z (planeGenerator a) F.toFun (fun y => (q y : Amb n)) =
      ((fderiv ℝ H (q x : Amb n) (planeGenerator a (q x : Amb n))) i : ℝ) := by
  dsimp only
  let F := harmonicTest H hH x i
  let z : F.sites := ⟨x, Finset.mem_singleton_self x⟩
  let p : (F.sites → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj z
  let c : Tensor n l →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  let u : F.sites → Amb n := fun y => q y
  change fderiv ℝ (c ∘ H ∘ p) u (siteGenerator z (planeGenerator a) u) = _
  have hd : DifferentiableAt ℝ H (p u) := (hH.differentiable (by simp)).differentiableAt
  rw [fderiv_comp u c.differentiableAt (hd.comp u p.differentiableAt),
    fderiv_comp u hd p.differentiableAt, c.fderiv, p.fderiv]
  simp [p, c, siteGenerator, u, z]

private theorem harmonicTest_site_energy {ι : Type*} [DecidableEq ι] {n l : ℕ}
    (H : Amb n → Tensor n l) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (henergy : ∀ q : Sph n,
      (∑ a : RotPlane n, ‖fderiv ℝ H (q : Amb n) (planeGenerator a q)‖ ^ 2) =
        spinEigenvalue n l) (x : ι) (q : Config ι n) (y : ι) :
    (∑ i, ‖(harmonicTest H hH x i).grad q y‖ ^ 2) =
      if y = x then spinEigenvalue n l else 0 := by
  classical
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl]
    have hgrad (i : Fin l → Fin n) :
        ‖(harmonicTest H hH x i).grad q x‖ ^ 2 =
          ∑ a : RotPlane n,
          ‖((fderiv ℝ H (q x : Amb n) (planeGenerator a (q x : Amb n))) i : ℂ)‖ ^ 2 := by
      let F := harmonicTest H hH x i
      let z : F.sites := ⟨x, Finset.mem_singleton_self x⟩
      rw [(GradientRotation.proof.{0, _}.2 n F q z).2]
      exact Finset.sum_congr rfl fun a _ => by rw [harmonicTest_rot]
    simp_rw [hgrad, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using henergy (q x)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    have hn : y ∉ (harmonicTest H hH x i).sites := by simpa [harmonicTest] using h
    have hz : (harmonicTest H hH x i).grad q y = 0 := by
      ext j
      simp [LocalFun.grad, LocalFun.ambGrad, hn]
    simp [hz]

/-- At any one site of a finite spin product, the normalized tensor's harmonic components
belong to the closed gradient graph, with total energy equal to the spherical eigenvalue. -/
theorem harmonicL2_energy {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n l : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ] (x : ι) :
    ∃ d : (Fin l → Fin n) → FormL2 μ,
      (∀ i, WithLp.toLp 2 (harmonicL2 μ l x i, d i) ∈ gradGraph μ) ∧
      (∑ i, ‖d i‖ ^ 2) = spinEigenvalue n l := by
  classical
  obtain ⟨P, c, hc⟩ := Harmonics.proof n l hn
  let H := spinHarmonic P c
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := (HarmonicIdentities.proof n l hn P c hc).1
  have he (q : Sph n) :
      (∑ a : RotPlane n, ‖fderiv ℝ H (q : Amb n) (planeGenerator a q)‖ ^ 2) =
        spinEigenvalue n l :=
    ((HarmonicIdentities.proof n l hn P c hc).2.2.2.1 q).2
  let F := harmonicTest H hH x
  let g (i : Fin l → Fin n) (p : Config ι n × ι) := (F i).grad p.1 p.2
  have hnonneg : 0 ≤ spinEigenvalue n l := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold spinEigenvalue
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hsum (p : Config ι n × ι) :
      (∑ i, ‖g i p‖ ^ 2) = if p.2 = x then spinEigenvalue n l else 0 :=
    harmonicTest_site_energy H hH he x p.1 p.2
  have hg (i : Fin l → Fin n) : MemLp (g i) 2 (μ.prod Measure.count) := by
    have hm : Measurable (g i) :=
      measurable_from_prod_countable_left fun y =>
        (ModelClosable.continuous_grad (F i) y).measurable
    refine MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt (spinEigenvalue n l))
      (Filter.Eventually.of_forall fun p => ?_)
    have hle : ‖g i p‖ ^ 2 ≤ spinEigenvalue n l := calc
      _ ≤ ∑ j, ‖g j p‖ ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := by rw [hsum]; split <;> simp_all
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rwa [Real.sq_sqrt hnonneg])
  let d (i : Fin l → Fin n) := (hg i).toLp (g i)
  refine ⟨d, ?_, ?_⟩
  · intro i
    apply Submodule.le_topologicalClosure _ (Submodule.subset_span _)
    refine ⟨F i, ?_, (hg i).coeFn_toLp⟩
    filter_upwards [(memLp_harmonic μ l x i).coeFn_toLp] with q hq
    change (harmonicL2 μ l x i : Config ι n → ℂ) q = _
    rw [harmonicL2, hq]
    simp [F, harmonicTest, LocalFun.val, H, (HarmonicDefs.proof n l P c hc).2 (q x)]
  · have hi (i : Fin l → Fin n) :
        Integrable (fun p => ‖g i p‖ ^ 2) (μ.prod Measure.count) :=
      (memLp_two_iff_integrable_sq_norm (hg i).aestronglyMeasurable).mp (hg i)
    simp_rw [PointDual.lp_norm_sq_eq_integral (d _) ((hg _).coeFn_toLp)]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    rw [integral_prod _ (integrable_finsetSum _ fun i _ => hi i)]
    simp_rw [hsum]
    simp [integral_count]

end SigmaModel.PointQuadratic

