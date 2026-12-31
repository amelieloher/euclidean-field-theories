module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth superposition on a compact space

Composition with a smooth function is smooth on continuous maps equipped with the supremum
norm. The derivative acts pointwise. Compactness makes the first-order remainder estimate
uniform in the evaluation point.
-/

public section

open Set Metric Filter
open scoped Topology

namespace KPZ.Foundations.Profile

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def applyContinuous :
    C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let f (g : C(K, E →L[ℝ] F)) (x : C(K, E)) : C(K, F) :=
    ⟨fun q => g q (x q), g.continuous.clm_apply x.continuous⟩
  let B : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ f
      (fun _ _ _ => ContinuousMap.ext fun _ => rfl)
      (fun _ _ _ => ContinuousMap.ext fun _ => rfl)
      (fun g x y => ContinuousMap.ext fun q => (g q).map_add (x q) (y q))
      (fun c g x => ContinuousMap.ext fun q => (g q).map_smul c (x q))
  refine LinearMap.mkContinuous₂ (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) B 1 fun g x => ?_
  change ‖f g x‖ ≤ 1 * ‖g‖ * ‖x‖
  rw [one_mul]
  exact (ContinuousMap.norm_le (f g x) (mul_nonneg (norm_nonneg g) (norm_nonneg x))).2 fun q =>
    ((g q).le_opNorm (x q)).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm g q)
        (ContinuousMap.norm_coe_le_norm x q) (norm_nonneg _) (norm_nonneg _))

private theorem applyContinuous_eq (g : C(K, E →L[ℝ] F)) (x : C(K, E)) (q : K) :
    applyContinuous g x q = g q (x q) := rfl

private theorem hasFDerivAt_superposition {φ : E → F} (hφ : ContDiff ℝ 1 φ) (x : C(K, E)) :
    HasFDerivAt
      (fun y : C(K, E) => (⟨φ, hφ.continuous⟩ : C(E, F)).comp y)
      (applyContinuous ((⟨fderiv ℝ φ, hφ.continuous_fderiv (by norm_num)⟩ :
        C(E, E →L[ℝ] F)).comp x)) x := by
  let D := fderiv ℝ φ
  have hD : Continuous D := hφ.continuous_fderiv (by norm_num)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcontinuous : Continuous fun p : C(K, E) × K =>
      ‖D (p.1 p.2) - D (x p.2)‖ :=
    ((hD.comp (continuous_fst.eval continuous_snd)).sub
      (hD.comp (x.continuous.comp continuous_snd))).norm
  have hnear : ∀ᶠ y : C(K, E) in 𝓝 x, ∀ q : K, ‖D (y q) - D (x q)‖ < ε := by
    simpa only [mem_univ, forall_true_left] using
      (isCompact_univ (X := K)).eventually_forall_of_forall_eventually
        (P := fun (y : C(K, E)) q => ‖D (y q) - D (x q)‖ < ε)
        (fun q _ => hcontinuous.continuousAt.eventually_lt tendsto_const_nhds
          (by simpa only [sub_self, norm_zero] using hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  filter_upwards [ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro q
  let G (z : C(K, E)) := φ (z q) - D (x q) (z q)
  have he (z : C(K, E)) :
      HasFDerivAt G ((D (z q) - D (x q)).comp (ContinuousMap.evalCLM ℝ q)) z := by
    have hz := (ContinuousMap.evalCLM ℝ (M := E) q).hasFDerivAt (x := z)
    have hφz := (hφ.differentiable (by norm_num) (z q)).hasFDerivAt.comp z hz
    have hlin := ((D (x q)).comp (ContinuousMap.evalCLM ℝ q)).hasFDerivAt (x := z)
    have heq : (D (z q) - D (x q)).comp (ContinuousMap.evalCLM ℝ q) =
        (D (z q)).comp (ContinuousMap.evalCLM ℝ q) -
          (D (x q)).comp (ContinuousMap.evalCLM ℝ q) :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [heq]
    exact hφz.sub hlin
  have hb (z : C(K, E)) (hz : z ∈ ball x δ) :
      ‖(D (z q) - D (x q)).comp (ContinuousMap.evalCLM ℝ q)‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro w
    calc
      _ ≤ ‖D (z q) - D (x q)‖ * ‖w q‖ := (D (z q) - D (x q)).le_opNorm _
      _ ≤ _ := mul_le_mul (hball z hz q).le (ContinuousMap.norm_coe_le_norm w q)
        (norm_nonneg _) hε.le
  have hbound := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (he z).hasFDerivWithinAt) hb (mem_ball_self hδ) hy
  convert hbound using 1
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    applyContinuous_eq, map_sub, G, D]
  abel_nf

private theorem contDiff_superposition_nat (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {φ : E → F} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ),
      ContDiff ℝ n (fun x : C(K, E) => (⟨φ, hφ.continuous⟩ : C(E, F)).comp x) := by
  induction n with
  | zero =>
      intro F _ _ φ hφ
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
        (hasFDerivAt_superposition (hφ.of_le (by simp)) x : HasFDerivAt _ _ _).continuousAt)
  | succ n ih =>
      intro F _ _ φ hφ
      apply contDiff_succ_iff_hasFDerivAt.2
      have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (by simp)
      refine ⟨fun x => applyContinuous ((⟨fderiv ℝ φ, hd.continuous⟩ :
        C(E, E →L[ℝ] F)).comp x), ?_, fun x => ?_⟩
      · exact applyContinuous.contDiff.comp (ih hd)
      · exact hasFDerivAt_superposition (hφ.of_le (by simp)) x

/-- Smooth scalar or Banach-valued functions act smoothly by composition on continuous
maps with compact source. -/
theorem contDiff_superposition {φ : E → F} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : C(K, E) => (⟨φ, hφ.continuous⟩ : C(E, F)).comp x) :=
  contDiff_infty.2 (fun n => contDiff_superposition_nat n hφ)

end KPZ.Foundations.Profile
