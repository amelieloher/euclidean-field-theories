module

public import Phi44Eps.Defs.S9.Chain
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Basic

/-!
# Linear reductions of the noise of the observations

Paper `paper/phi44eps.tex`, lines 2981–2992. Let `(ζ_u)` be a Gaussian noise of fields on a finite set. For a fixed length `r` the proof of Lemma 9.7 uses the processes
`ζ_u - A_u ζ_r` with matrices `A_u`: for `A_u = 1` this is the noise of the finer observations, and for `A_u = D_{u,R} D_{r,R}⁻¹` the noise of the coarse observations given `h_r`.
Here are their covariances (`cov_reduced`), that they are jointly Gaussian, and that two families of them are independent if their covariances vanish (`indepFun_reduced`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.Chain

variable {X Ω : Type} [Fintype X] [MeasurableSpace Ω] {P : Measure Ω}

/-- `ζ_u - A ζ_r`. -/
@[expose] def reduced (A : Matrix X X ℝ) (r : ℝ) (ζ : ℝ → Ω → X → ℝ) (u : ℝ) (ω : Ω) (x : X) : ℝ := ζ u ω x - ∑ y, A x y * ζ r ω y

variable {S : Set ℝ} {C : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ} {r : ℝ}

/-- The variables `(ζ_u - A ζ_r)(x)`, for any family of `u`, `A` and `x`, are jointly Gaussian. -/
theorem isGaussianProcess_reduced (h : IsGaussianNoise S C ζ P) (hr : r ∈ S) {T : Type} (A : T → Matrix X X ℝ) (u : T → S) (x : T → X) :
    IsGaussianProcess (fun t ω => reduced (A t) r ζ (u t) ω (x t)) P := by
  classical
  refine h.gaussian.of_isGaussianProcess fun t => ?_
  let I : Finset (S × X) := insert (u t, x t) (Finset.univ.image fun y => ((⟨r, hr⟩ : S), y))
  have h1 : (u t, x t) ∈ I := Finset.mem_insert_self _ _
  have h2 (y : X) : ((⟨r, hr⟩ : S), y) ∈ I := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  let p (i : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  refine ⟨I, p ⟨_, h1⟩ - ∑ y, A t (x t) y • p ⟨_, h2 y⟩, fun ω => ?_⟩
  simp [reduced, p]

omit [Fintype X] in
private theorem memLp_noise (h : IsGaussianNoise S C ζ P) (hr : r ∈ S) (x : X) : MemLp (fun ω => ζ r ω x) 2 P :=
  (h.gaussian.hasGaussianLaw_eval ((⟨r, hr⟩ : S), x)).memLp_two

theorem integral_reduced (h : IsGaussianNoise S C ζ P) (hr : r ∈ S) (A : Matrix X X ℝ) {u : ℝ} (hu : u ∈ S) (x : X) :
    ∫ ω, reduced A r ζ u ω x ∂P = 0 := by
  have hP := h.gaussian.isProbabilityMeasure
  have hi {v : ℝ} (hv : v ∈ S) (y : X) : Integrable (fun ω => ζ v ω y) P := (memLp_noise h hv y).integrable one_le_two
  unfold reduced
  rw [integral_sub (hi hu x) (integrable_finsetSum _ fun y _ => (hi hr y).const_mul _), integral_finsetSum _ fun y _ => (hi hr y).const_mul _, h.mean_zero u hu]
  simp [integral_const_mul, h.mean_zero r hr]

/-- The covariance of `ζ_u - A ζ_r` and `ζ_v - B ζ_r`. -/
theorem cov_reduced (h : IsGaussianNoise S C ζ P) (hr : r ∈ S) (A B : Matrix X X ℝ) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (x y : X) :
    cov[fun ω => reduced A r ζ u ω x, fun ω => reduced B r ζ v ω y; P] =
      (Matrix.of (C u v) - Matrix.of (C u r) * Bᵀ - A * Matrix.of (C r v) + A * Matrix.of (C r r) * Bᵀ) x y := by
  have hP := h.gaussian.isProbabilityMeasure
  have hs (A : Matrix X X ℝ) (x z : X) : MemLp (fun ω => A x z * ζ r ω z) 2 P := (memLp_noise h hr z).const_mul _
  have hS (A : Matrix X X ℝ) (x : X) : MemLp (fun ω => ∑ z, A x z * ζ r ω z) 2 P := memLp_finsetSum _ fun z _ => hs A x z
  unfold reduced
  rw [covariance_fun_sub_fun_sub (memLp_noise h hu x) (hS A x) (memLp_noise h hv y) (hS B y), h.covariance u hu v hv,
    covariance_fun_sum_right (hs B y) (memLp_noise h hu x), covariance_fun_sum_left (hs A x) (memLp_noise h hv y), covariance_fun_sum_left (hs A x) (hS B y)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h.covariance u hu r hr, h.covariance r hr v hv, covariance_fun_sum_right (hs B y) (memLp_noise h hr _),
    h.covariance r hr r hr, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  congr 1
  · congr 2
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

/-- Two families `(ζ_u - A_u ζ_r)_{u ∈ U}` and `(ζ_v - B_v ζ_r)_{v ∈ V}` are independent if their covariances vanish. -/
theorem indepFun_reduced (h : IsGaussianNoise S C ζ P) (hm : ∀ u ∈ S, Measurable (ζ u)) (hr : r ∈ S) {U V : Set ℝ} (hU : U ⊆ S) (hV : V ⊆ S) (A B : ℝ → Matrix X X ℝ)
    (h0 : ∀ u ∈ U, ∀ v ∈ V, Matrix.of (C u v) - Matrix.of (C u r) * (B v)ᵀ - A u * Matrix.of (C r v) + A u * Matrix.of (C r r) * (B v)ᵀ = 0) :
    IndepFun (obsPath (fun u => reduced (A u) r ζ u) U) (obsPath (fun v => reduced (B v) r ζ v) V) P := by
  have hme (A : Matrix X X ℝ) {u : ℝ} (hu : u ∈ S) (x : X) : Measurable fun ω => reduced A r ζ u ω x :=
    ((measurable_pi_apply x).comp (hm u hu)).sub (Finset.measurable_fun_sum _ fun y _ => ((measurable_pi_apply y).comp (hm r hr)).const_mul _)
  let XX : U × X → Ω → ℝ := fun p ω => reduced (A p.1) r ζ p.1 ω p.2
  let YY : V × X → Ω → ℝ := fun p ω => reduced (B p.1) r ζ p.1 ω p.2
  have hG : IsGaussianProcess (Sum.elim XX YY) P := by
    have h1 := isGaussianProcess_reduced h hr (T := (U × X) ⊕ (V × X)) (Sum.elim (fun p => A p.1) fun p => B p.1)
      (Sum.elim (fun p => ⟨p.1, hU p.1.2⟩) fun p => ⟨p.1, hV p.1.2⟩) (Sum.elim (fun p => p.2) fun p => p.2)
    convert! h1 using 1
    funext t
    rcases t with t | t <;> rfl
  have h2 : IndepFun (fun ω p => XX p ω) (fun ω p => YY p ω) P :=
    hG.indepFun_of_covariance_eq_zero (fun p => (hme _ (hU p.1.2) _).aemeasurable) (fun p => (hme _ (hV p.1.2) _).aemeasurable) fun p q => by
      simp only [XX, YY]
      rw [cov_reduced h hr _ _ (hU p.1.2) (hV q.1.2), h0 p.1 p.1.2 q.1 q.1.2]
      rfl
  have hc (W : Set ℝ) : Measurable fun (f : W × X → ℝ) (w : W) (x : X) => f (w, x) :=
    Measurable.of_eval fun w => Measurable.of_eval fun x => measurable_pi_apply _
  exact h2.comp (hc U) (hc V)

omit [Fintype X] in
/-- If `φ` is independent of a pair `(A, B)` of independent variables, then `(φ, A)` is independent of `B`. -/
theorem indepFun_prodMk {E F G : Type} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G] [IsProbabilityMeasure P] {φ : Ω → E} {A : Ω → F} {B : Ω → G}
    (hφ : Measurable φ) (hA : Measurable A) (hB : Measurable B) (h : IndepFun φ (fun ω => (A ω, B ω)) P) (hAB : IndepFun A B P) :
    IndepFun (fun ω => (φ ω, A ω)) B P := by
  have hφA : IndepFun φ A P := h.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hφ.prodMk hA).aemeasurable hB.aemeasurable, hφA.map_prod_eq_prod_map_map hφ.aemeasurable hA.aemeasurable]
  refine (MeasurableEquiv.prodAssoc (α := E) (β := F) (γ := G)).map_measurableEquiv_injective ?_
  rw [Measure.prodAssoc_prod, ← hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable, ← h.map_prod_eq_prod_map_map hφ.aemeasurable (hA.prodMk hB).aemeasurable,
    Measure.map_map (MeasurableEquiv.measurable _) ((hφ.prodMk hA).prodMk hB)]
  rfl

end Phi44Eps.Proofs.Chain
