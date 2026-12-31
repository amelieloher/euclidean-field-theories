module

public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Sec06.OneStep.Representation
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Sec06.OneStep.Projected
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
Adjoints of individual normalized trial profiles and of the truncated polynomial.
The measures use half-open representatives.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.OneStep

private theorem projected_map (h5 : Foundations.ProjectedPositionVariation.Stmt)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {n : ℕ} (ν : PositionMeasures n) :
    IsProjectedMeasure l (ν.map (projectPositions l)) := by
  let p := projectPositions l (n := n)
  obtain ⟨hp, hi, _⟩ := h5.1 l hl hlt n
  ext S hS
  change ((ν.map p).map p) S = (ν.map p) S
  rw [VectorMeasure.map_apply _ hp hS, VectorMeasure.map_apply _ hp (hp hS),
    VectorMeasure.map_apply _ hp hS]
  exact congrArg ν (Set.ext fun X => by
    change p (p X) ∈ S ↔ p X ∈ S
    rw [show p (p X) = p X from hi X])

public theorem scaledProfile_adjoint (h5 : Foundations.ProjectedPositionVariation.Stmt)
    {l l' : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (hl' : 0 < l') (hlt' : l' < ⊤)
    (η : Mollifier) (d s scale : ℝ) (hs : 0 < s) (D : ℕ → ℝ)
    (hW : ∀ j, Measurable (periodize l' (trialProfile η d (D j))))
    (hB : ∀ j, ∃ B, ∀ x, |periodize l' (trialProfile η d (D j)) x| ≤ B)
    (n q : ℕ) :
    ∃ G : PositionMeasures (n+2*q) →ₗ[ℝ] PositionMeasures n,
      (∀ ν, IsProjectedMeasure l (G ν)) ∧
      ∀ ν f, Measurable f → IsPeriodicTest l f → (∃ B : ℝ, ∀ X, |f X| ≤ B) →
        integrateSigned (G ν) f = integrateSigned ν (fun X =>
          profileTrialTest η d l' s D (fun Z => f (fun j => scale • Z j)) q 1 0
            (fun j => scale⁻¹ • X j)) := by
  let a (Z : Fin n → Plane) := fun j => scale • Z j
  let b (Z : Fin (n+2*q) → Plane) := ((1 : ℝ), fun j => scale⁻¹ • Z j)
  have ha : Measurable a := by fun_prop
  have hb : Measurable b := by fun_prop
  obtain ⟨κ, ρ, hκ, hρ, hr⟩ :=
    Trial.OneStep.profileTrialTest_represented η d hl' hlt' hs zero_le_one D hW hB n q 0
  let κ' := (κ.comap b hb).map a
  let ρ' := (ρ.comap b hb).map a
  let G := kernelPush κ' - kernelPush ρ'
  let p := projectPositions l (n := n)
  let pL : PositionMeasures n →ₗ[ℝ] PositionMeasures n := VectorMeasure.mapₗ p
  refine ⟨pL.comp G, fun ν => projected_map h5 hl hlt (G ν), ?_⟩
  intro ν f hf hfp hBf
  obtain ⟨R,hR⟩ := hBf
  have hp := (h5.1 l hl hlt n).1
  change integrateSigned ((G ν).map p) f = _
  rw [signedIntegral_map_bdd _ hp hf hR]
  rw [show (fun X => f (p X)) = f from funext (projection_test h5 hl hlt hfp)]
  change integrateSigned (kernelPush κ' ν - kernelPush ρ' ν) f = _
  rw [show integrateSigned (kernelPush κ' ν - kernelPush ρ' ν) f =
      integrateSigned (kernelPush κ' ν) f - integrateSigned (kernelPush ρ' ν) f from
        VectorMeasure.integral_sub_vectorMeasure
          (signedIntegrable_bdd _ hf hR) (signedIntegrable_bdd _ hf hR),
    kernelPush_integral _ _ hf hR, kernelPush_integral _ _ hf hR]
  have hpt (X : Fin (n+2*q) → Plane) :
      profileTrialTest η d l' s D (fun Z => f (a Z)) q 1 0 (b X).2 =
        (∫ Z, f Z ∂κ' X) - ∫ Z, f Z ∂ρ' X := by
    have hh := hr (fun Z => f (a Z)) (hf.comp ha) ⟨R, fun Z => hR (a Z)⟩ (b X)
    dsimp only [b, Prod.fst, Prod.snd] at hh
    rw [max_eq_right zero_le_one, min_self] at hh
    dsimp only [κ', ρ']
    rw [Kernel.map_apply _ ha, Kernel.map_apply _ ha,
      Kernel.comap_apply, Kernel.comap_apply,
      integral_map ha.aemeasurable hf.aestronglyMeasurable,
      integral_map ha.aemeasurable hf.aestronglyMeasurable]
    exact hh
  change _ = integrateSigned ν (fun X => profileTrialTest η d l' s D (fun Z => f (a Z))
    q 1 0 (b X).2)
  simp_rw [hpt]
  have hI (ρ : Kernel (Fin (n+2*q) → Plane) (Fin n → Plane)) [IsFiniteKernel ρ] :
      ν.Integrable (fun X => ∫ Z, f Z ∂ρ X) := by
    refine signedIntegrable_bdd _ hf.stronglyMeasurable.integral_kernel.measurable
      (B := (1 + |R|) * ρ.bound.toReal) ?_
    intro X
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun Z => (Real.norm_eq_abs (f Z)).trans_le
        ((hR Z).trans ((le_abs_self R).trans (le_add_of_nonneg_left zero_le_one))))).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ρ.bound_ne_top
        (ρ.measure_le_bound X Set.univ)) (by positivity))
  exact (VectorMeasure.integral_sub (hI κ') (hI ρ')).symm

public theorem coefficient_adjoint (h5 : Foundations.ProjectedPositionVariation.Stmt)
    {l l' : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (hl' : 0 < l') (hlt' : l' < ⊤)
    (η : Mollifier) (d s scale : ℝ) (hs : 0 < s) (D : ℕ → ℝ)
    (hW : ∀ j, Measurable (periodize l' (trialProfile η d (D j))))
    (hB : ∀ j, ∃ B, ∀ x, |periodize l' (trialProfile η d (D j)) x| ≤ B)
    (m : ℕ) (b : ℕ → ℕ → ℝ) :
    ∃ F : (a : ℕ) → PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m,
      (∀ a ν, IsProjectedMeasure l (F a ν)) ∧
      ∀ a ν f, Measurable f → IsPeriodicTest l f → (∃ B : ℝ, ∀ X, |f X| ≤ B) →
        integrateSigned (F a ν) f = ∑ q : Fin (a+1), b q a *
          integrateSigned ν (fun X => profileTrialTest η d l' s D
            (fun Z => f (fun j => scale • Z j)) q 1 0
            (fun j => scale⁻¹ • X (Fin.castLE (by omega) j))) := by
  classical
  choose G hG hGa using scaledProfile_adjoint h5 hl hlt hl' hlt' η d s scale hs D hW hB m
  let e (a : ℕ) (q : Fin (a+1)) (X : Fin (m+2*a) → Plane) (i : Fin (m+2*q)) :=
    X (Fin.castLE (by omega) i)
  have he (a : ℕ) (q : Fin (a+1)) : Measurable (e a q) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let M (a : ℕ) (q : Fin (a+1)) : PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures (m+2*q) :=
    VectorMeasure.mapₗ (e a q)
  let F (a : ℕ) : PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m :=
    ∑ q : Fin (a+1), b q a • ((G q).comp (M a q))
  have hsum (a : ℕ) (ν : PositionMeasures (m+2*a)) :
      F a ν = ∑ q : Fin (a+1), b q a • G q (ν.map (e a q)) := by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, M,
      VectorMeasure.mapₗ_apply]
  refine ⟨F, ?_, ?_⟩
  · intro a ν
    change (F a ν).map (projectPositions l) = F a ν
    rw [hsum]
    change (VectorMeasure.mapₗ (projectPositions l) : PositionMeasures m →ₗ[ℝ] PositionMeasures m)
      (∑ q : Fin (a+1), b q a • G q (ν.map (e a q))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [map_smul]
      exact congrArg (fun w : PositionMeasures m => b q a • w) (hG q (ν.map (e a q)))
  · intro a ν f hf hfp hBf
    obtain ⟨R,hR⟩ := hBf
    rw [hsum]
    unfold integrateSigned
    rw [VectorMeasure.integral_finsetSum_vectorMeasure
      (fun (q : Fin (a+1)) _ => signedIntegrable_bdd (b q a • G q (ν.map (e a q))) hf hR)]
    apply Finset.sum_congr rfl
    intro q _
    rw [VectorMeasure.integral_smul_vectorMeasure]
    change b q a * integrateSigned (G q (ν.map (e a q))) f = _
    rw [hGa q _ f hf hfp ⟨R,hR⟩]
    congr 1
    let H (X : Fin (m+2*q) → Plane) :=
      profileTrialTest η d l' s D (fun Z => f (fun j => scale • Z j)) q 1 0
        (fun j => scale⁻¹ • X j)
    change integrateSigned (ν.map (e a q)) H = _
    have hb : Measurable (fun X : Fin (m+2*q) → Plane => ((1 : ℝ), fun j => scale⁻¹ • X j)) := by
      fun_prop
    obtain ⟨κ,ρ,hκ,hρ,hr⟩ :=
      Trial.OneStep.profileTrialTest_represented η d hl' hlt' hs zero_le_one D hW hB m q 0
    let g (Z : Fin m → Plane) := f (fun j => scale • Z j)
    have hg : Measurable g := hf.comp (by fun_prop)
    have hRg (Z : Fin m → Plane) : |g Z| ≤ R := hR _
    have hrep (X : Fin (m+2*q) → Plane) :
        H X = (∫ Z, g Z ∂κ (1, fun j => scale⁻¹ • X j)) -
          ∫ Z, g Z ∂ρ (1, fun j => scale⁻¹ • X j) := by
      have hh := hr g hg ⟨R,hRg⟩ (1,fun j => scale⁻¹ • X j)
      simpa only [min_self, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), H] using hh
    have hm : Measurable H := by
      rw [funext hrep]
      exact (hg.stronglyMeasurable.integral_kernel.measurable.comp hb).sub
        (hg.stronglyMeasurable.integral_kernel.measurable.comp hb)
    have hBd (κ' : Kernel (ℝ × (Fin (m+2*q) → Plane)) (Fin m → Plane)) [IsFiniteKernel κ'] :
        ∀ x, |∫ Z, g Z ∂κ' x| ≤ (1+|R|)*κ'.bound.toReal := by
      intro x
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun Z => (Real.norm_eq_abs (g Z)).trans_le
          ((hRg Z).trans (by linarith only [le_abs_self R])))).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono κ'.bound_ne_top
          (κ'.measure_le_bound x Set.univ)) (by positivity))
    have hBd' (X : Fin (m+2*q) → Plane) : |H X| ≤ (1+|R|)*κ.bound.toReal + (1+|R|)*ρ.bound.toReal := by
      rw [hrep]
      exact (abs_sub _ _).trans (add_le_add (hBd κ _) (hBd ρ _))
    exact signedIntegral_map_bdd ν (he a q) hm hBd'

end KPZ.OneStep
