module

public import SigmaModel.Statements.Spin.Expansion
public import SigmaModel.Proofs.Spin.Contraction.HarmonicEquivariance

/-!
# Parity of the harmonic chart coefficients
L3483–L3487. Reflection fixing the pole changes the sign of each tangent
coordinate, and hence multiplies Taylor coefficients of odd order by minus one.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction
open scoped RealInnerProductSpace

private theorem chartPoint_reverse {n : ℕ} (e : Sph n)
    (t σ : ℝ) (z : SpinTangent e) :
    spinChartPoint e (-t) σ z =
      rotSpin ((ℝ ∙ (e : Amb n)).reflection) (spinChartPoint e t σ z) := by
  classical
  let R := (ℝ ∙ (e : Amb n)).reflection
  let w := spinChartClip σ z
  have he : R (e : Amb n) = e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hw : R (w : Amb n) = -(w : Amb n) :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg w.property
  have hgraph : spinGraphChart e ((-t) • w) = R (spinGraphChart e (t • w)) := by
    simp only [spinGraphChart, map_add, map_smul, he, Submodule.coe_smul, hw,
      norm_smul, norm_neg, Real.norm_eq_abs, neg_smul, smul_neg]
    rfl
  have hmem : spinGraphChart e ((-t) • w) ∈ Metric.sphere (0 : Amb n) 1 ↔
      spinGraphChart e (t • w) ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [hgraph, Metric.mem_sphere, Metric.mem_sphere, dist_zero_right, dist_zero_right,
      R.norm_map]
  apply Subtype.ext
  unfold spinChartPoint
  dsimp only [rotSpin]
  change (if h : spinGraphChart e ((-t) • w) ∈ Metric.sphere 0 1 then
      (⟨_, h⟩ : Sph n) else e : Sph n).val =
    R (if h : spinGraphChart e (t • w) ∈ Metric.sphere 0 1 then
      (⟨_, h⟩ : Sph n) else e : Sph n).val
  split_ifs with hn hp hp
  · exact hgraph
  · exact False.elim (hp (hmem.mp hn))
  · exact False.elim (hn (hmem.mpr hp))
  · exact he.symm

private theorem iteratedDeriv_equiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (R : E ≃L[ℝ] E) (f : ℝ → E) (m : ℕ) :
    iteratedDeriv m (R ∘ f) 0 = R (iteratedDeriv m f 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    R.iteratedFDeriv_comp_left]
  rfl

/-- Reflection through the pole axis acts by the parity of the chart Taylor degree. -/
theorem harmonic_jet_reflection {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (e : Sph n) (σ : ℝ) (p : X → ℝ)
    (m : ℕ) (z : X × Fin n → ℝ) :
    let R := (ℝ ∙ (e : Amb n)).reflection
    tensorRot R (spinHarmonicJet (l := l) e σ p m z) =
      (-1 : ℝ) ^ m • spinHarmonicJet (l := l) e σ p m z := by
  intro R
  let T := tensorRotationIsometry (l := l) R
  let U := LinearIsometryEquiv.ofSurjective T
    ((LinearMap.injective_iff_surjective).mp T.injective)
  let f := fun t : ℝ => spinLinear (n := n) l p
    (ambientConfig (spinChartReadAmbient e t σ z))
  have hrev : (fun t => f (-t)) = U ∘ f := by
    funext t
    have hre : spinChartReadAmbient e (-t) σ z =
        rotConfig R (spinChartReadAmbient e t σ z) := by
      funext x
      exact chartPoint_reverse e t σ (spinChartProject e z x)
    change spinLinear l p (ambientConfig (spinChartReadAmbient e (-t) σ z)) =
      tensorRot R (f t)
    rw [hre]
    exact (spinLinear_equivariant (l := l) hn p).2 R _
  have h := congrArg (fun f : ℝ → Tensor n l => iteratedDeriv m f 0) hrev
  have hU := iteratedDeriv_equiv U.toContinuousLinearEquiv f m
  change iteratedDeriv m (U ∘ f) 0 = U (iteratedDeriv m f 0) at hU
  rw [hU, iteratedDeriv_comp_neg] at h
  simp only [neg_zero] at h
  change (-1 : ℝ) ^ m • iteratedDeriv m f 0 = U (iteratedDeriv m f 0) at h
  change U ((m.factorial : ℝ)⁻¹ • iteratedDeriv m f 0) =
    (-1 : ℝ) ^ m • ((m.factorial : ℝ)⁻¹ • iteratedDeriv m f 0)
  rw [map_smul, ← h, smul_comm]

/-- Odd chart coefficients have zero projection onto the harmonic at alignment. -/
theorem harmonic_jet_odd_parallel {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (e : Sph n) (σ : ℝ) (p : X → ℝ)
    (m : ℕ) (hm : Odd m) (z : X × Fin n → ℝ) :
    inner ℝ (spinHarmonicJet (l := l) e σ p m z) (harmonic l (e : Amb n)) = 0 := by
  let R := (ℝ ∙ (e : Amb n)).reflection
  let T := tensorRotationIsometry (l := l) R
  have he : R (e : Amb n) = e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  obtain ⟨P, c, hP⟩ := Harmonics.proof n l hn
  have hfix : T (harmonic l (e : Amb n)) = harmonic l (e : Amb n) := by
    change tensorRot R (harmonic l (e : Amb n)) = harmonic l (e : Amb n)
    rw [← (HarmonicDefs.proof n l P c hP).2 e, ← Harmonics.harmonic_rotate P c hP R, he]
  let A := spinHarmonicJet (l := l) e σ p m z
  have hA : T A = -A := by
    have h := harmonic_jet_reflection (l := l) hn e σ p m z
    change T A = (-1 : ℝ) ^ m • A at h
    rwa [hm.neg_one_pow, neg_one_smul] at h
  have h := T.inner_map_map A (harmonic l (e : Amb n))
  rw [hA, hfix, inner_neg_left] at h
  change inner ℝ A (harmonic l (e : Amb n)) = 0
  linarith

end SigmaModel.SpinSource
