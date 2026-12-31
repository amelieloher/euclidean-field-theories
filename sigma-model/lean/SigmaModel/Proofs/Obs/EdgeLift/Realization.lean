module

public import SigmaModel.Proofs.Obs.EdgeLift.Forms
public import SigmaModel.Proofs.Obs.EdgeLift.Preliminary
public import SigmaModel.Proofs.Bg.Kernels.Resolvent.Coercive
public import SigmaModel.Proofs.Bg.Kernels.Strip.ContourShift
public import SigmaModel.Proofs.Bg.Kernels.Strip.PlaneFourier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fourier realization of edge matrices (EdgeLift, L869–L871)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg Bg.Resolvent Complex MeasureTheory Set
open scoped Matrix

noncomputable def matrixCoefficient (A : Momentum → EdgeMatrix) : EdgeCoef := fun z i j =>
  (planeCoeff (fun p => A (realMomentum p) i j) z).re

theorem continuous_on_real {a B : ℝ} {f : Momentum → ℂ}
    (ha : 0 < a) (hf : StripSymbol a B f) : Continuous fun p => f (realMomentum p) := by
  have h : Continuous realMomentum := continuous_pi fun i =>
    Complex.continuous_ofReal.comp (continuous_apply i)
  exact hf.2.1.continuousOn.comp_continuous h (real_mem_strip ha)

private theorem real_periodic {a B : ℝ} {f : Momentum → ℂ} (hf : StripSymbol a B f) :
    ∀ i (p : Fin 2 → ℝ), f (realMomentum (Function.update p i (p i + 2 * Real.pi))) =
      f (realMomentum p) := by
  intro i p
  rw [show realMomentum (Function.update p i (p i + 2 * Real.pi)) =
      Function.update (realMomentum p) i (realMomentum p i + (2 * Real.pi : ℝ)) by
    ext j
    by_cases hj : j = i
    · subst j
      simp [realMomentum, ofReal_add]
    · simp [realMomentum, Function.update_of_ne hj]]
  exact hf.1 _ _

private theorem coefficient_integrable {a B : ℝ} {f : Momentum → ℂ}
    (ha : 0 < a) (hf : StripSymbol a B f) (x : Lattice) :
    IntegrableOn (fun u : Fin 2 → ℝ =>
      f (realMomentum (fun i => 2 * Real.pi * u i)) *
        latticeWave (-realMomentum (fun i => 2 * Real.pi * u i)) x) unitMomentumCube := by
  have h := (PlaneFourier.proof (fun p => f (realMomentum p)) (continuous_on_real ha hf)
    (real_periodic hf)).1 x
  exact h

theorem coeff_edges_bound (a b : ℝ) (hb : 0 ≤ b) (hba : b < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ B A, 0 ≤ B →
      (∀ i j, StripSymbol a B (fun p => A p i j)) →
      (matrixCoefficient A).DistLe 0 b (C * B) := by
  obtain ⟨C, hC, hd⟩ := StripCoefficientDecay.proof a b hb hba
  refine ⟨4 * C, by positivity, fun B A hB hA S => ?_⟩
  have he (i j : Fin 2) : ∑ z ∈ S, Real.exp (b * euclNorm z) *
      |matrixCoefficient A z i j| ≤ C * B := by
    obtain ⟨_, hs, ht⟩ := hd B hB (fun p => A p i j) (hA i j)
    refine (Finset.sum_le_sum fun z _ => ?_).trans
      ((hs.sum_le_tsum _ (fun _ _ => by positivity)).trans ht)
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (euclNorm_le_size z) hb))
      (abs_re_le_norm _) (abs_nonneg _) (Real.exp_pos _).le
  simp only [Pi.zero_apply, sub_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S)]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  linarith only [he 0 0, he 0 1, he 1 0, he 1 1]

private theorem coeff_sub {a B C : ℝ} {A D : Momentum → EdgeMatrix}
    (ha : 0 < a) (hA : ∀ i j, StripSymbol a B (fun p => A p i j))
    (hD : ∀ i j, StripSymbol a C (fun p => D p i j)) :
    matrixCoefficient (fun p => A p - D p) = fun z i j =>
      matrixCoefficient A z i j - matrixCoefficient D z i j := by
  ext z i j
  unfold matrixCoefficient planeCoeff
  simp only [Matrix.sub_apply, sub_mul]
  exact (congrArg Complex.re (integral_sub (coefficient_integrable ha (hA i j) z)
    (coefficient_integrable ha (hD i j) z))).trans (Complex.sub_re _ _)

theorem coeff_edges_dist (a b : ℝ) (hb : 0 ≤ b) (hba : b < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ B N t A D, 0 ≤ t →
      (∀ i j, StripSymbol a B (fun p => A p i j)) →
      (∀ i j, StripSymbol a N (fun p => D p i j)) →
      (∀ i j, StripSymbol a t (fun p => A p i j - D p i j)) →
      (matrixCoefficient A).DistLe (matrixCoefficient D) b (C * t) := by
  obtain ⟨C, hC, h⟩ := coeff_edges_bound a b hb hba
  refine ⟨C, hC, fun B N t A D ht hA hD hdiff => ?_⟩
  have hd : ∀ i j, StripSymbol a t (fun p => (A p - D p) i j) := hdiff
  simpa only [coeff_sub (hb.trans_lt hba) hA hD, EdgeCoef.DistLe, Pi.zero_apply,
    sub_zero] using h t (fun p => A p - D p) ht hd

theorem coeff_edges_mass {a B : ℝ} {A : Momentum → EdgeMatrix} (ha : 0 < a) (hB : 0 ≤ B)
    (hA : ∀ i j, StripSymbol a B (fun p => A p i j)) (i j : Fin 2) :
    HasSum (fun z => matrixCoefficient A z i j) (A 0 i j).re := by
  let f (p : Fin 2 → ℝ) := A (realMomentum p) i j
  obtain ⟨C, _, hd⟩ := StripCoefficientDecay.proof a 0 le_rfl ha
  have hs : Summable fun x => ‖planeCoeff f x‖ := by
    simpa using (hd B hB (fun p => A p i j) (hA i j)).2.1
  have hf := (PlaneFourier.proof f (continuous_on_real ha (hA i j))
    (real_periodic (hA i j))).2 hs (0 : Fin 2 → ℝ)
  have h0 : realMomentum (0 : Fin 2 → ℝ) = 0 := by ext μ; simp [realMomentum]
  change HasSum (fun x => planeCoeff f x * latticeWave (realMomentum 0) x)
    (A (realMomentum 0) i j) at hf
  simp only [h0, wave_zero_momentum, mul_one] at hf
  exact Complex.reCLM.hasSum hf

private noncomputable def cubeMomentum (u : Fin 2 → ℝ) : Momentum :=
  realMomentum (fun i => 2 * Real.pi * u i)

private theorem compression_coefficient {a B : ℝ} {A : Momentum → EdgeMatrix}
    (ha : 0 < a) (hA : ∀ i j, StripSymbol a B (fun p => A p i j)) (z : Lattice) :
    (planeCoeff (fun p => compression (A (realMomentum p)) (realMomentum p)) z).re =
      formOfEdge (matrixCoefficient A) z := by
  let L (i j : Fin 2) (x : Lattice) (u : Fin 2 → ℝ) :=
    A (cubeMomentum u) i j * latticeWave (-cubeMomentum u) x
  let k (i j : Fin 2) (u : Fin 2 → ℝ) :=
    backward (cubeMomentum u) i * A (cubeMomentum u) i j *
      forward (cubeMomentum u) j * latticeWave (-cubeMomentum u) z
  have hL (i j : Fin 2) (x : Lattice) : IntegrableOn (L i j x) unitMomentumCube :=
    coefficient_integrable ha (hA i j) x
  have he (i j : Fin 2) :
      k i j = fun u => ((L i j (z + unitStep i - unitStep j) u - L i j (z + unitStep i) u) -
        L i j (z - unitStep j) u) + L i j z u := by
    funext u
    have hw : latticeWave (-cubeMomentum u) (-unitStep j) = phase (cubeMomentum u) j := by
      rw [← wave_neg, neg_neg, wave_step]
      rfl
    simp only [k, L, sub_eq_add_neg, wave_add, hw, wave_step, backward, forward, phase]
    ring
  have hK (i j : Fin 2) : IntegrableOn (k i j) unitMomentumCube := by
    rw [he]
    exact (((hL _ _ _).sub (hL _ _ _)).sub (hL _ _ _)).add (hL _ _ _)
  have hentry (i j : Fin 2) : (∫ u in unitMomentumCube, k i j u) =
      planeCoeff (fun q => A (realMomentum q) i j) (z + unitStep i - unitStep j) -
      planeCoeff (fun q => A (realMomentum q) i j) (z + unitStep i) -
      planeCoeff (fun q => A (realMomentum q) i j) (z - unitStep j) +
      planeCoeff (fun q => A (realMomentum q) i j) z := by
    let x := z + unitStep i - unitStep j
    let y := z + unitStep i
    let w := z - unitStep j
    calc
      _ = (∫ u in unitMomentumCube, L i j x u - L i j y u - L i j w u) +
          ∫ u in unitMomentumCube, L i j z u := by
        rw [he]
        exact integral_add (((hL i j x).sub (hL i j y)).sub (hL i j w)) (hL i j z)
      _ = ((∫ u in unitMomentumCube, L i j x u - L i j y u) -
          ∫ u in unitMomentumCube, L i j w u) + ∫ u in unitMomentumCube, L i j z u :=
        congrArg (fun s => s + ∫ u in unitMomentumCube, L i j z u)
          (integral_sub ((hL i j x).sub (hL i j y)) (hL i j w))
      _ = _ := congrArg (fun s => (s - ∫ u in unitMomentumCube, L i j w u) +
        ∫ u in unitMomentumCube, L i j z u) (integral_sub (hL i j x) (hL i j y))
  have hrow (i : Fin 2) : (∫ u in unitMomentumCube, ∑ j, k i j u) =
      ∑ j, ∫ u in unitMomentumCube, k i j u := integral_finsetSum _ (fun j _ => hK i j)
  change (∫ u in unitMomentumCube, (∑ i, ∑ j, backward (cubeMomentum u) i *
    A (cubeMomentum u) i j * forward (cubeMomentum u) j) *
      latticeWave (-cubeMomentum u) z).re = _
  simp only [Finset.sum_mul]
  change (∫ u in unitMomentumCube, ∑ i, ∑ j, k i j u).re = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hK i j))]
  simp only [hrow, hentry, Complex.re_sum, Complex.sub_re, Complex.add_re]
  rfl

theorem coeff_edges_form {a B : ℝ} {A : Momentum → EdgeMatrix} {κ : Lattice → ℝ}
    (ha : 0 < a) (hA : ∀ i j, StripSymbol a B (fun p => A p i j))
    (hw : planeCoeff (fun p => waveSymbol κ (realMomentum p)) = fun x => (κ x : ℂ))
    (hcomp : ∀ p : Fin 2 → ℝ, compression (A (realMomentum p)) (realMomentum p) =
      waveSymbol κ (realMomentum p)) : formOfEdge (matrixCoefficient A) = κ := by
  ext z
  rw [← compression_coefficient ha hA, show (fun p : Fin 2 → ℝ =>
    compression (A (realMomentum p)) (realMomentum p)) = _ from funext hcomp, hw]
  exact Complex.ofReal_re _

private noncomputable def edgeTest (S : Finset (EdgeOf Lattice)) (h : EdgeOf Lattice → ℝ)
    (p : Fin 2 → ℝ) (i : Fin 2) : ℂ :=
  ∑ e ∈ S, if e.2 = i then (h e : ℂ) * latticeWave (-realMomentum p) e.1 else 0

private theorem edgeTest_quad (A : EdgeMatrix) (S : Finset (EdgeOf Lattice))
    (h : EdgeOf Lattice → ℝ) (p : Fin 2 → ℝ) :
    reQuad A (edgeTest S h p) = (∑ e ∈ S, ∑ f ∈ S,
      (h e : ℂ) * (A e.2 f.2 * latticeWave (-realMomentum p) (f.1 - e.1)) * (h f : ℂ)).re := by
  have he (e : EdgeOf Lattice) :
      star (latticeWave (-realMomentum p) e.1) = latticeWave (realMomentum p) e.1 := by
    rw [wave_neg, wave_real_star, neg_neg]
  unfold reQuad
  congr 1
  simp only [edgeTest, Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))) (t := S)]
  rw [Finset.sum_comm (s := S) (t := S)]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_eq_single e.2]
  · rw [Finset.sum_eq_single f.2]
    · simp only [ite_true, star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, he, sub_eq_add_neg, wave_add, ← wave_neg, neg_neg]
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem edgeTest_integral {a B : ℝ} {A : Momentum → EdgeMatrix} (ha : 0 < a)
    (hA : ∀ i j, StripSymbol a B (fun p => A p i j)) (S : Finset (EdgeOf Lattice))
    (h : EdgeOf Lattice → ℝ) :
    IntegrableOn (fun u : Fin 2 → ℝ =>
      reQuad (A (cubeMomentum u)) (edgeTest S h (fun i => 2 * Real.pi * u i)))
        unitMomentumCube ∧
    (∫ u in unitMomentumCube,
      reQuad (A (cubeMomentum u)) (edgeTest S h (fun i => 2 * Real.pi * u i))) =
        ∑ e ∈ S, ∑ f ∈ S, h e * edgeKer (matrixCoefficient A) e f * h f := by
  let k (e f : EdgeOf Lattice) (u : Fin 2 → ℝ) :=
    A (cubeMomentum u) e.2 f.2 * latticeWave (-cubeMomentum u) (f.1 - e.1)
  have hk (e f : EdgeOf Lattice) : IntegrableOn (k e f) unitMomentumCube :=
    coefficient_integrable ha (hA e.2 f.2) (f.1 - e.1)
  have hpair (e f : EdgeOf Lattice) : IntegrableOn (fun u => h e * (k e f u).re * h f)
      unitMomentumCube := ((hk e f).re.const_mul _).mul_const _
  have heq (u : Fin 2 → ℝ) : reQuad (A (cubeMomentum u))
      (edgeTest S h (fun i => 2 * Real.pi * u i)) =
      ∑ e ∈ S, ∑ f ∈ S, h e * (k e f u).re * h f := by
    rw [edgeTest_quad]
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.re_mul_ofReal, k, cubeMomentum]
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun e _ => integrable_finsetSum _ (fun f _ => hpair e f)), ?_⟩
  rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun f _ => hpair e f))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ (fun f _ => hpair e f)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_mul_const, integral_const_mul]
  have hRe : (∫ u in unitMomentumCube, (k e f u).re) =
      (∫ u in unitMomentumCube, k e f u).re := integral_re (hk e f)
  rw [hRe]
  rfl

theorem coeff_identity : matrixCoefficient (fun _ => (1 : EdgeMatrix)) = edgeScalar 1 := by
  classical
  let δ (z : Lattice) : ℝ := if z = 0 then 1 else 0
  have hδ : FormDistLe δ 0 1 1 := by
    intro S
    by_cases h : (0 : Lattice) ∈ S
    · rw [Finset.sum_eq_single_of_mem 0 h]
      · simp [δ, euclNorm]
      · intro z _ hz
        simp [δ, hz]
    · exact (Finset.sum_eq_zero (fun x hx => by
        have hx0 : x ≠ 0 := fun he => h (he ▸ hx)
        simp [δ, hx0])).le.trans zero_le_one
  have h := (waveSymbol_weighted (a := 1) (by norm_num) hδ).2.2
  have hw (p : Momentum) : waveSymbol δ p = 1 := by
    unfold waveSymbol
    have he (z : Lattice) : (δ z : ℂ) * latticeWave p z = if z = 0 then 1 else 0 := by
      by_cases h : z = 0 <;> simp [δ, h]
    simp_rw [he]
    exact tsum_ite_eq 0 1
  ext z i j
  by_cases hij : i = j
  · subst j
    simp only [matrixCoefficient, Matrix.one_apply, ite_true, edgeScalar, and_true]
    have he := congrFun h z
    simp only [hw] at he
    rw [he]
    simp [δ]
  · simp only [matrixCoefficient, Matrix.one_apply, hij, ite_false, edgeScalar, and_false]
    simp [planeCoeff]

theorem coeff_edges_lower {a B γ : ℝ} {A : Momentum → EdgeMatrix} (ha : 0 < a)
    (hA : ∀ i j, StripSymbol a B (fun p => A p i j))
    (hγ : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → IsKernelCoercive (A (realMomentum p)) γ) :
    ∀ (S : Finset (EdgeOf Lattice)) (h : EdgeOf Lattice → ℝ),
    γ * ∑ e ∈ S, h e ^ 2 ≤ ∑ e ∈ S, ∑ f ∈ S, h e * edgeKer (matrixCoefficient A) e f * h f := by
  classical
  intro S h
  have hone (i j : Fin 2) : StripSymbol a 1 (fun _ => (1 : EdgeMatrix) i j) :=
    strip_mono_bound (strip_constant a _) le_rfl (by
      by_cases he : i = j <;> simp [Matrix.one_apply, he])
  obtain ⟨hi, he⟩ := edgeTest_integral ha hA S h
  obtain ⟨hI, hIe⟩ := edgeTest_integral ha hone S h
  have hdiag : ∑ e ∈ S, ∑ f ∈ S, h e * edgeKer (edgeScalar 1) e f * h f =
      ∑ e ∈ S, h e ^ 2 := by
    have hker (e f : EdgeOf Lattice) : edgeKer (edgeScalar 1) e f =
        if e = f then 1 else 0 := by
      simp [edgeScalar, edgeKer, sub_eq_zero, Prod.ext_iff, eq_comm]
    simp only [hker]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_eq_single_of_mem e he (fun f _ hf => by simp [Ne.symm hf])]
    simp [pow_two]
  rw [coeff_identity, hdiag] at hIe
  rw [← he, ← hIe, ← integral_const_mul]
  apply setIntegral_mono_on (hI.const_mul γ) hi measurableSet_Icc
  intro u hu
  have hcube (i : Fin 2) : |2 * Real.pi * u i| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg Real.two_pi_pos.le]
    have h₁ : -(1 / 2 : ℝ) ≤ u i := by simpa only [neg_div] using hu.1 i
    have h₂ := hu.2 i
    have h : |u i| ≤ 1 / 2 := abs_le.mpr ⟨h₁, h₂⟩
    nlinarith [mul_le_mul_of_nonneg_left h Real.two_pi_pos.le]
  have hh := hγ (fun i => 2 * Real.pi * u i) hcube (edgeTest S h (fun i => 2 * Real.pi * u i))
  change γ * Resolvent.sqNorm _ ≤ reQuad _ _ at hh
  have hIquad (v : Fin 2 → ℂ) : reQuad (1 : EdgeMatrix) v = Resolvent.sqNorm v := by
    simpa using reQuad_smul_one (ι := Fin 2) 1 v
  rw [hIquad]
  exact hh

end SigmaModel.ObsEdgeLift

