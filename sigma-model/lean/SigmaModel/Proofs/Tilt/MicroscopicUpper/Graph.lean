module

public import SigmaModel.Proofs.Stable.Stability.Graph
public import SigmaModel.Proofs.Entropy.Stable.InactiveFields
public import SigmaModel.Proofs.Entropy.Stable.RealRootRestriction
public import SigmaModel.Proofs.Stable.Transform.GraphTransform
public import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The rotor transform of a ferromagnetic graph for `TiltMicroscopicUpper`

P2:L5263–5270. Two facts about the normalised transform of a finite ferromagnetic spin graph:
it does not vanish when every field has its imaginary part in the closed forward cone,
strictly inside at the active sites; and along a real direction in the cone it is a locally
uniform limit of even real-rooted polynomials with value one at zero.
-/

public section

open Filter MvPolynomial
open scoped Topology

namespace SigmaModel.TiltMicroscopicUpper

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The normalised transform does not vanish on fields which are zero at the inactive sites and
inside the tube at the other sites, P2:L5263. -/
theorem normalizedTransform_ne_zero (g : SpinGraph V) (hg : g.Ferromagnetic) (hd : 2 ≤ d)
    (z : V × Fin (d + 1) → ℂ)
    (hz : ∀ i : V, (∀ a : Fin (d + 1), z (i, a) = 0) ∨
      (0 < (z (i, 0)).im ∧ ∑ a : Fin d, (z (i, a.succ)).im ^ 2 < (z (i, 0)).im ^ 2)) :
    g.normalizedTransform z ≠ 0 := by
  have hA := RotorTransformAnalytic.proof d V g
  have h0 : g.transform (0 : V × Fin (d + 1) → ℂ) ≠ 0 := by
    intro h
    have := hA.2.2
    rw [h] at this
    simp at this
  have h := EntropyInactiveFields.proof d V g.transform hA.2.1
    (RotorTransformLimit.proof d hd V g hg).2.1 h0 z hz
  exact div_ne_zero h h0

/-- A change of the index along a map which respects the filters. -/
private theorem reindex {ι κ X : Type*} [TopologicalSpace X] {F : ι → X → ℂ}
    {f : X → ℂ} {p : Filter ι} {q : Filter κ} {u : κ → ι}
    (h : TendstoLocallyUniformly F f p) (hu : Tendsto u q p) :
    TendstoLocallyUniformly (fun j => F (u j)) f q := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto] at h ⊢
  exact fun x => (h x).comp (hu.prodMap tendsto_id)

/-- Cutoffs which satisfy the bound of stability and tend to infinity. -/
private theorem exists_cutoffs (g : SpinGraph V) :
    ∃ N : ℕ → V → ℕ, (∀ j i, 0 < N j i) ∧
      (∀ j i, g.incidentWeight i / 2 ≤ (N j i : ℝ)) ∧ Tendsto N atTop atTop := by
  let M (i : V) : ℕ := ⌈g.incidentWeight i / 2⌉₊ + 1
  refine ⟨fun j i => j + M i, fun j i => by dsimp [M]; omega, fun j i => ?_, ?_⟩
  · refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈g.incidentWeight i / 2⌉₊ ≤ j + M i by dsimp [M]; omega)
  · refine tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨Finset.univ.sup b, fun j hj i => ?_⟩
    exact ((Finset.le_sup (Finset.mem_univ i)).trans hj).trans (Nat.le_add_right _ _)

/-- The line through zero in the direction `v`, normalised at zero. -/
private noncomputable def linePoly (P : RotorPoly V d) (v : V × Fin (d + 1) → ℝ) :
    Polynomial ℝ :=
  Polynomial.C (eval 0 P)⁻¹ * aeval (fun k => Polynomial.C (v k) * Polynomial.X) P

omit [Fintype V] [DecidableEq V] in
private theorem aeval_zero_ofReal (P : RotorPoly V d) :
    aeval (0 : V × Fin (d + 1) → ℂ) P = ((eval 0 P : ℝ) : ℂ) := by
  simp [MvPolynomial.aeval_def]

omit [Fintype V] [DecidableEq V] in
private theorem aeval_linePoly (P : RotorPoly V d) (v : V × Fin (d + 1) → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePoly P v) =
      aeval (fun k => z * (v k : ℂ)) P / aeval (0 : V × Fin (d + 1) → ℂ) P := by
  have h : Polynomial.aeval z (aeval (fun k => Polynomial.C (v k) * Polynomial.X) P) =
      aeval (fun k => z * (v k : ℂ)) P := by
    rw [comp_aeval_apply]
    congr 2
    funext k
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, Complex.coe_algebraMap]
  rw [linePoly, map_mul, Polynomial.aeval_C, h, aeval_zero_ofReal, div_eq_inv_mul]
  simp

omit [DecidableEq V] in
/-- Normalisation, evenness and real roots of the line polynomial, P2:L5268. -/
private theorem linePoly_props (P : RotorPoly V d) (hP : P.Stable)
    (heven : ∀ z : V × Fin (d + 1) → ℂ, aeval (-z) P = aeval z P)
    (h0 : aeval (0 : V × Fin (d + 1) → ℂ) P ≠ 0) (v : V × Fin (d + 1) → ℝ)
    (hv : ∀ i : V, (∀ a : Fin (d + 1), v (i, a) = 0) ∨
      (0 < v (i, 0) ∧ ∑ a : Fin d, v (i, a.succ) ^ 2 < v (i, 0) ^ 2)) :
    (linePoly P v).eval 0 = 1 ∧
      (∀ z : ℂ, Polynomial.aeval (-z) (linePoly P v) = Polynomial.aeval z (linePoly P v)) ∧
      ∀ z : ℂ, Polynomial.aeval z (linePoly P v) = 0 → z.im = 0 := by
  have h0' : eval 0 P ≠ 0 := by
    rw [aeval_zero_ofReal] at h0
    exact_mod_cast h0
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · have h := aeval_linePoly P v ((0 : ℝ) : ℂ)
    have hz : (fun k => ((0 : ℝ) : ℂ) * (v k : ℂ)) = 0 := by
      funext k
      simp
    rw [hz, div_self h0, ← Complex.coe_algebraMap,
      Polynomial.aeval_algebraMap_apply] at h
    simpa using h
  · rw [aeval_linePoly, aeval_linePoly]
    have hn : (fun k => -z * (v k : ℂ)) = -fun k => z * (v k : ℂ) := by
      funext k
      simp
    rw [hn, heven]
  · rw [aeval_linePoly, div_eq_zero_iff] at hz
    exact EntropyRealRootRestriction.proof d V P hP h0' v hv z (hz.resolve_right h0)

/-- The normalised transform along a real direction in the cone is a locally uniform limit of
even real-rooted polynomials with value one at zero, P2:L5268–5270. -/
theorem exists_line_approximants (g : SpinGraph V) (hg : g.Ferromagnetic) (hd : 2 ≤ d)
    (v : V × Fin (d + 1) → ℝ)
    (hv : ∀ i : V, (∀ a : Fin (d + 1), v (i, a) = 0) ∨
      (0 < v (i, 0) ∧ ∑ a : Fin d, v (i, a.succ) ^ 2 < v (i, 0) ^ 2)) :
    ∃ p : ℕ → Polynomial ℝ,
      (∀ j, (p j).eval 0 = 1 ∧
        (∀ z : ℂ, Polynomial.aeval (-z) (p j) = Polynomial.aeval z (p j)) ∧
        ∀ z : ℂ, Polynomial.aeval z (p j) = 0 → z.im = 0) ∧
      TendstoLocallyUniformly (fun j z => Polynomial.aeval z (p j))
        (fun z => g.normalizedTransform (fun k => z * (v k : ℂ))) atTop := by
  obtain ⟨N, hN, hbound, hNt⟩ := exists_cutoffs g
  let P (j : ℕ) : RotorPoly V d := g.deformation (N j) 0 1
  have hseq : TendstoLocallyUniformly (fun j z => aeval z (P j)) (g.transform (d := d))
      atTop := reindex (RotorTransformLimit.proof d hd V g hg).1 hNt
  have hA := RotorTransformAnalytic.proof d V g
  have h0 : g.transform (0 : V × Fin (d + 1) → ℂ) ≠ 0 := by
    intro h
    have := hA.2.2
    rw [h] at this
    simp at this
  have hev : ∀ᶠ j in atTop, aeval (0 : V × Fin (d + 1) → ℂ) (P j) ≠ 0 :=
    ((tendstoLocallyUniformlyOn_univ.mpr hseq).tendsto_at (Set.mem_univ 0)).eventually_ne h0
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  have hline := hseq.comp (fun z : ℂ => fun k => z * (v k : ℂ)) (by fun_prop)
  have hzero := hseq.comp (fun _ : ℂ => (0 : V × Fin (d + 1) → ℂ)) continuous_const
  have hdiv := hline.div₀ hzero
    (hA.2.1.continuous.comp (by fun_prop)) continuous_const (fun _ => h0)
  refine ⟨fun j => linePoly (P (j + J)) v, fun j => ?_, ?_⟩
  · have hs := RotorPolynomialStability.proof d hd V g hg (N (j + J)) (hN _) (hbound _)
    exact linePoly_props _ hs.1 hs.2 (hJ _ (Nat.le_add_left _ _)) v hv
  · refine (reindex hdiv (tendsto_add_atTop_nat J)).congr fun j z => ?_
    exact (aeval_linePoly (P (j + J)) v z).symm

end SigmaModel.TiltMicroscopicUpper
