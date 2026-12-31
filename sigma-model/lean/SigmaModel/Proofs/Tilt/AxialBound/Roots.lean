module

public import SigmaModel.Proofs.Stable.Stability.Graph
public import SigmaModel.Proofs.Entropy.Stable.RealRootRestriction
public import SigmaModel.Proofs.Stable.Transform.GraphTransform
public import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Real-rooted approximants of an axial transform

`TiltAxialBound`, P2:L5263–5269. For nonnegative axial weights on a finite
ferromagnetic spin graph, the normalised transform along the line of these weights is a
locally uniform limit of even real polynomials with value one at zero and real roots only.
Sites of weight zero are inactive; `EntropyRealRootRestriction` allows them.
-/

public section

open Filter MvPolynomial
open scoped Topology

namespace SigmaModel
namespace TiltAxialBound

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The real field direction with longitudinal entry `w i` at the site `i`. -/
@[expose] def fieldDir (d : ℕ) (w : V → ℝ) : V × Fin (d + 1) → ℝ :=
  fun k => if k.2 = 0 then w k.1 else 0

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
    (h0 : aeval (0 : V × Fin (d + 1) → ℂ) P ≠ 0) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (linePoly P (fieldDir d w)).eval 0 = 1 ∧
      (∀ z : ℂ, Polynomial.aeval (-z) (linePoly P (fieldDir d w)) =
        Polynomial.aeval z (linePoly P (fieldDir d w))) ∧
      ∀ z : ℂ, Polynomial.aeval z (linePoly P (fieldDir d w)) = 0 → z.im = 0 := by
  have h0' : eval 0 P ≠ 0 := by
    rw [aeval_zero_ofReal] at h0
    exact_mod_cast h0
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · have h := aeval_linePoly P (fieldDir d w) ((0 : ℝ) : ℂ)
    have hz : (fun k => ((0 : ℝ) : ℂ) * (fieldDir d w k : ℂ)) = 0 := by
      funext k
      simp
    rw [hz, div_self h0, ← Complex.coe_algebraMap,
      Polynomial.aeval_algebraMap_apply] at h
    simpa using h
  · rw [aeval_linePoly, aeval_linePoly]
    have hn : (fun k => -z * (fieldDir d w k : ℂ)) = -fun k => z * (fieldDir d w k : ℂ) := by
      funext k
      simp
    rw [hn, heven]
  · rw [aeval_linePoly, div_eq_zero_iff] at hz
    refine EntropyRealRootRestriction.proof d V P hP h0' (fieldDir d w) (fun i => ?_) z
      (hz.resolve_right h0)
    rcases (hw i).eq_or_lt with h | h
    · exact Or.inl fun a => by simp [fieldDir, ← h]
    · exact Or.inr ⟨by simpa [fieldDir] using h, by simpa [fieldDir] using pow_pos h 2⟩

/-- The hypotheses of `EntropyRootLogLimit` for the normalised transform of a finite
ferromagnetic graph along nonnegative longitudinal weights. -/
theorem exists_approximants (g : SpinGraph V) (hg : g.Ferromagnetic) (hd : 2 ≤ d)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ p : ℕ → Polynomial ℝ,
      (∀ j, (p j).eval 0 = 1 ∧
        (∀ z : ℂ, Polynomial.aeval (-z) (p j) = Polynomial.aeval z (p j)) ∧
        ∀ z : ℂ, Polynomial.aeval z (p j) = 0 → z.im = 0) ∧
      TendstoLocallyUniformly (fun j z => Polynomial.aeval z (p j))
        (fun z => g.normalizedTransform (fun k => z * (fieldDir d w k : ℂ))) atTop := by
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
  have hline := hseq.comp (fun z : ℂ => fun k => z * (fieldDir d w k : ℂ)) (by fun_prop)
  have hzero := hseq.comp (fun _ : ℂ => (0 : V × Fin (d + 1) → ℂ)) continuous_const
  have hdiv := hline.div₀ hzero
    (hA.2.1.continuous.comp (by fun_prop)) continuous_const (fun _ => h0)
  refine ⟨fun j => linePoly (P (j + J)) (fieldDir d w), fun j => ?_, ?_⟩
  · have hs := RotorPolynomialStability.proof d hd V g hg (N (j + J)) (hN _) (hbound _)
    exact linePoly_props _ hs.1 hs.2 (hJ _ (Nat.le_add_left _ _)) w hw
  · refine (reindex hdiv (tendsto_add_atTop_nat J)).congr fun j z => ?_
    exact (aeval_linePoly (P (j + J)) (fieldDir d w) z).symm

end TiltAxialBound
end SigmaModel
