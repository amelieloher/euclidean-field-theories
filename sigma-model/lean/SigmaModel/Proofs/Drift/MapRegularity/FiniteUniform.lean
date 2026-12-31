module

public import SigmaModel.Proofs.Drift.MapRegularity.FiniteCorrectionEstimate
public import SigmaModel.Proofs.Drift.MapRegularity.FoldLineEnvironment
public import SigmaModel.Proofs.Drift.MapRegularity.DirectionNormalization

/-!
# Uniform finite line estimates for `DriftMapRegularity`, L2343–2348.

This combines the scalar line estimate, folded input tensor estimates
and the common connected diagram bound. The interval is shared by
every finite compatible quotient.
-/

public section

open Filter
open scoped ENNReal Topology Matrix

namespace SigmaModel.DriftMapRegularity

theorem finite_uniform_entry {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    {d m : ℕ} (hm : m+1 ≤ 6) {a h B M : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hB : 0 ≤ B) (hM : 1 ≤ M) (hscale : a*6 ≤ h/4*g.side)
    (A A' : DriftTensors d Lattice)
    (hF : IsDriftTensor h A.F) (hF' : IsDriftTensor h A'.F)
    (hG : IsDriftTensor h A.G) (hG' : IsDriftTensor h A'.G)
    (hbF : driftTensorNorm (fun x y => euclNorm (y-x)) h A.F ≤ ENNReal.ofReal B)
    (hbF' : driftTensorNorm (fun x y => euclNorm (y-x)) h A'.F ≤ ENNReal.ofReal B)
    (hbG : driftTensorNorm (fun x y => euclNorm (y-x)) h A.G ≤ ENNReal.ofReal B)
    (hbG' : driftTensorNorm (fun x y => euclNorm (y-x)) h A'.G ≤ ENNReal.ofReal B)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {r δ : ℝ} (_hr : 0 < r) (hr₁ : r ≤ 1) (hδ : 0 ≤ δ) :
    let T := A.fold P
    let T' := A'.fold P
    let Qm := driftAverageMatrix g P Q
    let C (t : ℝ) : Matrix X X ℝ := (Matrix.of (T.mix T' t).K + Qmᵀ * Qm)⁻¹
    let Pr (t : ℝ) := C t * Qmᵀ
    let site := ObsEnergy.blockSiteEquiv hg.lawful hPQ
    (driftTensorNorm P.dist (h/4) (T'.F - T.F) ≤ ENNReal.ofReal δ) →
    (driftTensorNorm P.dist (h/4) (T'.G - T.G) ≤ ENNReal.ofReal δ) →
    (∀ u ∈ Set.Ioo (-r) (1+r), (C u).PosSemidef ∧
      (∀ x y, ContDiffAt ℝ 4 (fun t => C t x y) u) ∧
      (∀ x y, ContDiffAt ℝ 4 (fun t => Pr t x y) u) ∧
      (∀ j ≤ 4, ∀ x y k l, |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
        M * Real.exp (-a * Q.dist x y) * δ^j) ∧
      (∀ j ≤ 4, ∀ x y k, |iteratedDeriv j (fun t => Pr t (site (x,k)) y) u| ≤
        M * Real.exp (-a * Q.dist x y) * δ^j)) →
    ∀ (p : Fin 2) (I : Fin (m+1) → Y) (w : Fin (m+1) → Amb d),
      let D (t : ℝ) := if p = 0 then (driftFiniteCorrections Qm (T.mix T' t) (m+1)).1 I w else
        (driftFiniteCorrections Qm (T.mix T' t) (m+1)).2 I w
      (∀ u ∈ Set.Ioo (-r) (1+r), ContDiffAt ℝ 4 D u) ∧
      (∀ u ∈ Set.Ioo (-r) (1+r), ∀ j ≤ 4,
        Real.exp (a/18/2 * ⨆ i : Fin (m+1), ⨆ l : Fin (m+1), Q.dist (I i) (I l)) *
          |iteratedDeriv j D u| ≤
        directionFactor w * correctionBudget g d (m+1) 4 a (B*foldLineFactor h) M * δ^j) ∧
      (∀ u ∈ Set.Ioo (-r) (1+r), ∀ j ≤ 4, (∀ i, ‖w i‖ ≤ 1) →
        Real.exp (a/18/2 * ⨆ i : Fin (m+1), ⨆ l : Fin (m+1), Q.dist (I i) (I l)) *
          |iteratedDeriv j D u| ≤ correctionBudget g d (m+1) 4 a (B*foldLineFactor h) M * δ^j) := by
  intro T T' Qm C Pr site hFd hGd hscalar p I w D
  obtain ⟨hb₁,hb₂⟩ := folded_higher_bounds P hh hB A hbF hbG
  obtain ⟨hb₁',hb₂'⟩ := folded_higher_bounds P hh hB A' hbF' hbG'
  let B' := B*foldLineFactor h
  have hB' : 0 ≤ B' := mul_nonneg hB (zero_le_one.trans (foldLineFactor_ge_one h))
  have hFm (u : ℝ) (I : Fin 4 → X) :
      ∃ R : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, (T.mix T' u).F I w = R w :=
    folded_mix_multilinear P hh hF hF' u I
  have hGm (u : ℝ) (I : Fin 6 → X) :
      ∃ R : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, (T.mix T' u).G I w = R w :=
    folded_mix_multilinear P hh hG hG' u I
  have hunit (v : Fin (m+1) → Amb d) (hv : ∀ i, ‖v i‖ ≤ 1)
      (u : ℝ) (hu : u ∈ Set.Ioo (-r) (1+r)) :=
    finite_correction_entry_estimate hg P Q hPQ hm T T' ha (by positivity : 0 ≤ h/4)
      hB' hM hδ hscale hb₁ hb₁' hb₂ hb₂' hFd hGd u
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ hFm hGm I v hv p
      (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun t ht => (hscalar t ht).1)
      (hscalar u hu).2.1 (hscalar u hu).2.2.1 (hscalar u hu).2.2.2.1 (hscalar u hu).2.2.2.2
  let D' (t : ℝ) := if p = 0 then (driftFiniteCorrections Qm (T.mix T' t) (m+1)).1 I
    (normalizedDirections w) else (driftFiniteCorrections Qm (T.mix T' t) (m+1)).2 I
      (normalizedDirections w)
  have he : D = fun t => directionFactor w * D' t :=
    funext fun t => finite_corrections_direction_normalization Qm (T.mix T' t) I w p
  refine ⟨fun u hu => ?_, fun u hu j hj => ?_, fun u hu j hj hw => (hunit w hw u hu).2 j hj⟩
  · rw [he]
    exact contDiffAt_const.mul (hunit _ (normalizedDirections_norm w) u hu).1
  · rw [he, show (fun t => directionFactor w * D' t) = (fun t => directionFactor w • D' t) from rfl,
      iteratedDeriv_fun_const_smul_field, smul_eq_mul, abs_mul,
      abs_of_pos (directionFactor_pos w), mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ((hunit _ (normalizedDirections_norm w) u hu).2 j hj)
      (directionFactor_pos w).le).trans_eq (by ring)

end SigmaModel.DriftMapRegularity
