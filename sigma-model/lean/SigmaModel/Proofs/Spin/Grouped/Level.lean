module

public import SigmaModel.Proofs.Spin.Grouped.Local

/-! The local prediction data on the full future, L3557–L3561 and L3593. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

open Bg

noncomputable section

variable {n l k j : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinPredictionData n l g b k) (X : TorusChain) (m : ℕ) (hm : k+m < j)

abbrev stepIndex : Fin j := ⟨k+m,hm⟩

@[expose] def parentAxis (x : Lattice) (v : Future (n := n) X (stepIndex m hm)) : Tensor n l :=
  harmonic l (v ⟨(stepIndex m hm).succ,le_rfl⟩
    ((X.per (k+m+1)).proj (ancestor g k x (m+1))) : Amb n)

theorem harmonic_continuous_sphere (hn : 2 ≤ n) :
    Continuous (fun e : Sph n => harmonic l (e : Amb n)) := by
  apply continuous_iff_continuousAt.mpr
  intro e
  exact (SpinContraction.harmonic_contDiffAt_nonzero (l := l) hn
    (norm_ne_zero_iff.mp (by simp))).continuousAt.comp continuous_subtype_val.continuousAt

theorem level_local {Agrid : ℕ → ℝ} {β : ℝ} {p : ℝ≥0} {A R M : ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {B : ℕ → ℝ} {d : ℕ}
    (hn : 3 ≤ n) (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hRs : ∀ o : Lattice, Summable (fun y => weight (Periods.plane.dist o y)) ∧
      (∑' y, weight (Periods.plane.dist o y)) ≤ R)
    (hcomp : X.IsCompatible g j) (hr : ∀ i < j, (g i).IsRegular Agrid ∧ 0 < b i)
    (hTests : SpinPredictionTests C B j A d D) (x : Lattice)
    (hLocal : SpinLocalErrors D β X m x p M A) :
    open Classical in
    let i := stepIndex m hm
    let μ := futureLaw (n := n) X g b β i
    let π := fun v : Future (n := n) X i =>
      X.locBelow g b β i (v ⟨i.succ,le_rfl⟩)
    let E := parentAxis (n := n) (l := l) (g := g) (k := k) X m hm x
    let w := fun y : X.Grp i => weight ((X.per i).dist y
      ((X.per i).proj (ancestor g k x m)))
    let r := spinNoise (b i)
    ∃ d : LocalData (X.Grp i) (Future (n := n) X i) n l,
      (∀ q v, d.defect (ambientConfig q,v) = D.defect X m x q (v ⟨i.succ,le_rfl⟩)) ∧
      LocalBounds d μ π p E
        (fun y => A*r^2*w y) (fun y => A*R*w y)
        (fun y => A*r^3*w y) (fun y => A*r*w y) (A*(b i)^(-M)) := by
  classical
  intro i μ π E w r
  obtain ⟨U,err,hU,herr,hweak,hsite⟩ := hLocal
  let F := D.test m x ∘ readMap (X.per i)
  let Q := fun v : Future (n := n) X i =>
    D.factor m x • D.eval (X.per (i+1)) (m+1) x (v ⟨i.succ,le_rfl⟩)
  let d : LocalData (X.Grp i) (Future (n := n) X i) n l :=
    ⟨F,Q,U ∘ readNext X i,err ∘ readNext X i⟩
  have hF : SpinCOne (D.test m x) := (hTests m (by omega) x).2.2.2.1
  have hQ : SpinCOne (D.test (m+1) x) := (hTests (m+1) (by omega) x).2.2.2.1
  have hr0 : 0 ≤ r := by dsimp [r, spinNoise]; positivity
  have hNext := readNext_preserving X g b β i hn hcomp hr
  have hdEq (q : Config (X.Grp i) n) (v : Future (n := n) X i) :
      d.defect (ambientConfig q,v) = D.defect X m x q (v ⟨i.succ,le_rfl⟩) := rfl
  refine ⟨d,hdEq,⟨read_cOne _ hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hv : Continuous (fun v : Future (n := n) X i =>
        spinRestrict (X.per (i+1)) (spinPredWindow g b k (m+1) x) (v ⟨i.succ,le_rfl⟩)) := by
      apply continuous_pi
      intro y
      exact (continuous_apply ((X.per (i+1)).proj y.1)).comp
        (continuous_apply (⟨i.succ,le_rfl⟩ : {h : Fin (j+1) // i.succ ≤ h}))
    exact ((SpinPredictionBounds.continuous_config hQ).comp hv).const_smul (D.factor m x)
  · exact hU.comp_measurable hNext.measurable
  · intro v I
    simp_rw [hdEq]
    exact hweak (v ⟨i.succ,le_rfl⟩) I
  · change SpinLpLe μ p (err ∘ readNext X i) _
    exact lp_comp herr hNext
  · intro q y I
    refine ((hsite y).1 q.1 (q.2 ⟨i.succ,le_rfl⟩) I).2.trans ?_
    exact mul_le_mul_of_nonneg_left (decay_le_weight (Tools.dist_nonneg _ _ _)) (by positivity)
  · intro q y v hv ht
    apply read_derivative_bound (X.per i) (ancestor g k x m) _ hF A R hA hR
      (hRs _).2 (hRs _).1 _ q y v hv ht
    intro q' z
    exact (((hTests m (by omega) x).2.2.2.2.2.2.2 q').2 z).1
  · intro y
    have h := lp_comp (hsite y).2.1 hNext
    exact ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (decay_le_weight (Tools.dist_nonneg _ _ _)) (by positivity)))⟩
  · intro y
    have h := lp_comp (hsite y).2.2 hNext
    exact ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (decay_le_weight (Tools.dist_nonneg _ _ _)) (by positivity)))⟩

end

end SigmaModel.SpinGrouped
