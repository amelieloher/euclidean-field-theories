module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Statements.Drift.Ward
import SigmaModel.Proofs.Drift.Ward.Identity
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Ward identities for `DriftMapOneStepBounds`

The matched trajectory gives the constant-argument identities of L2350–L2356.
The existential coefficient bound is used to identify the energy derivatives.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

private theorem euclidean_local {d : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {T : DriftSeries d Lattice} (hT : IsDriftJetLocal h T) (j : Fin 3) :
    ∃ k, T.K j = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)) := by
  obtain ⟨k, hk, hs, _, _⟩ := hT.1 j
  refine ⟨k, hk, hs.of_nonneg_of_le (fun _ => by positivity) fun x => ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (FreeStep.euclNorm_le_latticeSize x) hh))
    (abs_nonneg _)

/-- Ward identities on the finite squares, including for the first-order quartic. -/
theorem trajectory_square_ward {d L s : ℕ} [NeZero L] [NeZero s]
    (hd : 2 ≤ d) (hs : 3 ≤ s) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → ℝ} {F : FormClass} {κ : ℕ → Lattice → ℝ} {a : ℕ → PolyCoef}
    {T : ℕ → DriftSeries d Lattice} {M : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (hTraj : IsDriftMapTrajectory φ L κ a T M α ζ)
    (hForm : ∀ i, IsForm F (κ i)) (hLoc : ∀ i, IsDriftJetLocal h (T i)) (i : ℕ) :
    let P := Periods.square s s
    let A : DriftTensors d Lattice := ⟨(T i).K 0, (T i).F 0, (T i).G⟩
    let B : DriftTensors d Lattice := ⟨(T i).K 1, (T i).F 1, 0⟩
    HasDriftWard (A.fold P) ∧ HasDriftWardAt (B.fold P) 3 := by
  obtain ⟨hJet, _, _, _, _, _, _, ⟨σ, U, hBound⟩, _⟩ := hTraj i
  exact (DriftWardIdentity.proof d hd F (κ i) (hForm i) (a i) σ U hBound
    (T i) h hh (euclidean_local hh.le (hLoc i))
    ((hLoc i).2.1 0) ((hLoc i).2.1 1) (hLoc i).2.2 hJet).2.2 s hs

open scoped Topology

noncomputable section

private noncomputable def wardPolynomial {d k : ℕ} {X : Type} [DecidableEq X]
    (T : DriftTensors d X) (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d)
    (z : Fin k → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.image I,
    (DriftWard.chartHeight (∑ i, if I i = x then z i • u i else 0) - 1) *
      ∑ l ∈ ({1, 3} : Finset ℕ).filter (fun l => l < k),
        (∑ J : Fin l → Fin k, (∏ i, z (J i)) *
          T.entry (l + 1) (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J))) / (l.factorial : ℝ)

private theorem wardPolynomial_smooth {d k : ℕ} {X : Type} [DecidableEq X]
    (T : DriftTensors d X) (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d) :
    ContDiffAt ℝ k (wardPolynomial T I u w) 0 := by
  unfold wardPolynomial
  apply ContDiffAt.sum
  intro x _
  apply ContDiffAt.mul
  · apply ContDiffAt.sub _ contDiffAt_const
    let g (z : Fin k → ℝ) := ∑ i, if I i = x then z i • u i else 0
    have hg : ContDiffAt ℝ k g 0 := by
      apply ContDiffAt.sum
      intro i _
      split_ifs <;> fun_prop
    have hzero : g 0 = 0 := by simp [g]
    have hheight : ContDiffAt ℝ k DriftWard.chartHeight (g 0) := by
      rw [hzero]
      exact DriftWard.chartHeight_smooth (by simp)
    exact hheight.comp 0 hg
  · apply ContDiffAt.sum
    intro l _
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro J _
    apply ContDiffAt.mul _ contDiffAt_const
    exact contDiffAt_prod fun i _ => by
      have h : ContDiff ℝ k (fun z : Fin k → ℝ => z (J i)) :=
        (ContinuousLinearMap.proj (J i) : (Fin k → ℝ) →L[ℝ] ℝ).contDiff
      exact h.contDiffAt

private def subTensors {d : ℕ} {X : Type} (T T' : DriftTensors d X) : DriftTensors d X :=
  ⟨T.K - T'.K, T.F - T'.F, T.G - T'.G⟩

private theorem subTensors_entry {d : ℕ} {X : Type} (T T' : DriftTensors d X)
    (m : ℕ) (I : Fin m → X) (w : Fin m → Amb d) :
    (subTensors T T').entry m I w = T.entry m I w - T'.entry m I w := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [DriftTensors.entry, subTensors, sub_mul]

private theorem sub_wardPolynomial {d k : ℕ} {X : Type} [DecidableEq X]
    (T T' : DriftTensors d X) (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d) :
    wardPolynomial (subTensors T T') I u w =
      fun z => wardPolynomial T I u w z - wardPolynomial T' I u w z := by
  funext z
  simp only [wardPolynomial, subTensors_entry, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- A difference of two tensors obeys the homogeneous Ward comparison. -/
theorem ward_difference {d k : ℕ} {X : Type} [DecidableEq X]
    (T T' : DriftTensors d X) (hT : HasDriftWardAt T k) (hT' : HasDriftWardAt T' k) :
    HasDriftWardAt ⟨T.K - T'.K, T.F - T'.F, T.G - T'.G⟩ k := by
  intro I u w
  change HasSum (fun x => (subTensors T T').entry (k + 1) (Fin.cons x I) (Fin.cons w u))
    (-driftWardRemainder (subTensors T T') I u w)
  have hr : driftWardRemainder (subTensors T T') I u w =
      driftWardRemainder T I u w - driftWardRemainder T' I u w := by
    change iteratedFDeriv ℝ k (wardPolynomial (subTensors T T') I u w) 0 _ = _
    rw [sub_wardPolynomial]
    exact congrArg (fun A : (Fin k → ℝ) [×k]→L[ℝ] ℝ => A (fun i => Pi.single i 1))
      (iteratedFDeriv_sub_apply (wardPolynomial_smooth T I u w)
        (wardPolynomial_smooth T' I u w))
  simp only [hr, subTensors_entry]
  convert (hT I u w).sub (hT' I u w) using 1
  ring

end

end SigmaModel.DriftMapOneStepBounds
