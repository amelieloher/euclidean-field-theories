module

public import SigmaModel.Proofs.Drift.Ward.Chart
public import SigmaModel.Proofs.Drift.Ward.Fold
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coincident labels in the Ward remainder

The finite derivative in L2356 is linear in the lower jets. The equalities
among any fixed set of plane labels persist on sufficiently large squares.
-/

public section

namespace SigmaModel.DriftWard

noncomputable section

open Filter
open scoped Topology

variable {d k : ℕ}

private def remainderFactor {X : Type} [DecidableEq X]
    (I : Fin k → X) (u : Fin k → Amb d) (x : X) (l : ℕ) (J : Fin l → Fin k)
    (z : Fin k → ℝ) : ℝ :=
  (chartHeight (∑ i, z i • (if I i = x then u i else 0)) - 1) *
    (∏ i, z (J i)) / l.factorial

private theorem remainderFactor_smooth {X : Type} [DecidableEq X]
    (I : Fin k → X) (u : Fin k → Amb d) (x : X) (l : ℕ) (J : Fin l → Fin k) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (remainderFactor I u x l J) 0 := by
  let L (z : Fin k → ℝ) := ∑ i, z i • (if I i = x then u i else 0)
  have hL : ContDiffAt ℝ (k : WithTop ℕ∞) L 0 := by
    unfold L
    fun_prop
  have hH : ContDiffAt ℝ (k : WithTop ℕ∞) chartHeight (L 0) := by
    apply chartHeight_smooth
    simp [L]
  have hprod : ContDiffAt ℝ (k : WithTop ℕ∞) (fun z : Fin k → ℝ => ∏ i, z (J i)) 0 :=
    by fun_prop
  exact (((hH.comp 0 hL).sub contDiffAt_const).mul hprod).div_const _

private def remainderCoeff {X : Type} [DecidableEq X]
    (I : Fin k → X) (u : Fin k → Amb d) (x : X) (l : ℕ) (J : Fin l → Fin k) : ℝ :=
  iteratedFDeriv ℝ k (remainderFactor I u x l J) 0 (fun i => Pi.single i 1)

private theorem remainder_formula {X : Type} [DecidableEq X]
    (T : DriftTensors d X) (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d) :
    driftWardRemainder T I u w =
      ∑ x ∈ Finset.univ.image I, ∑ l ∈ ({1, 3} : Finset ℕ).filter (fun l => l < k),
        ∑ J : Fin l → Fin k,
          T.entry (l + 1) (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J)) *
            remainderCoeff I u x l J := by
  let S := ({1, 3} : Finset ℕ).filter (fun l => l < k)
  let a (x : X) (l : ℕ) (J : Fin l → Fin k) :=
    T.entry (l + 1) (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J))
  have he : (fun z : Fin k → ℝ => ∑ x ∈ Finset.univ.image I,
      (Real.sqrt (1 - ‖∑ i, if I i = x then z i • u i else 0‖ ^ 2) - 1) *
        ∑ l ∈ S, (∑ J : Fin l → Fin k, (∏ i, z (J i)) * a x l J) / l.factorial) =
      fun z => ∑ x ∈ Finset.univ.image I, ∑ l ∈ S, ∑ J : Fin l → Fin k,
        a x l J * remainderFactor I u x l J z := by
    funext z
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    have hv : (∑ i, if I i = x then z i • u i else 0) =
        ∑ i, z i • (if I i = x then u i else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hv]
    unfold remainderFactor chartHeight
    ring
  have hf (x : X) (l : ℕ) (J : Fin l → Fin k) :
      ContDiffAt ℝ (k : WithTop ℕ∞) (fun z => a x l J * remainderFactor I u x l J z) 0 :=
    contDiffAt_const.mul (remainderFactor_smooth I u x l J)
  unfold driftWardRemainder
  refine (congrArg (fun f : (Fin k → ℝ) → ℝ =>
    iteratedFDeriv ℝ k f 0 (fun i => Pi.single i 1)) he).trans ?_
  rw [iteratedFDeriv_fun_sum_apply (fun x _ =>
    ContDiffAt.sum fun l _ => ContDiffAt.sum fun J _ => hf x l J)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [iteratedFDeriv_fun_sum_apply (fun l _ => ContDiffAt.sum fun J _ => hf x l J)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [iteratedFDeriv_fun_sum_apply (fun J _ => hf x l J)]
  simp only [sum_apply, remainderCoeff]
  apply Finset.sum_congr rfl
  intro J _
  change iteratedFDeriv ℝ k (fun z => a x l J • remainderFactor I u x l J z) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' (remainderFactor_smooth I u x l J)]
  rfl

theorem tendsto_wardRemainder (T : DriftTensors d Lattice)
    (I : Fin k → Lattice) (u : Fin k → Amb d) (w : Amb d)
    (hT : ∀ l ∈ ({1, 3} : Finset ℕ).filter (fun l => l < k),
      ∀ J : Fin (l + 1) → Lattice, ∀ v : Fin (l + 1) → Amb d,
        Tendsto (fun s => (T.fold (squarePeriods s)).entry (l + 1)
          ((squarePeriods s).proj ∘ J) v) atTop (𝓝 (T.entry (l + 1) J v))) :
    Tendsto (fun s => driftWardRemainder (T.fold (squarePeriods s))
      ((squarePeriods s).proj ∘ I) u w) atTop (𝓝 (driftWardRemainder T I u w)) := by
  classical
  let S := ({1, 3} : Finset ℕ).filter (fun l => l < k)
  let V := Finset.univ.image I
  let b (s : ℕ) (x : Lattice) (l : ℕ) (J : Fin l → Fin k) :=
    (T.fold (squarePeriods s)).entry (l + 1)
      ((squarePeriods s).proj ∘ Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J))
  rw [remainder_formula T I u w]
  have hb : Tendsto (fun s => ∑ x ∈ V, ∑ l ∈ S, ∑ J : Fin l → Fin k,
      b s x l J * remainderCoeff I u x l J) atTop
      (𝓝 (∑ x ∈ V, ∑ l ∈ S, ∑ J : Fin l → Fin k,
        T.entry (l + 1) (Fin.cons x (I ∘ J)) (Fin.cons w (u ∘ J)) *
          remainderCoeff I u x l J)) := by
    refine tendsto_finsetSum _ ?_
    intro x _
    refine tendsto_finsetSum _ ?_
    intro l hl
    refine tendsto_finsetSum _ ?_
    intro J _
    exact (hT l hl _ _).mul tendsto_const_nhds
  apply hb.congr'
  have he (x : ↥V) (i : Fin k) := square_eventually_injective (I i) x.val
  filter_upwards [(Filter.eventually_all.mpr (fun x : ↥V =>
    Filter.eventually_all.mpr (he x)))] with s hs
  let P := squarePeriods s
  change _ = driftWardRemainder (T.fold P) (P.proj ∘ I) u w
  rw [remainder_formula, ← Finset.image_image]
  have hinj : Set.InjOn P.proj ↑V := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hs ⟨y, hy⟩ i).mp hxy
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro J _
  have hc : P.proj ∘ Fin.cons x (I ∘ J) =
      Fin.cons (P.proj x) ((P.proj ∘ I) ∘ J) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  unfold b
  rw [hc]
  congr 1
  unfold remainderCoeff
  congr 1
  congr 1
  funext z
  unfold remainderFactor
  have hlabel (i : Fin k) : P.proj (I i) = P.proj x ↔ I i = x := hs ⟨x, hx⟩ i
  simp only [Function.comp_apply, hlabel]

end

end SigmaModel.DriftWard
