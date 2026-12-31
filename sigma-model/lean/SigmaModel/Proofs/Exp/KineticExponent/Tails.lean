module

public import SigmaModel.Proofs.Exp.KineticExponent.Root
public import SigmaModel.Proofs.Exp.KineticExponent.Anchors
public import SigmaModel.Proofs.Exp.KineticExponent.Profiles
public import SigmaModel.Proofs.Exp.KineticExponent.Data

/-!
# Restoration of the two kinetic tails (L1463–L1466, L1499)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable [Fintype G] [Fintype G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
variable (A : G' → Option Lattice)

omit [Fintype G] in
private theorem in_tail_sum (e : EdgeOf G)
    (h : Summable (fun f => ‖X.O.root (X.T.lift e.1, e.2) f‖)) :
    (∑ P : Finset G', ∑' f, X.tailInSummand s P e f) =
      ‖∑' f, X.O.root (X.T.lift e.1, e.2) f • X.T.diff s.q (X.T.projEdge f)‖ ^ 2 -
        ‖∑' f, (X.cutO.root (X.T.lift e.1, e.2) f) • X.T.diff s.q (X.T.projEdge f)‖ ^ 2 := by
  let r : EdgeOf Lattice := (X.T.lift e.1, e.2)
  let keep := fun f => placeDist (edgePlace r) (edgePlace f) ≤ cutRange X.M
  let key := fun f : EdgeOf Lattice × EdgeOf Lattice =>
    blocksOf X.g X.T X.T' ((bondPathSites r f.1 ∪ bondPathSites r f.2).image X.T.proj)
  have he := root_tail_by_key X.T s.q (X.O.root r) keep key h
  have ht : (∑' f, X.cutO.root r f • X.T.diff s.q (X.T.projEdge f)) =
      ∑' f, if keep f then X.O.root r f • X.T.diff s.q (X.T.projEdge f) else 0 := by
    apply tsum_congr
    intro f
    simp [r, keep, StepData.cutO, StepOps.cut]
  rw [ht, ← he]
  apply sum_congr rfl
  intro P _
  apply tsum_congr
  intro f
  unfold StepOn.tailInSummand
  by_cases hcond : key f = P ∧ ¬ (keep f.1 ∧ keep f.2)
  · simp [r, key, keep] at hcond ⊢
  · simp [r, key, keep] at hcond ⊢

omit [Fintype G] in
private theorem out_tail_sum (e : EdgeOf G')
    (h : Summable (fun f => ‖X.O.root' (X.T'.lift e.1, e.2) f‖)) :
    (∑ P : Finset G', ∑' f, X.tailOutSummand s P e f) =
      ‖∑' f, X.O.root' (X.T'.lift e.1, e.2) f • X.T'.diff s.V (X.T'.projEdge f)‖ ^ 2 -
        ‖∑' f, (X.cutO.root' (X.T'.lift e.1, e.2) f) • X.T'.diff s.V (X.T'.projEdge f)‖ ^ 2 := by
  let r : EdgeOf Lattice := (X.T'.lift e.1, e.2)
  let keep := fun f => placeDist (X.g.coarsePlace r) (X.g.coarsePlace f) ≤ cutRange X.M
  let key := fun f : EdgeOf Lattice × EdgeOf Lattice =>
    (bondPathSites r f.1 ∪ bondPathSites r f.2).image X.T'.proj
  have he := root_tail_by_key X.T' s.V (X.O.root' r) keep key h
  have ht : (∑' f, X.cutO.root' r f • X.T'.diff s.V (X.T'.projEdge f)) =
      ∑' f, if keep f then X.O.root' r f • X.T'.diff s.V (X.T'.projEdge f) else 0 := by
    apply tsum_congr
    intro f
    simp [r, keep, StepData.cutO, StepOps.cut]
  rw [ht, ← he]
  apply sum_congr rfl
  intro P _
  apply tsum_congr
  intro f
  unfold StepOn.tailOutSummand
  by_cases hcond : key f = P ∧ ¬ (keep f.1 ∧ keep f.2)
  · simp [r, key, keep] at hcond ⊢
  · simp [r, key, keep] at hcond ⊢

private theorem sum_subtype_univ {I E : Type*} [Fintype I] [AddCommMonoid E]
    (B : Finset I) (hB : B = Finset.univ) (v : I → E) :
    (∑ i : B, v i.val) = ∑ i : I, v i := by
  exact (Finset.sum_subtype Finset.univ (fun i => by simp [hB]) v).symm

omit [Fintype G'] in
private theorem input_roots (he : X.edges s.B = Finset.univ)
    (h : ∀ e, Summable (fun f => ‖X.O.root e f‖)) (e : X.edges s.B) :
    (activeData X s A).X (1, e) =
      ∑' f, X.cutO.root (X.T.lift e.val.1, e.val.2) f • X.T.diff s.q (X.T.projEdge f) := by
  let r : EdgeOf Lattice := (X.T.lift e.val.1, e.val.2)
  let keep := fun f => placeDist (edgePlace r) (edgePlace f) ≤ cutRange X.M
  rw [EnergyData.X, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  change (∑ j : X.edges s.B, X.ker.root e j • X.T.diff s.q j) = _
  rw [sum_subtype_univ _ he (fun j => X.ker.root e j • X.T.diff s.q j)]
  change (∑ j : EdgeOf G, (∑' f : {f // X.T.projEdge f = j},
    if keep f.val then X.O.root r f.val else 0) • X.T.diff s.q j) = _
  rw [fold_root X.T s.q _ keep (h r)]
  apply tsum_congr
  intro f
  simp [r, keep, StepData.cutO, StepOps.cut]

omit [Fintype G] in
private theorem output_roots (he : X.T'.bondsIn s.B = Finset.univ)
    (h : ∀ e, Summable (fun f => ‖X.O.root' e f‖)) (e : X.T'.bondsIn s.B) :
    (activeData X s A).X' (1, e) =
      ∑' f, X.cutO.root' (X.T'.lift e.val.1, e.val.2) f • X.T'.diff s.V (X.T'.projEdge f) := by
  let r : EdgeOf Lattice := (X.T'.lift e.val.1, e.val.2)
  let keep := fun f => placeDist (X.g.coarsePlace r) (X.g.coarsePlace f) ≤ cutRange X.M
  rw [EnergyData.X', ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  change (∑ j : X.T'.bondsIn s.B, X.ker.root' e j • X.T'.diff s.V j) = _
  rw [sum_subtype_univ _ he (fun j => X.ker.root' e j • X.T'.diff s.V j)]
  change (∑ j : EdgeOf G', (∑' f : {f // X.T'.projEdge f = j},
    if keep f.val then X.O.root' r f.val else 0) • X.T'.diff s.V j) = _
  rw [fold_root X.T' s.V _ keep (h r)]
  apply tsum_congr
  intro f
  simp [r, keep, StepData.cutO, StepOps.cut]

omit [Fintype G] in
private theorem in_anchor :
    (∑ o : G', ∑ P : Finset G', X.tailIn s o P) =
      ∑ e ∈ X.edges s.B, X.T.mask X.S.rStar X.u s.q e / 2 *
        ∑ P : Finset G', ∑' f, X.tailInSummand s P e f := by
  unfold StepOn.tailIn
  simp_rw [sum_comm (t := X.edges s.B)]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  simp_rw [mul_assoc, ← sum_mul, endWeight_sum X e, one_mul, ← mul_sum]

omit [Fintype G] in
private theorem out_anchor :
    (∑ o : G', ∑ P : Finset G', X.tailOut s o P) =
      ∑ e ∈ X.T'.bondsIn s.B,
        (if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1) / 2 *
        ∑ P : Finset G', ∑' f, X.tailOutSummand s P e f := by
  unfold StepOn.tailOut
  simp_rw [sum_comm (t := X.T'.bondsIn s.B)]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  simp_rw [mul_assoc, ← sum_mul, coarseEndWeight_sum X e, one_mul, ← mul_sum]

theorem tail_input (ε : ℕ → EdgeCoef) {c d R : ℝ}
    (hS : X.S = StepGeometry.ofRoots c d R ε) (hO : X.O.root = edgeKer (ε X.lvl))
    (he : X.edges s.B = Finset.univ) (h : ∀ e, Summable (fun f => ‖X.O.root e f‖)) :
    (∑ o : G', ∑ P : Finset G', X.tailIn s o P) =
      X.T.energy X.S X.lvl X.u s.q - (activeData X s A).input := by
  rw [in_anchor]
  simp_rw [in_tail_sum X s _ (h _)]
  rw [← Finset.sum_attach (X.edges s.B)]
  unfold Periods.energy EnergyData.input
  rw [← sum_subtype_univ _ he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [input_roots X s A he h]
  have hfull := apply_root X.T s.q ε c d R X.lvl e.val (by rw [← hO]; exact h _)
  rw [← hS, ← hO] at hfull
  rw [hfull]
  simp [activeData, StepOn.energyIn]
  ring

omit [Fintype G] in
theorem tail_output (ε : ℕ → EdgeCoef) {c d R : ℝ}
    (hS : X.S = StepGeometry.ofRoots c d R ε) (hO : X.O.root' = edgeKer (ε (X.lvl + 1)))
    (he : X.T'.bondsIn s.B = Finset.univ) (h : ∀ e, Summable (fun f => ‖X.O.root' e f‖))
    (hnomark : ¬ hasOutput s.m → ∀ e : EdgeOf G',
      ‖X.T'.diff s.V e‖ ≤ X.u' ∧ X.T'.mask X.S.rStar X.u' s.V e = 1) :
    (∑ o : G', ∑ P : Finset G', X.tailOut s o P) =
      X.T'.energy X.S (X.lvl + 1) X.u' s.V - (activeData X s A).output := by
  rw [out_anchor]
  simp_rw [out_tail_sum X s _ (h _)]
  rw [← Finset.sum_attach (X.T'.bondsIn s.B)]
  unfold Periods.energy EnergyData.output
  rw [← sum_subtype_univ _ he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [output_roots X s A he h]
  have hfull := apply_root X.T' s.V ε c d R (X.lvl + 1) e.val (by rw [← hO]; exact h _)
  rw [← hS, ← hO] at hfull
  rw [hfull]
  by_cases hm : hasOutput s.m
  · simp [activeData, StepOn.energyIn, hm]
    ring
  · obtain ⟨hs, hm'⟩ := hnomark hm e.val
    simp [activeData, StepOn.energyIn, hm, hm', surrogate, hs]
    ring

end SigmaModel.KineticExponentIdentity




