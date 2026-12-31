module

public import SigmaModel.Proofs.Exp.WeightLaw.NearKernels
public import SigmaModel.Proofs.Exp.WeightLaw.FoldedEntries

/-! # Folded root, isometry and precision tables of nearby regular steps (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

/-- The uniform plane distance controls all folded kernel entries and the precision at
common geometry, with one constant independent of the data, level and torus. -/
theorem regular_step_table_difference (Cl : StepClass) (hCl : Cl.IsValid) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n L k : ℕ} {σ : ℕ → ℕ → ℝ} {U W Kc P H a t : ℝ}
      (X X' : StepData), 0 ≤ a → 0 ≤ t →
      X.IsRegular Cl n L σ U W Kc P H k → X'.IsRegular Cl n L σ U W Kc P H k →
      X.IsNear X' a σ t →
      ∀ {G G' : Type} [AddCommGroup G] [AddCommGroup G']
        (T : Periods G) (T' : Periods G'), T.IsCoarse X.g T' →
        let A := X.cutO.fold T T'
        let A' := X'.cutO.fold T T'
        (∀ e f, ‖A.root e f-A'.root e f‖ ≤ t) ∧
        (∀ e f, ‖A.root' e f-A'.root' e f‖ ≤ t) ∧
        (∀ r s, ‖A.isoM r s-A'.isoM r s‖ ≤ t) ∧
        A.avg = A'.avg ∧
        (∀ x y, ‖A.gram T.step X.S.c₀ x y-A'.gram T.step X'.S.c₀ x y‖ ≤ K*t) := by
  obtain ⟨K,hK,hprec⟩ := precision_difference Cl.c₀ Cl.B hCl.B_pos.le
  refine ⟨K,hK,?_⟩
  intro n L k σ U W Kc P H a t X X' ha ht hX hX' hNear G G' _ _ T T' hc A A'
  obtain ⟨ε,ε',hr,hr',hs,hs',hd,hd',hc₀,hc₀',havg,havg',hb,hb',hg⟩ :=
    regular_near_roots hX hX' hNear
  have heG := congrArg StepData.g hNear.same
  change X'.g = X.g at heG
  have heM := congrArg StepData.M hNear.same
  change X'.M = X.M at heM
  have hEq : X'.cutO = X'.O.cut X.g (cutRange X.M) := by
    unfold StepData.cutO
    rw [heG,heM]
  have hA' : A' = (X'.O.cut X.g (cutRange X.M)).fold T T' := congrArg
    (fun O : StepOps Lattice Lattice => O.fold T T') hEq
  rw [hA']
  refine ⟨fun e f => ?_,fun e f => ?_,fun r s => ?_,?_,fun x y => ?_⟩
  · exact fine_root_difference T T' X.g (cutRange X.M) X.O X'.O hr hr'
      ha hCl.c_pos.le hb.root hb'.root hd e f
  · exact coarse_root_difference T T' X.g (cutRange X.M) X.O X'.O hs hs'
      ha hCl.c_pos.le hb.root' hb'.root' hd' e f
  · exact isoM_difference T T' X.g (cutRange X.M) X.O X'.O ha hCl.c_pos.le hb hb'
      hNear.ops r s
  · unfold A StepData.cutO StepOps.cut StepOps.fold
    rw [havg,havg']
  · rw [hc₀,hc₀']
    exact hprec T T' X.g (cutRange X.M) hg.lawful hc X.O X'.O
      (ε X.lvl) (ε' X.lvl) hr hr' havg havg' a Cl.c t ha hCl.c_pos.le ht
      hb.root hb'.root hd x y

end SigmaModel.WeightLaw


