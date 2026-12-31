module

public import SigmaModel.Proofs.Cost.Adjoint.Arrays
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Field
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-! Measurable global representatives for conditional graph projections (L4753, L4923–L4926). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostAdjoint

open FormCalc Bg

variable {n t w p : ℕ} {β r : ℝ} (Q : Finset (Site t w))
local notation "Ω" => Config (Site t w) n
local notation "X" => Config {x : Site t w // x ∉ Q} n

private theorem cls_of_isClass {ι : Type*} [Fintype ι] {ν : Measure (Config ι n)}
    {V : FormSp ℝ ν p} {W : Config ι n → Idx ι n p → ℝ}
    (h : IsClass V W) : cls ν W = V := by
  have hm := (memLp_congr_ae h).mp (Lp.memLp V.val)
  have he : hm.toLp _ = V.val := Lp.ext (hm.coeFn_toLp.trans h.symm)
  rw [cls, dite_eq_left hm, he, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- There are measurable fields, extended by zero off the box labels, representing both
components of every conditional graph projection. -/
theorem boxPair_representatives (hn : 0 < n)
    (Φ : Ω → Idx (Site t w) n p → ℝ) (hΦ : Measurable Φ) :
    ∃ (V : Ω → Idx Q n p → ℝ) (D : Ω → Idx Q n (p + 1) → ℝ),
      Measurable V ∧ Measurable D ∧ ∀ η,
      let P := boxPair β r Q Φ η
      let V' := fun q => extendArray Q (V q)
      let D' := fun q => extendArray Q (D q)
      IsClass (boxCls β Q V' η) (boxArr Q V' η) ∧
      IsClass (boxCls β Q D' η) (boxArr Q D' η) ∧
      boxCls β Q V' η = P.fst ∧ boxCls β Q D' η = P.snd := by
  classical
  obtain ⟨κ, hκ, hk⟩ := CondLawKernel.proof n t w hn β Q
  let := hκ
  have := isProbabilityMeasure_sphUnif hn
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphUnif n)
  let base (ξ : X) (x : Site t w) : Sph n :=
    if h : x ∉ Q then ξ ⟨x, h⟩ else s
  have hb : Measurable base := by
    apply Measurable.of_eval
    intro x
    by_cases h : x ∉ Q
    · simpa [base, h] using (measurable_pi_apply (⟨x, h⟩ : {x // x ∉ Q}) :
        Measurable (fun ξ : X => ξ ⟨x, h⟩))
    · simp only [base, dite_eq_right h]
      exact measurable_const
  have hext : Measurable (exterior Q : Ω → X) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  have hrestrict (η : Ω) (q : Config Q n) : Q.restrict (glue Q q η) = q := by
    funext x
    exact glue_of_mem q η x.property
  have houter (η : Ω) (q : Config Q n) : exterior Q (glue Q q η) = exterior Q η := by
    funext x
    exact glue_of_notMem q η x.property
  have hbase (η : Ω) (q : Config Q n) :
      glue Q q (base (exterior Q η)) = glue Q q η := by
    funext x
    by_cases hx : x ∈ Q <;> simp [glue, base, exterior, hx]
  let W (z : X × Config Q n) := boxArr Q Φ (base z.1) z.2
  have hW : Measurable W := by
    apply Measurable.of_eval
    intro I
    exact (measurable_pi_apply _).comp (hΦ.comp
      ((LawKernel.continuous_glue_joint Q).measurable.comp
        ((hb.comp measurable_fst).prodMk measurable_snd)))
  obtain ⟨Y, T, hY, hT, hrep⟩ :=
    FibreFields.exists_joint_representatives κ (fun _ => inferInstance)
      (fun _ => r / Real.sqrt β) W hW
  let V (η : Ω) := Y (exterior Q η, Q.restrict η)
  let D (η : Ω) := T (exterior Q η, Q.restrict η)
  refine ⟨V, D, hY.comp (hext.prodMk Q.measurable_restrict),
    hT.comp (hext.prodMk Q.measurable_restrict), fun η => ?_⟩
  have hA : (fun q => W (exterior Q η, q)) = boxArr Q Φ η := by
    funext q I
    simp only [W, boxArr, hbase]
  have h := hrep (exterior Q η)
  dsimp only at h
  rw [hk η, hA] at h
  change IsClass (boxPair β r Q Φ η).fst _ ∧
    IsClass (boxPair β r Q Φ η).snd _ at h
  have hV : boxArr Q (fun q => extendArray Q (V q)) η =
      fun q => Y (exterior Q η, q) := by
    funext q I
    change extendArray Q (V (glue Q q η)) (idxIn Q I) = _
    rw [extendArray_apply]
    simp only [V, houter, hrestrict]
  have hD : boxArr Q (fun q => extendArray Q (D q)) η =
      fun q => T (exterior Q η, q) := by
    funext q I
    change extendArray Q (D (glue Q q η)) (idxIn Q I) = _
    rw [extendArray_apply]
    simp only [D, houter, hrestrict]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [boxCls, hV, cls_of_isClass h.1]
    exact h.1
  · rw [boxCls, hD, cls_of_isClass h.2]
    exact h.2
  · rw [boxCls, hV, cls_of_isClass h.1]
  · rw [boxCls, hD, cls_of_isClass h.2]

end SigmaModel.CostAdjoint

