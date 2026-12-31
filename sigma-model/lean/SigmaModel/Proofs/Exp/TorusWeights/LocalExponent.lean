module

public import SigmaModel.Proofs.Exp.TorusWeights.MarkedState

/-! Transport of the finite-range exponent (paper L1450–L1456, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'
local notation "R" => ((Fin 2 × Subtype (fun x => x ∈ Y.edges P)) ⊕
    Subtype (fun o => o ∈ P))

include h

theorem MatchedState.rowNear_iff {t : ℝ} (ht : t ≤ 50) (r : R) :
    X.Near m' t (rowPlace X.g X.T X.T' (Sum.map Prod.snd id
      (projRow X.T X.T' (rawRowVal r)))) ↔
      Y.Near m t (rowPlace Y.g Y.T Y.T' (Sum.map Prod.snd id (rawRowVal r))) := by
  rcases r with ⟨i,e⟩ | o
  · have hb := e.property
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hb
    exact h.region.near_bond hb.1 ht
  · exact h.region.near_block o.property ht

theorem MatchedState.rowFar_eq (r : R) :
    X.rowFar s' (projRow X.T X.T' (rawRowVal r)) = Y.rowFar s (rawRowVal r) := by
  unfold StepOn.rowFar
  dsimp only
  rw [h.region.rowRest_eq h.integration V q q' h.spin.toSpinAgreement r h.spin,
    h.region.rowStat_eq h.integration V q q' h.spin.toSpinAgreement r]
  unfold StepOn.beyond
  simp only [h.rowNear_iff (by norm_num : (5 : ℝ) ≤ 50) r,
    h.rowNear_iff (by norm_num : (8 : ℝ) ≤ 50) r]

theorem MatchedState.bondFar_eq (e : Y.T'.bondsIn P) :
    X.bondFar s' (h.region.coarseEdgesEquiv e) = Y.bondFar s e := by
  unfold StepOn.bondFar
  dsimp only
  rw [← h.region.quad_eq h.integration V q q' h.spin]
  simp only [energyU_reindex, energyZ_reindex, energyN_reindex,
    RegionLift.normalEquiv, Equiv.sumCongr_apply, Equiv.prodCongr_apply]
  unfold StepOn.beyond
  exact if_congr (h.region.near_coarse_bond (coarse_place_mem e.property) (by norm_num)) rfl rfl

theorem MatchedState.plaquetteFar_eq (o : Y.T'.plaquettesIn P) :
    X.plaquetteFar s' (h.region.plaquetteEquiv o) = Y.plaquetteFar s o := by
  unfold StepOn.plaquetteFar
  dsimp only
  rw [← h.region.quad_eq h.integration V q q' h.spin]
  simp only [energyN_reindex, RegionLift.normalEquiv, Equiv.sumCongr_apply]
  have ho := o.property
  simp only [Periods.plaquettesIn, Finset.mem_filter] at ho
  unfold StepOn.beyond
  exact if_congr (h.region.near_plaquette ho.1 (by norm_num)) rfl rfl

theorem MatchedState.parent_test {x o : Lattice} (hx : x ∈ Y.sites P) (ho : o ∈ P) :
    X.T.blockOf X.g X.T' (X.T.proj x) = X.T'.proj o ↔
      Y.T.blockOf Y.g Y.T' x = o := by
  rw [h.region.parent_index_eq]
  exact ⟨h.region.patch.coarse_inj (h.region.in_parent hx) ho, congrArg X.T'.proj⟩

theorem MatchedState.endWeight_eq {e : EdgeOf Lattice} (he : e ∈ Y.edges P)
    {o : Lattice} (ho : o ∈ P) :
    endWeight X.g X.T X.T' (X.T.projEdge e) (X.T'.proj o) =
      endWeight Y.g Y.T Y.T' e o := by
  have hb := he
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at hb
  have ht : X.T.tip (X.T.projEdge e) = X.T.proj (Y.T.tip e) := by
    rw [h.region.folded.plane.1]
    simp [Periods.tip, Periods.step, Periods.projEdge, Periods.plane]
  unfold endWeight
  rw [ht]
  simp only [Periods.projEdge, h.parent_test hb.1 ho, h.parent_test hb.2 ho]
  split_ifs <;> rfl

theorem MatchedState.coarseEndWeight_eq {e : EdgeOf Lattice} (he : e ∈ Y.T'.bondsIn P)
    {o : Lattice} (ho : o ∈ P) :
    coarseEndWeight X.T' (X.T'.projEdge e) (X.T'.proj o) = coarseEndWeight Y.T' e o := by
  have hb := he
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hb
  have ht : X.T'.tip (X.T'.projEdge e) = X.T'.proj (Y.T'.tip e) := by
    rw [h.region.folded.plane.2]
    simp [Periods.tip, Periods.step, Periods.projEdge, Periods.plane]
  unfold coarseEndWeight
  rw [ht]
  have h₁ : X.T'.proj e.1 = X.T'.proj o ↔ e.1 = o :=
    ⟨h.region.patch.coarse_inj hb.1 ho, congrArg X.T'.proj⟩
  have h₂ : X.T'.proj (Y.T'.tip e) = X.T'.proj o ↔ Y.T'.tip e = o :=
    ⟨h.region.patch.coarse_inj hb.2 ho, congrArg X.T'.proj⟩
  simp only [Periods.projEdge, h₁, h₂]
  split_ifs <;> rfl

theorem MatchedState.cornerWeight_eq {a : Lattice} (ha : a ∈ Y.T'.plaquettesIn P)
    {o : Lattice} (ho : o ∈ P) :
    cornerWeight X.T' (X.T'.proj a) (X.T'.proj o) = cornerWeight Y.T' a o := by
  have ha' := ha
  simp only [Periods.plaquettesIn, Finset.mem_filter] at ha'
  have htest (x : Lattice) (hx : x ∈ P) :
      X.T'.proj x = X.T'.proj o ↔ x = o :=
    ⟨h.region.patch.coarse_inj hx ho, congrArg X.T'.proj⟩
  have hstep (x : Lattice) (i : Fin 2) :
      X.T'.proj x + X.T'.step i = X.T'.proj (x + Y.T'.step i) := by
    rw [h.region.folded.plane.2]
    simp [Periods.step, Periods.plane]
  unfold cornerWeight
  simp only [hstep, htest _ ha'.1, htest _ ha'.2.1, htest _ ha'.2.2.1, htest _ ha'.2.2.2]
  split_ifs <;> rfl

/-- The complete finite-range exponent is the same on both sides of the projection. -/
theorem MatchedState.locExp_eq {o : Lattice} (ho : o ∈ P) :
    X.locExp s' (X.T'.proj o) = Y.locExp s o := by
  classical
  unfold StepOn.locExp
  dsimp only
  rw [show Y.b = X.b from congrArg StepData.b h.region.folded.data]
  refine congrArg₂ (· - ·) (congrArg (fun z : ℝ => -X.b * z)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_)) ?_
  · rw [← Finset.sum_attach (X.edges P'), ← Finset.sum_attach (Y.edges P)]
    symm
    apply Fintype.sum_equiv h.region.edgesEquiv
    intro e
    refine congrArg₂ (· * ·) (h.endWeight_eq e.property ho).symm ?_
    apply Finset.sum_congr rfl
    intro i _
    exact (h.rowFar_eq (.inl (i,e))).symm
  · simp only [Finset.sum_filter]
    rw [← Finset.sum_attach P', ← Finset.sum_attach P]
    symm
    apply Fintype.sum_equiv h.region.blocksEquiv
    intro a
    have he : (h.region.blocksEquiv a).val = X.T'.proj o ↔ a.val = o :=
      ⟨h.region.patch.coarse_inj a.property ho, congrArg X.T'.proj⟩
    by_cases ha : a.val = o
    · rw [ite_eq_left ha, ite_eq_left (he.mpr ha)]
      exact (h.rowFar_eq (.inr a)).symm
    · rw [ite_eq_right ha, ite_eq_right (mt he.mp ha)]
  · symm
    apply Fintype.sum_equiv h.region.coarseEdgesEquiv
    intro e
    exact congrArg₂ (· * ·) (h.coarseEndWeight_eq e.property ho).symm (h.bondFar_eq e).symm
  · symm
    apply Fintype.sum_equiv h.region.plaquetteEquiv
    intro a
    exact congrArg₂ (· * ·) (h.cornerWeight_eq a.property ho).symm (h.plaquetteFar_eq a).symm
  · simp only [Finset.sum_filter]
    rw [← Finset.sum_attach (X.free P' m'), ← Finset.sum_attach (Y.free P m)]
    symm
    apply Fintype.sum_equiv h.region.freeEquiv
    intro x
    have hx := x.property
    simp only [StepOn.free, Finset.mem_filter] at hx
    have he : X.T.blockOf X.g X.T' (h.region.freeEquiv x) = X.T'.proj o ↔
        Y.T.blockOf Y.g Y.T' x = o := h.parent_test hx.1 ho
    by_cases hn : Y.T.blockOf Y.g Y.T' x = o
    · rw [ite_eq_left hn, ite_eq_left (he.mpr hn)]
      unfold StepOn.beyond
      symm
      apply if_congr (h.region.near_site hx.1 (by norm_num : (14 : ℝ) ≤ 50)) rfl
      change Real.log (inner ℝ (X.parent V (X.T.proj x) : Amb n) (q' (X.T.proj x))) =
        Real.log (inner ℝ (Y.parent (V₀ V) x : Amb n) (q x))
      rw [h.region.parent_eq V x, h.spin.sites x hx.1]
    · rw [ite_eq_right hn, ite_eq_right (mt he.mp hn)]

end SigmaModel.TorusWeightsProof
