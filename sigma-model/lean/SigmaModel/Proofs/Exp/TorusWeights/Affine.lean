module

public import SigmaModel.Proofs.Exp.TorusWeights.Physical
public import SigmaModel.Proofs.Exp.TorusWeights.Sampling

/-! The affine field and its mean on the matched sampling region (L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image (projLabel X.T X.T'))
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "R" => ((Fin 2 × Subtype (fun x => x ∈ Y.edges P)) ⊕
  Subtype (fun o => o ∈ P))

/-- The ambient row index of a row belonging to the finite region. -/
@[expose] def rawRowVal (r : R) : RowOf Lattice ⊕ Lattice :=
  Sum.map (Prod.map id Subtype.val) Subtype.val r

include h

theorem RegionLift.rowK_eq (hk : KernelData X) (r : R) {x : Lattice}
    (hx : x ∈ Y.sites P) :
    X.rowK (projRow X.T X.T' (rawRowVal r)) (X.T.proj x) = Y.rowK (rawRowVal r) x := by
  rcases r with ⟨i,e⟩ | o
  · exact h.row_fine_eq hk (r := (i,e.val)) e.property hx
  · exact h.row_block_eq hk o.property hx

theorem RegionLift.phys_eq (hd : IntegrationData X) (V : Config G' n)
    (q : Config Lattice n) (q' : Config G n)
    (hq : SampleAgreement (X := X) (Y := Y) (C := C) V q q') (r : R) :
    X.phys P' q' V (projRow X.T X.T' (rawRowVal r)) =
      Y.phys P q (V₀ V) (rawRowVal r) := by
  rcases r with ⟨i,e⟩ | o
  · exact h.phys_fine_eq hd V q q' hq i e.property
  · exact h.phys_block_eq hd V q q' hq o.property

omit h in
/-- A selected row is in particular a row belonging to its finite region. -/
@[expose] noncomputable def selectedRaw (r : Y.rows P m) : R :=
  match h : r.val with
  | .inl e => .inl (e.1, ⟨e.2, (mem_rows_fine Y P m e).mp (h ▸ r.property) |>.1⟩)
  | .inr o => .inr ⟨o, (mem_rows_block Y P m o).mp (h ▸ r.property) |>.1⟩

omit h in
theorem selectedRaw_val (r : Y.rows P m) : rawRowVal (selectedRaw r) = r.val := by
  unfold selectedRaw
  split <;> rename_i e he <;> simpa [rawRowVal] using he.symm

variable (hd : IntegrationData X) (V : Config G' n)
    (q : Config Lattice n) (q' : Config G n)
    (hq : SpinAgreement (X := X) (Y := Y) (C := C) q q')

local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include hd hq

omit hd hq in
theorem RegionLift.cutA_eq : X.cutA = Y.cutA := by
  have he := h.folded.data.symm
  exact congrArg (fun D : StepData => fun t => Bg.descendingCutoff
    ((D.Kc * D.u) ^ 2) ((2 * D.Kc * D.u) ^ 2) t) he

/-- The affine offset on the projected row equals the plane offset. -/
theorem RegionLift.affine_eq (r : R) :
    X.affine s' (projRow X.T X.T' (rawRowVal r)) = Y.affine s (rawRowVal r) := by
  unfold StepOn.affine
  dsimp only
  rw [h.phys_eq hd V _ _ (h.parent_agreement V) r]
  congr 1
  rw [← Finset.sum_attach (X.fixed P' m'), ← Finset.sum_attach (Y.fixed P m)]
  symm
  apply Fintype.sum_equiv h.fixedEquiv
  intro x
  have hx := x.property
  simp only [StepOn.fixed, Finset.mem_filter] at hx
  change (Y.rowK (rawRowVal r) x * Y.cutA (Y.turnSq (V₀ V) q x)) • Y.coord (V₀ V) q x =
    (X.rowK (projRow X.T X.T' (rawRowVal r)) (X.T.proj x) *
      X.cutA (X.turnSq V q' (X.T.proj x))) • X.coord V q' (X.T.proj x)
  rw [h.rowK_eq hd.toKernelData r hx.1, h.turnSq_eq hq V hx.1, h.coord_eq hq V hx.1,
    h.cutA_eq]

/-- The Gaussian mean agrees coordinate by coordinate at the free sites. -/
theorem RegionLift.mu_eq (x : Y.free P m) :
    X.mu s' (h.freeEquiv x) = Y.mu s x := by
  classical
  have hx := x.property
  have hx' := (h.freeEquiv x).property
  unfold StepOn.mu
  dsimp only
  rw [dite_eq_left hx, dite_eq_left hx']
  apply tangentMean_reindex h.freeEquiv h.rowsEquiv
  · intro r y
    have hy := y.property
    simp only [StepOn.free, Finset.mem_filter] at hy
    change X.rowK (projRow X.T X.T' r.val) (X.T.proj y) = Y.rowK r.val y
    rw [← selectedRaw_val r]
    exact h.rowK_eq hd.toKernelData _ hy.1
  · exact h.cov_eq hd.toKernelData.toPrecisionData
  · intro y
    exact h.parent_eq V y
  · intro r
    change X.affine s' (projRow X.T X.T' r.val) = Y.affine s r.val
    rw [← selectedRaw_val r]
    exact h.affine_eq hd V q q' hq _

/-- The complete affine field transports for any corresponding vectors on the free sites. -/
theorem RegionLift.affineAt_eq (r : R) (z : Lattice → Amb n) (z' : G → Amb n)
    (hz : ∀ x : Y.free P m, z' (h.freeEquiv x) = z x) :
    X.affineAt s' z' (projRow X.T X.T' (rawRowVal r)) = Y.affineAt s z (rawRowVal r) := by
  unfold StepOn.affineAt
  dsimp only
  rw [h.affine_eq hd V q q' hq r]
  congr 1
  rw [← Finset.sum_attach (X.free P' m'), ← Finset.sum_attach (Y.free P m)]
  symm
  apply Fintype.sum_equiv h.freeEquiv
  intro x
  have hx := x.property
  simp only [StepOn.free, Finset.mem_filter] at hx
  change Y.rowK (rawRowVal r) x • z x =
    X.rowK (projRow X.T X.T' (rawRowVal r)) (X.T.proj x) • z' (h.freeEquiv x)
  rw [h.rowK_eq hd.toKernelData r hx.1, hz]

theorem RegionLift.resid_eq (r : R) :
    X.resid s' (projRow X.T X.T' (rawRowVal r)) = Y.resid s (rawRowVal r) := by
  unfold StepOn.resid
  exact h.affineAt_eq hd V q q' hq r _ _ (h.mu_eq hd V q q' hq)

theorem RegionLift.rowStat_eq (r : R) :
    X.rowStat s' (projRow X.T X.T' (rawRowVal r)) = Y.rowStat s (rawRowVal r) := by
  unfold StepOn.rowStat
  rw [h.resid_eq hd V q q' hq r]

theorem RegionLift.rowRest_eq (r : R)
    (hq' : SampleAgreement (X := X) (Y := Y) (C := C) V q q') :
    X.rowRest s' (projRow X.T X.T' (rawRowVal r)) = Y.rowRest s (rawRowVal r) := by
  unfold StepOn.rowRest
  dsimp only
  rw [h.phys_eq hd V q q' hq' r]
  have he := h.affineAt_eq hd V q q' hq r (Y.coord (V₀ V) q) (X.coord V q') (fun x => by
    have hx := x.property
    simp only [StepOn.free, Finset.mem_filter] at hx
    exact h.coord_eq hq V hx.1)
  exact congrArg (fun z : Amb n => (‖Y.phys P q (V₀ V) (rawRowVal r)‖ ^ 2 -
    ‖z‖ ^ 2) / 2) he

end SigmaModel.TorusWeightsProof
