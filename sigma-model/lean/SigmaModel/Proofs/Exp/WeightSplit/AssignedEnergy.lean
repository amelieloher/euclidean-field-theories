module

public import SigmaModel.Proofs.Exp.WeightSplit.ReadGeometry
public import SigmaModel.Proofs.Exp.WeightSplit.Tail

/-!
# Assigned energy comparisons for WeightSplit (L1433–L1442, L1501–L1505)

In the common region, the energy data of a component agree on the
assigned rows and on every retained kernel entry used by those rows.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem close_place_le {a b : Lattice} {v : ℝ} (h : Close X.T a b v) :
    X.T.placeDist a b ≤ v := by
  obtain ⟨z,hz,hd⟩ := h
  let f (p : {p : Lattice // X.T.proj p = 0}) := euclNorm (a - b + 2 • p.val) / 2
  have hb : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨p,rfl⟩
    exact div_nonneg (ObsTorus.euclNorm_nonneg _) (by norm_num)⟩
  exact (ciInf_le hb ⟨z,hz⟩).trans hd

theorem near_transfer {C : Finset (StepLabel G G')} {a b : Lattice} {v r t : ℝ}
    (hna : X.Near (StepOn.patternOf C) v a) (hab : Close X.T a b r)
    (ht : v * X.M + r ≤ t * X.M) :
    X.Near (StepOn.patternOf C) t b := by
  obtain ⟨k,hk,hd⟩ := hna
  exact ⟨k,hk,close_place_le X ((hab.symm.trans (Close.of_le hd)).mono (by linarith))⟩

/-- Position of an output residual row. -/
@[expose] def residualPos (h : RowOf G' ⊕ G') : Lattice :=
  Sum.elim (fun r => coarsePos X r.2) (fun Y => X.g.plaquettePlace (X.T'.lift Y)) h

private theorem near_mono {C : Finset (StepLabel G G')} {a : Lattice} {v w : ℝ}
    (hv : v ≤ w) (h : X.Near (StepOn.patternOf C) v a) :
    X.Near (StepOn.patternOf C) w a := by
  obtain ⟨k,hk,hd⟩ := h
  exact ⟨k,hk,hd.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))⟩

private theorem coarse_project_close (hc : X.T.IsCoarse X.g X.T') {a Y : Lattice}
    {i : Fin 2} {r : ℝ} (h : Close X.T a (X.g.coarsePlace (Y,i)) r) :
    Close X.T a (X.g.coarsePlace (X.T'.lift (X.T'.proj Y),i)) r := by
  let z := X.T'.lift (X.T'.proj Y) - Y
  have hz : X.T'.proj z = 0 := by simp [z,X.T'.proj_lift]
  have hp := (hc _).mpr ⟨z,hz,rfl⟩
  have he : X.g.coarsePlace (X.T'.lift (X.T'.proj Y),i) =
      X.g.coarsePlace (Y,i) + 2 • (X.g.mat *ᵥ z) := by
    have hy : X.T'.lift (X.T'.proj Y) = Y + z := by dsimp [z]; abel
    rw [hy]
    unfold StepGrid.coarsePlace
    rw [show edgePlace (Y + z,i) = edgePlace (Y,i) + 2 • z by
      ext j
      simp [edgePlace, two_mul]
      ring, Matrix.mulVec_add, Matrix.mulVec_smul]
    ext j
    simp [Pi.add_apply]
    ring
  rw [he]
  simpa using h.shift (p := 0) (map_zero _) hp

theorem isoN_close (hc : X.T.IsCoarse X.g X.T') {h : RowOf G' ⊕ G'}
    {r : RowOf G'} (hn : X.ker.isoN h r ≠ 0) :
    Close X.T (residualPos X h) (coarsePos X r.2) (cutRange X.M) := by
  obtain ⟨⟨j,z,i⟩,hz,hk⟩ := ObsEnergy.foldKernel_ne_zero hn
  change (j,X.T'.proj z,i) = r at hz
  have hd : placeDist (residualPos X h) (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    cases h <;> by_contra hn' <;> exact hk (ite_eq_right hn')
  rw [← hz]
  exact coarse_project_close X hc (Close.plane hd)

structure AssignedContext (C D : Finset (StepLabel G G')) (V : Config G' n)
    (A AC : G' → Option Lattice) : Prop where
  localData : LocalData X C D (readBlocks X C)
  output : X.selections.test X.T' X.u' V C
  radius : 0 < X.S.rStar
  threshold : 0 < X.u'
  maskRange : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side
  choices : ∀ Y ∈ supportUnion X.supp C ∪ supportUnion X.supp D,
    X.Near (StepOn.patternOf C) 14 (X.g.blockPlace (X.T'.lift Y)) → A Y = AC Y

namespace AssignedContext

variable {X} {C D : Finset (StepLabel G G')} {V : Config G' n}
  {A AC : G' → Option Lattice} (h : AssignedContext X C D V A AC)
  (q : Config G n)

local notation "B" => supportUnion X.supp C ∪ supportUnion X.supp D
local notation "m" => StepOn.patternOf C
local notation "mU" => StepOn.patternOf (C ∪ D)
local notation "E" => X.edges B
local notation "F" => X.T'.bondsIn B
local notation "P" => X.T'.plaquettesIn B
local notation "DU" => X.energyIn B (decide (hasOutput mU)) q V (X.chosen A q)
local notation "DC" => X.energyIn B (decide (hasOutput m)) q V (X.chosen AC q)

include h

private theorem mask_short {e : EdgeOf G'} (he : X.Near m 8 (coarsePos X e))
    (hm : ¬ hasOutput m) :
    X.T'.mask X.S.rStar X.u' V e = 1 ∧ ‖X.T'.diff V e‖ ≤ X.u' := by
  obtain ⟨k,hk,hd⟩ := he
  obtain ⟨l,hl,hm',Y,hY,hcentre⟩ :=
    mark_centre X h.localData.grid h.localData.coarse hk
  have hc' := (hcentre.symm.trans (Close.of_le hd).symm).mono (by
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.localData.grid.side_pos
    linarith [h.localData.scale] : (X.g.side : ℝ) + 1 + 8 * X.M ≤ 10 * X.M)
  have hm1 := mask_one_near_place X h.localData.grid h.localData.coarse h.localData.scale
    h.radius h.threshold h.maskRange h.output hm hl hY hc'
  refine ⟨hm1,?_⟩
  have hm2 : ∀ f : Bond 0, ‖bondDiff (X.T'.extend V) f‖ ≤
      X.u' * Real.exp (bondDist (X.T'.liftBond e) f / X.S.rStar) := by
    unfold Periods.mask at hm1
    by_contra hn
    rw [ite_eq_right hn] at hm1
    norm_num at hm1
  have hdiff := hm2 (X.T'.liftBond e)
  have heq : bondDiff (X.T'.extend V) (X.T'.liftBond e) = X.T'.diff V e := by
    unfold bondDiff Periods.extend Periods.diff Periods.tip Periods.step Bond.tip Periods.liftBond
    rw [LocSiteSums.toLattice_add, LocSiteSums.toLattice_step, LocSiteSums.toLattice_toPlane,
      map_add,X.T'.proj_lift]
  rw [heq] at hdiff
  simpa [bondDist] using hdiff

theorem zeta_same (r : Fin 2 × F) (hr : X.Near m 8 (coarsePos X r.2.val)) :
    (DU).ζ r = (DC).ζ r := by
  by_cases hm : hasOutput m
  · have hmU := hasOutput_union_left (D := D) hm
    simp only [EnergyData.ζ, EnergyData.Long, StepOn.energyIn, decide_eq_true hmU,
      decide_eq_true hm, EnergyData.X']
  · by_cases hmU : hasOutput mU
    · obtain ⟨hmask,hshort⟩ := mask_short h hr hm
      simp [EnergyData.ζ, EnergyData.Long, StepOn.energyIn, EnergyData.X', hmU, hm,
        not_lt.mpr hshort, hmask]
    · simp only [EnergyData.ζ, EnergyData.Long, StepOn.energyIn, decide_eq_false hmU,
        decide_eq_false hm, EnergyData.X']

theorem obs_same (Y : (B : Finset G')) (hY : X.Near m 14 (X.g.blockPlace (X.T'.lift Y))) :
    (DU).obs Y = (DC).obs Y := by
  simp only [StepOn.energyIn, StepOn.chosen, h.choices Y Y.property hY]

theorem zw_same (r : (Fin 2 × E) ⊕ (B : Finset G'))
    (hr : X.Near m 7 (rowPos X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    (DU).zw r = (DC).zw r := by
  unfold EnergyData.zw
  apply Finset.sum_congr rfl
  intro f _
  let r' := Sum.map (Prod.map id Subtype.val) Subtype.val r
  by_cases hn : X.ker.isoM r' (f.1,f.2.val) = 0
  · simp [StepOn.energyIn, r', hn]
  · have hf : X.Near m 8 (coarsePos X f.2.val) :=
      near_transfer X (C := C) (a := rowPos X r') (b := coarsePos X f.2.val)
        (v := 7) (r := cutRange X.M) (t := 8) hr
        (isoM_close X h.localData.coarse (h := r') (r := (f.1,f.2.val)) hn)
        (by linarith [cut_le X,range_le X])
    rw [zeta_same h q f hf]
    rfl

theorem Nζ_same (r : (Fin 2 × F) ⊕ P)
    (hr : X.Near m 7 (residualPos X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    (DU).Nζ r = (DC).Nζ r := by
  unfold EnergyData.Nζ
  apply Finset.sum_congr rfl
  intro f _
  let r' := Sum.map (Prod.map id Subtype.val) Subtype.val r
  by_cases hn : X.ker.isoN r' (f.1,f.2.val) = 0
  · simp [StepOn.energyIn, r', hn]
  · have hf : X.Near m 8 (coarsePos X f.2.val) :=
      near_transfer X (C := C) (a := residualPos X r') (b := coarsePos X f.2.val)
        (v := 7) (r := cutRange X.M) (t := 8) hr
        (isoN_close X h.localData.coarse (h := r') (r := (f.1,f.2.val)) hn)
        (by linarith [cut_le X,range_le X])
    rw [zeta_same h q f hf]
    rfl

theorem F_same (e : E) (he : X.Near m 5 (X.T.bondPlace e)) :
    (DU).F e = (DC).F e := by
  have hw (i : Fin 2) : (DU).zw (Sum.inl (i,e)) = (DC).zw (Sum.inl (i,e)) :=
    zw_same h q (Sum.inl (i,e)) (near_mono X (C := C) (v := 5) (w := 7) (by norm_num) he)
  unfold EnergyData.F
  simp only [hw]
  rfl

theorem B_same (Y : (B : Finset G')) (hY : X.Near m 5 (X.g.blockPlace (X.T'.lift Y))) :
    (DU).B Y = (DC).B Y := by
  unfold EnergyData.B
  have hy14 := near_mono X (C := C) (v := 5) (w := 14) (by norm_num) hY
  have hy7 := near_mono X (C := C) (v := 5) (w := 7) (by norm_num) hY
  rw [obs_same h q Y hy14, zw_same h q (Sum.inr Y) hy7]

theorem C_same (f : F) (hf : X.Near m 5 (coarsePos X f.val)) :
    (DU).C f = (DC).C f := by
  by_cases hm : hasOutput m
  · have hmU := hasOutput_union_left (D := D) hm
    simp only [EnergyData.C, EnergyData.Long, StepOn.energyIn, decide_eq_true hmU,
      decide_eq_true hm]
  · by_cases hmU : hasOutput mU
    · obtain ⟨_,hshort⟩ := mask_short h (near_mono X (C := C) (v := 5) (w := 8) (by norm_num) hf) hm
      simp [EnergyData.C, EnergyData.Long, StepOn.energyIn, hmU, hm, hshort]
    · simp only [EnergyData.C, EnergyData.Long, StepOn.energyIn, decide_eq_false hmU,
        decide_eq_false hm]

theorem N_same (r : (Fin 2 × F) ⊕ P)
    (hr : X.Near m 5 (residualPos X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    (DU).N r = (DC).N r := by
  unfold EnergyData.N
  rw [Nζ_same h q r (near_mono X (C := C) (v := 5) (w := 7) (by norm_num) hr)]

private theorem obs_sum_same (f : F) (i : Fin 2) (hf : X.Near m 5 (coarsePos X f.val)) :
    (∑ Y, (DU).isoM (Sum.inr Y) (i,f) • (DU).obs Y) =
      ∑ Y, (DC).isoM (Sum.inr Y) (i,f) • (DC).obs Y := by
  apply Finset.sum_congr rfl
  intro Y _
  change X.ker.isoM (Sum.inr Y.val) (i,f.val) • (DU).obs Y =
    X.ker.isoM (Sum.inr Y.val) (i,f.val) • (DC).obs Y
  by_cases hn : X.ker.isoM (Sum.inr Y.val) (i,f.val) = 0
  · simp [hn]
  · have hY : X.Near m 14 (X.g.blockPlace (X.T'.lift Y)) :=
      near_transfer X (C := C) (a := coarsePos X f.val)
        (b := rowPos X (Sum.inr Y.val)) (v := 5) (r := cutRange X.M) (t := 14) hf
        (isoM_close X h.localData.coarse (h := Sum.inr Y.val) (r := (i,f.val)) hn).symm
        (by linarith [cut_le X,range_le X])
    rw [obs_same h q Y hY]

theorem U_same (f : F) (hf : X.Near m 5 (coarsePos X f.val)) :
    (DU).U f = (DC).U f := by
  unfold EnergyData.U
  apply Finset.sum_congr rfl
  intro i _
  have hf8 := near_mono X (C := C) (v := 5) (w := 8) (by norm_num) hf
  rw [zeta_same h q (i,f) hf8, obs_sum_same h q f i hf]
  rfl

private theorem zw_sum_same (f : F) (i : Fin 2) (hf : X.Near m 5 (coarsePos X f.val)) :
    (∑ ρ, (DU).isoM ρ (i,f) • (DU).zw ρ) =
      ∑ ρ, (DC).isoM ρ (i,f) • (DC).zw ρ := by
  apply Finset.sum_congr rfl
  intro ρ _
  let r := Sum.map (Prod.map id Subtype.val) Subtype.val ρ
  change X.ker.isoM r (i,f.val) • (DU).zw ρ = X.ker.isoM r (i,f.val) • (DC).zw ρ
  by_cases hn : X.ker.isoM r (i,f.val) = 0
  · simp [hn]
  · have hr : X.Near m 7 (rowPos X r) :=
      near_transfer X (C := C) (a := coarsePos X f.val)
        (b := rowPos X r) (v := 5) (r := cutRange X.M) (t := 7) hf
        (isoM_close X h.localData.coarse (h := r) (r := (i,f.val)) hn).symm
        (by linarith [cut_le X,range_le X])
    rw [zw_same h q ρ hr]

private theorem Nζ_sum_same (f : F) (i : Fin 2) (hf : X.Near m 5 (coarsePos X f.val)) :
    (∑ r, (DU).isoN r (i,f) • (DU).Nζ r) =
      ∑ r, (DC).isoN r (i,f) • (DC).Nζ r := by
  apply Finset.sum_congr rfl
  intro ρ _
  let r := Sum.map (Prod.map id Subtype.val) Subtype.val ρ
  change X.ker.isoN r (i,f.val) • (DU).Nζ ρ = X.ker.isoN r (i,f.val) • (DC).Nζ ρ
  by_cases hn : X.ker.isoN r (i,f.val) = 0
  · simp [hn]
  · have hr : X.Near m 7 (residualPos X r) :=
      near_transfer X (C := C) (a := coarsePos X f.val)
        (b := residualPos X r) (v := 5) (r := cutRange X.M) (t := 7) hf
        (isoN_close X h.localData.coarse (h := r) (r := (i,f.val)) hn).symm
        (by linarith [cut_le X,range_le X])
    rw [Nζ_same h q ρ hr]

theorem Z_same (f : F) (hf : X.Near m 5 (coarsePos X f.val)) :
    (DU).Z f = (DC).Z f := by
  unfold EnergyData.Z
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hf8 := near_mono X (C := C) (v := 5) (w := 8) (by norm_num) hf
  rw [zeta_same h q (i,f) hf8, zw_sum_same h q f i hf, Nζ_sum_same h q f i hf]

end AssignedContext

end SigmaModel.ExpWeightSplit
