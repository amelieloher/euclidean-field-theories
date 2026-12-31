module

public import SigmaModel.Proofs.Lift.Edge.Paths
public import SigmaModel.Proofs.Lift.Equivariance.Cutoff
public import SigmaModel.Proofs.Lift.Gluing.PeriodGeometry
public import SigmaModel.Proofs.Lift.Gluing.PredictionFold
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights
public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-! Geometry of the receiving completion for LiftOneEdge, L4018–L4020 and L4044. -/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftEdge

open Tools ObsTorus LiftOneProof

variable {n L : ℕ} [NeZero L]

/-- Data of a receiving patch. -/
structure Patch (D : LiftStepData n L) (X : TorusChain) (i : ℕ) where
  phi : ℝ → ℝ
  grid : D.grid = ordinaryGrid phi L
  period : LiftPatchPeriod D X i
  side : (1 : ℝ) ≤ L
  log : 16 ≤ Real.log D.strength
  next : D.strength / 2 ≤ D.nextStrength
  scale : Real.log D.strength ^ 45 ≤ Real.sqrt D.strength

namespace Patch

variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ} (H : Patch D X i)

noncomputable abbrev s (_H : Patch D X i) := Real.log D.strength
abbrev T (_H : Patch D X i) := X.per i
abbrev U (_H : Patch D X i) := X.per (i + 1)
noncomputable abbrev A (_H : Patch D X i) := (liftAux L D.strength).per 0
noncomputable abbrev B (_H : Patch D X i) := (liftAux L D.strength).per 1

include H

theorem lawful : D.grid.IsLawful := by rw [H.grid]; exact ordinaryGrid_isLawful H.phi (NeZero.pos L)
omit [NeZero L] in
theorem side_eq : D.grid.side = L := by rw [H.grid]; rfl
theorem auxCoarse : H.A.IsCoarse D.grid H.B := LiftOneProof.aux_coarse D H.grid

omit [NeZero L] in
theorem strength_pos : 0 < D.strength := by
  apply Real.sqrt_pos.mp
  exact (pow_pos (by linarith [H.log] : 0 < Real.log D.strength) 45).trans_le H.scale

theorem parentDist_upper (x : X.Grp i) (Y : X.Grp (i + 1)) :
    X.liftParentDist D.grid i x Y ≤ L * (1 + H.U.dist (H.T.blockOf D.grid H.U x) Y) := by
  rw [LiftChordProof.parentDist_eq_place X D.grid i H.period.1]
  let P := D.grid.blockPlace (H.U.lift (H.T.blockOf D.grid H.U x))
  have h := placeDist_triangle H.T (H.T.sitePlace x) P (D.grid.blockPlace (H.U.lift Y))
  have hh := place_near_parent H.lawful H.T H.U H.period.1 x
  rw [H.side_eq] at hh
  change H.T.placeDist (H.T.sitePlace x) P ≤ (L : ℝ) at hh
  change H.T.placeDist (H.T.sitePlace x) _ ≤
    H.T.placeDist (H.T.sitePlace x) P + H.T.placeDist
      (D.grid.blockPlace (H.U.lift (H.T.blockOf D.grid H.U x))) _ at h
  rw [block_place_dist H.lawful H.T H.U H.period.1, H.side_eq] at h
  linarith

theorem fineDist_upper (x y : X.Grp i) :
    H.T.dist x y ≤ L * (2 + H.U.dist (H.T.blockOf D.grid H.U x)
      (H.T.blockOf D.grid H.U y)) := by
  let P := D.grid.blockPlace (H.U.lift (H.T.blockOf D.grid H.U x))
  let Q := D.grid.blockPlace (H.U.lift (H.T.blockOf D.grid H.U y))
  have h₁ := placeDist_triangle H.T (H.T.sitePlace x) P (H.T.sitePlace y)
  have h₂ := placeDist_triangle H.T P Q (H.T.sitePlace y)
  have hp := place_near_parent H.lawful H.T H.U H.period.1 x
  have hq := place_near_parent H.lawful H.T H.U H.period.1 y
  rw [← placeDist_symm H.T Q (H.T.sitePlace y)] at hq
  have hh : H.T.placeDist P Q = L * H.U.dist (H.T.blockOf D.grid H.U x)
      (H.T.blockOf D.grid H.U y) := by
    dsimp only [P, Q]
    rw [block_place_dist H.lawful H.T H.U H.period.1, H.side_eq]
  rw [H.side_eq] at hp hq
  change H.T.placeDist (H.T.sitePlace x) P ≤ (L : ℝ) at hp
  change H.T.placeDist Q (H.T.sitePlace y) ≤ (L : ℝ) at hq
  rw [hh] at h₂
  rw [site_place_dist] at h₁
  linarith

omit [NeZero L] in
/-- The centre-distance infimum is attained by a coarse representative. -/
theorem centre_witness (x : X.Grp i) (Y : X.Grp (i + 1)) :
    ∃ z : Lattice, H.U.proj z = Y ∧
      D.grid.centreDist (H.T.lift x) z = X.liftParentDist D.grid i x Y := by
  rw [LiftChordProof.parentDist_eq_place X D.grid i H.period.1]
  obtain ⟨p, hp, he⟩ := place_attained H.T (H.T.sitePlace x)
    (D.grid.blockPlace (H.U.lift Y))
  obtain ⟨w, hw, rfl⟩ := (H.period.1 p).mp hp
  let z := H.U.lift Y - w
  refine ⟨z, by simp [z, hw, H.U.proj_lift], ?_⟩
  rw [← he]
  have hd : H.T.sitePlace x - D.grid.blockPlace (H.U.lift Y) + 2 • (D.grid.mat *ᵥ w) =
      2 • H.T.lift x - D.grid.blockPlace z := by
    rw [Periods.sitePlace, block_place_eq, block_place_eq, Matrix.mulVec_sub]
    abel
  rw [hd, centre_distance]
  ring

/-- A coordinate segment from the parent block to another block cannot increase the
centre distance beyond that of the other block. -/
private theorem centre_mono (x : Lattice) {v w : Lattice}
    (hw : ∀ j, min 0 (v j) ≤ w j ∧ w j ≤ max 0 (v j)) :
    D.grid.centreDist x (D.grid.index x + w) ≤
      D.grid.centreDist x (D.grid.index x + v) := by
  let k := x - D.grid.mat *ᵥ D.grid.index x
  have hk := ObsEnergy.offset_mem H.lawful x
  change k ∈ D.grid.block at hk
  rw [H.grid] at hk
  have hb := (ObsGrid.ordinary_mem_block H.phi (NeZero.pos L) k).mp hk
  have hx : k + D.grid.mat *ᵥ D.grid.index x = x := sub_add_cancel _ _
  have he (z : Lattice) : D.grid.centreDist x (D.grid.index x + z) =
      D.grid.centreDist k z := by
    rw [add_comm (D.grid.index x) z, ← LiftFlat.centreDist_shift D.grid k z (D.grid.index x), hx]
  rw [he, he]
  have hc (z : Lattice) (j : Fin 2) :
      D.grid.centre z j = (L : ℝ) * z j + ((L : ℝ) - 1) / 2 := by
    rw [H.grid]
    fin_cases j <;> simp [StepGrid.centre, StepGrid.twiceCentre, StepGrid.mat,
      ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hL : 0 < (L : ℝ) := by linarith [H.side]
  have ha (j : Fin 2) :
      |(k j : ℝ) - D.grid.centre w j| ≤ |(k j : ℝ) - D.grid.centre v j| := by
    rw [hc, hc]
    have hk0 : 0 ≤ (k j : ℝ) := by exact_mod_cast (hb j).1
    have hk1 : (k j : ℝ) ≤ (L : ℝ) - 1 := by
      exact_mod_cast (show k j ≤ (L : ℤ) - 1 by have := (hb j).2; omega)
    by_cases hv : 0 ≤ v j
    · have hw0 : 0 ≤ w j := by have := (hw j).1; omega
      have hw1 : w j ≤ v j := by have := (hw j).2; omega
      by_cases hv0 : v j = 0
      · have : w j = 0 := by omega
        simp [hv0, this]
      have hv1 : (1 : ℝ) ≤ v j := by exact_mod_cast (show (1 : ℤ) ≤ v j by omega)
      have hw0' : 0 ≤ (w j : ℝ) := by exact_mod_cast hw0
      have hw1' : (w j : ℝ) ≤ v j := by exact_mod_cast hw1
      have hprod := mul_le_mul_of_nonneg_left hv1 hL.le
      have hprod₀ := mul_nonneg hL.le hw0'
      have hprod₁ := mul_le_mul_of_nonneg_left hw1' hL.le
      rw [abs_le, abs_of_nonpos (show (k j : ℝ) -
        ((L : ℝ) * v j + ((L : ℝ) - 1) / 2) ≤ 0 by nlinarith)]
      constructor <;> nlinarith
    · have hw0 : w j ≤ 0 := by have := (hw j).2; omega
      have hw1 : v j ≤ w j := by have := (hw j).1; omega
      have hv1 : (v j : ℝ) ≤ -1 := by exact_mod_cast (show v j ≤ -1 by omega)
      have hw0' : (w j : ℝ) ≤ 0 := by exact_mod_cast hw0
      have hw1' : (v j : ℝ) ≤ w j := by exact_mod_cast hw1
      have hprod := mul_le_mul_of_nonneg_left hv1 hL.le
      have hprod₀ := mul_nonpos_of_nonneg_of_nonpos hL.le hw0'
      have hprod₁ := mul_le_mul_of_nonneg_left hw1' hL.le
      rw [abs_le, abs_of_nonneg (show 0 ≤ (k j : ℝ) -
        ((L : ℝ) * v j + ((L : ℝ) - 1) / 2) by nlinarith)]
      constructor <;> nlinarith
  unfold StepGrid.centreDist
  apply Real.sqrt_le_sqrt
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (ha 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (ha 1) 2
  rw [sq_abs, sq_abs] at h0 h1
  exact add_le_add h0 h1

/-- A point in the receiving patch has a short representative relative to the parent.
The entire coordinate segment of this representative belongs to the patch. -/
theorem patch_walk (x : X.Grp i) (Z : X.Grp (i + 1))
    (hZ : Z ∈ patch D X i x) :
    ∃ v : Lattice, H.U.proj (anchor D X i x + v) = Z ∧
      (L : ℝ) * euclNorm v ≤ L * (2 + H.U.dist (H.T.blockOf D.grid H.U x) Z) ∧
      ∀ w : Lattice, (∀ j, min 0 (v j) ≤ w j ∧ w j ≤ max 0 (v j)) →
        H.U.proj (anchor D X i x + w) ∈ patch D X i x := by
  classical
  obtain ⟨z, hz, he⟩ := H.centre_witness x Z
  let o := anchor D X i x
  let v := z - o
  have hv : o + v = z := by dsimp [v]; abel
  refine ⟨v, by rw [hv, hz], ?_, ?_⟩
  · have h := LiftGluingProof.coarseNorm_le_centres D.grid H.lawful (H.T.lift x) z o
    rw [H.side_eq] at h
    have hown := (IndexSpread.proof D.grid H.lawful (H.T.lift x) (H.T.lift x)).2.1
    rw [H.side_eq] at hown
    change (L : ℝ) * euclNorm v ≤ D.grid.centreDist (H.T.lift x) z +
      D.grid.centreDist (H.T.lift x) o at h
    rw [he] at h
    have hh := H.parentDist_upper x Z
    change D.grid.centreDist (H.T.lift x) o ≤ L at hown
    linarith
  · intro w hw
    have hm := H.centre_mono (H.T.lift x) hw
    change D.grid.centreDist (H.T.lift x) (o + w) ≤
      D.grid.centreDist (H.T.lift x) (o + v) at hm
    rw [hv, he] at hm
    have hs : X.liftParentDist D.grid i x Z ≤ H.s ^ 14 := by
      simpa [patch, TorusChain.liftBlocks] using hZ
    simpa [patch, TorusChain.liftBlocks] using
      (parentDist_le X D.grid i x _ (o + w) rfl).trans (hm.trans hs)

theorem pull_dist (x : X.Grp i) (j : AuxCoarse D) :
    H.U.dist (H.T.blockOf D.grid H.U x) (pull D X i x j) ≤ H.B.dist 0 j := by
  have h := ObsTorus.dist_le H.U (z := H.B.lift j)
    (x := H.T.blockOf D.grid H.U x) (y := pull D X i x j) (by
      simp only [pull, map_add]
      change H.U.proj (H.B.lift j) = H.U.proj (anchor D X i x) +
        H.U.proj (H.B.lift j) - H.U.proj (anchor D X i x)
      abel)
  have hh : H.B.dist 0 j = euclNorm (H.B.lift j) := by
    change (Periods.square _ _).dist 0 j = _
    rw [SpinContraction.square_dist_eq_lift, sub_zero]
  rwa [hh]

theorem aux_parent (x : X.Grp i) : D.chart.parent (auxAnchor D X i x) = 0 := by
  change H.A.blockOf D.grid H.B (H.A.proj (H.T.lift x -
    D.grid.mat *ᵥ D.grid.index (H.T.lift x))) = 0
  rw [blockOf_proj H.lawful H.auxCoarse]
  have h := H.lawful.index_add (H.T.lift x -
    D.grid.mat *ᵥ D.grid.index (H.T.lift x)) (D.grid.index (H.T.lift x))
  rw [sub_add_cancel] at h
  have hz : D.grid.index (H.T.lift x -
    D.grid.mat *ᵥ D.grid.index (H.T.lift x)) = 0 := by
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  rw [hz, map_zero]

theorem aux_fine_dist (x : X.Grp i) (y : AuxFine D) :
    H.T.dist x (pullFine D X i x y) ≤ L * (2 + H.B.dist 0 (D.chart.parent y)) := by
  refine (H.fineDist_upper x _).trans ?_
  rw [parent_pull D X i H.lawful H.period]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (H.pull_dist x _) _) (by positivity)

end Patch

section ClippedWeight
variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ} (H : Patch D X i)

omit [NeZero L] in
theorem clipped_weight_one (a : ℝ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (x : X.Grp i) :
    1 ≤ min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) := by
  apply le_min (by linarith [H.log])
  unfold TorusChain.liftChordWeight
  have h₁ : 0 ≤ ∑ e : EdgeOf (X.Grp i),
      Real.exp (-a * H.T.dist x e.1) * X.liftFineChord D.strength i q e :=
    Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
  have h₂ : 0 ≤ ∑ e : EdgeOf (X.Grp (i + 1)),
      Real.exp (-a * X.liftParentDist D.grid i x e.1) *
        X.liftFineChord D.nextStrength (i + 1) V e :=
    Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
  have h₃ : 0 ≤ ∑ y, Real.exp (-a * H.T.dist x y) *
      X.liftParentChord D.grid D.strength i q V y :=
    Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftParentChord; positivity
  linarith

end ClippedWeight

/-- The completion of one receiving patch, on the nonzero cutoff support. -/
structure Receiver {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i) where
  x : X.Grp i
  q : Config (X.Grp i) n
  V : Config (X.Grp (i + 1)) n
  support : X.liftCutoff D.grid D.strength D.nextStrength i x q V ≠ 0

namespace Receiver

variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ} {H : Patch D X i}
    (R : Receiver H)

noncomputable abbrev pole := R.V (H.T.blockOf D.grid H.U R.x)
noncomputable abbrev Q := completeQ D X i R.x R.q R.V
noncomputable abbrev W := completeV D X i R.x R.V
noncomputable abbrev weight (a : ℝ) :=
  min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i R.x R.q R.V)

omit [NeZero L] in
theorem weight_one (a : ℝ) : 1 ≤ R.weight a :=
  clipped_weight_one H a R.q R.V R.x

omit [NeZero L] in
theorem cutoff_chord (j : EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i + 1)) ⊕ X.Grp i) :
    X.liftPatchChords D.grid D.strength D.nextStrength i (patch D X i R.x)
      R.q R.V j < 2 * H.s := by
  classical
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hzero, _⟩ := hcut (H.s ^ 2) ((2 * H.s) ^ 2)
    (by nlinarith [H.log])
  by_contra! h
  apply R.support
  unfold TorusChain.liftCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply hzero
  change (2 * H.s) ^ 2 ≤ (X.liftPatchChords D.grid D.strength D.nextStrength i
    (patch D X i R.x) R.q R.V j) ^ 2
  exact pow_le_pow_left₀ (by linarith [H.log]) h 2

omit [NeZero L] in
theorem cutoff_le_one :
    0 ≤ X.liftCutoff D.grid D.strength D.nextStrength i R.x R.q R.V ∧
    X.liftCutoff D.grid D.strength D.nextStrength i R.x R.q R.V ≤ 1 := by
  classical
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, hval, _, _, _⟩ := hcut (H.s ^ 2) ((2 * H.s) ^ 2)
    (by nlinarith [H.log])
  unfold TorusChain.liftCutoff
  exact ⟨Finset.prod_nonneg (fun _ _ => (hval _).1),
    Finset.prod_le_one₀ (fun _ _ => (hval _).1) (fun _ _ => (hval _).2)⟩

omit [NeZero L] in
theorem parent_small (y : X.Grp i)
    (hy : H.T.blockOf D.grid H.U y ∈ patch D X i R.x) :
    X.liftParentChord D.grid D.strength i R.q R.V y ≤ 2 * H.s := by
  have h := R.cutoff_chord (.inr (.inr y))
  have hm : y ∈ X.liftBlockSites D.grid i (patch D X i R.x) := by
    simpa [TorusChain.liftBlockSites] using hy
  simpa only [TorusChain.liftPatchChords, hm, ite_true] using h.le

omit [NeZero L] in
theorem output_small (e : EdgeOf (X.Grp (i + 1)))
    (he : e.1 ∈ patch D X i R.x) (ht : H.U.tip e ∈ patch D X i R.x) :
    X.liftFineChord D.nextStrength (i + 1) R.V e ≤ 2 * H.s := by
  have h := R.cutoff_chord (.inr (.inl e))
  simpa only [TorusChain.liftPatchChords, he, ht, and_self, ite_true] using h.le

omit [NeZero L] in
/-- Each parent chord is controlled by both the cutoff and the weighted chord sum. -/
theorem parent_weighted (a : ℝ) (ha : 0 ≤ a) (y : X.Grp i)
    (hy : H.T.blockOf D.grid H.U y ∈ patch D X i R.x) :
    X.liftParentChord D.grid D.strength i R.q R.V y ≤
      2 * Real.exp (a * H.T.dist R.x y) * R.weight a := by
  classical
  let W := X.liftChordWeight D.grid D.strength D.nextStrength a i R.x R.q R.V
  let t := H.T.dist R.x y
  let d := X.liftParentChord D.grid D.strength i R.q R.V y
  have hsum : Real.exp (-a * t) * d ≤ W := by
    have h := Finset.single_le_sum
      (f := fun y => Real.exp (-a * H.T.dist R.x y) *
        X.liftParentChord D.grid D.strength i R.q R.V y)
      (fun _ _ => by unfold TorusChain.liftParentChord; positivity) (Finset.mem_univ y)
    unfold W TorusChain.liftChordWeight
    have h₁ : 0 ≤ ∑ e : EdgeOf (X.Grp i),
        Real.exp (-a * H.T.dist R.x e.1) * X.liftFineChord D.strength i R.q e :=
      Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
    have h₂ : 0 ≤ ∑ e : EdgeOf (X.Grp (i + 1)),
        Real.exp (-a * X.liftParentDist D.grid i R.x e.1) *
          X.liftFineChord D.nextStrength (i + 1) R.V e :=
      Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
    linarith
  have he : 1 ≤ Real.exp (a * t) := Real.one_le_exp (mul_nonneg ha (dist_nonneg _ _ _))
  have hd : d ≤ Real.exp (a * t) * W := by
    have h := mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg (a * t))
    rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring,
      Real.exp_zero, one_mul] at h
    exact h
  have hW : 1 ≤ W := (R.weight_one a).trans (min_le_right _ _)
  rw [show R.weight a = min H.s W from rfl, mul_min_of_nonneg _ _ (by positivity)]
  exact le_min
    ((R.parent_small y hy).trans (by nlinarith [H.log]))
    (hd.trans (by nlinarith [mul_nonneg (Real.exp_nonneg (a * t)) (show 0 ≤ W by linarith)]))

omit [NeZero L] in
theorem output_weighted (a : ℝ) (ha : 0 ≤ a) (e : EdgeOf (X.Grp (i + 1)))
    (he : e.1 ∈ patch D X i R.x) (ht : H.U.tip e ∈ patch D X i R.x) :
    X.liftFineChord D.nextStrength (i + 1) R.V e ≤
      2 * Real.exp (a * X.liftParentDist D.grid i R.x e.1) * R.weight a := by
  classical
  let W := X.liftChordWeight D.grid D.strength D.nextStrength a i R.x R.q R.V
  let t := X.liftParentDist D.grid i R.x e.1
  let d := X.liftFineChord D.nextStrength (i + 1) R.V e
  have hsum : Real.exp (-a * t) * d ≤ W := by
    have h := Finset.single_le_sum
      (f := fun e : EdgeOf (X.Grp (i + 1)) => Real.exp (-a *
        X.liftParentDist D.grid i R.x e.1) * X.liftFineChord D.nextStrength (i + 1) R.V e)
      (fun _ _ => by unfold TorusChain.liftFineChord; positivity) (Finset.mem_univ e)
    unfold W TorusChain.liftChordWeight
    have h₁ : 0 ≤ ∑ e : EdgeOf (X.Grp i),
        Real.exp (-a * H.T.dist R.x e.1) * X.liftFineChord D.strength i R.q e :=
      Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
    have h₃ : 0 ≤ ∑ y, Real.exp (-a * H.T.dist R.x y) *
        X.liftParentChord D.grid D.strength i R.q R.V y :=
      Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftParentChord; positivity
    linarith
  have he' : 1 ≤ Real.exp (a * t) := Real.one_le_exp
    (mul_nonneg ha (parentDist_nonneg _ _ _ _ _))
  have hd : d ≤ Real.exp (a * t) * W := by
    have h := mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg (a * t))
    rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring,
      Real.exp_zero, one_mul] at h
    exact h
  have hW : 1 ≤ W := (R.weight_one a).trans (min_le_right _ _)
  rw [show R.weight a = min H.s W from rfl, mul_min_of_nonneg _ _ (by positivity)]
  exact le_min
    ((R.output_small e he ht).trans (by nlinarith [H.log]))
    (hd.trans (by nlinarith [mul_nonneg (Real.exp_nonneg (a * t)) (show 0 ≤ W by linarith)]))

theorem output_path (a : ℝ) (ha : 0 ≤ a) (Z : X.Grp (i + 1))
    (hZ : Z ∈ patch D X i R.x) :
    Real.sqrt D.strength * ‖(R.V Z : Amb n) - R.pole‖ ≤
      8 * (2 + H.U.dist (H.T.blockOf D.grid H.U R.x) Z) *
        Real.exp (a * L * (3 + H.U.dist (H.T.blockOf D.grid H.U R.x) Z)) * R.weight a := by
  let o := anchor D X i R.x
  let d := H.U.dist (H.T.blockOf D.grid H.U R.x) Z
  let f := fun w : Lattice => Real.sqrt D.nextStrength • (R.V (H.U.proj (o + w)) : Amb n)
  let u := 2 * Real.exp (a * L * (3 + d)) * R.weight a
  have hd : 0 ≤ d := dist_nonneg _ _ _
  have hW : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
  obtain ⟨v, hv, hlen, hmem⟩ := H.patch_walk R.x Z hZ
  have hlen' : euclNorm v ≤ 2 + d := by
    exact le_of_mul_le_mul_left hlen (by linarith [H.side] : 0 < (L : ℝ))
  have hpath := box_chord f v (u := u) (by dsimp [u]; positivity)
    (fun w j hw ht => by
      let e : EdgeOf (X.Grp (i + 1)) := (H.U.proj (o + w), j)
      have he : e.1 ∈ patch D X i R.x := hmem w hw
      have htip : H.U.tip e = H.U.proj (o + (w + unitStep j)) := by
        simp [e, Periods.tip, Periods.step, map_add, add_assoc]
      have ht' : H.U.tip e ∈ patch D X i R.x := htip ▸ hmem _ ht
      have hnorm : euclNorm w ≤ euclNorm v := by
        apply ObsTorus.euclNorm_mono
        intro k
        have := hw k
        rw [abs_le]
        by_cases hk : 0 ≤ v k
        · rw [abs_of_nonneg hk]; omega
        · rw [abs_of_nonpos (by omega)]; omega
      have hdist : H.U.dist (H.T.blockOf D.grid H.U R.x) e.1 ≤ euclNorm w := by
        apply ObsTorus.dist_le H.U
        change H.U.proj w = H.U.proj (o + w) - H.U.proj o
        rw [map_add]; abel
      have hb := H.parentDist_upper R.x e.1
      have hb' : X.liftParentDist D.grid i R.x e.1 ≤ L * (3 + d) := by
        refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith [hdist.trans (hnorm.trans hlen')]
      calc
        ‖f (w + unitStep j) - f w‖ =
            X.liftFineChord D.nextStrength (i + 1) R.V e := by
          dsimp [f]
          rw [← htip, ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          rfl
        _ ≤ _ := (R.output_weighted a ha e he ht').trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hb' ha])) (by norm_num))
            hW))
  have hh : ‖f v - f 0‖ = Real.sqrt D.nextStrength * ‖(R.V Z : Amb n) - R.pole‖ := by
    dsimp [f]
    rw [hv, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hh] at hpath
  have hnext : 0 < D.nextStrength := by linarith [H.strength_pos, H.next]
  have hsqrt : Real.sqrt D.strength ≤ 2 * Real.sqrt D.nextStrength := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt H.strength_pos.le, Real.sq_sqrt hnext.le]
    linarith [H.next]
  have hstep := (DriftHighPrediction.stepNorm_le_two_eucl v).trans
    (mul_le_mul_of_nonneg_left hlen' (by norm_num))
  calc
    _ ≤ (2 * Real.sqrt D.nextStrength) * ‖(R.V Z : Amb n) - R.pole‖ :=
      mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
    _ ≤ 2 * (u * stepNorm v) := by linarith
    _ ≤ 2 * (u * (2 * (2 + d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity)) (by norm_num)
    _ = _ := by dsimp [u, d]; ring

theorem complete_output_bound (a : ℝ) (ha : 0 ≤ a) (j : AuxCoarse D) :
    Real.sqrt D.strength * ‖(R.W j : Amb n) - R.pole‖ ≤
      8 * (2 + H.B.dist 0 j) * Real.exp (a * L * (3 + H.B.dist 0 j)) * R.weight a := by
  classical
  unfold W completeV
  split_ifs with hj
  · refine (R.output_path a ha _ hj).trans ?_
    have h := H.pull_dist R.x j
    have hW : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
    have h₁ : 0 ≤ H.U.dist (H.T.blockOf D.grid H.U R.x) (pull D X i R.x j) :=
      dist_nonneg _ _ _
    have h₂ := dist_nonneg H.B 0 j
    gcongr
  · change Real.sqrt D.strength * ‖(R.pole : Amb n) - R.pole‖ ≤ _
    rw [sub_self, norm_zero, mul_zero]
    have hW : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
    have h₂ := dist_nonneg H.B 0 j
    positivity

theorem complete_parent_bound (a : ℝ) (ha : 0 ≤ a) (y : AuxFine D) :
    Real.sqrt D.strength * ‖(R.Q y : Amb n) - R.W (D.chart.parent y)‖ ≤
      2 * Real.exp (a * L * (2 + H.B.dist 0 (D.chart.parent y))) * R.weight a := by
  classical
  unfold Q completeQ
  split_ifs with hy
  · have hp := parent_pull D X i H.lawful H.period R.x y
    have hV : R.W (D.chart.parent y) =
        R.V (H.T.blockOf D.grid H.U (pullFine D X i R.x y)) := by
      unfold W completeV
      rw [← hp, ite_eq_left hy]
    rw [hV]
    refine (R.parent_weighted a ha _ hy).trans ?_
    have h := H.aux_fine_dist R.x y
    have hW : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
    apply mul_le_mul_of_nonneg_right _ hW
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  · rw [sub_self, norm_zero, mul_zero]
    have hW : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
    positivity

theorem complete_output_small (j : AuxCoarse D) :
    Real.sqrt D.strength * ‖(R.W j : Amb n) - R.pole‖ ≤ H.s ^ 45 := by
  classical
  unfold W completeV
  split_ifs with hj
  · have h := R.output_path 0 le_rfl _ hj
    have hh := LiftChordProof.parentDist_lower X H.lawful i H.period.1
      R.x (pull D X i R.x j)
    rw [H.side_eq] at hh
    have hpatch : X.liftParentDist D.grid i R.x (pull D X i R.x j) ≤ H.s ^ 14 := by
      simpa [patch, TorusChain.liftBlocks] using hj
    let d := H.U.dist (H.T.blockOf D.grid H.U R.x) (pull D X i R.x j)
    have hd : 0 ≤ d := dist_nonneg _ _ _
    have hd' : d ≤ H.s ^ 14 + 1 := by
      change d * (L : ℝ) ≤ _ at hh
      have hL : d * 1 ≤ d * (L : ℝ) := mul_le_mul_of_nonneg_left H.side hd
      have hL' : d ≤ d * (L : ℝ) := by simpa using hL
      have hdiv : (d - 1) * (L : ℝ) ≤ H.s ^ 14 := by linarith
      by_cases hpos : 0 ≤ d - 1
      · nlinarith [mul_le_mul_of_nonneg_left H.side hpos]
      · linarith [show 0 ≤ H.s ^ 14 by positivity]
    have hW : 0 ≤ R.weight 0 := (R.weight_one 0).trans' zero_le_one
    have hWs : R.weight 0 ≤ H.s := min_le_left _ _
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    refine h.trans ?_
    change 8 * (2 + d) * R.weight 0 ≤ H.s ^ 45
    have hs : 1 ≤ H.s := by linarith [H.log]
    have hpow : 1 ≤ H.s ^ 14 := one_le_pow₀ hs
    calc
      _ ≤ 32 * H.s ^ 14 * H.s := by
        have h₁ : 8 * (2 + d) ≤ 32 * H.s ^ 14 := by linarith
        exact mul_le_mul h₁ hWs hW (by positivity)
      _ ≤ H.s ^ 17 := by
        have h₂ : 32 ≤ H.s ^ 2 := by nlinarith [H.log]
        calc
          _ ≤ H.s ^ 2 * H.s ^ 14 * H.s := by gcongr
          _ = _ := by ring
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  · change Real.sqrt D.strength * ‖(R.pole : Amb n) - R.pole‖ ≤ _
    simp only [sub_self, norm_zero, mul_zero]
    exact pow_nonneg (by linarith [H.log]) _

theorem complete_parent_small (y : AuxFine D) :
    Real.sqrt D.strength * ‖(R.Q y : Amb n) - R.W (D.chart.parent y)‖ ≤ 2 * H.s := by
  classical
  unfold Q completeQ
  split_ifs with hy
  · have hp := parent_pull D X i H.lawful H.period R.x y
    have hV : R.W (D.chart.parent y) =
        R.V (H.T.blockOf D.grid H.U (pullFine D X i R.x y)) := by
      unfold W completeV
      rw [← hp, ite_eq_left hy]
    rw [hV]
    exact R.parent_small _ hy
  · simp only [sub_self, norm_zero, mul_zero]
    linarith [H.log]

end Receiver
end SigmaModel.LiftEdge
