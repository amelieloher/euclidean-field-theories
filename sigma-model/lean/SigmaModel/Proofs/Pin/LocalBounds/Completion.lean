module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Lift.Edge.Chart
public import SigmaModel.Proofs.Lift.ErrorApprox.Chart

/-! Common completion for PinLocalBounds, L4519–L4526.
The coordinate path argument generalizes the radius in Lift/Edge/Geometry.lean
of this repository. -/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof Tools ObsTorus

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

include H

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
theorem patch_walk (r : ℝ) (x : X.Grp i) (Z : X.Grp (i + 1))
    (hZ : Z ∈ X.liftBlocks D.grid i x r) :
    ∃ v : Lattice, H.U.proj (anchor D X i x + v) = Z ∧
      (L : ℝ) * euclNorm v ≤ L * (2 + H.U.dist (H.T.blockOf D.grid H.U x) Z) ∧
      ∀ w : Lattice, (∀ j, min 0 (v j) ≤ w j ∧ w j ≤ max 0 (v j)) →
        H.U.proj (anchor D X i x + w) ∈ X.liftBlocks D.grid i x r := by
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
    have hm := centre_mono H (H.T.lift x) hw
    change D.grid.centreDist (H.T.lift x) (o + w) ≤
      D.grid.centreDist (H.T.lift x) (o + v) at hm
    rw [hv, he] at hm
    have hs : X.liftParentDist D.grid i x Z ≤ r := by
      simpa [TorusChain.liftBlocks] using hZ
    simpa [TorusChain.liftBlocks] using
      (parentDist_le X D.grid i x _ (o + w) rfl).trans (hm.trans hs)

/-- Parent distances on a patch are controlled by its internal coarse chords. -/
theorem patch_output_bound (r : ℝ) (x : X.Grp i) (Z : X.Grp (i+1))
    (V : Config (X.Grp (i+1)) n) (hZ : Z ∈ X.liftBlocks D.grid i x r)
    (hedge : ∀ e : EdgeOf (X.Grp (i+1)),
      e.1 ∈ X.liftBlocks D.grid i x r → H.U.tip e ∈ X.liftBlocks D.grid i x r →
      X.liftFineChord D.nextStrength (i+1) V e ≤ 2*H.s) :
    Real.sqrt D.strength * ‖(V Z : Amb n) - V (H.T.blockOf D.grid H.U x)‖ ≤
      8 * H.s * (2 + H.U.dist (H.T.blockOf D.grid H.U x) Z) := by
  let o := anchor D X i x
  let f := fun w : Lattice => Real.sqrt D.nextStrength • (V (H.U.proj (o+w)) : Amb n)
  obtain ⟨v, hv, hlen, hmem⟩ := patch_walk H r x Z hZ
  have hlen' : euclNorm v ≤ 2 + H.U.dist (H.T.blockOf D.grid H.U x) Z :=
    le_of_mul_le_mul_left hlen (by linarith [H.side] : 0 < (L : ℝ))
  have hs : 0 ≤ H.s := by linarith [H.log]
  have hpath := LiftEdge.box_chord f v (u := 2*H.s) (by positivity)
    (fun w j hw ht => by
      let e : EdgeOf (X.Grp (i+1)) := (H.U.proj (o+w),j)
      have htip : H.U.tip e = H.U.proj (o+(w+unitStep j)) := by
        simp [e, Periods.tip, Periods.step, map_add, add_assoc]
      have he := hedge e (hmem _ hw) (htip ▸ hmem _ ht)
      simpa only [f, ← htip, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), TorusChain.liftFineChord, Periods.diff] using he)
  have hh : ‖f v - f 0‖ = Real.sqrt D.nextStrength *
      ‖(V Z : Amb n) - V (H.T.blockOf D.grid H.U x)‖ := by
    dsimp [f]
    rw [hv, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hh] at hpath
  have hnext : 0 < D.nextStrength := by linarith [H.next, H.strength_pos]
  have hsqrt : Real.sqrt D.strength ≤ 2 * Real.sqrt D.nextStrength := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt H.strength_pos.le, Real.sq_sqrt hnext.le]
    linarith [H.next]
  have hstep := (DriftHighPrediction.stepNorm_le_two_eucl v).trans
    (mul_le_mul_of_nonneg_left hlen' (by norm_num))
  calc
    _ ≤ (2 * Real.sqrt D.nextStrength) *
          ‖(V Z : Amb n) - V (H.T.blockOf D.grid H.U x)‖ :=
      mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
    _ ≤ 2 * ((2*H.s) * stepNorm v) := by linarith
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2*(2*H.s) by positivity)
      linarith

omit H

/-- A completion on the nonzero support of the symmetric cutoff. -/
structure TensorPatch (H : Patch D X i) where
  x : X.Grp i
  y : X.Grp i
  close : H.T.dist x y ≤ H.s ^ 13
  q : Config (X.Grp i) n
  V : Config (X.Grp (i+1)) n
  support : D.pinCutoff X i x y (H.s ^ 20) H.s (2*H.s) q V ≠ 0

namespace TensorPatch

variable {H : Patch D X i} (R : TensorPatch H)

noncomputable abbrev blocks := open Classical in
  X.liftBlocks D.grid i R.x (H.s ^ 20) ∪ X.liftBlocks D.grid i R.y (H.s ^ 20)
noncomputable abbrev pole := R.V (H.T.blockOf D.grid H.U R.x)

noncomputable def W : Config (AuxCoarse D) n :=
  open Classical in fun j => if pull D X i R.x j ∈ R.blocks
    then R.V (pull D X i R.x j) else R.pole

noncomputable def Q : Config (AuxFine D) n :=
  open Classical in fun j => if H.T.blockOf D.grid H.U (pullFine D X i R.x j) ∈ R.blocks
    then R.q (pullFine D X i R.x j) else R.W (D.chart.parent j)

omit [NeZero L] in
theorem cutoff_chord (j : EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i+1)) ⊕ X.Grp i) :
    X.liftPatchChords D.grid D.strength D.nextStrength i R.blocks R.q R.V j < 2*H.s := by
  classical
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hzero, _⟩ := hcut (H.s^2) ((2*H.s)^2) (by nlinarith [H.log])
  by_contra! hh
  apply R.support
  unfold LiftStepData.pinCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply hzero
  exact pow_le_pow_left₀ (by linarith [H.log]) hh 2

omit [NeZero L] in
theorem cutoff_bounds :
    0 ≤ D.pinCutoff X i R.x R.y (H.s ^ 20) H.s (2*H.s) R.q R.V ∧
    D.pinCutoff X i R.x R.y (H.s ^ 20) H.s (2*H.s) R.q R.V ≤ 1 := by
  classical
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, hval, _, _, _⟩ := hcut (H.s^2) ((2*H.s)^2) (by nlinarith [H.log])
  unfold LiftStepData.pinCutoff
  exact ⟨Finset.prod_nonneg (fun _ _ => (hval _).1),
    Finset.prod_le_one₀ (fun _ _ => (hval _).1) (fun _ _ => (hval _).2)⟩

theorem parent_small (j : AuxFine D) :
    Real.sqrt D.strength * ‖(R.Q j : Amb n) - R.W (D.chart.parent j)‖ ≤ 2*H.s := by
  classical
  unfold Q
  split_ifs with hj
  · have hp := LiftOneProof.parent_pull D X i H.lawful H.period R.x j
    have hV : R.W (D.chart.parent j) =
        R.V (H.T.blockOf D.grid H.U (pullFine D X i R.x j)) := by
      unfold W
      rw [← hp, ite_eq_left hj]
    rw [hV]
    have hc := R.cutoff_chord (.inr (.inr (pullFine D X i R.x j)))
    have hm : pullFine D X i R.x j ∈ X.liftBlockSites D.grid i R.blocks := by
      simpa [TorusChain.liftBlockSites] using hj
    simpa only [TorusChain.liftPatchChords, hm, ite_true, TorusChain.liftParentChord]
      using hc.le
  · simp only [sub_self, norm_zero, mul_zero]
    linarith [H.log]

theorem chord_on_patch (z : X.Grp i) (hz : z = R.x ∨ z = R.y)
    (Z : X.Grp (i+1)) (hZ : Z ∈ X.liftBlocks D.grid i z (H.s^20)) :
    Real.sqrt D.strength * ‖(R.V Z : Amb n) - R.V (H.T.blockOf D.grid H.U z)‖ ≤
      8 * H.s * (2 + H.U.dist (H.T.blockOf D.grid H.U z) Z) := by
  classical
  apply patch_output_bound H _ z Z R.V hZ
  intro e he ht
  have hsub : X.liftBlocks D.grid i z (H.s^20) ⊆ R.blocks := by
    rcases hz with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have h := R.cutoff_chord (.inr (.inl e))
  simpa only [TorusChain.liftPatchChords, hsub he, hsub ht, and_self, ite_true] using h.le

theorem chord_uniform (z : X.Grp i) (hz : z = R.x ∨ z = R.y)
    (Z : X.Grp (i+1)) (hZ : Z ∈ X.liftBlocks D.grid i z (H.s^20)) :
    Real.sqrt D.strength * ‖(R.V Z : Amb n) - R.V (H.T.blockOf D.grid H.U z)‖ ≤
      H.s^23 := by
  have h := R.chord_on_patch z hz Z hZ
  have hd := LiftChordProof.parentDist_lower X H.lawful i H.period.1 z Z
  rw [H.side_eq] at hd
  have hpatch : X.liftParentDist D.grid i z Z ≤ H.s^20 := by
    simpa [TorusChain.liftBlocks] using hZ
  let d := H.U.dist (H.T.blockOf D.grid H.U z) Z
  have hd0 : 0 ≤ d := dist_nonneg _ _ _
  have hd' : d ≤ H.s^20 + 1 := by
    change d * (L : ℝ) ≤ _ at hd
    have hdiv : (d-1) * (L : ℝ) ≤ H.s^20 := by linarith
    by_cases hpos : 0 ≤ d-1
    · nlinarith [mul_le_mul_of_nonneg_left H.side hpos]
    · linarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 20]
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hs0 : 0 ≤ H.s := hs.trans' (by norm_num)
  have hpow : 1 ≤ H.s^20 := one_le_pow₀ hs
  refine h.trans ?_
  change 8 * H.s * (2+d) ≤ H.s^23
  calc
    _ ≤ 32 * H.s * H.s^20 := by
      have hh : 2+d ≤ 4 * H.s^20 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*H.s by positivity)]
    _ ≤ H.s^2 * H.s * H.s^20 := by
      have hh : 32 ≤ H.s^2 := by nlinarith [H.log]
      gcongr
    _ = _ := by ring

theorem parent_y_in_x (hL : (L : ℝ) ≤ H.s) :
    H.T.blockOf D.grid H.U R.y ∈ X.liftBlocks D.grid i R.x (H.s^20) := by
  let Z := H.T.blockOf D.grid H.U R.y
  have h := placeDist_triangle H.T (H.T.sitePlace R.x) (H.T.sitePlace R.y)
    (D.grid.blockPlace (H.U.lift Z))
  rw [site_place_dist] at h
  have hp := place_near_parent H.lawful H.T H.U H.period.1 R.y
  rw [H.side_eq] at hp
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hs' : H.s^13 + (L : ℝ) ≤ H.s^20 := by
    calc
      _ ≤ H.s^13 + H.s^13 := by
        have h := pow_le_pow_right₀ hs (show 1 ≤ 13 by decide)
        rw [pow_one] at h
        linarith
      _ ≤ H.s^14 := by
        rw [pow_succ]
        nlinarith [mul_nonneg (show 0 ≤ H.s - 2 by linarith [H.log])
          (pow_nonneg (by linarith : 0 ≤ H.s) 13)]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  have hbound : X.liftParentDist D.grid i R.x Z ≤ H.s^20 := by
    rw [LiftChordProof.parentDist_eq_place X D.grid i H.period.1]
    exact h.trans (by linarith [R.close])
  simpa [TorusChain.liftBlocks, Z] using hbound

theorem output_small (hL : (L : ℝ) ≤ H.s) (j : AuxCoarse D) :
    Real.sqrt D.strength * ‖(R.W j : Amb n) - R.pole‖ ≤ H.s^45 := by
  classical
  unfold W
  split_ifs with hj
  · rcases Finset.mem_union.mp hj with hj | hj
    · exact (R.chord_uniform R.x (Or.inl rfl) _ hj).trans
        (pow_le_pow_right₀ (by linarith [H.log]) (by decide))
    · have h₁ := R.chord_uniform R.y (Or.inr rfl) _ hj
      have h₂ := R.chord_uniform R.x (Or.inl rfl) _ (R.parent_y_in_x hL)
      calc
        _ ≤ Real.sqrt D.strength *
            (‖(R.V (pull D X i R.x j) : Amb n) - R.V
              (H.T.blockOf D.grid H.U R.y)‖ +
            ‖(R.V (H.T.blockOf D.grid H.U R.y) : Amb n) - R.pole‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (Real.sqrt_nonneg _)
        _ ≤ 2*H.s^23 := by
          rw [mul_add]
          linarith
        _ ≤ H.s^24 := by
          rw [pow_succ]
          nlinarith [mul_nonneg (show 0 ≤ H.s - 2 by linarith [H.log])
            (pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 23)]
        _ ≤ _ := pow_le_pow_right₀ (by linarith [H.log]) (by decide)
  · simp only [sub_self, norm_zero, mul_zero]
    exact pow_nonneg (by linarith [H.log]) _

end TensorPatch

section CommonRead

open Bg LiftFlat

/- The following reconstruction generalizes the box conclusion in
SigmaModel/Proofs/Lift/ErrorApprox/Chart.lean in this repository. -/

private theorem projected_coordinates {I : Type*} {n : ℕ} (e : Sph n)
    (q : Config I n) (g : ℝ) (x : I) :
    spinProj e (coordinatesAt (fun i : I × Fin n =>
      (g • spinProj e (q i.1 : Amb n) : Amb n) i.2) x) =
      g • spinProj e (q x : Amb n) := by
  have h : coordinatesAt (fun i : I × Fin n =>
      (g • spinProj e (q i.1 : Amb n) : Amb n) i.2) x =
      g • spinProj e (q x : Amb n) := by rfl
  rw [h, Bg.ZonalWeighted.proj_smul]
  congr 1
  change spinProj e (q x : Amb n) -
    inner ℝ (e : Amb n) (spinProj e (q x : Amb n)) • (e : Amb n) = _
  rw [show inner ℝ (e : Amb n) (spinProj e (q x : Amb n)) = 0 from
    Bg.ZonalWeighted.height_proj e (q x : Amb n), zero_smul, sub_zero]

theorem common_completion_box {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (e : Sph n) (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (hs : (n + 1 : ℝ) ≤ Real.log D.strength) (hs1 : 1 ≤ Real.log D.strength)
    (hg : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2 * Real.log D.strength ^ 60) < 1)
    (hV : D.chart.IsCoherent e V)
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (hz : ‖D.chart.coordinates q V‖ ≤ Real.log D.strength ^ 2) :
    ∃ p ∈ D.commonBox 50, D.commonRead e p = (q, V) := by
  classical
  let s := Real.log D.strength
  let g := spinNoise D.strength
  let w : D.OutputCoord → ℝ := fun i => (g⁻¹ • spinProj e (V i.1 : Amb n) : Amb n) i.2
  let y := D.chart.coordinates q V
  let z := (D.chart.commonFrame e V)ᵀ *ᵥ y
  have hs0 : 0 < s := by linarith
  have hm (k l : ℕ) (h : k ≤ l) : s ^ k ≤ s ^ l := pow_le_pow_right₀ hs1 h
  have hw : ‖w‖ ≤ s ^ 45 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    exact (PiLp.norm_apply_le _ _).trans (hV j.1).2
  have hanti (x) : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) :=
    (by norm_num : (-1 : ℝ) < 0).trans (hV _).1
  have hy (x) : ‖coordinatesAt y x‖ ≤ s ^ 3 := by
    refine (norm_coordinatesAt_le y x).trans ?_
    calc
      _ ≤ s * s ^ 2 := mul_le_mul hs hz (norm_nonneg _) hs0.le
      _ = _ := by ring
  have hz' : ‖z‖ ≤ s ^ 50 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have he := LiftVelocity.coordinatesAt_frame_transpose D.chart e V y j.1
    have hn : ‖coordinatesAt z j.1‖ = ‖coordinatesAt y j.1‖ := by
      rw [show z = _ from rfl, he]
      apply (Bg.ShortestRotation.proof n (V (D.chart.parent j.1)) e _).1
      rw [real_inner_comm]
      exact hanti _
    exact (PiLp.norm_apply_le (coordinatesAt z j.1) j.2).trans
      (hn ▸ (hy j.1).trans (hm 3 50 (by decide)))
  have hreadV : D.chart.outputAt e w = V := by
    funext j
    apply Subtype.ext
    have hp := projected_coordinates e V g⁻¹ j
    have hh := (hV j).2
    have hsm : |g| * ‖spinProj e (coordinatesAt w j)‖ ≤ 1 := by
      rw [show spinProj e (coordinatesAt w j) = _ from hp, abs_of_pos hg]
      calc
        _ ≤ g * s ^ 45 := mul_le_mul_of_nonneg_left hh hg.le
        _ ≤ g * (2 * s ^ 60) := mul_le_mul_of_nonneg_left
          ((hm 45 60 (by decide)).trans (by linarith [pow_nonneg hs0.le 60])) hg.le
        _ ≤ 1 := hsmall.le
    rw [LiftFlat.output_graph D.chart e w j hsm, hp]
    exact (LiftFlat.graph_repr e (V j) (hV j).1.le
      (by change spinProj e (V j : Amb n) = g • (g⁻¹ • spinProj e (V j : Amb n))
          rw [smul_smul, mul_inv_cancel₀ hg.ne', one_smul])).symm
  have hreadQ : D.chart.read V y = q := by
    funext x
    have hsize : ‖g⁻¹ • spinProj (V (D.chart.parent x)) (q x : Amb n)‖ ≤ (s ^ 3) ^ 20 := by
      rw [← pow_mul]
      exact (hy x).trans (hm 3 60 (by decide))
    have hsmall' : |g| * (2 * (s ^ 3) ^ 20) < 1 := by
      rw [abs_of_pos hg, ← pow_mul]
      exact hsmall
    exact SpinContraction.chart_readout_recovers (V (D.chart.parent x)) q x
      (pow_pos hs0 3) hg.ne' hsmall' (hq x).le hsize
  refine ⟨(w,z), ⟨hw, by simpa using hz'⟩, ?_⟩
  unfold LiftStepData.commonRead
  dsimp only
  rw [hreadV, LiftVelocity.frame_mul_transpose D.chart e V hanti, hreadQ]

end CommonRead

namespace TensorPatch

variable {H : Patch D X i} (R : TensorPatch H)

private theorem positive_chart {b r : ℝ} {e q : Sph n} (hb : 0 < b)
    (hr : r ≤ Real.sqrt b) (h : Real.sqrt b * ‖(q : Amb n) - e‖ ≤ r) :
    0 < inner ℝ (e : Amb n) (q : Amb n) ∧
      ‖(spinNoise b)⁻¹ • Bg.spinProj (e : Amb n) (q : Amb n)‖ ≤ r := by
  have hn : ‖(q : Amb n) - e‖ ≤ 1 := by
    have h' := h.trans hr
    exact le_of_mul_le_mul_left (by simpa using h') (Real.sqrt_pos.2 hb)
  refine ⟨(by norm_num : (0:ℝ) < 1/2).trans_le
    (inner_ge_half_of_chord e q hn), ?_⟩
  simpa only [spinNoise, inv_inv, LocScore.chartCoord] using
    (chartCoord_norm_le_chord b e q).trans h

theorem coherent (hL : (L : ℝ) ≤ H.s) :
    D.chart.IsCoherent R.pole R.W ∧
      (∀ j, 0 < inner ℝ (R.W (D.chart.parent j) : Amb n) (R.Q j : Amb n)) ∧
      ‖D.chart.coordinates R.Q R.W‖ ≤ H.s^2 := by
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hsize : 2*H.s ≤ H.s^45 := by
    calc
      _ ≤ H.s^2 := by nlinarith [H.log]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  have hpar j := positive_chart H.strength_pos (hsize.trans H.scale) (R.parent_small j)
  refine ⟨fun j => positive_chart H.strength_pos H.scale (R.output_small hL j),
    fun j => (hpar j).1, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖((spinNoise D.strength)⁻¹ • Bg.spinProj (R.W (D.chart.parent j.1) : Amb n)
    (R.Q j.1 : Amb n) : Amb n) j.2‖ ≤ H.s^2
  exact (PiLp.norm_apply_le _ _).trans ((hpar j.1).2.trans (by nlinarith [H.log]))

theorem common_read (hL : (L : ℝ) ≤ H.s) (hn : (n+1 : ℝ) ≤ H.s)
    (hsmall : spinNoise D.strength * (2*H.s^60) < 1) :
    ∃ p ∈ D.commonBox 50, D.commonRead R.pole p = (R.Q, R.W) := by
  obtain ⟨hV, hq, hz⟩ := R.coherent hL
  exact common_completion_box D R.pole R.Q R.W hn (by linarith [H.log])
    (inv_pos.mpr (Real.sqrt_pos.mpr H.strength_pos)) hsmall hV hq hz

end TensorPatch

end SigmaModel.PinLocalBoundsAux
