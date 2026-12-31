module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Lift.OneSmooth.Geometry

/-! Receiving-patch geometry for PinPatchZeroSums, L4519–L4523.
The radius-parametric walk adapts Lift/Edge/Geometry.lean in this repository. -/

public section

namespace SigmaModel.PinZeroSums

open Bg Tools LiftEdge LiftOneProof ObsTorus Finset
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

/-- A coordinate segment from the parent block to another block cannot increase the
centre distance beyond that of the other block. -/
private theorem centre_mono (H : Patch D X i) (x : Lattice) {v w : Lattice}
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
theorem patch_walk_radius (H : Patch D X i) (r : ℝ) (x : X.Grp i) (Z : X.Grp (i + 1))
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

private theorem ball_output_bound (H : LiftOneSmoothProof.Geometry D X i 2)
    (x : X.Grp i) (V : Config (X.Grp (i + 1)) n)
    (h : ∀ e : EdgeOf (X.Grp (i + 1)),
      e.1 ∈ X.liftBlocks D.grid i x (H.s ^ 20) →
      (X.per (i + 1)).tip e ∈ X.liftBlocks D.grid i x (H.s ^ 20) →
      X.liftFineChord D.nextStrength (i + 1) V e ≤ 2 * H.s)
    (Z : X.Grp (i + 1)) (hZ : Z ∈ X.liftBlocks D.grid i x (H.s ^ 20)) :
    Real.sqrt D.strength * ‖(V Z : Amb n) -
      V ((X.per i).blockOf D.grid (X.per (i + 1)) x)‖ ≤ 32 * H.s ^ 21 := by
  let U := X.per (i + 1)
  let o := anchor D X i x
  let f := fun w : Lattice => Real.sqrt D.nextStrength • (V (U.proj (o + w)) : Amb n)
  obtain ⟨v, hv, hlen, hmem⟩ := patch_walk_radius H.walkPatch (H.s ^ 20) x Z hZ
  have hlen' : euclNorm v ≤ 2 + U.dist ((X.per i).blockOf D.grid U x) Z :=
    le_of_mul_le_mul_left hlen (by exact_mod_cast NeZero.pos L : 0 < (L : ℝ))
  change U.proj (o + v) = Z at hv
  have hpath := box_chord f v (u := 2 * H.s) (by positivity [H.log_one])
    (fun w j hw ht => by
      let e : EdgeOf (X.Grp (i + 1)) := (U.proj (o + w), j)
      have he : e.1 ∈ X.liftBlocks D.grid i x (H.s ^ 20) := hmem w hw
      have htip : U.tip e = U.proj (o + (w + unitStep j)) := by
        simp [e, Periods.tip, Periods.step, map_add, add_assoc]
      have ht' : U.tip e ∈ X.liftBlocks D.grid i x (H.s ^ 20) := htip ▸ hmem _ ht
      have hh := h e he ht'
      dsimp [f]
      rw [← htip, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hh)
  have hh : ‖f v - f 0‖ = Real.sqrt D.nextStrength *
      ‖(V Z : Amb n) - V ((X.per i).blockOf D.grid U x)‖ := by
    dsimp [f]
    rw [hv, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hh] at hpath
  have hd : U.dist ((X.per i).blockOf D.grid U x) Z ≤ H.s ^ 20 + 1 := by
    have hh := LiftChordProof.parentDist_lower X H.walkPatch.lawful i H.period.1 x Z
    have hside : D.grid.side = L := by rw [H.grid]; rfl
    rw [hside] at hh
    have hpatch : X.liftParentDist D.grid i x Z ≤ H.s ^ 20 := by
      simpa [TorusChain.liftBlocks] using hZ
    let d := U.dist ((X.per i).blockOf D.grid U x) Z
    change d * (L : ℝ) ≤ _ at hh
    have hL : (1 : ℝ) ≤ L := H.walkPatch.side
    by_cases hpos : 0 ≤ d - 1
    · nlinarith [mul_le_mul_of_nonneg_left hL hpos]
    · linarith [show 0 ≤ H.s ^ 20 by positivity [H.log_one]]
  have hpow : 1 ≤ H.s ^ 20 := one_le_pow₀ H.log_one
  have hstep := (DriftHighPrediction.stepNorm_le_two_eucl v).trans
    (mul_le_mul_of_nonneg_left hlen' (by norm_num))
  have hstep' : (stepNorm v : ℝ) ≤ 8 * H.s ^ 20 := by linarith
  calc
    _ ≤ (2 * Real.sqrt D.nextStrength) * _ :=
      mul_le_mul_of_nonneg_right H.sqrt_ratio (norm_nonneg _)
    _ ≤ 2 * (2 * H.s * stepNorm v) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpath (by norm_num)
    _ ≤ 2 * (2 * H.s * (8 * H.s ^ 20)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hstep' (by positivity [H.log_one])) (by norm_num)
    _ = 32 * H.s ^ 21 := by ring

/-- The output completion for the pair of receiving sites in pinLocalTensor. -/
@[expose] def pairOutput (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x y : X.Grp i) (V : Config (X.Grp (i + 1)) n) :
    Config ((liftAux L D.strength).Grp 1) n :=
  open Classical in
  let s := Real.log D.strength
  let o := D.grid.index ((X.per i).lift x)
  let pull := fun j => (X.per (i + 1)).proj (o + ((liftAux L D.strength).per 1).lift j)
  fun j => if pull j ∈ X.liftBlocks D.grid i x (s ^ 20) ∪
    X.liftBlocks D.grid i y (s ^ 20) then V (pull j) else V ((X.per (i + 1)).proj o)

private theorem parent_in_ball (H : LiftOneSmoothProof.Geometry D X i 2)
    (hL : (L : ℝ) ≤ H.s) (x y : X.Grp i)
    (hd : (X.per i).dist x y ≤ H.s ^ 13) :
    (X.per i).blockOf D.grid (X.per (i + 1)) y ∈ X.liftBlocks D.grid i x (H.s ^ 20) := by
  let T := X.per i
  let U := X.per (i + 1)
  let P := D.grid.blockPlace (U.lift (T.blockOf D.grid U y))
  have h := placeDist_triangle T (T.sitePlace x) (T.sitePlace y) P
  have hy := place_near_parent H.walkPatch.lawful T U H.period.1 y
  have hs : D.grid.side = L := H.walkPatch.side_eq
  rw [hs] at hy
  rw [site_place_dist] at h
  have hh : X.liftParentDist D.grid i x (T.blockOf D.grid U y) ≤ H.s ^ 13 + L := by
    rw [LiftChordProof.parentDist_eq_place X D.grid i H.period.1]
    linarith
  have hpow : H.s ^ 13 + L ≤ H.s ^ 20 := by
    have h₁ := pow_le_pow_right₀ H.log_one (by decide : 13 ≤ 19)
    have h₂ := le_self_pow₀ H.log_one (by decide : 19 ≠ 0)
    have h₃ : 2 ≤ H.s := by linarith [H.log]
    have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ H.s ^ 19 by positivity [H.log_one])
    rw [← pow_succ'] at h₄
    norm_num at h₄
    linarith only [h₁, h₂, hL, h₄]
  simpa [TorusChain.liftBlocks] using hh.trans hpow

/-- Nonzero common cutoff puts the output completion in the coherent chart. -/
theorem pair_output_coherent (H : LiftOneSmoothProof.Geometry D X i 2)
    (hL : (L : ℝ) ≤ H.s) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (x y : X.Grp i) (hd : (X.per i).dist x y ≤ H.s ^ 13)
    (hc : D.pinCutoff X i x y (H.s ^ 20) H.s (2 * H.s) q V ≠ 0) :
    D.chart.IsCoherent (V ((X.per i).blockOf D.grid (X.per (i + 1)) x))
      (pairOutput D X i x y V) := by
  classical
  let S := X.liftBlocks D.grid i x (H.s ^ 20) ∪ X.liftBlocks D.grid i y (H.s ^ 20)
  let p := V ((X.per i).blockOf D.grid (X.per (i + 1)) x)
  have hch (e : EdgeOf (X.Grp (i + 1))) (he : e.1 ∈ S)
      (ht : (X.per (i + 1)).tip e ∈ S) :
      X.liftFineChord D.nextStrength (i + 1) V e ≤ 2 * H.s := by
    by_contra! h
    obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
    obtain ⟨_, _, _, hz, _⟩ := hcut (H.s ^ 2) ((2 * H.s) ^ 2)
      (by nlinarith [H.log_one])
    apply hc
    unfold LiftStepData.pinCutoff
    dsimp only
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (Sum.inl e)))
    apply hz
    have he' : X.liftPatchChords D.grid D.strength D.nextStrength i S q V
        (Sum.inr (Sum.inl e)) = X.liftFineChord D.nextStrength (i + 1) V e := by
      simp [TorusChain.liftPatchChords, he, ht]
    change (2 * H.s) ^ 2 ≤ (X.liftPatchChords D.grid D.strength D.nextStrength i S q V
      (Sum.inr (Sum.inl e))) ^ 2
    rw [he']
    exact pow_le_pow_left₀ (by positivity [H.log_one]) h.le 2
  have hball₁ := ball_output_bound H x V
    (fun e he ht => hch e (mem_union_left _ he) (mem_union_left _ ht))
  have hball₂ := ball_output_bound H y V
    (fun e he ht => hch e (mem_union_right _ he) (mem_union_right _ ht))
  have hy := hball₁ _ (parent_in_ball H hL x y hd)
  have hout (Z : X.Grp (i + 1)) (hZ : Z ∈ S) :
      Real.sqrt D.strength * ‖(V Z : Amb n) - p‖ ≤ 64 * H.s ^ 21 := by
    rcases mem_union.mp hZ with hz | hz
    · exact (hball₁ Z hz).trans (by linarith [show 0 ≤ H.s ^ 21 by positivity [H.log_one]])
    · have h := hball₂ Z hz
      have hsum := dist_triangle (V Z : Amb n)
        (V ((X.per i).blockOf D.grid (X.per (i + 1)) y) : Amb n) (p : Amb n)
      simp only [dist_eq_norm] at hsum
      have hh := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg D.strength)
      rw [mul_add] at hh
      linarith
  have hpow : 64 * H.s ^ 21 ≤ H.s ^ 45 := by
    have h₁ : 64 ≤ H.s ^ 2 := by nlinarith [H.log]
    have h₂ : H.s ^ 23 ≤ H.s ^ 45 := pow_le_pow_right₀ H.log_one (by decide)
    calc
      _ ≤ H.s ^ 2 * H.s ^ 21 := mul_le_mul_of_nonneg_right h₁ (by positivity [H.log_one])
      _ = H.s ^ 23 := by ring
      _ ≤ _ := h₂
  intro j
  let v := pairOutput D X i x y V j
  have hv : Real.sqrt D.strength * ‖(v : Amb n) - p‖ ≤ H.s ^ 45 := by
    dsimp [v, pairOutput]
    split
    · exact (hout _ ‹_›).trans hpow
    · change Real.sqrt D.strength * ‖(p : Amb n) - p‖ ≤ _
      simp [show 0 ≤ H.s ^ 45 by positivity [H.log_one]]
  have hv' : ‖(v : Amb n) - p‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr H.positive)
    simpa only [mul_one] using hv.trans
      ((pow_le_pow_right₀ H.log_one (by decide : 45 ≤ 60)).trans H.scale)
  refine ⟨lt_of_lt_of_le (by norm_num) (inner_ge_half_of_chord p v hv'), ?_⟩
  rw [spinNoise, inv_inv]
  exact (chartCoord_norm_le_chord D.strength p v).trans hv

end

end SigmaModel.PinZeroSums


