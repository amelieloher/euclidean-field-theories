module

public import SigmaModel.Proofs.Lift.Edge.Geometry
public import SigmaModel.Proofs.Lift.OneSmooth.Geometry
public import SigmaModel.Statements.Pin.Local

/-! Geometry of the receiving completion at L4521 and L4563.
The coordinate path argument adapts Lift/Edge/Geometry.lean in this repository,
with arbitrary receiving radius. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinLocalResidual

open Tools LiftOneProof LiftEdge

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : LiftEdge.Patch D X i)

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
theorem receiving_walk (R : ℝ) (x : X.Grp i) (Z : X.Grp (i + 1))
    (hZ : Z ∈ X.liftBlocks D.grid i x R) :
    ∃ v : Lattice, H.U.proj (anchor D X i x + v) = Z ∧
      (L : ℝ) * euclNorm v ≤ L * (2 + H.U.dist (H.T.blockOf D.grid H.U x) Z) ∧
      ∀ w : Lattice, (∀ j, min 0 (v j) ≤ w j ∧ w j ≤ max 0 (v j)) →
        H.U.proj (anchor D X i x + w) ∈ X.liftBlocks D.grid i x R := by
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
    have hs : X.liftParentDist D.grid i x Z ≤ R := by
      simpa [TorusChain.liftBlocks] using hZ
    simpa [TorusChain.liftBlocks] using
      (parentDist_le X D.grid i x _ (o + w) rfl).trans (hm.trans hs)

omit H in
@[expose] def pairBlocks (x y : X.Grp i) : Finset (X.Grp (i+1)) :=
  open Classical in
  X.liftBlocks D.grid i x (Real.log D.strength^20) ∪
    X.liftBlocks D.grid i y (Real.log D.strength^20)

omit H in
@[expose] def pairOutput (x y : X.Grp i) (V : Config (X.Grp (i+1)) n) :
    Config (AuxCoarse D) n :=
  open Classical in
  fun j => if pull D X i x j ∈ pairBlocks (D := D) x y then V (pull D X i x j)
    else V ((X.per (i+1)).proj (anchor D X i x))

omit H in
@[expose] def pairInput (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) : Config (AuxFine D) n :=
  open Classical in
  fun j => if (X.per i).blockOf D.grid (X.per (i+1)) (pullFine D X i x j) ∈
      pairBlocks (D := D) x y then q (pullFine D X i x j)
    else pairOutput (D := D) x y V (D.chart.parent j)

omit H in
@[expose] def pairSecond (x y : X.Grp i) : AuxFine D :=
  open Classical in
  ((liftAux L D.strength).per 0).proj ((X.per i).lift x - D.grid.mat *ᵥ anchor D X i x +
    ∑ z ∈ spinWindow 0 ⌈Real.log D.strength^13⌉₊,
      if (X.per i).proj z = y-x ∧ euclNorm z ≤ Real.log D.strength^13 then z else 0)

omit H in
@[expose] def ClosedPatch (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) : Prop :=
  ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
    (pairBlocks (D := D) x y) q V e ≤ 2 * Real.log D.strength

local notation "s" => Real.log D.strength
local notation "T" => X.per i
local notation "U" => X.per (i+1)

private theorem pair_path (x y a : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) (h : ClosedPatch (D := D) x y q V)
    (Z : X.Grp (i+1)) (hZ : Z ∈ X.liftBlocks D.grid i a (s^20))
    (ha : X.liftBlocks D.grid i a (s^20) ⊆ pairBlocks (D := D) x y) :
    Real.sqrt D.strength * ‖(V Z : Amb n) - V ((T).blockOf D.grid U a)‖ ≤ 32*s^21 := by
  let o := anchor D X i a
  let f := fun w : Lattice => Real.sqrt D.nextStrength • (V ((U).proj (o+w)) : Amb n)
  obtain ⟨v,hv,hlen,hmem⟩ := receiving_walk H (s^20) a Z hZ
  have hl : euclNorm v ≤ 2 + (U).dist ((T).blockOf D.grid U a) Z :=
    le_of_mul_le_mul_left hlen (by exact_mod_cast NeZero.pos L)
  have hs : 1 ≤ s := by linarith [H.log]
  have hpath := box_chord f v (u := 2*s) (by positivity)
    (fun w j hw ht => by
      let e : EdgeOf (X.Grp (i+1)) := ((U).proj (o+w), j)
      have he : e.1 ∈ pairBlocks (D := D) x y := ha (hmem w hw)
      have htip : (U).tip e = (U).proj (o+(w+unitStep j)) := by
        simp [e, Periods.tip, Periods.step, map_add, add_assoc]
      have het : (U).tip e ∈ pairBlocks (D := D) x y := htip ▸ ha (hmem _ ht)
      have hh := h (.inr (.inl e))
      simp only [TorusChain.liftPatchChords, he, het, and_self, ite_true] at hh
      dsimp [f]
      rw [← htip, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hh)
  have hf : ‖f v-f 0‖ = Real.sqrt D.nextStrength *
      ‖(V Z : Amb n)-V ((T).blockOf D.grid U a)‖ := by
    dsimp [f]
    rw [show (U).proj (o+v) = Z from hv, add_zero, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hf] at hpath
  have hd := LiftChordProof.parentDist_lower X H.lawful i H.period.1 a Z
  rw [H.side_eq] at hd
  have hZ' : X.liftParentDist D.grid i a Z ≤ s^20 := (Finset.mem_filter.mp hZ).2
  have hd' : (U).dist ((T).blockOf D.grid U a) Z ≤ s^20+1 := by
    by_cases hpos : 0 ≤ (U).dist ((T).blockOf D.grid U a) Z - 1
    · nlinarith [mul_le_mul_of_nonneg_left H.side hpos]
    · linarith [one_le_pow₀ hs (n := 20)]
  have hstep := (DriftHighPrediction.stepNorm_le_two_eucl v).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hstep' : (stepNorm v:ℝ) ≤ 8*s^20 := by linarith [one_le_pow₀ hs (n := 20)]
  have hnext : 0 < D.nextStrength := by linarith [H.next, H.strength_pos]
  have hratio : Real.sqrt D.strength ≤ 2*Real.sqrt D.nextStrength := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt H.strength_pos.le, Real.sq_sqrt hnext.le]
    nlinarith [H.next]
  calc
    _ ≤ (2*Real.sqrt D.nextStrength)*_ :=
      mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
    _ ≤ 2*(2*s*stepNorm v) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpath (by norm_num)
    _ ≤ 2*(2*s*(8*s^20)) := by gcongr
    _ = _ := by ring

theorem pair_parent_chord (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) (h : ClosedPatch (D := D) x y q V) (j : AuxFine D) :
    Real.sqrt D.strength *
      ‖(pairInput (D := D) x y q V j : Amb n) -
        pairOutput (D := D) x y V (D.chart.parent j)‖ ≤ 2*s := by
  classical
  unfold pairInput
  split_ifs with hj
  · have hp := LiftOneProof.parent_pull D X i H.lawful H.period x j
    have hv : pairOutput (D := D) x y V (D.chart.parent j) =
        V ((T).blockOf D.grid U (pullFine D X i x j)) := by
      unfold pairOutput
      rw [← hp, ite_eq_left hj]
    rw [hv]
    have hh := h (.inr (.inr (pullFine D X i x j)))
    simpa [TorusChain.liftPatchChords, TorusChain.liftBlockSites, hj,
      TorusChain.liftParentChord] using hh
  · simp [show 0 ≤ 2*s by linarith [H.log]]

theorem pair_output_chord (hL : (L:ℝ) ≤ s) (x y : X.Grp i)
    (hd : (T).dist x y ≤ s^13) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) (h : ClosedPatch (D := D) x y q V) (j : AuxCoarse D) :
    Real.sqrt D.strength *
      ‖(pairOutput (D := D) x y V j : Amb n)-V ((T).blockOf D.grid U x)‖ ≤ s^45 := by
  classical
  have hs : 1 ≤ s := by linarith [H.log]
  have hpow : 64*s^21 ≤ s^45 := calc
    _ ≤ s^2*s^21 := mul_le_mul_of_nonneg_right (by nlinarith [H.log]) (by positivity)
    _ = s^23 := by ring
    _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  unfold pairOutput
  split_ifs with hj
  · rcases Finset.mem_union.mp hj with hx | hy
    · exact (pair_path H x y x q V h _ hx Finset.subset_union_left).trans
        (by linarith [show 0 ≤ s^21 by positivity])
    · have hp : (T).blockOf D.grid U y ∈ X.liftBlocks D.grid i x (s^20) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        have hh := parentDist_triangle X D.grid i H.period.1 x y ((T).blockOf D.grid U y)
        have hv := place_near_parent H.lawful T U H.period.1 y
        rw [← LiftChordProof.parentDist_eq_place X D.grid i H.period.1, H.side_eq] at hv
        refine hh.trans ?_
        have h1 := pow_le_pow_right₀ hs (show 1 ≤ 13 by decide)
        have h2 := pow_le_pow_right₀ hs (show 14 ≤ 20 by decide)
        have h3 : 2*s^13 ≤ s^14 := by
          rw [pow_succ]
          nlinarith [mul_nonneg (show 0 ≤ s-2 by linarith [H.log])
            (show 0 ≤ s^13 by positivity)]
        linarith
      have h1 := pair_path H x y y q V h _ hy Finset.subset_union_right
      have h2 := pair_path H x y x q V h _ hp Finset.subset_union_left
      calc
        _ ≤ Real.sqrt D.strength *
            (‖(V (pull D X i x j) : Amb n)-V ((T).blockOf D.grid U y)‖ +
              ‖(V ((T).blockOf D.grid U y) : Amb n)-V ((T).blockOf D.grid U x)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (Real.sqrt_nonneg _)
        _ ≤ 64*s^21 := by rw [mul_add]; linarith
        _ ≤ _ := hpow
  · change Real.sqrt D.strength *
      ‖(V ((T).blockOf D.grid U x) : Amb n)-V ((T).blockOf D.grid U x)‖ ≤ _
    simp [show 0 ≤ s^45 by positivity]

theorem pair_coherent (hL : (L:ℝ) ≤ s) (x y : X.Grp i)
    (hd : (T).dist x y ≤ s^13) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) (h : ClosedPatch (D := D) x y q V) :
    let e := V ((T).blockOf D.grid U x)
    let Q := pairInput (D := D) x y q V
    let W := pairOutput (D := D) x y V
    D.chart.IsCoherent e W ∧
      (∀ j, 1/2 ≤ inner ℝ (W (D.chart.parent j) : Amb n) (Q j : Amb n)) := by
  intro e Q W
  have hV j := pair_output_chord H hL x y hd q V h j
  have hq j := pair_parent_chord H x y q V h j
  have hs : 1 ≤ s := by linarith [H.log]
  have hsmall : 2*s ≤ s^45 := by
    calc
      _ ≤ s^2 := by nlinarith [H.log]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  have hshort (v w : Sph n) (h : Real.sqrt D.strength * ‖(w : Amb n)-v‖ ≤ s^45) :
      1/2 ≤ inner ℝ (v : Amb n) (w : Amb n) := by
    apply inner_ge_half_of_chord
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr H.strength_pos)
    simpa using h.trans H.scale
  refine ⟨fun j => ⟨(by norm_num : (0:ℝ) < 1/2).trans_le (hshort e (W j) (hV j)),?_⟩,
    fun j => hshort _ _ ((hq j).trans hsmall)⟩
  rw [spinNoise, inv_inv]
  exact (chartCoord_norm_le_chord D.strength e (W j)).trans (hV j)

end
end SigmaModel.PinLocalResidual

