module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Rule
public import SigmaModel.Proofs.Moves.FineMatch.Means

/-!
# The rules of `CompactObservedReplacement` under matches (P2:L1726, L1769)

The fine lift of a match carries the square of a site, its blocks, their means and the marks, so
the rules of matched squares agree mark by mark.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.FineMatch

namespace SigmaModel.CompactObservedReplacement

noncomputable section

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {S : ℕ} {m : Match A A' S}
  {P : RulePatchMap g.index id g'.index id m} {t r : ℕ}

section Squares

variable (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
  (y : {x : g.X // g.index x ∈ neighbourhood A S}) (hy : g.index y.val ∈ neighbourhood A t)
  (h : t + 2 * r ≤ S)

include hg hg' hP hy h

/-- The touched blocks of matched squares correspond. -/
theorem match_mem_obsSet_iff (Y : neighbourhood A S) :
    Y.val ∈ obsSet g y.val r ↔ (m.equiv Y).val ∈ obsSet g' (P.fine y).val r := by
  constructor
  · intro hY
    obtain ⟨x, hx, hxY⟩ := Finset.mem_image.mp hY
    have hxS := index_mem_of_mem_ball hg hy hx h
    refine Finset.mem_image.mpr ⟨(P.fine ⟨x, hxS⟩).val,
      (fine_mem_ball_iff hg hg' hP y ⟨x, hxS⟩ hy h).mp hx, ?_⟩
    exact (match_index_iff (P := P) Y ⟨x, hxS⟩).mp hxY
  · intro hY
    obtain ⟨x', hx', hxY⟩ := Finset.mem_image.mp hY
    let z := (fineBall hg hg' hP y hy h).symm ⟨x', hx'⟩
    have hzS := index_mem_of_mem_ball hg hy z.2 h
    have hz : (P.fine ⟨z.val, hzS⟩).val = x' := by
      rw [← fineBall_val hg hg' hP y hy h z]
      exact congrArg Subtype.val ((fineBall hg hg' hP y hy h).apply_symm_apply ⟨x', hx'⟩)
    refine Finset.mem_image.mpr ⟨z.val, z.2, ?_⟩
    exact (match_index_iff (P := P) Y ⟨z.val, hzS⟩).mpr (by rw [hz]; exact hxY)

omit hg' hP in
theorem mem_nbhd_of_mem_obsSet {Y : g.Y} (hY : Y ∈ obsSet g y.val r) :
    Y ∈ neighbourhood A S := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hY
  exact index_mem_of_mem_ball hg hy hx h

omit hg hP in
theorem mem_nbhd_of_mem_obsSet' {Y : g'.Y} (hY : Y ∈ obsSet g' (P.fine y).val r) :
    Y ∈ neighbourhood A' S := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hY
  refine index_mem_of_mem_ball hg' (t := t) ?_ hx h
  rw [fine_index]
  exact match_nbhd m (by omega) _ hy

/-- The bijection of the touched blocks of matched squares. -/
def matchObs : obsSet g y.val r ≃ obsSet g' (P.fine y).val r where
  toFun Y := ⟨(m.equiv ⟨Y.val, mem_nbhd_of_mem_obsSet hg y hy h Y.2⟩).val,
    (match_mem_obsSet_iff hg hg' hP y hy h _).mp Y.2⟩
  invFun Y := ⟨(m.equiv.symm ⟨Y.val, mem_nbhd_of_mem_obsSet' hg' y hy h Y.2⟩).val,
    (match_mem_obsSet_iff hg hg' hP y hy h _).mpr (by simp)⟩
  left_inv Y := by simp
  right_inv Y := by simp

theorem matchObs_val (Y : obsSet g y.val r) :
    (matchObs hg hg' hP y hy h Y).val =
      (m.equiv ⟨Y.val, mem_nbhd_of_mem_obsSet hg y hy h Y.2⟩).val := rfl

/-- The relabelling of the marks. -/
def matchMarks : Mark g y.val r ≃ₜ Mark g' (P.fine y).val r :=
  (Homeomorph.piCongrLeft (Y := fun _ => G) (fineBall hg hg' hP y hy h)).prodCongr
    (Homeomorph.piCongrLeft (Y := fun _ => G) (matchObs hg hg' hP y hy h))

theorem matchMarks_fst (O : Mark g y.val r) (x : ball y.val r) :
    (matchMarks hg hg' hP y hy h O).1 (fineBall hg hg' hP y hy h x) = O.1 x :=
  Equiv.piCongrLeft_apply_apply (fun _ => G) (fineBall hg hg' hP y hy h) O.1 x

theorem matchMarks_snd (O : Mark g y.val r) (Y : obsSet g y.val r) :
    (matchMarks hg hg' hP y hy h O).2 (matchObs hg hg' hP y hy h Y) = O.2 Y :=
  Equiv.piCongrLeft_apply_apply (fun _ => G) (matchObs hg hg' hP y hy h) O.2 Y

theorem measurePreserving_matchMarks :
    MeasurePreserving (matchMarks hg hg' hP y hy h) (marks g y.val r)
      (marks g' (P.fine y).val r) :=
  (measurePreserving_piCongrLeft (α := fun _ => G) (fun _ => haar)
      (fineBall hg hg' hP y hy h)).prod
    (measurePreserving_piCongrLeft (α := fun _ => G) (fun _ => haar)
      (matchObs hg hg' hP y hy h))

theorem extA_match (O : Mark g y.val r) (x : {x : g.X // g.index x ∈ neighbourhood A S}) :
    extA (matchMarks hg hg' hP y hy h O) (P.fine x).val = extA O x.val := by
  have hiff := fine_mem_ball_iff hg hg' hP (r := r) y x hy h
  by_cases hx : x.val ∈ ball y.val r
  · have he : (⟨(P.fine x).val, hiff.mp hx⟩ : ball (P.fine y).val r)
        = fineBall hg hg' hP y hy h ⟨x.val, hx⟩ := Subtype.ext (by rw [fineBall_val])
    rw [extA_in O hx, extA_in _ (hiff.mp hx), he, matchMarks_fst]
  · rw [extA_out O hx, extA_out _ (mt hiff.mpr hx)]

theorem extB_match (O : Mark g y.val r) (Y : neighbourhood A S) :
    extB (matchMarks hg hg' hP y hy h O) (m.equiv Y).val = extB O Y.val := by
  have hiff := match_mem_obsSet_iff hg hg' hP y hy h Y
  by_cases hY : Y.val ∈ obsSet g y.val r
  · have he : (⟨(m.equiv Y).val, hiff.mp hY⟩ : obsSet g' (P.fine y).val r)
        = matchObs hg hg' hP y hy h ⟨Y.val, hY⟩ := Subtype.ext rfl
    rw [extB_in O hY, extB_in _ (hiff.mp hY), he, matchMarks_snd]
  · rw [extB_out O hY, extB_out _ (mt hiff.mpr hY)]

end Squares

/-- The rules of matched squares agree. -/
theorem rule_agree (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {φ : ℝ → ℝ}
    (hφ : IsBump φ) {D : ℕ} (h2D : 2 * D ≤ S)
    (y : {x : g.X // g.index x ∈ neighbourhood A S})
    (hy : g.index y.val ∈ neighbourhood A (S - 2 * D)) (hrD : r ≤ D)
    {w : Config (g.X ⊕ g.X) 3 → ℝ} {w' : Config (g'.X ⊕ g'.X) 3 → ℝ}
    (hww : ∀ z z', (∀ x : {x : g.X // g.index x ∈ neighbourhood A S},
      z (.inl x.val) = z' (.inl (P.fine x).val) ∧
      z (.inr x.val) = z' (.inr (P.fine x).val)) → w z = w' z') :
    P.rulesAgree (rule φ y.val r D w) (rule φ (P.fine y).val r D w') false := by
  have h : S - 2 * D + 2 * r ≤ S := by omega
  have hD : S - 2 * D + 2 * D ≤ S := by omega
  have hy' : g'.index (P.fine y).val ∈ neighbourhood A' (S - 2 * D) := by
    rw [fine_index]
    exact match_nbhd m (by omega) _ hy
  refine ⟨fun x hx => mem_nbhd_of_mem_ball hy hx hD,
    fun x hx => mem_nbhd_of_mem_ball hy' hx hD, fun x => ?_,
    fun x => match_mem_obsSet_iff hg hg' hP y hy h x,
    matchMarks hg hg' hP y hy h, measurePreserving_matchMarks hg hg' hP y hy h, fun _ => rfl,
    fun s s' hs => ⟨rfl, fun O : Mark g y.val r => ?_⟩⟩
  · change x.val ∈ ball (g.index y.val) D ↔ (m.equiv x).val ∈ ball (g'.index (P.fine y).val) D
    rw [fine_index]
    exact match_mem_ball_iff m ⟨g.index y.val, y.2⟩ x hy hD
  let O' := matchMarks hg hg' hP y hy h O
  have hA : ∀ x : {x : g.X // g.index x ∈ neighbourhood A S},
      extA O' (P.fine x).val = extA O x.val := extA_match hg hg' hP y hy h O
  have hB : ∀ Y : neighbourhood A S, extB O' (m.equiv Y).val = extB O Y.val :=
    extB_match hg hg' hP y hy h O
  -- fine fields which agree keep agreeing after the rotations, and have the same means
  have hrot : ∀ (a : g.X → G) (a' : g'.X → G) (q : Config g.X 3) (q' : Config g'.X 3),
      (∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, a x.val = a' (P.fine x).val) →
      (∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, q x.val = q' (P.fine x).val) →
      ∀ x : {x : g.X // g.index x ∈ neighbourhood A S},
        fineRot a q x.val = fineRot a' q' (P.fine x).val := by
    intro a a' q q' ha hq x
    rw [fineRot_apply, fineRot_apply, ha x, hq x]
  have hmean : ∀ (q : Config g.X 3) (q' : Config g'.X 3),
      (∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, q x.val = q' (P.fine x).val) →
      ∀ Y : neighbourhood A S, g.mean φ q Y.val = g'.mean φ q' (m.equiv Y).val :=
    fun q q' hq Y => match_mean hg hg' hP hφ Y q q' fun x _ => hq x
  have h1 := hrot (extA O) (extA O') s.1 s'.1 (fun x => (hA x).symm) hs.1
  refine ⟨?_, ⟨h1, fun Y => ?_⟩, ?_, fun hf => absurd hf Bool.false_ne_true⟩
  · change w (joinState (s.1, fineRot (extA O) s.1)) * ∏ Y : obsSet g y.val r,
        phi (g.mean φ s.1 Y.val) (g.mean φ (fineRot (extA O) s.1) Y.val) (O.2 Y) =
      w' (joinState (s'.1, fineRot (extA O') s'.1)) * ∏ Y : obsSet g' (P.fine y).val r,
        phi (g'.mean φ s'.1 Y.val) (g'.mean φ (fineRot (extA O') s'.1) Y.val) (O'.2 Y)
    congr 1
    · exact hww _ _ fun x => ⟨hs.1 x, h1 x⟩
    refine Fintype.prod_equiv (matchObs hg hg' hP y hy h) _ _ fun Y => ?_
    have hO : O'.2 (matchObs hg hg' hP y hy h Y) = O.2 Y := matchMarks_snd hg hg' hP y hy h O Y
    rw [hO, matchObs_val,
      ← hmean s.1 s'.1 hs.1 ⟨Y.val, mem_nbhd_of_mem_obsSet hg y hy h Y.2⟩,
      ← hmean _ _ h1 ⟨Y.val, mem_nbhd_of_mem_obsSet hg y hy h Y.2⟩]
  · change obsRot φ (extA O) (extB O) s.1 s.2 Y.val =
      obsRot φ (extA O') (extB O') s'.1 s'.2 (P.observation Y).val
    let Z : neighbourhood A S := ⟨Y.val, Y.2⟩
    have hV : s.2 Y.val = s'.2 (m.equiv Z).val := by
      rw [← observation_val P Y]
      exact hs.2 Y
    rw [observation_val P Y, obsRot_apply, obsRot_apply, hmean s.1 s'.1 hs.1 Z,
      hmean _ _ h1 Z, hB Z, hV]
  · have h2 := hrot (fun x => (extA O x)⁻¹) (fun x => (extA O' x)⁻¹) s.1 s'.1
      (fun x => by rw [hA x]) hs.1
    have h3 := hrot (extA O) (extA O') _ _ (fun x => (hA x).symm) h2
    refine ⟨h2, fun Y => ?_⟩
    let Z : neighbourhood A S := ⟨Y.val, Y.2⟩
    have hV : s.2 Y.val = s'.2 (m.equiv Z).val := by
      rw [← observation_val P Y]
      exact hs.2 Y
    change (obsRot φ (extA O) (extB O) (fineRot (fun x => (extA O x)⁻¹) s.1)).symm s.2 Y.val =
      (obsRot φ (extA O') (extB O') (fineRot (fun x => (extA O' x)⁻¹) s'.1)).symm s'.2
        (P.observation Y).val
    refine Subtype.ext ?_
    rw [observation_val P Y, obsRot_symm_val, obsRot_symm_val, hmean _ _ h2 Z, hmean _ _ h3 Z,
      hB Z, hV]

end

end SigmaModel.CompactObservedReplacement
