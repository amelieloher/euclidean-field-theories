module

public import SigmaModel.Proofs.Gap.OverlapStrip.Geometry
public import SigmaModel.Proofs.Gap.OverlapStrip.Pieces

/-! # Reveal order and free collars for the tapered strip (P2:L6074–6076). -/

public section

namespace SigmaModel.GapOverlapStrip.Trial

open Gap GapCutFamily

variable {w : ℕ} (G : Trial w) (p : Pieces G.h)

@[expose] noncomputable def pieceBox (second : Bool) (i : ℕ) : Rectangle w :=
  box G.rect G.axis (G.start second+G.B-p.halfWidth i) (p.row i)
    (2*p.halfWidth i+1) (p.length i)

open Classical in
noncomputable def piece (second : Bool) (i : ℕ) : Finset (Site w w) :=
  if G.active second then (G.pieceBox p second i).sites else ∅

def second {h : ℕ} (p : Pieces h) (i : ℕ) : Bool := decide (p.count ≤ i)

def rowIndex {h : ℕ} (p : Pieces h) (i : ℕ) : ℕ := if i < p.count then i else i-p.count

@[expose] noncomputable def reveal (i : ℕ) : Finset (Site w w) :=
  G.piece p (second p i) (rowIndex p i)

theorem rowIndex_lt {h : ℕ} (p : Pieces h) {i : ℕ} (hi : i < 2*p.count) :
    rowIndex p i < p.count := by
  unfold rowIndex
  split <;> omega

theorem rowIndex_lt_of_second_eq {h : ℕ} (p : Pieces h) {i j : ℕ} (hij : i < j)
    (hb : second p i = second p j) : rowIndex p i < rowIndex p j := by
  by_cases hi : i < p.count <;> by_cases hj : j < p.count
  · simp [rowIndex, hi, hj, hij]
  · simp [second, Nat.not_le.mpr hi, Nat.le_of_not_gt hj] at hb
  · omega
  · simp [rowIndex, hi, hj]
    omega

theorem piece_subset_collar {b : Bool} {i : ℕ} (hi : i < p.count)
    (hu : p.halfWidth i ≤ G.B) : G.piece p b i ⊆ G.collar b := by
  classical
  unfold piece
  split
  · exact G.box_subset_collar (by omega) (by omega) (p.fits i hi).2
  · exact Finset.empty_subset _

theorem expanded_subset_collar {b : Bool} {i : ℕ} (ha : p.radius i ≤ p.row i)
    (ht : p.row i+p.length i+p.radius i ≤ G.h) (hu : p.halfWidth i+p.radius i ≤ G.B) :
    ((G.pieceBox p b i).expand (p.radius i)).sites ⊆ G.collar b := by
  rw [pieceBox, box_expand _ _ (by omega) ha]
  exact G.box_subset_collar (by omega) (by omega) (by omega)

theorem mem_piece_rows {b : Bool} {i : ℕ} {x : Site w w} (hx : x ∈ G.piece p b i) :
    ∃ s t : ℕ, t ∈ p.rows i ∧ x = G.rect.origin + axisPoint G.axis s t := by
  classical
  unfold piece at hx
  split at hx
  · obtain ⟨s,t,_,_,ht,ht',he⟩ := (mem_box ..).mp hx
    exact ⟨s,t,by rw [Pieces.rows]; exact Finset.mem_Ico.mpr ⟨ht,ht'⟩,he⟩
  · simp at hx

theorem mem_expanded_rows {b : Bool} {i : ℕ} {x : Site w w} (ha : p.radius i ≤ p.row i)
    (hu : p.halfWidth i+p.radius i ≤ G.B)
    (hx : x ∈ ((G.pieceBox p b i).expand (p.radius i)).sites) :
    ∃ s t : ℕ, p.row i-p.radius i ≤ t ∧ t < p.row i+p.length i+p.radius i ∧
      x = G.rect.origin + axisPoint G.axis s t := by
  rw [pieceBox, box_expand _ _ (by omega) ha] at hx
  obtain ⟨s,t,_,_,ht,ht',he⟩ := (mem_box ..).mp hx
  exact ⟨s,t,ht,by omega,he⟩

private theorem active_of_mem_piece {b : Bool} {i : ℕ} {x : Site w w}
    (hx : x ∈ G.piece p b i) : G.active b := by
  classical
  by_contra hn
  simp [piece, hn] at hx

private theorem disjoint_other_collar {b b' : Bool} (hb : G.active b) (hb' : G.active b')
    (hne : b ≠ b') : Disjoint (G.collar b) (G.collar b') := by
  unfold active at hb hb'
  cases b <;> cases b' <;> simp at hb hb' hne
  · exact G.collars_disjoint hb'
  · exact (G.collars_disjoint hb).symm

theorem reveals_disjoint {i j : ℕ} (hi : i < 2*p.count) (hj : j < 2*p.count) (hne : i ≠ j)
    (hu : ∀ k < p.count, p.halfWidth k ≤ G.B) :
    Disjoint (G.reveal p i) (G.reveal p j) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have hi' := rowIndex_lt p hi
  have hj' := rowIndex_lt p hj
  by_cases hs : second p i = second p j
  · obtain ⟨s,t,ht,he⟩ := G.mem_piece_rows p hx
    obtain ⟨s',t',ht',he'⟩ := G.mem_piece_rows p hx'
    have hy := (Finset.mem_Ico.mp ht).2.trans_le (p.fits _ hi').2
    have hy' := (Finset.mem_Ico.mp ht').2.trans_le (p.fits _ hj').2
    have heq := G.transverse_eq hy hy' (he.symm.trans he')
    have hr := p.row_unique hi' hj' ht (heq ▸ ht')
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.ne_of_lt (rowIndex_lt_of_second_eq p hlt hs)) hr
    · exact (Nat.ne_of_lt (rowIndex_lt_of_second_eq p hgt hs.symm)) hr.symm
  · have hd := G.disjoint_other_collar (G.active_of_mem_piece p hx)
      (G.active_of_mem_piece p hx') hs
    exact Finset.disjoint_left.mp hd (G.piece_subset_collar p hi' (hu _ hi') hx)
      (G.piece_subset_collar p hj' (hu _ hj') hx')

variable [NeZero w]

theorem reveals_free {i : ℕ} (hi : i < 2*p.count) (orientation : Bool)
    (hu : ∀ k < p.count, p.halfWidth k ≤ G.B) :
    Disjoint (G.prescribed orientation) (G.reveal p i) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hi' := rowIndex_lt p hi
  exact Finset.disjoint_left.mp (G.collar_disjoint_prescribed (G.active_of_mem_piece p hy) _)
    (G.piece_subset_collar p hi' (hu _ hi') hy) hx

theorem expanded_free {b : Bool} (hb : G.active b) {i : ℕ} (orientation : Bool)
    (ha : p.radius i ≤ p.row i) (ht : p.row i+p.length i+p.radius i ≤ G.h)
    (hu : p.halfWidth i+p.radius i ≤ G.B) :
    Disjoint (G.prescribed orientation) ((G.pieceBox p b i).expand (p.radius i)).sites :=
  (G.collar_disjoint_prescribed hb orientation).symm.mono_right
    (G.expanded_subset_collar p ha ht hu)

omit [NeZero w] in
theorem expanded_disjoint_earlier {i j : ℕ} (hji : j < i) (hi : i < 2*p.count)
    (hactive : G.active (second p i)) (hu : ∀ k < p.count, p.halfWidth k ≤ G.B)
    (ha : p.radius (rowIndex p i) ≤ p.row (rowIndex p i))
    (ht : p.row (rowIndex p i)+p.length (rowIndex p i)+p.radius (rowIndex p i) ≤ G.h)
    (hb : p.halfWidth (rowIndex p i)+p.radius (rowIndex p i) ≤ G.B)
    (hsep : ∀ k < rowIndex p i,
      p.row k+p.length k+p.radius (rowIndex p i) ≤ p.row (rowIndex p i) ∨
      p.row (rowIndex p i)+p.length (rowIndex p i)+p.radius (rowIndex p i) ≤ p.row k) :
    Disjoint (G.reveal p j) ((G.pieceBox p (second p i) (rowIndex p i)).expand
      (p.radius (rowIndex p i))).sites := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have hj' := rowIndex_lt p (hji.trans hi)
  by_cases hs : second p j = second p i
  · obtain ⟨s,t,htj,he⟩ := G.mem_piece_rows p hx
    obtain ⟨s',t',hlo,hup,he'⟩ := G.mem_expanded_rows p ha hb hx'
    obtain ⟨hlj,huj⟩ := Finset.mem_Ico.mp htj
    have heq := G.transverse_eq (huj.trans_le (p.fits _ hj').2) (hup.trans_le ht)
      (he.symm.trans he')
    rcases hsep _ (rowIndex_lt_of_second_eq p hji hs) with hh | hh <;> omega
  · have hd := G.disjoint_other_collar (G.active_of_mem_piece p hx) hactive hs
    exact Finset.disjoint_left.mp hd (G.piece_subset_collar p hj' (hu _ hj') hx)
      (G.expanded_subset_collar p ha ht hb hx')

omit [NeZero w] in
theorem reveal_eq {i : ℕ} (hi : G.active (second p i)) :
    G.reveal p i = (G.pieceBox p (second p i) (rowIndex p i)).sites := by
  classical
  simp [reveal, piece, hi]

omit [NeZero w] in
theorem reveal_empty {i : ℕ} (hi : ¬ G.active (second p i)) :
    G.reveal p i = ∅ := by
  classical
  simp [reveal, piece, hi]

omit [NeZero w] in
theorem pieceBox_longest (b : Bool) (i : ℕ) :
    (G.pieceBox p b i).longest = max (2*p.halfWidth i+1) (p.length i) := by
  have eq_max (D : Rectangle w) :
      D.longest = max (D.axisLength G.axis) (D.axisLength (!G.axis)) := by
    cases G.axis <;> simp [Rectangle.longest, Rectangle.axisLength, max_comm]
  rw [eq_max, pieceBox, box_axisLength, box_axisLength_not]

omit [NeZero w] in
theorem pieceBox_valid (b : Bool) (i : ℕ) (hi : 1 ≤ p.length i)
    (hw : (G.pieceBox p b i).longest ≤ w) : (G.pieceBox p b i).valid := by
  have hn := box_axisLength G.rect G.axis (G.start b+G.B-p.halfWidth i)
    (p.row i) (2*p.halfWidth i+1) (p.length i)
  have ht := box_axisLength_not G.rect G.axis (G.start b+G.B-p.halfWidth i)
    (p.row i) (2*p.halfWidth i+1) (p.length i)
  change (G.pieceBox p b i).axisLength G.axis = _ at hn
  change (G.pieceBox p b i).axisLength (!G.axis) = _ at ht
  refine ⟨?_, ?_, hw⟩ <;>
    cases ha : G.axis <;> simp [ha, Rectangle.axisLength] at hn ht <;> omega

omit [NeZero w] in
theorem pieceBox_card_le (b : Bool) (i : ℕ) :
    (G.pieceBox p b i).sites.card ≤ (2*p.halfWidth i+1)*p.length i := by
  simpa only [pieceBox, box_axisLength, box_axisLength_not] using
    card_sites_le_axis (G.pieceBox p b i) G.axis

omit [NeZero w] in
private theorem mem_all_reveals (x : Site w w) :
    x ∈ (Finset.range (2*p.count)).biUnion (G.reveal p) ↔
      ∃ (b : Bool) (i : ℕ), i < p.count ∧ x ∈ G.piece p b i := by
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact ⟨_,_,rowIndex_lt p hi,hx⟩
  · rintro ⟨b,i,hi,hx⟩
    cases b
    · refine ⟨i, by omega, ?_⟩
      simpa [reveal, second, rowIndex, hi, Nat.not_le.mpr hi] using hx
    · refine ⟨p.count+i, by omega, ?_⟩
      have hn : ¬ p.count+i < p.count := by omega
      simpa [reveal, second, rowIndex, hn] using hx

omit [NeZero w] in
private theorem mem_raw_strip (b : Bool) (x : Site w w) :
    x ∈ (Finset.range G.h).biUnion (fun y =>
        (Finset.range (2*p.widthAt y+1)).image (fun a =>
          G.rect.origin + axisPoint G.axis (G.start b+G.B-p.widthAt y+a) y)) ↔
      ∃ i < p.count, x ∈ (G.pieceBox p b i).sites := by
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, pieceBox, mem_box]
  constructor
  · rintro ⟨y,hy,a,ha,rfl⟩
    obtain ⟨i,hi,hl,hu⟩ := (p.covers y hy).exists
    have he := p.widthAt_eq hi (show y ∈ p.rows i from Finset.mem_Ico.mpr ⟨hl,hu⟩)
    rw [he] at ha ⊢
    exact ⟨i,hi,_,y,by omega,by omega,hl,hu,rfl⟩
  · rintro ⟨i,hi,s,t,hs,hs',ht,ht',rfl⟩
    have hY := ht'.trans_le (p.fits i hi).2
    have he := p.widthAt_eq hi (show t ∈ p.rows i from Finset.mem_Ico.mpr ⟨ht,ht'⟩)
    refine ⟨t,hY,s-(G.start b+G.B-p.halfWidth i),?_⟩
    rw [he]
    exact ⟨by omega, by rw [Nat.add_sub_of_le hs]⟩

omit [NeZero w] in
theorem all_reveals :
    (Finset.range (2*p.count)).biUnion (G.reveal p) =
      G.rect.tapered G.axis G.k G.k' G.B p.widthAt := by
  classical
  ext x
  rw [G.mem_all_reveals p]
  change _ ↔ x ∈ (if G.N = w then _ ∪ _ else _)
  have first := G.mem_raw_strip p false x
  have last := G.mem_raw_strip p true x
  simp only [start, Bool.false_eq_true, ↓reduceIte, axisPoint] at first last
  by_cases he : G.N = w
  · rw [ite_eq_left he, Finset.mem_union]
    rw [show _ ↔ _ from first, show _ ↔ _ from last]
    simp only [Bool.exists_bool, piece, active, he, or_true, ite_true]
  · rw [ite_eq_right he]
    rw [show _ ↔ _ from first]
    simp [Bool.exists_bool, piece, active, he]

end SigmaModel.GapOverlapStrip.Trial
