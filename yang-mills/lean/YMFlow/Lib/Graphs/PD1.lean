module

public import YMFlow.M2.Statements.OneLoop.Dom
public import YMFlow.Lib.Graphs.Graphs04

/-!
# YMFlow.Lib.Graphs.PD1

The free coordinates of `ℤ⁴` as pairs
(coarse point, free cell coordinate), `freeEquiv : Pt ℤ × FreeIdx b N ≃ FreeLinkZ b N`, and sums over the free
coordinates (`summable_free_iff`, `tsum_free`). Moved unchanged except for the namespace from
`YMFlow.M2.Proofs.CriticalField.LZ.Free`; `inTree_link` is the library's
(`YMFlow.Lib.Graphs.Graphs04`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow

variable {N : ℕ}

/-- The free coordinate of a coarse point and a free cell coordinate. -/
def freeOf (b : ℕ) (y : Pt ℤ) (a : FreeIdx b N) : FreeLinkZ b N :=
  ⟨(a.1.link y, a.1.2.2), fun h => a.2 ((inTree_link b y a.1).1 h)⟩

/-- The offset of a fine point in its cell. -/
def cellOff (b : ℕ) (hb : 0 < b) (x : Pt ℤ) : Dir → Fin b := fun α =>
  ⟨(x α % (b : ℤ)).toNat, by
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have h1 := Int.emod_nonneg (x α) hb'.ne'
    have h2 := Int.emod_lt_of_pos (x α) hb'
    omega⟩

theorem link_cell (b : ℕ) (hb : 0 < b) (x : Pt ℤ) (i : Dir) (α : LieIdx N) :
    CellIdx.link (M2.cellZ b x) ((cellOff b hb x, i, α) : CellIdx b N) = (x, i) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine Prod.ext (funext fun l => ?_) rfl
  simp only [CellIdx.link, cellOff, M2.cellZ]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg (x l) hb'.ne')]
  exact Int.mul_ediv_add_emod (x l) b

theorem cellZ_link (b : ℕ) (hb : 0 < b) (y : Pt ℤ) (a : CellIdx b N) : M2.cellZ b (a.link y).1 = y := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  funext l
  simp only [M2.cellZ, CellIdx.link]
  rw [add_comm, Int.add_mul_ediv_left _ _ hb'.ne', Int.ediv_eq_zero_of_lt (by positivity)
    (by exact_mod_cast (a.1 l).2), zero_add]

theorem cellOff_link (b : ℕ) (hb : 0 < b) (y : Pt ℤ) (a : CellIdx b N) : cellOff b hb (a.link y).1 = a.1 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  funext l
  refine Fin.ext ?_
  simp only [cellOff, CellIdx.link]
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a.1 l).2)]
  simp

/-- **The free coordinates as pairs.** -/
def freeEquiv (b : ℕ) (hb : 0 < b) : Pt ℤ × FreeIdx b N ≃ FreeLinkZ b N where
  toFun x := freeOf b x.1 x.2
  invFun p := (M2.cellZ b p.1.1.1, ⟨(cellOff b hb p.1.1.1, p.1.1.2, p.1.2), fun h => p.2 (by
    have := (inTree_link (N := N) b (M2.cellZ b p.1.1.1) ((cellOff b hb p.1.1.1, p.1.1.2, p.1.2) : CellIdx b N)).2 h
    rwa [link_cell] at this)⟩)
  left_inv x := by
    obtain ⟨y, a⟩ := x
    refine Prod.ext (cellZ_link b hb y a.1) (Subtype.ext ?_)
    simp only [freeOf]
    exact Prod.ext (cellOff_link b hb y a.1) rfl
  right_inv p := by
    refine Subtype.ext ?_
    simp only [freeOf]
    exact Prod.ext (link_cell b hb p.1.1.1 p.1.1.2 p.1.2) rfl

theorem freeEquiv_apply (b : ℕ) (hb : 0 < b) (x : Pt ℤ × FreeIdx b N) :
    freeEquiv (N := N) b hb x = freeOf b x.1 x.2 := rfl

theorem cellZ_freeOf (b : ℕ) (hb : 0 < b) (y : Pt ℤ) (a : FreeIdx b N) :
    M2.cellZ b (freeOf b y a).1.1.1 = y := cellZ_link b hb y a.1

theorem freeOf_inj {b : ℕ} (hb : 0 < b) {y y' : Pt ℤ} {a a' : FreeIdx b N} :
    freeOf b y a = freeOf b y' a' ↔ y = y' ∧ a = a' := by
  constructor
  · intro h
    have := congrArg (freeEquiv (N := N) b hb).symm h
    rw [← freeEquiv_apply b hb (y, a), ← freeEquiv_apply b hb (y', a'), Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at this
    exact Prod.ext_iff.1 this
  · rintro ⟨rfl, rfl⟩; rfl

theorem summable_free_iff {b : ℕ} (hb : 0 < b) {g : FreeLinkZ b N → ℝ} (hg : ∀ p, 0 ≤ g p) :
    Summable g ↔ Summable fun y => ∑ a : FreeIdx b N, g (freeOf b y a) := by
  rw [← (freeEquiv (N := N) b hb).summable_iff]
  change Summable (fun x : Pt ℤ × FreeIdx b N => g (freeOf b x.1 x.2)) ↔ _
  rw [summable_prod_of_nonneg (fun x => hg _)]
  constructor
  · rintro ⟨-, h⟩; simpa [freeEquiv_apply, tsum_fintype] using h
  · intro h
    exact ⟨fun y => (hasSum_fintype _).summable, by simpa [freeEquiv_apply, tsum_fintype] using h⟩

theorem tsum_free {b : ℕ} (hb : 0 < b) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : FreeLinkZ b N → E} (hg : Summable g) :
    ∑' p, g p = ∑' y, ∑ a : FreeIdx b N, g (freeOf b y a) := by
  rw [← (freeEquiv (N := N) b hb).tsum_eq]
  have hs : Summable (fun x : Pt ℤ × FreeIdx b N => g (freeOf b x.1 x.2)) :=
    (freeEquiv (N := N) b hb).summable_iff.2 hg
  change ∑' x : Pt ℤ × FreeIdx b N, g (freeOf b x.1 x.2) = _
  rw [hs.tsum_prod' fun y => (hasSum_fintype _).summable]
  simp [tsum_fintype]

end YMFlow.Lib.Graphs
