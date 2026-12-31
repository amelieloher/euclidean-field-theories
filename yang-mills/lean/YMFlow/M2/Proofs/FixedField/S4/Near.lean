module

public import YMFlow.M2.Proofs.FixedField.S3.Tz
public import YMFlow.M2.Proofs.FixedField.S4.Loc
public import YMFlow.M2.Proofs.FixedField.S1.Hess
import YMFlow.Lib.Misc.Misc14

/-!
# l.fixedfield, helper: the fine links near a coarse point and the torus

All fine links read near the coarse point `y` (the boxes of the coarse links at `y`, the links of the cells
`z ∈ Zc y`) lie within `D_K = R₀b + 2b` of `b y` (`near_box`, `near_Pc`). On a torus of fine side `b L_c > 2 D_K`
the projection is injective on them, so the coordinates `Pc y` of `ℤ⁴` embed into the free coordinates of the
torus (`phiT`, `phiT_inj`), and every free torus link with a lift in a box at `y` is hit (`phiT_cover`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S2 S3 S1

variable {N : ℕ} {ε : ℝ}

/-- The radius `R₀ b + 2 b`. -/
def DK (K : Construction N ε) : ℤ := ((K.R₀ * K.b : ℕ) : ℤ) + 2 * (K.b : ℤ)

theorem box_near (K : Construction N ε) {f l : Link ℤ} (hl : l ∈ boxF K f) (j : Dir) :
    |l.1 j - (K.b : ℤ) * f.1 j| ≤ ((K.R₀ * K.b : ℕ) : ℤ) := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hl
  have hm' := Fintype.mem_piFinset.1 (Finset.mem_product.1 hm).1 j
  rw [Finset.mem_Icc] at hm'
  simp only [coarseZ, Pi.add_apply, add_sub_cancel_right]
  exact abs_le.2 hm'

theorem cellZ_near {b : ℕ} (hb : 0 < b) (x : Pt ℤ) (j : Dir) : |(b : ℤ) * cellZ b x j - x j| < b := by
  simp only [cellZ]
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_add_mul_ediv (x j) b
  have h2 := Int.emod_nonneg (x j) hb'.ne'
  have h3 := Int.emod_lt_of_pos (x j) hb'
  rw [abs_lt]
  constructor <;> linarith

theorem Zc_near (K : Construction N ε) {y z : Pt ℤ} (hz : z ∈ Zc K y) (j : Dir) :
    |(K.b : ℤ) * z j - K.b * y j| ≤ ((K.R₀ * K.b : ℕ) : ℤ) + K.b := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨i, -, hl⟩ := Finset.mem_biUnion.1 hl
  have h1 := abs_le.1 (box_near K hl j)
  have h2 := abs_lt.1 (cellZ_near (Lib.Misc.K_b_pos K) l.1 j)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem cellLink_near {b : ℕ} (x : CellIdx b N) (z : Pt ℤ) (j : Dir) :
    |(x.link z).1 j - (b : ℤ) * z j| < b := by
  simp only [CellIdx.link, add_sub_cancel_left]
  have h1 : (0 : ℤ) ≤ ((x.1 j : ℕ) : ℤ) := by positivity
  have h2 : ((x.1 j : ℕ) : ℤ) < b := by exact_mod_cast (x.1 j).isLt
  rw [abs_lt]
  constructor <;> linarith

theorem near_Pc (K : Construction N ε) {y : Pt ℤ} (q : Pc K y) (j : Dir) :
    |(q.2.1.link q.1.1).1 j - K.b * y j| ≤ DK K := by
  have h1 := abs_le.1 (Zc_near K q.1.2 j)
  have h2 := abs_lt.1 (cellLink_near q.2.1 q.1.1 j)
  unfold DK
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem near_box (K : Construction N ε) {y : Pt ℤ} {d : Dir} {l : Link ℤ} (hl : l ∈ boxF K (y, d)) (j : Dir) :
    |l.1 j - K.b * y j| ≤ DK K := by
  have h1 := box_near K hl j
  have hb : (0 : ℤ) ≤ K.b := by positivity
  unfold DK
  exact h1.trans (by linarith)

theorem proj_inj_near (K : Construction N ε) {L : ℕ+} (hL : 2 * DK K < (L : ℤ)) {y : Pt ℤ} {l l' : Link ℤ}
    (hl : ∀ j, |l.1 j - K.b * y j| ≤ DK K) (hl' : ∀ j, |l'.1 j - K.b * y j| ≤ DK K)
    (h : projLink L l = projLink L l') : l = l' :=
  projLink_inj h fun j => by
    have h1 := abs_le.1 (hl j)
    have h2 := abs_le.1 (hl' j)
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem hbF (K : Construction N ε) (Lc : ℕ+) : (K.b : ℤ) ∣ ((K.fineSide Lc : ℕ+) : ℤ) :=
  ⟨((Lc : ℕ) : ℤ), by simp [Construction.fineSide]⟩

/-- The torus free coordinate of a coordinate `(z, a) ∈ Pc y` of `ℤ⁴`. -/
def phiT (K : Construction N ε) (Lc : ℕ+) (FI : FreeIx K.b N) (y : Pt ℤ) (q : Pc K y) :
    FreeT K.b (K.fineSide Lc) × LieIdx N :=
  eqvF K Lc (projF (hbF K Lc) (FI.e (q.1.1, q.2)))

theorem phiT_fst (K : Construction N ε) (Lc : ℕ+) (FI : FreeIx K.b N) (y : Pt ℤ) (q : Pc K y) :
    (phiT K Lc FI y q).1.1 = projLink (K.fineSide Lc) (q.2.1.link q.1.1) := by
  show projLink _ (FI.e (q.1.1, q.2)).1.1 = _
  rw [FI.link]

theorem phiT_snd (K : Construction N ε) (Lc : ℕ+) (FI : FreeIx K.b N) (y : Pt ℤ) (q : Pc K y) :
    (phiT K Lc FI y q).2 = q.2.1.2.2 := by
  show (FI.e (q.1.1, q.2)).1.2 = _
  rw [FI.link]

theorem phiT_inj (K : Construction N ε) {Lc : ℕ+} (FI : FreeIx K.b N) (y : Pt ℤ)
    (hL : 2 * DK K < ((K.fineSide Lc : ℕ+) : ℤ)) : Function.Injective (phiT K Lc FI y) := by
  intro q q' h
  have h1 : (phiT K Lc FI y q).1.1 = (phiT K Lc FI y q').1.1 := by rw [h]
  have h2 : (phiT K Lc FI y q).2 = (phiT K Lc FI y q').2 := by rw [h]
  rw [phiT_fst, phiT_fst] at h1
  rw [phiT_snd, phiT_snd] at h2
  have hl := proj_inj_near K hL (near_Pc K q) (near_Pc K q') h1
  have he : FI.e (q.1.1, q.2) = FI.e (q'.1.1, q'.2) := Subtype.ext (by rw [FI.link, FI.link, hl, h2])
  have h3 := FI.e.injective he
  rw [Prod.mk.injEq] at h3
  exact Prod.ext (Subtype.ext h3.1) h3.2

theorem phiT_cover (K : Construction N ε) {Lc : ℕ+} (FI : FreeIx K.b N) (y : Pt ℤ) (d : Dir)
    (i : FreeT K.b (K.fineSide Lc) × LieIdx N) {l : Link ℤ} (hl : l ∈ boxF K (y, d))
    (hli : projLink (K.fineSide Lc) l = i.1.1) : ∃ q, phiT K Lc FI y q = i := by
  have hfree : ¬ inTree K.b l := fun h => i.1.2 (by rw [← hli]; exact (inTreeT_proj K.b (hbF K Lc) l).2 h)
  set p : FreeLinkZ K.b N := ⟨(l, i.2), hfree⟩ with hpdef
  set za := FI.e.symm p with hza
  have hp : FI.e za = p := FI.e.apply_symm_apply p
  have hlink : za.2.1.link za.1 = l := by
    have h := FI.link za.1 za.2
    rw [show ((za.1, za.2) : Pt ℤ × FreeIdx K.b N) = za from rfl, hp] at h
    exact (congrArg Prod.fst h).symm
  have hz : za.1 ∈ Zc K y := mem_Zc K y za.1 d za.2.1 (by rw [hlink]; exact hl)
  refine ⟨(⟨za.1, hz⟩, za.2), ?_⟩
  have hq : FI.e (za.1, za.2) = p := hp
  unfold phiT
  simp only
  rw [hq]
  exact Prod.ext (Subtype.ext hli) rfl

end YMFlow.M2.Proofs.FixedField.S4
