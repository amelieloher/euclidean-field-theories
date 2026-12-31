module

public import YMFlow.M3.Proofs.Generator.Lev5
public import YMFlow.M3.Proofs.Generator.Star

/-!
# l.generator, helper: the algebra of the truncated problem at `t = 0`
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {S S' T T' : Type}

/-- A local kernel at `t = 0` on the coarse lattice. -/
def Lo (κ κ' : JSpace) (f : κ.Ty → κ'.Ty → LieEnd N) : Prop := LT 1 κ κ' (z0 f)

/-- A kernel of polynomial growth at `t = 0` on the coarse lattice. -/
def Gr (κ κ' : JSpace) (f : κ.Ty → κ'.Ty → LieEnd N) : Prop := GT 1 κ κ' (z0 f)

instance fact_one : Fact (1 ≤ 1) := ⟨le_rfl⟩

/-- The element of the ring. -/
def oo (κ κ' : JSpace) (f : κ.Ty → κ'.Ty → LieEnd N) : Om (wL N 1) := oL 1 κ κ' (z0 f)

variable {κ κ' κ'' : JSpace}

theorem Lo.gr {f : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) : Gr κ κ' f := LT.gt h

theorem Lo.add {f g : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) (h' : Lo κ κ' g) : Lo κ κ' (f + g) := by
  unfold Lo; rw [z0_add]; exact LT.add h h'

theorem Lo.sub {f g : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) (h' : Lo κ κ' g) : Lo κ κ' (f - g) := by
  unfold Lo; rw [z0_sub]; exact LT.sub h h'

theorem Lo.aj {f : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) : Lo κ' κ (aj f) := by
  unfold Lo; rw [← z0_adj]; exact LT.adj h

theorem Lo.pp {f : κ.Ty → κ'.Ty → LieEnd N} {g : κ'.Ty → κ''.Ty → LieEnd N} (h : Lo κ κ' f) (h' : Lo κ' κ'' g) :
    Lo κ κ'' (Lib.Resolvent.pp f g) := by
  unfold Lo; rw [← z0_mul]; exact LT.mul h h'

theorem oo_mul {f : κ.Ty → κ'.Ty → LieEnd N} {g : κ'.Ty → κ''.Ty → LieEnd N} (h : Lo κ κ' f) (h' : Lo κ' κ'' g) :
    oo κ κ'' (Lib.Resolvent.pp f g) = oo κ κ' f * oo κ' κ'' g := by
  unfold oo; rw [← z0_mul]; exact (oL_mul h h').symm

theorem oo_add {f g : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) (h' : Lo κ κ' g) :
    oo κ κ' (f + g) = oo κ κ' f + oo κ κ' g := by
  unfold oo; rw [z0_add]; exact oL_add h h'

theorem oo_sub {f g : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) (h' : Lo κ κ' g) :
    oo κ κ' (f - g) = oo κ κ' f - oo κ κ' g := by
  unfold oo; rw [z0_sub]; exact oL_sub h h'

theorem oo_aj {f : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) : oo κ' κ (aj f) = (oo κ κ' f).st := by
  unfold oo; rw [← z0_adj]; exact (st_oL h).symm

theorem oo_inj {f g : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) (h' : Lo κ κ' g) (e : oo κ κ' f = oo κ κ' g) : f = g :=
  z0_inj (YMFlow.Lib.Resolvent.ext_lab (bl_inj (by rw [← oL_l h, ← oL_l h']; exact congrArg _ e)))

/-- The kernel of the identity. -/
def id0 (N : ℕ) (S : Type) [DecidableEq S] : S → S → LieEnd N := fun s s' => if s = s' then 1 else 0

theorem lo_id [DecidableEq κ.Ty] : Lo κ κ (id0 N κ.Ty) := by
  unfold Lo id0; rw [z0_one]; exact LT.one

theorem oo_one_l [DecidableEq κ.Ty] {f : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) :
    oo κ κ (id0 N κ.Ty) * oo κ κ' f = oo κ κ' f := by
  unfold oo id0; rw [z0_one]; exact oL_one_l h

theorem oo_one_r [DecidableEq κ'.Ty] {f : κ.Ty → κ'.Ty → LieEnd N} (h : Lo κ κ' f) :
    oo κ κ' f * oo κ' κ' (id0 N κ'.Ty) = oo κ κ' f := by
  unfold oo id0; rw [z0_one]; exact oL_one_r h

/-- The product of a difference of kernels of polynomial growth. -/
theorem pp_sub_l {f g : κ.Ty → κ'.Ty → LieEnd N} {k : κ'.Ty → κ''.Ty → LieEnd N} (h : Gr κ κ' f) (h' : Gr κ κ' g)
    (hk : Lo κ' κ'' k) : Lib.Resolvent.pp (f - g) k = Lib.Resolvent.pp f k - Lib.Resolvent.pp g k := by
  have e1 : (z0 f - z0 g).mul (z0 k) = (z0 f).mul (z0 k) - (z0 g).mul (z0 k) := by
    refine oG_inj (GT.mul_lt (GT.sub h h') hk) (GT.sub (GT.mul_lt h hk) (GT.mul_lt h' hk)) ?_
    rw [← oGL_mul (GT.sub h h') hk, oG_sub h h', oG_sub (GT.mul_lt h hk) (GT.mul_lt h' hk), ← oGL_mul h hk,
      ← oGL_mul h' hk, sub_mul]
  rw [← z0_sub, z0_mul, z0_mul, z0_mul, ← z0_sub] at e1
  exact z0_inj e1

section Ident

variable {D : Link ℤ → Pt ℤ → LieEnd N} {K G c : Link ℤ → Link ℤ → LieEnd N} {n h : Pt ℤ → Link ℤ → LieEnd N}
variable (hD : Lo .coarseL .coarseP D) (hK : Lo .coarseL .coarseL K) (hG : Lo .coarseL .coarseL G)
  (hc : Lo .coarseL .coarseL c) (hn : Lo .coarseP .coarseL n) (hh : Lo .coarseP .coarseL h)
include hD hK hG hc hn hh

/-- The equation `m𝒦 = h` for the truncated kernels. -/
theorem ident1 : Lib.Resolvent.pp (Lib.Resolvent.pp n c + Lib.Resolvent.pp h G) K = h + h +
    ((Lib.Resolvent.pp (Lib.Resolvent.pp n D - id0 N (Pt ℤ)) h + Lib.Resolvent.pp n (Lib.Resolvent.pp c K - Lib.Resolvent.pp D h)) +
      (Lib.Resolvent.pp h (Lib.Resolvent.pp D n + Lib.Resolvent.pp G K - id0 N (Link ℤ)) - Lib.Resolvent.pp (Lib.Resolvent.pp h D) n)) := by
  have l1 : Lo .coarseP .coarseL (Lib.Resolvent.pp n c) := hn.pp hc
  have l2 : Lo .coarseP .coarseL (Lib.Resolvent.pp h G) := hh.pp hG
  have i1 : Lo .coarseP .coarseP (id0 N (Pt ℤ)) := lo_id (κ := .coarseP)
  have i2 : Lo .coarseL .coarseL (id0 N (Link ℤ)) := lo_id (κ := .coarseL)
  have l3 : Lo .coarseP .coarseP (Lib.Resolvent.pp n D) := hn.pp hD
  have l4 : Lo .coarseL .coarseL (Lib.Resolvent.pp c K) := hc.pp hK
  have l5 : Lo .coarseL .coarseL (Lib.Resolvent.pp D h) := hD.pp hh
  have l6 : Lo .coarseL .coarseL (Lib.Resolvent.pp D n) := hD.pp hn
  have l7 : Lo .coarseL .coarseL (Lib.Resolvent.pp G K) := hG.pp hK
  have l8 : Lo .coarseP .coarseP (Lib.Resolvent.pp h D) := hh.pp hD
  have r1 : Lo .coarseP .coarseL (Lib.Resolvent.pp (Lib.Resolvent.pp n D - id0 N (Pt ℤ)) h) := (l3.sub i1).pp hh
  have r2 : Lo .coarseP .coarseL (Lib.Resolvent.pp n (Lib.Resolvent.pp c K - Lib.Resolvent.pp D h)) := hn.pp (l4.sub l5)
  have r3 : Lo .coarseP .coarseL (Lib.Resolvent.pp h (Lib.Resolvent.pp D n + Lib.Resolvent.pp G K - id0 N (Link ℤ))) := hh.pp ((l6.add l7).sub i2)
  have r4 : Lo .coarseP .coarseL (Lib.Resolvent.pp (Lib.Resolvent.pp h D) n) := l8.pp hn
  refine oo_inj (κ := .coarseP) (κ' := .coarseL) ((l1.add l2).pp hK) ((hh.add hh).add ((r1.add r2).add (r3.sub r4))) ?_
  rw [oo_mul (l1.add l2) hK, oo_add l1 l2, oo_mul hn hc, oo_mul hh hG, oo_add (hh.add hh) ((r1.add r2).add (r3.sub r4)),
    oo_add hh hh, oo_add (r1.add r2) (r3.sub r4), oo_add r1 r2, oo_sub r3 r4, oo_mul (l3.sub i1) hh, oo_sub l3 i1,
    oo_mul hn (l4.sub l5), oo_sub l4 l5, oo_mul hh ((l6.add l7).sub i2), oo_sub (l6.add l7) i2, oo_add l6 l7,
    oo_mul l8 hn, oo_mul hn hD, oo_mul hc hK, oo_mul hD hh, oo_mul hD hn, oo_mul hG hK, oo_mul hh hD]
  have u1 := oo_one_l (κ := .coarseP) hh
  have u2 := oo_one_r (κ' := .coarseL) hh
  simp only [sub_mul, mul_sub, add_mul, mul_add]
  erw [u1, u2]
  noncomm_ring

/-- The equation `𝒟m + m*𝒟* = c` for the truncated kernels. -/
theorem ident2 (sK : aj K = K) (sG : aj G = G) (sc : aj c = c) :
    Lib.Resolvent.pp D (Lib.Resolvent.pp n c + Lib.Resolvent.pp h G) + aj (Lib.Resolvent.pp D (Lib.Resolvent.pp n c + Lib.Resolvent.pp h G)) = c + c +
      ((Lib.Resolvent.pp (Lib.Resolvent.pp D n + Lib.Resolvent.pp G K - id0 N (Link ℤ)) c - Lib.Resolvent.pp (Lib.Resolvent.pp c K - Lib.Resolvent.pp D h) G) +
        aj (Lib.Resolvent.pp (Lib.Resolvent.pp D n + Lib.Resolvent.pp G K - id0 N (Link ℤ)) c - Lib.Resolvent.pp (Lib.Resolvent.pp c K - Lib.Resolvent.pp D h) G)) := by
  have l1 : Lo .coarseP .coarseL (Lib.Resolvent.pp n c) := hn.pp hc
  have l2 : Lo .coarseP .coarseL (Lib.Resolvent.pp h G) := hh.pp hG
  have i2 : Lo .coarseL .coarseL (id0 N (Link ℤ)) := lo_id (κ := .coarseL)
  have l4 : Lo .coarseL .coarseL (Lib.Resolvent.pp c K) := hc.pp hK
  have l5 : Lo .coarseL .coarseL (Lib.Resolvent.pp D h) := hD.pp hh
  have l6 : Lo .coarseL .coarseL (Lib.Resolvent.pp D n) := hD.pp hn
  have l7 : Lo .coarseL .coarseL (Lib.Resolvent.pp G K) := hG.pp hK
  have p1 : Lo .coarseL .coarseL (Lib.Resolvent.pp D (Lib.Resolvent.pp n c + Lib.Resolvent.pp h G)) := hD.pp (l1.add l2)
  have q1 : Lo .coarseL .coarseL (Lib.Resolvent.pp (Lib.Resolvent.pp D n + Lib.Resolvent.pp G K - id0 N (Link ℤ)) c) := ((l6.add l7).sub i2).pp hc
  have q2 : Lo .coarseL .coarseL (Lib.Resolvent.pp (Lib.Resolvent.pp c K - Lib.Resolvent.pp D h) G) := (l4.sub l5).pp hG
  have q := q1.sub q2
  have u1 := oo_one_l (κ := .coarseL) hc
  have u2 := oo_one_r (κ' := .coarseL) hc
  have a1 : (oo .coarseL .coarseL K).st = oo .coarseL .coarseL K := by rw [← oo_aj hK, sK]
  have a2 : (oo .coarseL .coarseL G).st = oo .coarseL .coarseL G := by rw [← oo_aj hG, sG]
  have a3 : (oo .coarseL .coarseL c).st = oo .coarseL .coarseL c := by rw [← oo_aj hc, sc]
  have e1 : oo .coarseL .coarseL (Lib.Resolvent.pp (Lib.Resolvent.pp D n + Lib.Resolvent.pp G K - id0 N (Link ℤ)) c - Lib.Resolvent.pp (Lib.Resolvent.pp c K - Lib.Resolvent.pp D h) G) =
      oo .coarseL .coarseP D * oo .coarseP .coarseL n * oo .coarseL .coarseL c +
        oo .coarseL .coarseL G * oo .coarseL .coarseL K * oo .coarseL .coarseL c - oo .coarseL .coarseL c -
      oo .coarseL .coarseL c * oo .coarseL .coarseL K * oo .coarseL .coarseL G +
        oo .coarseL .coarseP D * oo .coarseP .coarseL h * oo .coarseL .coarseL G := by
    rw [oo_sub q1 q2, oo_mul ((l6.add l7).sub i2) hc, oo_sub (l6.add l7) i2, oo_add l6 l7, oo_mul (l4.sub l5) hG,
      oo_sub l4 l5, oo_mul hD hn, oo_mul hc hK, oo_mul hD hh, oo_mul hG hK, sub_mul]
    erw [u1]
    noncomm_ring
  refine oo_inj (κ := .coarseL) (κ' := .coarseL) (p1.add p1.aj) ((hc.add hc).add (q.add q.aj)) ?_
  rw [oo_add p1 p1.aj, oo_aj p1, oo_add (hc.add hc) (q.add q.aj), oo_add hc hc, oo_add q q.aj, oo_aj q, e1,
    oo_mul hD (l1.add l2), oo_add l1 l2, oo_mul hn hc, oo_mul hh hG]
  simp only [Om.st_sub, Om.st_add, Om.st_mul, a1, a2, a3]
  noncomm_ring

end Ident

end YMFlow.M3.Proofs.Generator
