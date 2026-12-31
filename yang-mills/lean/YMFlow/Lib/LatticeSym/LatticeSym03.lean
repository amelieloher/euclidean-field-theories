module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Taylor.Taylor03

/-!
# YMFlow.Lib.LatticeSym.LatticeSym03

Library subject `LatticeSym`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Fluctuation.TorB`
- `YMFlow.M1.Proofs.Byparts.Geom`
- `YMFlow.M1.Proofs.Realise.Local`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow

theorem pdist_proj_le (L : ℕ+) (x y : Pt ℤ) : pdist (proj L x) (proj L y) ≤ pdist x y := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  have : proj L x i - proj L y i = ((x i - y i : ℤ) : Torus L) := by simp [proj]
  rw [this]
  exact (YMFlow.Lib.Misc.cabs_torus_le L _).trans
    (Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) (Finset.mem_univ i))

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {b : ℕ} {Lc Lf : ℕ+}

/-- `b |a - a'| ≤ |ba - ba'|`. -/
theorem mul_cabs_le (h : (Lf : ℕ) = b * Lc) (a a' : Torus Lc) :
    b * CoordAbs.cabs (a - a') ≤
      CoordAbs.cabs (((b * a.val : ℕ) : Torus Lf) - ((b * a'.val : ℕ) : Torus Lf)) := by
  set D : Torus Lf := ((b * a.val : ℕ) : Torus Lf) - ((b * a'.val : ℕ) : Torus Lf) with hD
  set d : ℤ := ZMod.valMinAbs D with hd_def
  have hd : ((b * ((a.val : ℤ) - a'.val) : ℤ) : Torus Lf) = (d : Torus Lf) := by
    rw [hd_def, ZMod.coe_valMinAbs, hD]; push_cast; ring
  have hdvd : ((Lf : ℕ) : ℤ) ∣ d - b * ((a.val : ℤ) - a'.val) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hd
  obtain ⟨q, hq⟩ := hdvd
  set k : ℤ := ((a.val : ℤ) - a'.val) + (Lc : ℤ) * q with hk_def
  have hLf : ((Lf : ℕ) : ℤ) = (b : ℤ) * (Lc : ℤ) := by exact_mod_cast h
  have hdk : d = b * k := by
    rw [hk_def]; rw [hLf] at hq; linear_combination hq
  have hk : (k : Torus Lc) = a - a' := by
    rw [hk_def]; push_cast; simp
  have h1 : CoordAbs.cabs (a - a') ≤ k.natAbs := YMFlow.Lib.Misc.cabs_le_natAbs _ k hk
  have h2 : CoordAbs.cabs D = d.natAbs := rfl
  rw [h2, hdk, Int.natAbs_mul]
  simpa using Nat.mul_le_mul_left b h1

theorem mul_pdist_le (h : (Lf : ℕ) = b * Lc) (y y' : Pt (Torus Lc)) :
    b * pdist y y' ≤ pdist (coarsePt h y) (coarsePt h y') := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Dir) Finset.univ_nonempty
    (fun i => CoordAbs.cabs (y i - y' i))
  unfold pdist
  rw [hi]
  exact (mul_cabs_le h (y i) (y' i)).trans
    (Finset.le_sup (f := fun i => CoordAbs.cabs (coarsePt h y i - coarsePt h y' i)) (Finset.mem_univ i))

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {L : ℕ+}
variable {L0 : ℕ+}

theorem cabs_scl_sub {c : ℕ} (h : (L0 : ℕ) = c * L) (a a' : Torus L) :
    CoordAbs.cabs (scl c L0 L a - scl c L0 L a') ≤ c * CoordAbs.cabs (a - a') := by
  set t : ℤ := ZMod.valMinAbs (a - a') with ht
  have h1 : ((((a.val : ℤ) - a'.val : ℤ)) : Torus L) = (t : Torus L) := by
    rw [ht, ZMod.coe_valMinAbs]; simp
  have h2 : (L : ℤ) ∣ t - ((a.val : ℤ) - a'.val) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h3 : (L0 : ℤ) ∣ (c * t : ℤ) - c * ((a.val : ℤ) - a'.val) := by
    rw [← mul_sub]
    have : (L0 : ℤ) = c * L := by exact_mod_cast h
    rw [this]
    exact mul_dvd_mul_left _ h2
  have h4 : ((c * ((a.val : ℤ) - a'.val) : ℤ) : Torus L0) = ((c * t : ℤ) : Torus L0) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h3
  have h5 : scl c L0 L a - scl c L0 L a' = ((c * t : ℤ) : Torus L0) := by
    rw [← h4]; unfold scl; push_cast; ring
  rw [h5]
  have := YMFlow.Lib.Misc.cabs_le_natAbs (L := L0) (((c * t : ℤ) : Torus L0)) (c * t) rfl
  refine this.trans ?_
  rw [Int.natAbs_mul]
  simp [ht]
  rfl

theorem pdist_scl {c : ℕ} (h : (L0 : ℕ) = c * L) (y y' : Pt (Torus L)) :
    pdist (fun α => scl c L0 L (y α)) (fun α => scl c L0 L (y' α)) ≤ c * pdist y y' := by
  unfold pdist
  refine Finset.sup_le fun i _ => (cabs_scl_sub h _ _).trans ?_
  exact Nat.mul_le_mul_left c
    (Finset.le_sup (f := fun i => CoordAbs.cabs (y i - y' i)) (Finset.mem_univ i))

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem pdist_attachPt {j : ℕ} (hj : F.Def j) (y y' : Pt (Torus (F.side j))) :
    pdist (F.attachPt j y) (F.attachPt j y') ≤ K.b ^ j * pdist y y' :=
  pdist_scl (side_zero F hj) y y'

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {L : ℕ+}

theorem pdist_self (x : Pt (Torus L)) : pdist x x = 0 := by
  unfold pdist
  simp [YMFlow.Lib.Misc.cabs_zero]

theorem pdist_triangle_Realise (x y z : Pt (Torus L)) : pdist x z ≤ pdist x y + pdist y z := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  have : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [this]
  refine (YMFlow.Lib.Taylor.cabs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun i => CoordAbs.cabs (y i - z i)) (Finset.mem_univ i)

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {b : ℕ} {Lc Lf : ℕ+}

/-- A coarse link `f` whose fine position is within `R₀ b` of a fine link `e'` with
`|e' - b o| ≤ Rf` is a link of the cube `Y` if `R₀ + Rf + 1 ≤ R`. -/
theorem linkOfCube_of_near (h : (Lf : ℕ) = b * Lc) (hb : 0 < b) (o : Pt (Torus Lc)) {R R₀ Rf : ℕ}
    (e' : Link (Torus Lf)) (he' : pdist e'.1 (coarsePt h o) ≤ Rf) (f : Link (Torus Lc))
    (hf : ldist e' (coarsePos h f) ≤ R₀ * b) (hR : R₀ + Rf + 1 ≤ R) : LinkOfCubeT o R f := by
  refine linkOfCube_of_pdist ?_
  have h1 := mul_pdist_le h f.1 o
  have h2 : pdist (coarsePt h f.1) (coarsePt h o) ≤ R₀ * b + Rf := by
    have := YMFlow.Lib.LatticeSym.pdist_triangle_Realise (coarsePt h f.1) e'.1 (coarsePt h o)
    have h3 : pdist (coarsePt h f.1) e'.1 = ldist e' (coarsePos h f) := pdist_comm _ _
    omega
  have h4 : b * pdist f.1 o ≤ b * (R₀ + Rf) := by nlinarith
  have := Nat.le_of_mul_le_mul_left h4 hb
  omega

end YMFlow.Lib.LatticeSym
