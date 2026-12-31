module

public import YMFlow.M1.Defs.GaussStep
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# x.covops, helper: `T̄` on real fields as a kernel

Copied from M1 `Proofs/Fluctuation/Tb.lean` and `TbRows.lean`: the finite set of fine links read by `T̄` at a
coarse link, the kernel representation, the covariance under the translations, the range and the bounds.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.CovOps

open YMFlow

/-! ## Covariance under translations -/

/-! ## Range and bounds -/

/-- The coarse links `f` with `T̄(f,e)` possibly nonzero. -/
def colSet (p : BlockParams) (e : Link ℤ) : Finset (Link ℤ) :=
  (Fintype.piFinset fun l : Dir =>
    Finset.Icc ((e.1 l / (p.b : ℤ)) - (Lib.Resolvent.RT p + p.b : ℕ)) ((e.1 l / (p.b : ℤ)) + (Lib.Resolvent.RT p + p.b : ℕ))) ×ˢ
    Finset.univ

theorem mem_colSet (p : BlockParams) (hb : 1 ≤ p.b) {f e : Link ℤ} (h : p.TbKern f e ≠ 0) :
    f ∈ colSet p e := by
  have hd := Lib.Resolvent.TbKern_ne_zero_dist p h
  refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun l => ?_, Finset.mem_univ _⟩
  have h1 := Lib.LatticeSym.abs_le_of_pdist_le hd l
  have hb' : (0 : ℤ) < p.b := by exact_mod_cast hb
  have h3 := Int.emod_def (e.1 l) (p.b : ℤ)
  have h4 := Int.emod_nonneg (e.1 l) hb'.ne'
  have h5 := Int.emod_lt_of_pos (e.1 l) hb'
  simp only [coarseZ] at h1
  rw [abs_le] at h1
  set q := e.1 l / (p.b : ℤ)
  set y := f.1 l
  have key : |q - y| ≤ |(p.b : ℤ) * (q - y)| := by
    rw [abs_mul, abs_of_pos hb']
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hb)
  have key2 : |(p.b : ℤ) * (q - y)| ≤ (Lib.Resolvent.RT p + p.b : ℕ) := by
    rw [abs_le]; push_cast; constructor <;> nlinarith
  rw [Finset.mem_Icc]
  have := key.trans key2
  rw [abs_le] at this
  constructor <;> linarith

theorem TbKern_col_zero (p : BlockParams) (hb : 1 ≤ p.b) (e : Link ℤ) :
    ∀ f ∉ colSet p e, p.TbKern f e = 0 := fun f hf => by
  by_contra h
  exact hf (mem_colSet p hb h)

end YMFlow.M2.Proofs.CovOps
