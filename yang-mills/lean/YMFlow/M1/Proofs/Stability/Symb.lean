module

public import YMFlow.M1.Proofs.Stability.ClassBasic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import YMFlow.Lib.Torus.Torus01

/-!
# Stability: the symbol of a kernel of the class: summability, continuity, hermiticity
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open scoped ComplexConjugate

/-- The largest coordinate `|z|_∞` of a point of `ℤ⁴`. -/
def zn (z : Pt ℤ) : ℕ := Finset.univ.sup fun a => (z a).natAbs

theorem ldist_zero_left (i i' : Dir) (z : Pt ℤ) : ldist ((0 : Pt ℤ), i) (z, i') = zn z := by
  unfold ldist pdist zn
  simp [CoordAbs.cabs]

theorem abs_le_zn (z : Pt ℤ) (a : Dir) : |(z a : ℝ)| ≤ (zn z : ℝ) := by
  have : (z a).natAbs ≤ zn z := Finset.le_sup (f := fun a => (z a).natAbs) (Finset.mem_univ a)
  have h2 : ((z a).natAbs : ℝ) ≤ (zn z : ℝ) := by exact_mod_cast this
  rwa [Nat.cast_natAbs, Int.cast_abs] at h2

theorem summable_row_z {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η)
    (i i' : Dir) :
    Summable (fun z : Pt ℤ => |K (0, i) (z, i')| * Real.exp (ν * (zn z : ℝ))) ∧
      ∑' z : Pt ℤ, |K (0, i) (z, i')| * Real.exp (ν * (zn z : ℝ)) ≤ η⁻¹ := by
  obtain ⟨hs, hb⟩ := cls_row_summable h hη ((0 : Pt ℤ), i)
  have hinj : Function.Injective (fun z : Pt ℤ => ((z, i') : Link ℤ)) :=
    fun a b hab => (Prod.mk.inj hab).1
  have e : ∀ z : Pt ℤ, |K (0, i) (z, i')| * Real.exp (ν * (zn z : ℝ)) =
      (fun e' => |K ((0 : Pt ℤ), i) e'| * Real.exp (ν * (ldist ((0 : Pt ℤ), i) e' : ℝ))) (z, i') := by
    intro z
    simp only [ldist_zero_left]
  have hs' : Summable (fun z : Pt ℤ => |K (0, i) (z, i')| * Real.exp (ν * (zn z : ℝ))) := by
    simp only [e]
    exact hs.comp_injective hinj
  refine ⟨hs', ?_⟩
  refine le_trans ?_ hb
  simp only [e]
  exact tsum_comp_le_tsum_of_inj hs (fun e' => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hinj

theorem summable_row_abs {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η) (hν : 0 ≤ ν)
    (i i' : Dir) : Summable (fun z : Pt ℤ => |K (0, i) (z, i')|) ∧
      ∑' z : Pt ℤ, |K (0, i) (z, i')| ≤ η⁻¹ := by
  obtain ⟨hs, hb⟩ := summable_row_z h hη i i'
  have hle : ∀ z : Pt ℤ, |K (0, i) (z, i')| ≤ |K (0, i) (z, i')| * Real.exp (ν * (zn z : ℝ)) := by
    intro z
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    exact Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _))
  have hs2 : Summable (fun z : Pt ℤ => |K (0, i) (z, i')|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hs
  exact ⟨hs2, le_trans (hs2.tsum_le_tsum hle hs) hb⟩

theorem symbolK_hermitian {K : Kern} (hs : K.IsSymm) (ht : K.TransInv) (k : Dir → ℝ) :
    (K.symbolK k)ᴴ = K.symbolK k := by
  ext i i'
  rw [Matrix.conjTranspose_apply, Lib.Torus.symbolK_apply, Lib.Torus.symbolK_apply, Complex.star_def, Complex.conj_tsum]
  rw [← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal]
  have h1 : K (0, i') (-z, i) = K (0, i) (z, i') := by
    rw [hs (0, i') (-z, i)]
    have := ht z (-z, i) (0, i')
    simp only [neg_add_cancel, zero_add] at this
    exact this.symm
  rw [h1]
  congr 1
  have : (starRingEnd ℂ) (ewave k (-z)) = ewave k z := by
    unfold ewave kdot
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_sum]
  rw [this]

theorem symbolK_continuous {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η) (hν : 0 ≤ ν)
    (i i' : Dir) : Continuous fun k : Dir → ℝ => K.symbolK k i i' := by
  simp only [Lib.Torus.symbolK_apply]
  refine continuous_tsum (u := fun z => |K (0, i) (z, i')|) (fun z => ?_)
    (summable_row_abs h hη hν i i').1 (fun z k => ?_)
  · exact continuous_const.mul (continuous_ewave z)
  · rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]

end YMFlow.M1.Stability
