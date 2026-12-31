module

public import YMFlow.M1.Proofs.Symbols.Wave
public import YMFlow.M1.Proofs.Symbols.Alias
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus01

/-!
# The rows of `T^j`: finite, non-negative, of sum `ℓ_j`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

theorem ewave_zero_mom (x : Pt ℤ) : ewave 0 x = 1 := by
  simp [ewave, kdot]

theorem Tpow_nonneg (b r : ℕ) : ∀ (j : ℕ) (f e : Link ℤ), 0 ≤ Tpow b r j f e := by
  intro j
  induction j with
  | zero =>
    intro f e
    simp only [Tpow, Kern.idK]
    split_ifs <;> norm_num
  | succ j ih =>
    intro f e
    show 0 ≤ ∑' g, Tker b r f g * Tpow b r j g e
    exact tsum_nonneg fun g => mul_nonneg (Lib.Misc.Tker_nonneg b r f g) (ih g e)

theorem Tpow_succ_apply (b r j : ℕ) (f e : Link ℤ) :
    Tpow b r (j + 1) f e = ∑ g ∈ tsupp b r f, Tker b r f g * Tpow b r j g e := by
  show ∑' g, Tker b r f g * Tpow b r j g e = _
  exact tsum_eq_sum fun g hg => by rw [Tker_eq_zero b r f g hg, zero_mul]

theorem Tpow_support_finite (b r : ℕ) :
    ∀ (j : ℕ) (f : Link ℤ), (Function.support (Tpow b r j f)).Finite := by
  intro j
  induction j with
  | zero =>
    intro f
    refine (Set.finite_singleton f).subset fun e he => ?_
    simp only [Function.mem_support, Tpow, Kern.idK] at he
    by_contra hne
    exact he (if_neg (Ne.symm hne))
  | succ j ih =>
    intro f
    refine (Set.Finite.biUnion (tsupp b r f).finite_toSet fun g _ => ih g).subset fun e he => ?_
    simp only [Function.mem_support, Tpow_succ_apply] at he
    obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    simp only [Set.mem_iUnion]
    exact ⟨g, hg, fun h0 => hne (by rw [h0, mul_zero])⟩

theorem Tpow_row_hasSum {b : ℕ} (hb : Odd b) (r j : ℕ) (f : Link ℤ) :
    HasSum (fun e => Tpow b r j f e) ((b : ℝ) ^ j) := by
  have h := planeWave_aux hb r j 0 (fun _ => 1) f
  have hbj : Odd (b ^ j) := hb.pow
  simp only [smul_zero, ewave_zero_mom, mul_one, one_mul] at h
  rw [That_mulVec, mul_one] at h
  have h1 : whatJ b r j (realK 0) = 1 := by
    simp [whatJ, realK, dirichletAvg_zero hbj]
  have h2 : Lib.Torus.pathSum (b ^ j) (realK 0 f.2) = ((b : ℝ) ^ j : ℝ) := by
    simp [realK, pathSum_zero]
  rw [h1, h2, one_mul] at h
  exact Complex.hasSum_ofReal.1 h

end YMFlow.M1.Symbols
