module

public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Aliases
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Uniform: `J*` preserves orthogonality to gradients

`⟨J* g, ∇φ⟩ = ⟨g, J ∇φ⟩ = ⟨g, ∇φ̄⟩` for finitely supported `φ`, where `φ̄(x) = φ(x / b)` is again
finitely supported.
-/

public section

namespace YMFlow.M1.Uniform

open YMFlow

/-- The cell-constant function `φ̄(x) = φ(⌊x/b⌋)` of a finitely supported `φ` is finitely supported. -/
theorem exists_cellConst (b : ℕ) (hb : 1 ≤ b) (φ : Pt ℤ →₀ ℝ) :
    ∃ φb : Pt ℤ →₀ ℝ, ∀ x, φb x = φ (fun α => x α / (b : ℤ)) := by
  classical
  set q : Pt ℤ → Pt ℤ := fun x α => x α / (b : ℤ) with hq
  have hfib : ∀ y : Pt ℤ, (q ⁻¹' {y}).Finite := by
    intro y
    refine (Set.Finite.pi (t := fun α : Dir => Set.Icc ((b : ℤ) * y α) ((b : ℤ) * y α + b - 1))
      (fun α => Set.finite_Icc _ _)).subset ?_
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro α
    have hbpos : (0 : ℤ) < b := by exact_mod_cast hb
    have h1 := congrFun hx α
    simp only [hq] at h1
    have h2 := Int.mul_ediv_self_le (x := x α) hbpos.ne'
    have h3 := Int.lt_mul_ediv_self_add (x := x α) hbpos
    rw [h1] at h2 h3
    constructor <;> linarith
  have hfin : (q ⁻¹' (φ.support : Set (Pt ℤ))).Finite :=
    Set.Finite.preimage' φ.support.finite_toSet (fun y _ => hfib y)
  refine ⟨Finsupp.onFinset hfin.toFinset (fun x => φ (q x)) ?_, fun x => rfl⟩
  intro x hx
  simpa using hx

/-- Pairing `⟨J* g, A⟩` for a finitely supported `A`, as `⟨g, J A⟩`. -/
theorem l2inner_transpose_act (J : Kern) (g : Field ℤ ℝ) (A : Link ℤ →₀ ℝ)
    (hsum : ∀ f, Summable fun e => J e f * g e) :
    l2inner (J.transpose.act g) ⇑A = l2inner g (J.act ⇑A) := by
  classical
  have hT : ∀ f, J.transpose.act g f = ∑' e, J e f * g e := fun f => by
    simp [Kern.act, Kern.transpose, smul_eq_mul]
  have hA : ∀ e, J.act (⇑A) e = ∑ f ∈ A.support, J e f * A f := fun e => by
    unfold Kern.act
    rw [tsum_eq_sum (s := A.support)]
    · simp [smul_eq_mul]
    · intro f hf
      simp [Finsupp.notMem_support_iff.1 hf]
  unfold l2inner
  rw [tsum_eq_sum (s := A.support)]
  · calc ∑ f ∈ A.support, J.transpose.act g f * A f
        = ∑ f ∈ A.support, ∑' e, J e f * g e * A f := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hT, tsum_mul_right]
      _ = ∑' e, ∑ f ∈ A.support, J e f * g e * A f :=
          (Summable.tsum_finsetSum fun f _ => (hsum f).mul_right _).symm
      _ = ∑' e, g e * J.act (⇑A) e := by
          refine tsum_congr fun e => ?_
          rw [hA, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
  · intro f hf
    simp [Finsupp.notMem_support_iff.1 hf]

end YMFlow.M1.Uniform
