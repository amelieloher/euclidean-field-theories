module

public import YMFlow.M2.Proofs.Halving.Lattice
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.XU1

/-!
# x.halving: the scalar lift of a column of `J_{m',j}` (10:312-314, l.lift)

For a coarse link `e`, the column `a(f) = J_{m',j}(f, e)` is `J_{m',j}` applied to the unit scalar field
at `e`; l.lift (ii) splits it as `a = ∇ψ + t` with `|t| ≤ Cℓ^{-1}` and neighbour differences
`≤ Cℓ^{-2}`, so `|t(y,i) - t(x,i)| ≤ 4Cℓ^{-2}|x - y|` (path bound). (iii) gives the decay of `a`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

/-- `|φ(y) - φ(x)| ≤ 4G|x - y|` if `|∇φ| ≤ G`. -/
theorem lip_of_grad {M : Type} [SeminormedAddCommGroup M] (φ : Pt ℤ → M) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ e : Link ℤ, ‖grad φ e‖ ≤ G) (x y : Pt ℤ) :
    ‖φ y - φ x‖ ≤ 4 * G * (pdist x y : ℝ) := by
  have hb := Lib.LatticeSym.path_bound φ x hG0 (∑ k, (x k - y k).natAbs) y rfl fun z i _ => hG (z, i)
  have hn : ((∑ k, (x k - y k).natAbs : ℕ) : ℝ) ≤ 4 * (pdist x y : ℝ) := by
    have : ∑ k, (x k - y k).natAbs ≤ 4 * pdist x y := by
      rw [Fin.sum_univ_four]
      have := Lib.LatticeSym.natAbs_le_pdist x y 0; have := Lib.LatticeSym.natAbs_le_pdist x y 1
      have := Lib.LatticeSym.natAbs_le_pdist x y 2; have := Lib.LatticeSym.natAbs_le_pdist x y 3
      omega
    exact_mod_cast this
  refine hb.trans ?_
  calc ((∑ k, (x k - y k).natAbs : ℕ) : ℝ) * G ≤ 4 * (pdist x y : ℝ) * G :=
        mul_le_mul_of_nonneg_right hn hG0
    _ = _ := by ring

/-- `J` applied to the unit scalar field at `e` is the column `J(·, e)`. -/
theorem act_single (J : Kern) (e f : Link ℤ) :
    J.act (⇑(Finsupp.single e (1 : ℝ))) f = J f e := by
  unfold Kern.act
  rw [tsum_eq_single e fun g hg => by simp [Ne.symm hg]]
  simp

/-- **The scalar lift of a column** (l.lift (ii) for `B = δ_e`). -/
theorem slot_lift {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ}
    (hB : LiftAll.BodyOf p c C Km Kmj J j) (e : Link ℤ) :
    ∃ (t : Link ℤ → ℝ) (ψ : Pt ℤ → ℝ), (∀ f, J f e = grad ψ f + t f) ∧
      (∀ f, |t f| ≤ C * ((p.b : ℝ)⁻¹) ^ j) ∧
      ∀ (x y : Pt ℤ) (i : Dir), |t (y, i) - t (x, i)| ≤
        4 * (C * ((p.b : ℝ)⁻¹) ^ (2 * j)) * (pdist x y : ℝ) := by
  obtain ⟨A, ψ, -, -, hact, -, -, hA, hA'⟩ := hB.1 (Finsupp.single e 1)
  have hs : ∑ f ∈ (Finsupp.single e (1 : ℝ)).support, |(Finsupp.single e (1 : ℝ)) f| = 1 := by
    rw [Finsupp.support_single _ one_ne_zero]; simp
  rw [hs, mul_one] at hA hA'
  refine ⟨A, ψ, fun f => ?_, hA, fun x y i => ?_⟩
  · rw [← act_single J e f, hact, Pi.add_apply, add_comm]
  · have hG0 : 0 ≤ C * ((p.b : ℝ)⁻¹) ^ (2 * j) := (abs_nonneg _).trans (hA' 0 0 0)
    have := lip_of_grad (fun z : Pt ℤ => A (z, i)) hG0 (fun e' => by
      simp only [grad, Link.tgt, Real.norm_eq_abs]; exact hA' e'.1 i e'.2) x y
    simpa [Real.norm_eq_abs] using this

/-- The decay of a column of `J_{m',j}`, with the rate `c/ℓ`. -/
theorem col_decay {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ}
    (hB : LiftAll.BodyOf p c C Km Kmj J j) (e f : Link ℤ) :
    |J f e| ≤ C ^ j * Real.exp (-((c / (p.b : ℝ) ^ j) * (pdist f.1 (coarseZ (p.b ^ j) e.1) : ℝ))) := by
  refine (hB.2 f e).trans (le_of_eq ?_)
  congr 2
  ring

/-- `|J(f, e)| ≤ C^j`. -/
theorem col_le_pow {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ}
    (hB : LiftAll.BodyOf p c C Km Kmj J j) (hc : 0 < c) (e f : Link ℤ) : |J f e| ≤ C ^ j := by
  have hpos : (0 : ℝ) ≤ c / (p.b : ℝ) ^ j := div_nonneg hc.le (by positivity)
  have h1 := col_decay hB e f
  have h2 : Real.exp (-((c / (p.b : ℝ) ^ j) * (pdist f.1 (coarseZ (p.b ^ j) e.1) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ pdist f.1 (coarseZ (p.b ^ j) e.1) := Nat.cast_nonneg _
                              nlinarith)
  have h3 : 0 ≤ C ^ j := by
    rcases j.eq_zero_or_pos with h | h
    · subst h; simp
    · have := (abs_nonneg _).trans h1
      have h4 : 0 < Real.exp (-((c / (p.b : ℝ) ^ j) * (pdist f.1 (coarseZ (p.b ^ j) e.1) : ℝ))) :=
        Real.exp_pos _
      exact nonneg_of_mul_nonneg_left this h4
  exact h1.trans (by nlinarith)

end YMFlow.M2.Proofs.Halving
