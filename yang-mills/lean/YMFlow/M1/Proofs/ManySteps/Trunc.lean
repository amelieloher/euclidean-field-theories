module

public import YMFlow.M1.Proofs.ManySteps.KernGrad
public import YMFlow.M1.Proofs.ManySteps.Growth
public import YMFlow.M1.Proofs.ManySteps.Expect
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Torus.Torus01

/-!
# Truncations of fields and the evaluation of forms on them
-/

@[expose] public section

noncomputable section

open YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

theorem mem_ballPts_of_pdist_le {x : Pt ℤ} {n : ℕ} (h : pdist x 0 ≤ n) : x ∈ Lib.Torus.cubeN n := by
  unfold Lib.Torus.cubeN
  rw [Fintype.mem_piFinset]
  intro j
  have h1 := Lib.LatticeSym.natAbs_le_pdist x (0 : Pt ℤ) j
  simp only [Pi.zero_apply, sub_zero] at h1
  rw [Finset.mem_Icc]
  omega

theorem mem_ballLinks_of_pdist_le {e : Link ℤ} {n : ℕ} (h : pdist e.1 0 ≤ n) : e ∈ ballLinks n := by
  unfold ballLinks
  exact Finset.mem_product.2 ⟨mem_ballPts_of_pdist_le h, Finset.mem_univ _⟩

/-- The restriction of a function on the points to the ball of radius `n`, as a finitely supported
function. -/
def truncPt (n : ℕ) (ψ : Pt ℤ → Lie N) : Pt ℤ →₀ Lie N :=
  Finsupp.onFinset (Lib.Torus.cubeN n) (fun x => if pdist x 0 ≤ n then ψ x else 0) (by
    intro x hx
    by_cases hp : pdist x 0 ≤ n
    · exact mem_ballPts_of_pdist_le hp
    · simp [hp] at hx)

theorem truncPt_apply (n : ℕ) (ψ : Pt ℤ → Lie N) (x : Pt ℤ) :
    truncPt n ψ x = if pdist x 0 ≤ n then ψ x else 0 := rfl

/-- The restriction of a field to the links in the ball of radius `n`. -/
def truncField (n : ℕ) (W : Field ℤ (Lie N)) : Link ℤ →₀ Lie N :=
  Finsupp.onFinset (ballLinks n) (fun e => if pdist e.1 0 ≤ n then W e else 0) (by
    intro e he
    by_cases hp : pdist e.1 0 ≤ n
    · exact mem_ballLinks_of_pdist_le hp
    · simp [hp] at he)

theorem truncField_apply (n : ℕ) (W : Field ℤ (Lie N)) (e : Link ℤ) :
    truncField n W e = if pdist e.1 0 ≤ n then W e else 0 := rfl

/-- The gradient of the truncation is the gradient away from the boundary. -/
theorem grad_truncPt (n : ℕ) (ψ : Pt ℤ → Lie N) (e : Link ℤ) (he : pdist e.1 0 + 1 ≤ n) :
    grad (⇑(truncPt n ψ)) e = grad ψ e := by
  unfold grad
  rw [truncPt_apply, truncPt_apply, if_pos (le_trans (Lib.LatticeSym.pdist_tgt e) he),
    if_pos (le_trans (Nat.le_succ _) he)]

theorem norm_truncPt_le {ψ : Pt ℤ → Lie N} {C : ℝ} {q : ℕ}
    (h : ∀ x, ‖ψ x‖ ≤ C * (1 + (pdist x 0 : ℝ)) ^ q) (hC : 0 ≤ C) (n : ℕ) (x : Pt ℤ) :
    ‖truncPt n ψ x‖ ≤ C * (1 + (pdist x 0 : ℝ)) ^ q := by
  rw [truncPt_apply]
  split_ifs
  · exact h x
  · rw [norm_zero]; positivity

theorem norm_truncField_le {W : Field ℤ (Lie N)} {C : ℝ} {q : ℕ}
    (h : ∀ e, ‖W e‖ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q) (hC : 0 ≤ C) (n : ℕ) (e : Link ℤ) :
    ‖truncField n W e‖ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  rw [truncField_apply]
  split_ifs
  · exact h e
  · rw [norm_zero]; positivity

end YMFlow.M1.ManySteps
