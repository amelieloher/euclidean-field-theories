module

public import SigmaModel.Proofs.Tilt.Intermediate.Gains
public import SigmaModel.Proofs.Tilt.Intermediate.Scales

/-!
# Numerical budgets for the coupled descent (P2:L5663–5666)
The initial gain is bounded by the growth power at depth k. Each failure
contribution is bounded by a polynomial times a linear exponential.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

@[expose] noncomputable def failureScale (D : Chain s hs) (c : ℝ) (l : Fin s.J) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.exp (-(c/2)*D.b l.val))

/-- The uniform tail budget for the linear chord recurrence. -/
theorem tail_budget {c : ℝ} (hCI : r.ChainInput D) (hc : 0 < c) (hCL : 0 < r.CL)
    {H M C c₀ : ℝ} (hsH : s.H = H) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ (i : ℕ) (S : Finset ℕ), (∀ d ∈ S, i ≤ d) →
      ∑ d ∈ S, 4*M*(H+d)^(5/4 : ℝ)*Real.exp (-(c/(4*r.CL))*(H+d)) ≤
        C*Real.exp (-c₀*(H+i))) (lo hi : Fin (s.J+1)) :
    (∑ l ∈ stepsIn s lo hi, gainScale H M l.succ * (2*(failureScale D c l)^(1/2 : ℝ))) ≤
      ENNReal.ofReal (C*Real.exp (-c₀*(H+Cal.depth hi))) := by
  classical
  let f := fun d : ℕ => 4*M*(H+d)^(5/4 : ℝ)*Real.exp (-(c/(4*r.CL))*(H+d))
  let j := fun l : Fin s.J => Cal.depth l.succ
  let I := stepsIn s lo hi
  have hinj : Function.Injective j := by
    intro a b hab
    apply Fin.ext
    change s.J-(a.val+1) = s.J-(b.val+1) at hab
    have := a.isLt
    have := b.isLt
    omega
  have hterm (l : Fin s.J) :
      gainScale H M l.succ * (2*(failureScale D c l)^(1/2 : ℝ)) ≤
        ENNReal.ofReal (f (j l)) := by
    have hlow : (H + Cal.depth l.succ)/r.CL ≤ D.b l.val := by
      have h := (level_scale hCI l.castSucc).2.1
      rw [hsH] at h
      refine le_trans ?_ h
      gcongr
      exact Nat.sub_le_sub_left l.castSucc_lt_succ.le _
    have hE := failure_root_le hc hlow
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hE)).trans_eq ?_
    have h₀ : 0 ≤ H + (Cal.depth l.succ : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Cal.depth l.succ)]
    unfold gainScale
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg hM (Real.rpow_nonneg h₀ _))]
    congr 1
    dsimp [f, j]
    ring
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => by
    have hh : 0 ≤ H + (j d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j d)]
    dsimp only [f]
    positivity)]
  change ENNReal.ofReal (∑ l ∈ I, f (j l)) ≤ _
  rw [← Finset.sum_image hinj.injOn]
  refine ENNReal.ofReal_le_ofReal (hbound _ _ fun n hn => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hn
  exact Nat.sub_le_sub_left (TiltPathExpand.mem_steps.mp hl).2 _

/-- The initial error plus the chosen inner tolerance uses up at most the allotted error. -/
theorem initial_budget {M H δ P : ℝ} {k : ℕ} {lo : Fin (s.J+1)} (hM : 0 < M)
    (hH : 1 ≤ H) (hδ : 0 < δ) (hlok : Cal.depth lo ≤ k)
    (hinit : M*(H+k)^(5/4 : ℝ)*P ≤ δ/2) :
    let α := δ/(2 * (M*(H+k)^(5/4 : ℝ)))
    gainScale H M lo * ENNReal.ofReal (P+α) ≤ ENNReal.ofReal δ := by
  let U := M*(H+k)^(5/4 : ℝ)
  have hHk : 0 < H + (k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hU : 0 < U := mul_pos hM (Real.rpow_pos_of_pos hHk _)
  let α := δ/(2*U)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  change gainScale H M lo * ENNReal.ofReal (P+α) ≤ _
  have hscale : M*(H+Cal.depth lo)^(5/4 : ℝ) ≤ U := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by norm_num)) hM.le
    · linarith [Nat.cast_nonneg (α := ℝ) (Cal.depth lo)]
    · exact add_le_add_right (Nat.cast_le.mpr hlok) H
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hscale) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul hU.le]
  apply ENNReal.ofReal_le_ofReal
  have he : U*α = δ/2 := by dsimp [α]; field_simp
  rw [mul_add, he]
  linarith

end SigmaModel.TiltIntermediate
