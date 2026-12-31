module

public import YMFlow.M2.Proofs.FixedField.S1.Setting
public import YMFlow.M2.Statements.OneLoop

/-!
# l.fixedfield, Step 1: `σ ↦ log U_*(exp(σB))` is smooth at `0`

From the smoothness clause of x.critfield on the torus (slices through `V₀ = 1` over all coarse links,
`t_i = σ`, directions `B_{e_i}`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε : ℝ}

theorem sum_atLink_eq {L : ℕ+} (B : Field (Torus L) (Lie N)) (σ : ℝ) :
    ∑ i : Fin (Fintype.card (Link (Torus L))),
        σ • atLink ((Fintype.equivFin (Link (Torus L))).symm i) (B ((Fintype.equivFin _).symm i)) =
      σ • B := by
  rw [← Finset.smul_sum]
  congr 1
  rw [Equiv.sum_comp (Fintype.equivFin (Link (Torus L))).symm
    (fun e => atLink e (B e))]
  funext e
  simp [atLink, Finset.sum_apply, Pi.single_apply]

theorem contDiffAt_inner_log (K : Construction N ε) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (B : Field (Torus Lc) (Lie N)) (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (j : ℕ)
    (hS : SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1) 0) :
    ContDiffAt ℝ j (fun σ => inner ℝ (lieBasis N α) (logSU (U0 K Ustar B σ e))) 0 := by
  set es := (Fintype.equivFin (Link (Torus Lc))).symm
  have h := hS _ es (fun i => B (es i))
  have hc : ContDiffAt ℝ j (fun σ : ℝ => fun _ : Fin (Fintype.card (Link (Torus Lc))) => σ) 0 :=
    contDiffAt_pi.2 fun _ => contDiffAt_id
  have h2 := h.comp (0 : ℝ) (by simpa using hc)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
  simp only [Function.comp_apply, coarseChart, zero_add, U0]
  rw [sum_atLink_eq B σ]
  congr 4
  funext f
  simp [expMul, Vs, expField]

theorem contDiffAt_Lfull (K : Construction N ε) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (B : Field (Torus Lc) (Lie N))
    (hS : ∀ (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (j : ℕ),
      SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1) 0)
    (j : ℕ) : ContDiffAt ℝ j (Lfull K Ustar B) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have h : (fun σ => Lfull K Ustar B σ e) =
      fun σ => ∑ α, inner ℝ (lieBasis N α) (logSU (U0 K Ustar B σ e)) • lieBasis N α := by
    funext σ
    rw [(lieBasis N).sum_repr']
    rfl
  rw [h]
  exact ContDiffAt.sum fun α _ =>
    (contDiffAt_inner_log K Ustar B e α j (hS e α j)).smul contDiffAt_const

end YMFlow.M2.Proofs.FixedField.S1
