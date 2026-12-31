module

public import YMFlow.M2.Proofs.FixedField.S1.Sigma
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.SUChart.SUChart06

/-!
# l.fixedfield (i), helper: `U_*(1) = 1` on a torus

`s ↦ Φ(exp(sY_e), 1)` is smooth (`torusPhi_eq_Fphi`, `Fphi_contDiffAt`); its `W₀`-part has derivative `0` at
`s = 0` (`psi_hasFDerivAt_zero`) and its `ρ`-part is `≥ 0` with the value `0` at `s = 0`, so it has derivative `0`
there. Hence `1` is critical at `V = 1` (`isCriticalT_one`) and `U_*(1) = 1` by uniqueness (`ustarT_one`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem expMul_one_torus {L : ℕ+} (A : Field (Torus L) (Lie N)) : expMul A 1 = expField A := by
  funext e; simp [expMul, expField]

/-- **The flat field is critical at `V = 1`** on a torus. -/
theorem isCriticalT_one (K : Construction N ε) (W0 : LocalAction N c Cj) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (Lc : ℕ+) : IsCriticalT K W0 r (1 : Field (Torus Lc) (SU N)) (1 : Field (Torus (K.fineSide Lc)) (SU N)) := by
  refine ⟨rfl, ⟨fun _ _ => rfl, fun _ _ => ?_⟩, fun e _ X => ?_⟩
  · show absSU (1 : SU N) ≤ r
    rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hr
  set a : Field (Torus (K.fineSide Lc)) (Lie N) := atLink e X
  have hφ : (fun s : ℝ => torusPhi K W0 (expMul (s • a) 1) (1 : Field (Torus Lc) (SU N))) =
      fun s => YMFlow.Lib.Taylor.Fphi K W0 Lc (s • a, 0) := by
    funext s
    rw [expMul_one_torus, ← Lib.Taylor.expField_zero (L := Lc), YMFlow.Lib.Taylor.torusPhi_eq_Fphi]
  have hlin : HasDerivAt (fun s : ℝ => ((s • a, 0) : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)))
      (a, 0) 0 := ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const _ _) |>.congr_deriv (by simp)
  have hF := ((YMFlow.Lib.Taylor.Fphi_contDiffAt K W0 Lc 1).differentiableAt (by norm_num)).hasFDerivAt
  have hdφ : HasDerivAt (fun s : ℝ => YMFlow.Lib.Taylor.Fphi K W0 Lc (s • a, 0))
      (fderiv ℝ (YMFlow.Lib.Taylor.Fphi K W0 Lc) 0 (a, 0)) 0 :=
    hF.comp_hasDerivAt_of_eq (0 : ℝ) hlin (by simp; rfl)
  have hW0 := YMFlow.Lib.OneStep.psi_hasFDerivAt_zero W0.toLocalTerms (K.fineSide Lc)
  have hdW : HasDerivAt (fun s : ℝ => W0.onTorus (expField (s • a))) 0 0 := by
    have h := hW0.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const a) (by simp)
    simp only [zero_apply] at h
    exact h
  -- the `ρ`-part
  set R : ℝ → ℝ := fun s => YMFlow.Lib.Taylor.Fphi K W0 Lc (s • a, 0) - W0.onTorus (expField (s • a))
  have hR : HasDerivAt R (fderiv ℝ (YMFlow.Lib.Taylor.Fphi K W0 Lc) 0 (a, 0) - 0) 0 := hdφ.sub hdW
  have hRnn : ∀ s, 0 ≤ R s := fun s => by
    simp only [R]
    rw [← (congrFun hφ s), expMul_one_torus]
    unfold torusPhi
    simp only [add_sub_cancel_left]
    exact Finset.sum_nonneg fun f _ => (YMFlow.Lib.Misc.rho_mem_Icc' _).1
  have hR0 : R 0 = 0 := by
    simp only [R, zero_smul]
    rw [show ((0 : Field (Torus (K.fineSide Lc)) (Lie N)), (0 : Field (Torus Lc) (Lie N))) = 0 from rfl,
      YMFlow.Lib.Taylor.Fphi_zero, (@Lib.Taylor.expField_zero _ _)]
    have : W0.onTorus (1 : Field (Torus (K.fineSide Lc)) (SU N)) = 0 := YMFlow.Lib.Taylor.onTorus_one (W0 := W0) _
    rw [this, sub_zero]
  have hmin : IsLocalMin R 0 := Eventually.of_forall fun s => by rw [hR0]; exact hRnn s
  have hR' := hmin.hasDerivAt_eq_zero hR
  rw [sub_zero] at hR'
  rw [hφ]
  rw [hR'] at hdφ
  exact hdφ

/-- **`U_*(1) = 1`** on a torus. -/
theorem ustarT_one {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hB : CritField.Body K W0 r r')
    (hN : 0 < N) (hr : 0 ≤ r) (hr' : 0 ≤ r') {Lc : ℕ+}
    {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hcrit : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') → IsCriticalT K W0 r V (Ustar V)) :
    Ustar 1 = 1 := by
  obtain ⟨_, _, -, -, hTB, -⟩ := hB
  obtain ⟨h1, -⟩ := hTB Lc (K.fineSide Lc) rfl
  have hV : ∀ f, absSU ((1 : Field (Torus Lc) (SU N)) f) ≤ r' := fun f => by
    show absSU (1 : SU N) ≤ r'
    rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hr'
  exact (h1 1 hV).1.unique (hcrit 1 hV) (isCriticalT_one K W0 hN hr Lc)

end YMFlow.M2.Proofs.FixedField.P3
