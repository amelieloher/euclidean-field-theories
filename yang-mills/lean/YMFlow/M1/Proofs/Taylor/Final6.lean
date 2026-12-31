module

public import YMFlow.M1.Proofs.Taylor.Final5
public import YMFlow.M1.Proofs.Taylor.ActFn3
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.Taylor.Taylor12

/-!
# The action data of the flow, `Y_0` and `Y^s` (for Statement 6.5)

`act_data`: for the family `F.Wterm` and the kernel `F.Kt` of Statement 2.16, the term `s⁻² W^Λ(exp(sA))` is `C³`
and its derivative at `A` is `B(A, ·)` up to `C r² s` (the continuation of `act_bound`); `Y_0` is smooth; and
`Y^s - Y_0 = Dfull`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem act_data (hPD : Data.PartD N) (hPR : PerRule.Stmt N) (hDN : DerivNorm.Stmt N)
    (hN : Normal.Stmt N ε K) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ), 0 < s → s ≤ 1 →
      (∀ U, F.Wt m hm U = torusSum (F.Wterm m hm) U) ∧
      ContDiff ℝ 3 (Lib.Taylor.what (F.Wterm m hm) (F.side m) s) ∧
      (∀ e e', perKern (F.side m) (F.side m) (F.Kt m hm) e e' = perKern (F.side m) (F.side m) (F.Kt m hm) e' e) ∧
      ∀ (A : Field (Torus (F.side m)) (Lie N)) (r : ℝ), (∀ e, ‖A e‖ ≤ r) → ∀ (e : Link (Torus (F.side m))) (X : Lie N),
        ‖X‖ ≤ 1 → |s⁻¹ ^ 2 * fderiv ℝ (Lib.Taylor.what (F.Wterm m hm) (F.side m) s) A (atLink e X) -
          Bf (perKern (F.side m) (F.side m) (F.Kt m hm)) A (atLink e X)| ≤ Ca * r ^ 2 * s := by
  obtain ⟨-, -, Cj, -, hN⟩ := hN
  obtain ⟨Ca, hCa0, hCa⟩ := act_bound hPD hPR hDN K.c Cj
  refine ⟨Ca, hCa0, ?_⟩
  intro F m hm s hs hs1
  obtain ⟨d, hdW, -, -, hWt, hKt, hhess, -, hb, -⟩ := hN F m hm
  have hh : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm d.W.a 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y := by
    intro e e' X Y; rw [hdW]; exact hhess e e' X Y
  have hsum : ∀ es, CoverFormSummable d.W.a 2 es := by
    intro es; rw [hdW]; exact (hb 2 (by norm_num)).1 es
  obtain ⟨h3, hbd⟩ := hCa d.W hh hsum (F.side m) s hs hs1
  have hsym := perKern_symm hPR K.two_le_N d.W hh hsum (F.side m)
  rw [hdW] at h3 hbd
  rw [← hKt] at hbd
  rw [← hKt] at hsym
  exact ⟨hWt, h3, hsym, hbd⟩

theorem Y0_contDiff (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {n : ℕ∞} :
    ContDiff ℝ n (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      F.Y0 m hm1 p.1 p.2) := by
  unfold Flow.Y0 Flow.TbarT
  refine ContDiff.add (ContDiff.div_const (ContDiff.sum fun e _ => ContDiff.sum fun e' _ => ?_) _)
    (ContDiff.div_const (ContDiff.sum fun f _ => ?_) _)
  · exact contDiff_const.mul (((contDiff_apply ℝ (Lie N) e).comp contDiff_fst).inner ℝ
      ((contDiff_apply ℝ (Lie N) e').comp contDiff_fst))
  · refine (contDiff_norm_sq ℝ).comp ?_
    refine ((contDiff_apply ℝ (Lie N) f).comp contDiff_snd).sub (ContDiff.sum fun e _ => ?_)
    exact ((contDiff_apply ℝ (Lie N) e).comp contDiff_fst).const_smul _

/-- `Y^s - Y_0 = Dfull` (Statement 2.16 gives the torus sum and the kernel). -/
theorem Ys_sub_Y0_eq (hSU : Facts.SU.Stmt N) (hED : Facts.Calc.ExpDerivStmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (H : HaarChart N)
    {s : ℝ} (hs : s ≠ 0) (hW : ∀ U, F.Wt m hm1.prev U = torusSum (F.Wterm m hm1.prev) U)
    (A' : Field (Torus (F.side m)) (Lie N)) (B' : Field (Torus (F.side (m + 1))) (Lie N)) :
    F.Ys m hm1 H s A' B' - F.Y0 m hm1 A' B' =
      Dfull K (F.Wterm m hm1.prev) (F.Kt m hm1.prev) H (F.side m) (F.side (m + 1)) s (A', B') :=
  Ys_sub_Y0 hSU hED hEB F m hm1 H hs hW A' B'

end YMFlow.M1.Taylor
