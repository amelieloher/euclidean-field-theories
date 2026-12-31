module

public import YMFlow.M1.Proofs.Taylor.Final4
public import YMFlow.Lib.Taylor.Taylor12

/-!
# The function `Y^s - Y_0` and its derivatives (for Statement 6.5)

`Dfull(A', B') = act(A') - haar(A') + Σ_f lik_f(A', B'_f)`: its smoothness at `(A, B)` and its derivatives
in one fine direction and in one or two coarse directions.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `Y^s - Y_0` as a function of the pair of fields. -/
def Dfull (K : Construction N ε) (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (Kc : Link ℤ → Link ℤ → ℝ)
    (H : HaarChart N) (L Lc : ℕ+) (s : ℝ)
    (p : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) : ℝ :=
  actG a Kc L s p.1 - haarF H K.b L s p.1 +
    ∑ f : Link (Torus Lc), likFun K f.2 s (Tf K L (coarseZ K.b (liftPt f.1)) (p.1, p.2 f))

/-- The pair map `(A', B') ↦ T_f(A', B'_f)`. -/
def Mp (K : Construction N ε) (L Lc : ℕ+) (f : Link (Torus Lc)) :
    (Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) →L[ℝ] Wp K :=
  (Tf K L (coarseZ K.b (liftPt f.1))).comp
    ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus Lc) => Lie N) f).comp
        (ContinuousLinearMap.snd ℝ _ _)))

theorem Dfull_contDiffAt (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N)
    {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {Kc : Link ℤ → Link ℤ → ℝ} (H : HaarChart N) {L Lc : ℕ+}
    {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hsr : s * r ≤ K.δ₀ / 8) (hw : ContDiff ℝ 3 (Lib.Taylor.what a L s))
    (A : Field (Torus L) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, ‖A e‖ ≤ r)
    (hB : ∀ f, ‖B f‖ ≤ r) (hH : ∀ e, ‖s • A e‖ < H.r) :
    ContDiffAt ℝ 2 (Dfull K a Kc H L Lc s) (A, B) := by
  unfold Dfull
  refine ContDiffAt.add (ContDiffAt.sub ?_ ?_) (ContDiffAt.sum fun f _ => ?_)
  · exact ContDiffAt.comp (g := actG a Kc L s) (f := Prod.fst) (A, B)
      ((actG_contDiffAt hw).of_le (by norm_num)).contDiffAt contDiff_fst.contDiffAt
  · exact ContDiffAt.comp (g := haarF H K.b L s) (f := Prod.fst) (A, B)
      (haarF_contDiffAt H K.b s A hH) contDiff_fst.contDiffAt
  · have h := (lik_term_data hSU hEB hr hs A B hA hB f hsr).2
    exact ContDiffAt.comp (g := likFun K f.2 s) (f := Mp K L Lc f) (A, B) h (Mp K L Lc f).contDiff.contDiffAt

/-- The fine-direction derivative of `Dfull`. -/
theorem Dfull_fine (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N)
    {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {Kc : Link ℤ → Link ℤ → ℝ} (H : HaarChart N) {L Lc : ℕ+}
    {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hsr : s * r ≤ K.δ₀ / 8) (hw : ContDiff ℝ 3 (Lib.Taylor.what a L s))
    (hsym : ∀ e e', perKern L L Kc e e' = perKern L L Kc e' e)
    (A : Field (Torus L) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, ‖A e‖ ≤ r)
    (hB : ∀ f, ‖B f‖ ≤ r) (hH : ∀ e, ‖s • A e‖ < H.r)
    (e : Link (Torus L)) (X : Lie N) :
    dirDeriv (fun A' => Dfull K a Kc H L Lc s (A', B)) A ![e] ![X] =
      (s⁻¹ ^ 2 * fderiv ℝ (Lib.Taylor.what a L s) A (atLink e X) - Bf (perKern L L Kc) A (atLink e X)) -
        dirDeriv (haarF H K.b L s) A ![e] ![X] +
      ∑ f : Link (Torus Lc), dirDeriv (fun A' => likFun K f.2 s
          (Tf K L (coarseZ K.b (liftPt f.1)) (A', B f))) A ![e] ![X] := by
  have h1 : ContDiffAt ℝ 1 (actG a Kc L s) A := ((actG_contDiffAt hw).of_le (by norm_num)).contDiffAt
  have h2 : ContDiffAt ℝ 1 (haarF H K.b L s) A := haarF_contDiffAt H K.b s A hH
  have h3 : ∀ f ∈ (Finset.univ : Finset (Link (Torus Lc))), ContDiffAt ℝ 1 (fun A' => likFun K f.2 s
      (Tf K L (coarseZ K.b (liftPt f.1)) (A', B f))) A := by
    intro f _
    have h : ContDiffAt ℝ 1 (likFun K f.2 s) (Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)) :=
      (lik_term_data hSU hEB hr hs A B hA hB f hsr).2.of_le (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 2))
    have hM : ContDiff ℝ 1 (fun A' : Field (Torus L) (Lie N) =>
        Tf K L (coarseZ K.b (liftPt f.1)) (A', B f)) :=
      ((Tf K L (coarseZ K.b (liftPt f.1))).contDiff.comp (contDiff_id.prodMk contDiff_const)).of_le le_top
    exact ContDiffAt.comp (g := likFun K f.2 s) (f := fun A' : Field (Torus L) (Lie N) =>
        Tf K L (coarseZ K.b (liftPt f.1)) (A', B f)) A h hM.contDiffAt
  have e1 : (fun A' => Dfull K a Kc H L Lc s (A', B)) = fun A' => (actG a Kc L s A' - haarF H K.b L s A') +
      ∑ f : Link (Torus Lc), likFun K f.2 s (Tf K L (coarseZ K.b (liftPt f.1)) (A', B f)) := rfl
  rw [e1, dirDeriv_add _ _ (h1.sub h2) (ContDiffAt.sum h3), dirDeriv_sub _ _ h1 h2,
    dirDeriv_sum Finset.univ _ A _ _ h3, dirDeriv_actG hw hsym]

/-- The coarse-direction derivatives of `Dfull` are those of the likelihood sum. -/
theorem Dfull_coarse (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N)
    {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {Kc : Link ℤ → Link ℤ → ℝ} (H : HaarChart N) {L Lc : ℕ+}
    {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hsr : s * r ≤ K.δ₀ / 8)
    (A : Field (Torus L) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, ‖A e‖ ≤ r)
    (hB : ∀ f, ‖B f‖ ≤ r) {j : ℕ} (hj : j ≠ 0) (hj2 : j ≤ 2) (es : Fin j → Link (Torus Lc)) (Xs : Fin j → Lie N) :
    dirDeriv (fun B' => Dfull K a Kc H L Lc s (A, B')) B es Xs =
      dirDeriv (fun B' : Field (Torus Lc) (Lie N) => ∑ f'' : Link (Torus Lc), likFun K f''.2 s
          (Tf K L (coarseZ K.b (liftPt f''.1)) (A, B' f''))) B es Xs := by
  have h3 : ∀ f ∈ (Finset.univ : Finset (Link (Torus Lc))), ContDiffAt ℝ j (fun B' : Field (Torus Lc) (Lie N) =>
      likFun K f.2 s (Tf K L (coarseZ K.b (liftPt f.1)) (A, B' f))) B := by
    intro f _
    refine likB_contDiffAt L _ f.2 s A B f ?_
    exact ((lik_term_data hSU hEB hr hs A B hA hB f hsr).2).of_le (by exact_mod_cast hj2)
  have e1 : (fun B' => Dfull K a Kc H L Lc s (A, B')) = fun B' : Field (Torus Lc) (Lie N) =>
      (actG a Kc L s A - haarF H K.b L s A) +
      ∑ f : Link (Torus Lc), likFun K f.2 s (Tf K L (coarseZ K.b (liftPt f.1)) (A, B' f)) := rfl
  rw [e1, dirDeriv_add _ _ contDiffAt_const (ContDiffAt.sum h3), dirDeriv_const hj]
  simp

end YMFlow.M1.Taylor
