module

public import YMFlow.Lib.Laplace.RQ11
public import YMFlow.Lib.Laplace.RQ8
public import YMFlow.Lib.Laplace.RQ7
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Torus.Torus04
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The critical field as a function of the coarse field

* Smoothness along all finite slices at `0` (M1 `SmoothSlicesAt`, every order) is smoothness at `0` on a torus;
  with re-centering, the coordinates of `log U_*(exp B)` (l.criticalfield (i)) are `C^∞` in `B`.
* The flat field is the critical point at `V = 1`: `Φ(exp A, 1) = W_0(exp A) + Σ_f H_f(A)` with `W_0(exp ·)`
  invariant under the constant adjoint action (so its derivative at `0` vanishes, `dirDeriv_one_eq_zero`) and
  `Σ_f H_f ≥ 0 = Σ_f H_f(0)`.

Taken from `YMFlow.M3.Proofs.Reproduction.CritFam`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The coordinates `⟨u_a, B_e⟩` of a field on a torus, enumerated by `Fin k`. -/
def sliceCoord (L : ℕ+) (N : ℕ) :
    Field (Torus L) (Lie N) →L[ℝ] (Fin (Fintype.card (Link (Torus L) × LieIdx N)) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B i => inner ℝ (lieBasis N ((Fintype.equivFin _).symm i).2) (B ((Fintype.equivFin _).symm i).1)
      map_add' := fun B B' => funext fun i => inner_add_right _ _ _
      map_smul' := fun r B => funext fun i => by simp [inner_smul_right] }

theorem sum_sliceCoord {L : ℕ+} (B : Field (Torus L) (Lie N)) :
    ∑ i, sliceCoord L N B i • atLink ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).1
      (lieBasis N ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).2) = B := by
  have hs : ∀ i, sliceCoord L N B i = inner ℝ (lieBasis N ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).2)
      (B ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).1) := fun i => rfl
  simp only [hs]
  rw [Fintype.sum_equiv (Fintype.equivFin (Link (Torus L) × LieIdx N)).symm _
    (fun p : Link (Torus L) × LieIdx N => inner ℝ (lieBasis N p.2) (B p.1) • atLink p.1 (lieBasis N p.2))
    (fun i => rfl), Fintype.sum_prod_type]
  funext e
  simp only [Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply, smul_ite, smul_zero]
  rw [Finset.sum_eq_single e (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  exact (lieBasis N).sum_repr' (B e)

/-- **Smoothness along all slices is smoothness**, at `0` on a torus. -/
theorem contDiffAt_of_smoothSlices {L : ℕ+} {g : Field (Torus L) (Lie N) → ℝ}
    (h : ∀ j : ℕ, SmoothSlicesAt j g 0) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g 0 := by
  set σ := Fintype.equivFin (Link (Torus L) × LieIdx N)
  refine contDiffAt_infty.2 fun j => ?_
  have hs := h j _ (fun i => (σ.symm i).1) (fun i => lieBasis N (σ.symm i).2)
  have hT : sliceCoord L N 0 = 0 := map_zero _
  rw [← hT] at hs
  refine (hs.comp 0 (sliceCoord L N).contDiff.contDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun B => ?_)
  simp only [Function.comp_apply, zero_add]
  rw [sum_sliceCoord]

/-- The coordinates of a function of the coarse field in `exp B` are smooth at `B₀` when its chart at
`exp(B₀)` is smooth along all slices. -/
theorem contDiffAt_of_coarseChart (H : HaarChart N) {L : ℕ+} (G : Field (Torus L) (SU N) → ℝ)
    (B₀ : Field (Torus L) (Lie N)) (h : ∀ j : ℕ, SmoothSlicesAt j (_root_.YMFlow.M2.coarseChart G (expField B₀)) 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B => G (expField B)) B₀ :=
  contDiffAt_recenter H G B₀ (contDiffAt_of_smoothSlices h)

/-- `W_0(exp ·)` has derivative `0` at the flat field. -/
theorem fderiv_onTorus_exp_zero (H : HaarChart N) (W : LocalTerms N c Cj) (L : ℕ+) :
    fderiv ℝ (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0 = 0 := by
  set φ := fun A : Field (Torus L) (Lie N) => W.onTorus (expField A) with hφ
  have hd : DifferentiableAt ℝ φ 0 := (contDiff_onTorus_exp H W L).differentiable (by simp) 0
  have hinv : ∀ g : SU N, ∀ᶠ B in 𝓝 0, φ (adFieldL g B) = φ B := fun g => Eventually.of_forall fun B => by
    have he : expField (adFieldL g B) = gaugeAct (fun _ => g) (expField B) := by
      funext e
      simp [adFieldL, expField, gaugeAct, YMFlow.Lib.SUChart.expSU_adSU]
    simp only [hφ, he, YMFlow.Lib.Critical.onTorus_gaugeAct]
  have hline : ∀ (f : Link (Torus L)) (Y : Lie N), fderiv ℝ φ 0 (atLink f Y) = 0 := by
    intro f Y
    have h0 := dirDeriv_one_eq_zero hd hinv f Y
    have hl : HasDerivAt (fun t : ℝ => φ (0 + t • atLink f Y)) (fderiv ℝ φ 0 (atLink f Y)) 0 := by
      have hl' : HasDerivAt (fun t : ℝ => (0 : Field (Torus L) (Lie N)) + t • atLink f Y) (atLink f Y) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (atLink f Y)
      have hφ' : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : Field (Torus L) (Lie N)) + (0 : ℝ) • atLink f Y) := by
        simpa using hd.hasFDerivAt
      exact hφ'.comp_hasDerivAt (0 : ℝ) hl'
    have ef : (![f] : Fin 1 → Link (Torus L)) = fun _ => f := by funext i; fin_cases i; rfl
    have eY : (![Y] : Fin 1 → Lie N) = fun _ => Y := by funext i; fin_cases i; rfl
    rw [ef, eY, dirDeriv_one φ 0 f Y hl] at h0
    exact h0
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ f, atLink f (v f) := (Finset.univ_sum_single v).symm
  rw [hv, map_sum, zero_apply]
  exact Finset.sum_eq_zero fun f _ => hline f (v f)

/-- **The flat field is critical for `Φ(·, 1)`**: the derivative at `0` of `A ↦ Φ(exp A, 1)` vanishes. -/
theorem fderiv_Fphi_flat (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+) :
    fderiv ℝ (fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, 0)) 0 = 0 := by
  set ψ : Field (Torus (K.fineSide Lc)) (Lie N) → ℝ :=
    fun A => ∑ f, YMFlow.Lib.Torus.Hq K f.2 (YMFlow.Lib.Taylor.pairL K Lc f (A, 0)) with hψ
  have hδ : 0 ≤ K.δ₀ / 4 := by have := K.δ₀_pos; positivity
  have hψd : DifferentiableAt ℝ ψ 0 := by
    refine DifferentiableAt.fun_sum fun f _ => ?_
    have hH := (contDiffAt_Hq H K f.2 (YMFlow.Lib.Taylor.pairL K Lc f (0, 0))
      (by rw [Prod.mk_zero_zero, map_zero]; simpa using hδ)).differentiableAt (by simp)
    have hp : DifferentiableAt ℝ (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
        YMFlow.Lib.Taylor.pairL K Lc f (A, 0)) 0 :=
      (YMFlow.Lib.Taylor.pairL K Lc f).differentiableAt.comp (0 : Field (Torus (K.fineSide Lc)) (Lie N))
        ((differentiableAt_id (x := (0 : Field (Torus (K.fineSide Lc)) (Lie N)))).prodMk
          (differentiableAt_const (0 : Field (Torus Lc) (Lie N))))
    exact DifferentiableAt.comp (g := YMFlow.Lib.Torus.Hq K f.2)
      (f := fun A : Field (Torus (K.fineSide Lc)) (Lie N) => YMFlow.Lib.Taylor.pairL K Lc f (A, 0))
      (0 : Field (Torus (K.fineSide Lc)) (Lie N)) hH hp
  have hψ0 : ψ 0 = 0 := by
    simp only [hψ, Prod.mk_zero_zero, map_zero]
    exact Finset.sum_eq_zero fun f _ => YMFlow.Lib.Torus.Hq_zero K f.2
  have hmin : IsLocalMin ψ 0 := Eventually.of_forall fun A => by
    rw [hψ0]; exact Finset.sum_nonneg fun f _ => YMFlow.Lib.Torus.Hq_nonneg K f.2 _
  have hW := fderiv_onTorus_exp_zero H W0.toLocalTerms (K.fineSide Lc)
  have hWd : DifferentiableAt ℝ (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => W0.onTorus (expField A)) 0 :=
    (contDiff_onTorus_exp H W0.toLocalTerms _).differentiable (by simp) 0
  have he : (fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, 0)) =
      fun A => W0.onTorus (expField A) + ψ A := rfl
  rw [he, fderiv_fun_add hWd hψd, hmin.fderiv_eq_zero]
  rw [show (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => W0.onTorus (expField A)) =
    fun A => W0.toLocalTerms.onTorus (expField A) from rfl, hW, add_zero]

/-- The flat field is a critical point of `Φ(·, 1)` in the region (`IsCriticalT`). -/
theorem isCriticalT_one (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    {r : ℝ} (hr : 0 ≤ r) :
    IsCriticalT K W0 r (Lc := Lc) (Lf := K.fineSide Lc) 1 1 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  refine ⟨rfl, ⟨fun _ _ => rfl, fun e _ => ?_⟩, fun e _ X => ?_⟩
  · simp only [Pi.one_apply, YMFlow.Lib.SUChart.absSU_one' hN]; exact hr
  set a : Field (Torus (K.fineSide Lc)) (Lie N) := atLink e X
  have hfun : (fun s : ℝ => torusPhi K W0 (expMul (s • atLink e X) 1) (1 : Field (Torus Lc) (SU N))) =
      fun s => YMFlow.Lib.Taylor.Fphi K W0 Lc (s • a, 0) := by
    funext s
    rw [← YMFlow.Lib.Taylor.torusPhi_eq_Fphi]
    congr 1
    · funext e'; simp [expMul, expField, a]
    · funext f; simp [expField, YMFlow.Lib.SUChart.expSU_zero']
  rw [hfun]
  have hδ : 0 ≤ K.δ₀ / 4 := by have := K.δ₀_pos; positivity
  have hd : DifferentiableAt ℝ (fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, 0)) 0 := by
    have h1 := (contDiffAt_Fphi H K W0 Lc (0, 0) (by simpa using hδ)).differentiableAt (by simp)
    exact DifferentiableAt.comp (g := YMFlow.Lib.Taylor.Fphi K W0 Lc)
      (f := fun A : Field (Torus (K.fineSide Lc)) (Lie N) => (A, (0 : Field (Torus Lc) (Lie N))))
      (0 : Field (Torus (K.fineSide Lc)) (Lie N)) h1
      ((differentiableAt_id (x := (0 : Field (Torus (K.fineSide Lc)) (Lie N)))).prodMk
        (differentiableAt_const (0 : Field (Torus Lc) (Lie N))))
  have hl : HasDerivAt (fun s : ℝ => s • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
  have hd' : HasFDerivAt (fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, 0))
      (fderiv ℝ (fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, 0)) 0) ((0 : ℝ) • a) := by
    rw [zero_smul]; exact hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℝ) hl
  rw [fderiv_Fphi_flat H K W0 Lc, zero_apply] at h
  exact h

end YMFlow.Lib.Laplace
