module

public import YMFlow.M2.Proofs.FixedField.S1.Radius
public import YMFlow.M2.Statements.OneLoop

/-!
# l.fixedfield, Step 1: the facts at one `σ`

`CritT` collects the torus clauses of x.critfield for a critical family `U_*`. For `|σ| ‖B‖ ≤ r'` and a
radius `r` with `3Cr ≤ δ`: `U₀(σ)` is in the region with `|U₀(σ)_e| ≤ r/2`, `exp(L_e) = U₀(σ)_e` and
`‖L‖ ≤ r` for `L = log U₀(σ)`, and for `‖ιa‖ ≤ 3r`,
`F0(σ,a) = Fphi(Bch(ιa, L), σB) - Fphi(Bch(0, L), σB)`, `W_h(exp(a)U₀) - W_h(U₀) = ψ_h(Bch(ιa, L)) - ψ_h(Bch(0, L))`.
-/

@[expose] public section

noncomputable section

open Metric

open YMFlow.Lib.SUChart (absSU_expSU_le)
open YMFlow.Lib.Taylor (Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The torus clauses of x.critfield for one critical family. -/
structure CritT (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+) (r r' cH : ℝ)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) : Prop where
  crit : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') → IsCriticalT K W0 r V (Ustar V)
  half : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') → ∀ e, absSU (Ustar V e) ≤ r / 2
  hessT : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
    ∀ U : Field (Torus (K.fineSide Lc)) (SU N), InLaplaceRegionT K r U → HessGeT (critHessT K W0 V U) cH
  hessE : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
    ∀ A₀ : Field (Torus (K.fineSide Lc)) (Lie N), (∀ e, inTreeT K.b e → A₀ e = 0) →
      (∀ e, ‖A₀ e‖ ≤ 2 * r) → HessGeT (hessExpT K W0 V A₀) cH
  smooth : ∀ (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (j : ℕ),
    SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1) 0

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+} {H : HaarChart N}
  {δ C : ℝ}

theorem Rad.bch_norm_le (hR : Rad K W Lc H δ C) {p : Fld K Lc × Fld K Lc} (hp : ‖p‖ ≤ 2 * δ) :
    ‖Bch p‖ ≤ C * ‖p‖ := by
  have hc : Convex ℝ (closedBall (0 : Fld K Lc × Fld K Lc) (2 * δ)) := convex_closedBall _ _
  have h := hc.norm_image_sub_le_of_norm_fderiv_le (f := Bch (N := N))
    (fun x hx => (hR.bch_smooth x (by simpa using hx)).differentiableAt (by norm_num))
    (fun x hx => hR.bch_deriv x (by simpa using hx))
    (mem_closedBall_self (by linarith [hR.δ_pos])) (by simpa using hp)
  simpa [Bch_zero] using h

theorem absSU_Vs_le (hN : 0 < N) {B : Field (Torus Lc) (Lie N)} {σ r' : ℝ} (hσ : |σ| * ‖B‖ ≤ r') (f : Link (Torus Lc)) :
    absSU (Vs B σ f) ≤ r' := by
  refine (absSU_expSU_le hN _).trans ?_
  calc ‖(σ • B) f‖ = |σ| * ‖B f‖ := by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    _ ≤ |σ| * ‖B‖ := by gcongr; exact norm_le_pi_norm B f
    _ ≤ r' := hσ

variable {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {B : Field (Torus Lc) (Lie N)} {r r' cH σ : ℝ}

theorem U0_tree (hT : CritT K (W 0) Lc r r' cH Ustar) (hσ : ∀ f, absSU (Vs B σ f) ≤ r') :
    ∀ e, inTreeT K.b e → U0 K Ustar B σ e = 1 :=
  (hT.crit _ hσ).2.1.1

theorem Lfull_exp (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    (hσ : ∀ f, absSU (Vs B σ f) ≤ r') (e : Link (Torus (K.fineSide Lc))) :
    expSU (Lfull K Ustar B σ e) = U0 K Ustar B σ e ∧ ‖Lfull K Ustar B σ e‖ ≤ r := by
  have hh := hT.half _ hσ e
  have hr : 0 ≤ r := by have : 0 ≤ absSU (Ustar (Vs B σ) e) := Real.sqrt_nonneg _; linarith
  have hC := hR.one_le_C
  have h2 := hR.log (U0 K Ustar B σ e) (by unfold U0; nlinarith)
  refine ⟨h2.1, h2.2.trans ?_⟩
  unfold U0 at *
  nlinarith [Real.pi_le_four, Real.pi_pos]

theorem Lfull_norm (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    (hσ : ∀ f, absSU (Vs B σ f) ≤ r') : ‖Lfull K Ustar B σ‖ ≤ r := by
  have h := fun e => (Lfull_exp hR hT hrδ hσ e).2
  have hr : 0 ≤ r := (norm_nonneg _).trans (h (Classical.arbitrary _))
  exact (pi_norm_le_iff_of_nonneg hr).2 h

theorem rep_ok (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    (hσ : ∀ f, absSU (Vs B σ f) ≤ r') {a : FE K Lc} (ha : ‖iotaF K Lc a‖ ≤ 3 * r) :
    ‖((iotaF K Lc a, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
  have hL := Lfull_norm hR hT hrδ hσ
  have hr : 0 ≤ r := (norm_nonneg _).trans hL
  have hC := hR.one_le_C
  have h3 : 3 * r ≤ δ := by nlinarith
  rw [Prod.norm_def]
  exact max_le (by linarith [hR.δ_pos]) (by linarith [hR.δ_pos])

theorem F0_eq (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    (hσ : ∀ f, absSU (Vs B σ f) ≤ r') {a : FE K Lc} (ha : ‖iotaF K Lc a‖ ≤ 3 * r) :
    F0 K W Ustar B (σ, a) = Fphi K (W 0) Lc (Bch (iotaF K Lc a, Lfull K Ustar B σ), σ • B) -
      Fphi K (W 0) Lc (Bch (0, Lfull K Ustar B σ), σ • B) := by
  have hL := fun e => (Lfull_exp hR hT hrδ hσ e).1
  have hTr := U0_tree hT hσ
  have h0 : ‖iotaF K Lc (0 : FE K Lc)‖ ≤ 3 * r := by
    rw [map_zero, norm_zero]; linarith [(norm_nonneg _).trans (Lfull_norm hR hT hrδ hσ)]
  have e1 := phi_Uz_eq K (W 0) Lc (U0 K Ustar B σ) (Lfull K Ustar B σ) a B σ hL hTr
    (hR.bch_mul _ (rep_ok hR hT hrδ hσ ha))
  have e0 := phi_Uz_eq K (W 0) Lc (U0 K Ustar B σ) (Lfull K Ustar B σ) 0 B σ hL hTr
    (hR.bch_mul _ (rep_ok hR hT hrδ hσ h0))
  rw [Uz_zero K Lc _ hTr, map_zero] at e0
  rw [F0, e1, e0]

theorem Wd_eq (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    (hσ : ∀ f, absSU (Vs B σ f) ≤ r') {a : FE K Lc} (ha : ‖iotaF K Lc a‖ ≤ 3 * r) (h : Fin (q + 1)) :
    Wd K W Ustar B h (σ, a) = psiW (W h).toLocalTerms (Bch (iotaF K Lc a, Lfull K Ustar B σ)) -
      psiW (W h).toLocalTerms (Bch (0, Lfull K Ustar B σ)) := by
  have hL := fun e => (Lfull_exp hR hT hrδ hσ e).1
  have hTr := U0_tree hT hσ
  have h0 : ‖iotaF K Lc (0 : FE K Lc)‖ ≤ 3 * r := by
    rw [map_zero, norm_zero]; linarith [(norm_nonneg _).trans (Lfull_norm hR hT hrδ hσ)]
  have e1 := W_Uz_eq K (W h).toLocalTerms Lc (U0 K Ustar B σ) (Lfull K Ustar B σ) a hL hTr
    (hR.bch_mul _ (rep_ok hR hT hrδ hσ ha))
  have e0 := W_Uz_eq K (W h).toLocalTerms Lc (U0 K Ustar B σ) (Lfull K Ustar B σ) 0 hL hTr
    (hR.bch_mul _ (rep_ok hR hT hrδ hσ h0))
  rw [Uz_zero K Lc _ hTr, map_zero] at e0
  rw [Wd, e1, ← e0]

end YMFlow.M2.Proofs.FixedField.S1
