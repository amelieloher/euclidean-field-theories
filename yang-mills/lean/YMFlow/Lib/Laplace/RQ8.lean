module

public import YMFlow.Lib.Laplace.RQ6
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Resolvent.Resolvent03

/-!
# Smoothness of `Φ` in exponential coordinates

The torus sum of local terms is `C^∞` in `A` at every field `exp(A)` (Lib `isCk_torusSum` and re-centering),
and `q_i(exp c)` is `C^∞` at every `c` with `|c| ≤ δ₀/4` (part (iii) of Axiom a.average and re-centering), so
`Φ(exp A, exp B)` (Lib `Fphi`) is `C^∞` where `‖A‖ < δ₀/4`.

Taken from `YMFlow.M3.Proofs.Reproduction.Smooth`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- **The torus sum is smooth in exponential coordinates.** -/
theorem contDiff_onTorus_exp (H : HaarChart N) (W : LocalTerms N c Cj) (L : ℕ+) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) := by
  refine contDiff_iff_contDiffAt.2 fun A₀ => contDiffAt_recenter H (fun U => W.onTorus U) A₀ ?_
  have hc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (chart (torusSum W.a (L := L)) Finset.univ (expField A₀)) (YMFlow.Lib.Misc.iotaU L 0) := by
    rw [map_zero]; exact YMFlow.Lib.Torus.isCk_torusSum W (expField A₀)
  have he : (fun a : Field (Torus L) (Lie N) => W.onTorus (fun e => expSU (a e) * expSU (A₀ e))) =
      chart (torusSum W.a (L := L)) Finset.univ (expField A₀) ∘ YMFlow.Lib.Misc.iotaU L := by
    funext a
    have hx : extendZero (Finset.univ : Finset (Link (Torus L))) (YMFlow.Lib.Misc.iotaU L a) = a := by
      funext e; simp [extendZero, YMFlow.Lib.Misc.iotaU]
    simp only [Function.comp_apply, chart, hx, LocalTerms.onTorus_eq_torusSum]
    rfl
  rw [he]
  exact hc.comp 0 (YMFlow.Lib.Misc.iotaU L).contDiff.contDiffAt

/-- `q̂_i` is smooth at every small `c`. -/
theorem contDiffAt_qhat (H : HaarChart N) (K : Construction N ε) (i : Dir) (c₀ : YMFlow.Lib.Taylor.Cc K)
    (hc₀ : ‖c₀‖ ≤ K.δ₀ / 4) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Taylor.qhat K i) c₀ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨δ₁, hδ, hqs⟩ := K.q_smooth
  set X := YMFlow.Lib.Taylor.XB K
  set U₀ : Field ℤ (SU N) := expMul (extendZero X c₀) 1 with hU₀
  have hU : ∀ e, absSU (U₀ e) ≤ ‖c₀‖ := by
    intro e
    simp only [hU₀, expMul, Pi.one_apply, mul_one]
    refine (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans ?_
    unfold extendZero
    split_ifs with h
    · exact norm_le_pi_norm c₀ ⟨e, h⟩
    · simp
  have hp : ∀ p ∈ plaqNear ((0 : Pt ℤ), i) (K.R₀ * K.b), absSU (hol U₀ p) < δ₁ := fun p _ =>
    (YMFlow.Lib.Resolvent.absSU_hol_le hN U₀ hU p).trans_lt (by linarith)
  have hch := hqs i U₀ hp
  let f : (X → SU N) → (Fin N → Fin N → ℂ) := fun V s t =>
    (K.q i (fun e => if h : e ∈ X then V ⟨e, h⟩ else 1) : Matrix (Fin N) (Fin N) ℂ) s t
  have hqf : YMFlow.Lib.Taylor.qhat K i = fun a : X → Lie N => f (fun e => expSU (a e)) := by
    funext a s t
    have hx : expMul (extendZero X a) (1 : Field ℤ (SU N)) =
        fun e => if h : e ∈ X then expSU (a ⟨e, h⟩) else 1 := by
      funext e
      simp only [expMul, extendZero, Pi.one_apply, mul_one]
      split_ifs <;> simp [YMFlow.Lib.SUChart.expSU_zero']
    simp only [YMFlow.Lib.Taylor.qhat, chartSU, f, X, hx]
  rw [hqf]
  refine contDiffAt_recenter H f c₀ ?_
  have he : (fun a : X → Lie N => f (fun e => expSU (a e) * expSU (c₀ e))) = chartSU (K.q i) X U₀ := by
    funext a s t
    have hx : expMul (extendZero X a) U₀ =
        fun e => if h : e ∈ X then expSU (a ⟨e, h⟩) * expSU (c₀ ⟨e, h⟩) else 1 := by
      funext e
      simp only [hU₀, expMul, extendZero, Pi.one_apply, mul_one]
      split_ifs <;> simp [YMFlow.Lib.SUChart.expSU_zero']
    simp only [chartSU, f, hx]
  rw [he]
  exact hch

/-- `H_i` is smooth at every `(c, β)` with `|c| ≤ δ₀/4`. -/
theorem contDiffAt_Hq (H : HaarChart N) (K : Construction N ε) (i : Dir)
    (w : YMFlow.Lib.Taylor.Cc K × Lie N) (hw : ‖w.1‖ ≤ K.δ₀ / 4) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Torus.Hq K i) w := by
  have hq : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : YMFlow.Lib.Taylor.Cc K × Lie N => YMFlow.Lib.Taylor.qhat K i w.1) w :=
    (contDiffAt_qhat H K i w.1 hw).comp w contDiffAt_fst
  have hE : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : YMFlow.Lib.Taylor.Cc K × Lie N => YMFlow.Lib.Taylor.expE N w.2) :=
    YMFlow.Lib.Torus.contDiff_expE.comp contDiff_snd
  have hφ : ∀ s t, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w => YMFlow.Lib.Torus.phiE K i w s t) w := fun s t =>
    ((contDiff_apply_apply ℝ ℂ s t).contDiffAt.comp w hE.contDiffAt).sub
      ((contDiff_apply_apply ℝ ℂ s t).contDiffAt.comp w hq)
  unfold YMFlow.Lib.Torus.Hq
  refine contDiffAt_const.mul (ContDiffAt.sum fun j _ => ContDiffAt.pow ?_ 2)
  show ContDiffAt ℝ _ (fun w => YMFlow.Lib.Torus.comp (YMFlow.Lib.Torus.phiE K i w j.1 j.2.1) j.2.2) w
  unfold YMFlow.Lib.Torus.comp
  split_ifs
  · exact Complex.reCLM.contDiff.contDiffAt.comp w (hφ _ _)
  · exact Complex.imCLM.contDiff.contDiffAt.comp w (hφ _ _)

/-- **`Φ(exp A, exp B)` is smooth where `‖A‖ ≤ δ₀/4`.** -/
theorem contDiffAt_Fphi (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) (hw : ‖w.1‖ ≤ K.δ₀ / 4) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Taylor.Fphi K W0 Lc) w := by
  unfold YMFlow.Lib.Taylor.Fphi
  refine ((contDiff_onTorus_exp H W0.toLocalTerms _).comp contDiff_fst).contDiffAt.add
    (ContDiffAt.sum fun f _ => ?_)
  refine (contDiffAt_Hq H K f.2 _ ?_).comp w (YMFlow.Lib.Taylor.pairL K Lc f).contDiff.contDiffAt
  rw [YMFlow.Lib.Taylor.pairL_apply]
  exact (YMFlow.Lib.Torus.norm_piQ_apply_le K f w.1).trans hw

end YMFlow.Lib.Laplace
