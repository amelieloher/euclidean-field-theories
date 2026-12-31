module

public import YMFlow.M2.Proofs.FixedField.S1.Meas2

/-!
# l.fixedfield, Step 1: measurability of the scaled integrand `1_{S_s} exp(-Y_s)`

On the closed set `S_s`, `Y_s` is a continuous expression in `M(z) = Bch(ι(sz), L)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Topology

open YMFlow.Lib.Misc (continuous_absSU)
open YMFlow.Lib.SUChart (continuous_expSU coordE)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem isClosed_Sf (s : ℝ) : IsClosed (Sf (Rg K Ustar B (3 * r) r) σ s) := by
  have hg : ∀ f : FreeT K.b (K.fineSide Lc), Continuous fun z : FE K Lc => coordE _ N (s • z) f :=
    fun f => by
      have : (fun z : FE K Lc => coordE _ N (s • z) f) = fun z => iotaF K Lc (s • z) f.1 :=
        funext fun z => (iotaF_free K Lc _ f).symm
      rw [this]
      exact (continuous_apply f.1).comp ((iotaF K Lc).continuous.comp (continuous_const_smul s))
  have e : Sf (Rg K Ustar B (3 * r) r) σ s = ⋂ f, ({z : FE K Lc | ‖coordE _ N (s • z) f‖ ≤ 3 * r} ∩
      {z | absSU (expSU (coordE _ N (s • z) f) * U0 K Ustar B σ f.1) ≤ r}) := by
    ext z; simp [Sf, Rg]
  rw [e]
  exact isClosed_iInter fun f => (isClosed_le (hg f).norm continuous_const).inter
    (isClosed_le (continuous_absSU.comp ((continuous_expSU.comp (hg f)).mul continuous_const))
      continuous_const)

/-- The exponent on `S_s` in terms of `M(z) = Bch(ι(sz), L)`. -/
def Yform (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
    (H : HaarChart N) (σ s : ℝ) (z : FE K Lc) : ℝ :=
  (s ^ 2)⁻¹ * (phiS K W B σ (Bch (iotaF K Lc (s • z), Lfull K Ustar B σ)) - phiS K W B σ (Ast K Ustar B σ)) +
    (∑ k ∈ Finset.univ.filter (fun k : Fin (q + 1) => (k : ℕ) = 1),
        (psiW (W k).toLocalTerms (Bch (iotaF K Lc (s • z), Lfull K Ustar B σ)) -
          psiW (W k).toLocalTerms (Ast K Ustar B σ)) -
      ∑ f : FreeT K.b (K.fineSide Lc), Real.log (H.J (iotaF K Lc (s • z) f.1) / H.J 0)) +
    s ^ 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin (q + 1) => 2 ≤ (k : ℕ)), s ^ (2 * (k : ℕ) - 4) *
      (psiW (W k).toLocalTerms (Bch (iotaF K Lc (s • z), Lfull K Ustar B σ)) -
        psiW (W k).toLocalTerms (Ast K Ustar B σ))

theorem SigOK.Ysf_eq_form (h : SigOK K W Ustar B H δ C r r' cH σ) {s : ℝ} {z : FE K Lc}
    (hz : z ∈ Sf (Rg K Ustar B (3 * r) r) σ s) :
    Ysf (F0 K W Ustar B) (F1 K W Ustar B H) (chi K W Ustar B) σ s z = Yform K W Ustar B H σ s z := by
  have hι := h.iota_norm hz
  have hW := fun k => Wd_eq h.hR h.hT h.hrδ h.vs hι k
  rw [Ysf, Yform, F0_eq h.hR h.hT h.hrδ h.vs hι, F1, chi]
  simp only [hW, iotaF_free]
  rfl

theorem SigOK.continuousAt_form (h : SigOK K W Ustar B H δ C r r' cH σ) {s : ℝ} {z : FE K Lc}
    (hz : z ∈ Sf (Rg K Ustar B (3 * r) r) σ s) : ContinuousAt (Yform K W Ustar B H σ s) z := by
  have hι := h.iota_norm hz
  have h3 := h.r_le_δ
  have hp2 := rep_ok h.hR h.hT h.hrδ h.vs hι
  obtain ⟨-, hn1, -, -⟩ := h.A_spec hz
  have hM2 : ‖Bch (iotaF K Lc (s • z), Lfull K Ustar B σ)‖ ≤ 2 * δ := by
    have := h.hrδ; linarith [h.hR.δ_pos]
  have hl : Continuous fun z : FE K Lc => iotaF K Lc (s • z) :=
    (iotaF K Lc).continuous.comp (continuous_const_smul s)
  have hM : ContinuousAt (fun z : FE K Lc => Bch (iotaF K Lc (s • z), Lfull K Ustar B σ)) z :=
    ContinuousAt.comp (g := Bch (N := N)) (h.hR.bch_smooth _ hp2).continuousAt
      (hl.prodMk continuous_const).continuousAt
  have hψ : ∀ k : Fin (q + 1), ContinuousAt (fun z : FE K Lc =>
      psiW (W k).toLocalTerms (Bch (iotaF K Lc (s • z), Lfull K Ustar B σ)) -
        psiW (W k).toLocalTerms (Ast K Ustar B σ)) z := fun k =>
    (ContinuousAt.comp (g := psiW (W k).toLocalTerms)
      (f := fun z : FE K Lc => Bch (iotaF K Lc (s • z), Lfull K Ustar B σ))
      (h.hR.psi_smooth k _ hM2).continuousAt hM).sub
      continuousAt_const
  have hφ : ContinuousAt (fun z : FE K Lc =>
      phiS K W B σ (Bch (iotaF K Lc (s • z), Lfull K Ustar B σ)) - phiS K W B σ (Ast K Ustar B σ)) z :=
    (ContinuousAt.comp (g := phiS K W B σ)
      (f := fun z : FE K Lc => Bch (iotaF K Lc (s • z), Lfull K Ustar B σ))
      (h.phi_smooth_at hM2).continuousAt hM).sub continuousAt_const
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
  have hJ : ∀ f : FreeT K.b (K.fineSide Lc), ContinuousAt (fun z : FE K Lc =>
      Real.log (H.J (iotaF K Lc (s • z) f.1) / H.J 0)) z := fun f => by
    have hb : iotaF K Lc (s • z) f.1 ∈ ball (0 : Lie N) H.r := by
      rw [mem_ball, dist_zero_right]
      have := (norm_le_pi_norm (iotaF K Lc (s • z)) f.1).trans hι
      linarith [h.hR.δ_lt, h.hr]
    have hc : ContinuousAt H.J (iotaF K Lc (s • z) f.1) :=
      (H.J_smooth.contDiffAt (isOpen_ball.mem_nhds hb)).continuousAt
    have hf : Continuous fun z : FE K Lc => iotaF K Lc (s • z) f.1 :=
      (continuous_apply (A := fun _ : Link (Torus (K.fineSide Lc)) => Lie N) f.1).comp hl
    refine ((ContinuousAt.comp (g := H.J) (f := fun z : FE K Lc => iotaF K Lc (s • z) f.1)
      hc hf.continuousAt).div_const _).log ?_
    exact (div_pos (H.J_pos _ hb) hJ0).ne'
  unfold Yform
  refine ((continuousAt_const.mul hφ).add ((tendsto_finsetSum _ fun k _ => hψ k).sub
    (tendsto_finsetSum _ fun f _ => hJ f))).add (continuousAt_const.mul
      (tendsto_finsetSum _ fun k _ => continuousAt_const.mul (hψ k)))

theorem SigOK.meas_S (h : SigOK K W Ustar B H δ C r r' cH σ) (s : ℝ) :
    AEStronglyMeasurable ((Sf (Rg K Ustar B (3 * r) r) σ s).indicator
      fun z => Real.exp (-Ysf (F0 K W Ustar B) (F1 K W Ustar B H) (chi K W Ustar B) σ s z)) volume := by
  have hS := isClosed_Sf (K := K) (Ustar := Ustar) (B := B) (r := r) (σ := σ) s
  have hc : ContinuousOn (fun z => Real.exp (-Ysf (F0 K W Ustar B) (F1 K W Ustar B H)
      (chi K W Ustar B) σ s z)) (Sf (Rg K Ustar B (3 * r) r) σ s) := by
    have h1 : ContinuousOn (fun z => Real.exp (-Yform K W Ustar B H σ s z))
        (Sf (Rg K Ustar B (3 * r) r) σ s) := fun z hz =>
      (Real.continuous_exp.continuousAt.comp (h.continuousAt_form hz).neg).continuousWithinAt
    exact h1.congr fun z hz => by simp only [h.Ysf_eq_form hz]
  exact (aestronglyMeasurable_indicator_iff hS.measurableSet).2 (hc.aestronglyMeasurable hS.measurableSet)

end YMFlow.M2.Proofs.FixedField.S1
