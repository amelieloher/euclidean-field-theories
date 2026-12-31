module

public import YMFlow.M2.Proofs.FixedField.S1.Meas

/-!
# l.fixedfield, Step 1: measurability of the integrand of `laplaceIntV` at `V_σ`, in the coordinates
`x ↦ xU₀(σ)`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Topology

open YMFlow.Lib.Misc (aesm_free)
open YMFlow.Lib.Resolvent (treeExt)
open YMFlow.Lib.Taylor (torusPhi_eq_Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem SigOK.r_le_δ (h : SigOK K W Ustar B H δ C r r' cH σ) : 3 * r ≤ δ := by
  have := h.hrδ; have := h.hR.one_le_C; nlinarith [h.hr]

theorem SigOK.box_norm (h : SigOK K W Ustar B H δ C r r' cH σ) {A : Fld K Lc}
    (hA : ∀ e, ‖A e‖ ≤ 2 * r) : ‖A‖ ≤ 2 * δ :=
  (pi_norm_le_iff_of_nonneg (by linarith [h.hR.δ_pos])).2 fun e => (hA e).trans (by linarith [h.r_le_δ, h.hr])

theorem integrand_exp (β : ℝ) (A : Fld K Lc) :
    Real.exp (-(∑ k : Fin (q + 1), β ^ ((1 : ℝ) - k) * (W k).onTorus (expField A)) -
        β * ∑ e, rho (Vs B σ e * (K.qLocal (expField A) e)⁻¹)) =
      Real.exp (-(∑ k : Fin (q + 1), β ^ ((1 : ℝ) - k) * psiW (W k).toLocalTerms A) -
        β * (phiS K W B σ A - psiW (W 0).toLocalTerms A)) := by
  have e1 : ∑ e, rho (Vs B σ e * (K.qLocal (expField A) e)⁻¹) =
      torusPhi K (W 0) (expField A) (Vs B σ) - (W 0).onTorus (expField A) := by
    rw [torusPhi]; ring
  rw [e1, show Vs B σ = expField (σ • B) from rfl, torusPhi_eq_Fphi]
  rfl

theorem SigOK.hmeas (h : SigOK K W Ustar B H δ C r r' cH σ) (β : ℝ) :
    AEStronglyMeasurable (fun x => lapG K W Lc r β (Vs B σ) (fun f => x f * U0 K Ustar B σ f.1))
      (Measure.pi fun _ => haarSU N) := by
  have hr := h.hr
  have h3 := h.r_le_δ
  set Fint : Field (Torus (K.fineSide Lc)) (SU N) → ℝ := fun U =>
    Real.exp (-(∑ k : Fin (q + 1), β ^ ((1 : ℝ) - k) * (W k).onTorus U) -
      β * ∑ e, rho (Vs B σ e * (K.qLocal U e)⁻¹))
  have hl : lapG K W Lc r β (Vs B σ) =
      {x : FreeT K.b (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ r}.indicator
        fun x => Fint (treeExt K.b (K.fineSide Lc) x) := by
    funext x; simp only [lapG, Set.indicator, Set.mem_setOf_eq, Fint]
  have hlog : ∀ V : SU N, absSU V ≤ r → ∃ X : Lie N, ‖X‖ ≤ 2 * r ∧ expSU X = V := fun V hV => by
    have := h.hR.log V (by linarith)
    refine ⟨logSU V, this.2.trans ?_, this.1⟩
    nlinarith [Real.pi_le_four, Real.pi_pos, (Real.sqrt_nonneg _ : 0 ≤ absSU V)]
  have hcont : ContinuousOn (fun A : Fld K Lc => Fint (expField A)) {A | ∀ e, ‖A e‖ ≤ 2 * r} := by
    intro A hA
    have hn := h.box_norm hA
    refine ContinuousAt.continuousWithinAt ?_
    have e : (fun A : Fld K Lc => Fint (expField A)) = fun A =>
        Real.exp (-(∑ k : Fin (q + 1), β ^ ((1 : ℝ) - k) * psiW (W k).toLocalTerms A) -
          β * (phiS K W B σ A - psiW (W 0).toLocalTerms A)) := funext fun A => integrand_exp β A
    rw [e]
    refine Real.continuous_exp.continuousAt.comp ?_
    have hs : ContinuousAt (fun A : Fld K Lc =>
        ∑ k : Fin (q + 1), β ^ ((1 : ℝ) - k) * psiW (W k).toLocalTerms A) A :=
      tendsto_finsetSum _ fun k _ => (continuousAt_const.mul (h.hR.psi_smooth k A hn).continuousAt)
    refine (hs.neg).sub (continuousAt_const.mul ?_)
    exact (h.phi_smooth_at hn).continuousAt.sub (h.hR.psi_smooth 0 A hn).continuousAt
  have hA := aesm_free K Lc H h.hr.le (by linarith [h.hR.δ_lt]) hlog Fint hcont
  rw [← hl] at hA
  exact hA.comp_measurePreserving
    (mp_mulRight (fun f : FreeT K.b (K.fineSide Lc) => U0 K Ustar B σ f.1))

end YMFlow.M2.Proofs.FixedField.S1
