module

public import YMFlow.M2.Proofs.FixedField.S1.Data

/-!
# l.fixedfield, Step 1: the torus Laplace integral in the scaled coordinates
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology

open YMFlow.Lib.Haar (J0_pos)
open YMFlow.Lib.Resolvent (absSU_inv absSU_mul)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

/-- The support of the integrand lies in the chart of radius `3r`. -/
theorem SigOK.hsupp (h : SigOK K W Ustar B H δ C r r' cH σ) (f : FreeT K.b (K.fineSide Lc)) (x : SU N)
    (hx : absSU (x * U0 K Ustar B σ f.1) ≤ r) : x ∈ expSU '' closedBall (0 : Lie N) (3 * r) := by
  have hU : absSU (U0 K Ustar B σ f.1) ≤ r / 2 := h.hT.half _ h.vs f.1
  have hxa : absSU x ≤ r + r / 2 := by
    have := absSU_mul h.hN (x * U0 K Ustar B σ f.1) (U0 K Ustar B σ f.1)⁻¹
    rw [mul_inv_cancel_right, absSU_inv] at this
    linarith
  have h3 := h.r_le_δ
  have hr := h.hr
  obtain ⟨h1, h2⟩ := h.hR.log x (by linarith)
  refine ⟨logSU x, ?_, h1⟩
  rw [mem_closedBall, dist_zero_right]
  have hpi := Real.pi_le_four
  have : Real.pi / 2 * absSU x ≤ 2 * (r + r / 2) := by
    have h0 : 0 ≤ absSU x := Real.sqrt_nonneg _
    nlinarith
  linarith

/-- The scaled integral `I(σ,s)`. -/
def Iint (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
    (H : HaarChart N) (r σ s : ℝ) : ℝ :=
  ∫ z, (Sf (Rg K Ustar B (3 * r) r) σ s).indicator
    (fun z => Real.exp (-Ysf (F0 K W Ustar B) (F1 K W Ustar B H) (chi K W Ustar B) σ s z)) z

/-- The exponent `E(σ,s) = s^{-2}Φ(U₀(σ),V_σ) + Σ_{h≥1} s^{2h-2} W_h(U₀(σ))`. -/
def Eexp (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
    (σ s : ℝ) : ℝ :=
  (s ^ 2)⁻¹ * torusPhi K (W 0) (U0 K Ustar B σ) (Vs B σ) +
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 2) *
      (W h).onTorus (U0 K Ustar B σ)

theorem SigOK.lap_eq (h : SigOK K W Ustar B H δ C r r' cH σ) {s : ℝ} (hs : 0 < s) :
    laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B σ) =
      s ^ Fintype.card (FreeT K.b (K.fineSide Lc) × LieIdx N) *
        (H.J 0 ^ Fintype.card (FreeT K.b (K.fineSide Lc)) * Real.exp (-Eexp K W Ustar B σ s) *
          Iint K W Ustar B H r σ s) := by
  have h3 := h.r_le_δ
  have hρ : 3 * r < H.r := by linarith [h.hR.δ_lt, h.hR.δ_pos]
  rw [laplaceIntV_eq_scaled K W Lc H hρ hs (Vs B σ) (U0 K Ustar B σ) h.hsupp (h.hmeas _), Iint, Eexp]
  have hI : (∫ z, (Sset K Lc (U0 K Ustar B σ) (3 * r) r s).indicator
      (fun z => Real.exp (-Yexp K W Lc H (Vs B σ) (U0 K Ustar B σ) s z)) z) =
      ∫ z, (Sf (Rg K Ustar B (3 * r) r) σ s).indicator
        (fun z => Real.exp (-Ysf (F0 K W Ustar B) (F1 K W Ustar B H) (chi K W Ustar B) σ s z)) z := by
    simp only [Sf_Rg, Ysf_eq]
  rw [hI, neg_add]
  ring_nf

/-- The logarithm of the torus Laplace integral. -/
theorem SigOK.log_lap (h : SigOK K W Ustar B H δ C r r' cH σ) {s : ℝ} (hs : 0 < s)
    (hI : 0 < Iint K W Ustar B H r σ s) :
    0 < laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B σ) ∧
    Real.log (laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B σ)) =
      Fintype.card (FreeT K.b (K.fineSide Lc) × LieIdx N) * Real.log s +
        Fintype.card (FreeT K.b (K.fineSide Lc)) * Real.log (H.J 0) - Eexp K W Ustar B σ s +
          Real.log (Iint K W Ustar B H r σ s) := by
  have hJ := J0_pos H
  rw [h.lap_eq hs]
  refine ⟨by positivity, ?_⟩
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hI.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
  ring

end YMFlow.M2.Proofs.FixedField.S1
