module

public import YMFlow.M2.Proofs.LaplaceAsymp.Hyp2
public import YMFlow.M2.Proofs.LaplaceAsymp.Hess0
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Torus.Torus14

/-!
# The hypotheses of the Laplace estimate (3): coercivity of `Y^s` on the region `S_s`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset Metric

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem bound_logJ (G : HaarChart N) {ρ : ℝ} (hρ : ρ < G.r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : Lie N, ‖X‖ ≤ ρ → Real.log (G.J X / G.J 0) ≤ M := by
  have hpos : ∀ X ∈ closedBall (0 : Lie N) ρ, 0 < G.J X := fun X hX =>
    G.J_pos X (closedBall_subset_ball hρ hX)
  have h0 : 0 < G.J 0 := G.J_pos 0 (mem_ball_self G.r_pos)
  have hc : ContinuousOn (fun X => Real.log (G.J X / G.J 0)) (closedBall 0 ρ) :=
    ((Lib.SUChart.continuousOn_J G hρ).div_const _).log fun X hX => (div_pos (hpos X hX) h0).ne'
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Lie N) ρ).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun X hX => ?_⟩
  have := hM X (mem_closedBall_zero_iff.2 hX)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

theorem sum_norm_smul_emb_sq {b : ℕ} {L : ℕ+} (s : ℝ) (z : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    ∑ e, ‖(s • (emb z : Field (Torus L) (Lie N))) e‖ ^ 2 = (s * ‖z‖) ^ 2 := by
  rw [sum_free (b := b) _ fun e he => by simp [emb_tree z e he]]
  simp only [Pi.smul_apply, emb_free, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← mul_sum, sum_norm_coordE_sq]

/-- **Coercivity of `Y^s` on `S_s`**, uniformly in `|B| ≤ r₀`, from the coercivity of `Φ`. -/
theorem coer_hyp (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) {c₁ C ε₀ ε₁ r₀ s₁ rF : ℝ} (hc₁ : 0 < c₁) (hε₁ : 0 < ε₁)
    (hcoer : ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * ε₀) → (∀ f, ‖B f‖ ≤ 2 * ε₀) →
        c₁ * ∑ e, ‖A e‖ ^ 2 - C * (⨆ f, ‖B f‖) * Real.sqrt (∑ e, ‖A e‖ ^ 2) ≤
          torusPhi K (W 0) (expField A) (expField B))
    (hε : ε₁ ≤ ε₀) (hr₀ : 0 ≤ r₀) (hs₁ : s₁ * r₀ ≤ 2 * ε₀)
    (hW : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide Lc)) (Lie N)), ‖A‖ < rF →
      ContinuousAt (fun A => (W h).onTorus (expField A)) A)
    (hrF : 2 * ε₁ < rF) (hJ : 2 * ε₁ < G.r) :
    ∃ C₀ : ℝ, ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) → ∀ s, 0 < s → s ≤ s₁ → s ≤ 1 →
      ∀ z ∈ regionSs K.b (K.fineSide Lc) N ε₁ s, c₁ / 2 * ‖z‖ ^ 2 - C₀ ≤ torusYs K W G s (emb z) B := by
  choose MW hMW0 hMW using fun h => Lib.Torus.bound_onTorus (W h).toLocalTerms (K.fineSide Lc) (hW h) hrF
  obtain ⟨ML, hML0, hML⟩ := bound_logJ G hJ
  set D := (|C| * r₀) ^ 2 / (2 * c₁) with hDdef
  have hD : D * (2 * c₁) = (|C| * r₀) ^ 2 := by rw [hDdef]; field_simp
  set CW := ∑ h, MW h
  set nF : ℝ := (Fintype.card (FreeT K.b (K.fineSide Lc)) : ℝ)
  refine ⟨D + CW + nF * ML, fun B hB s hs0 hss₁ hs1 z hz => ?_⟩
  set A : Field (Torus (K.fineSide Lc)) (Lie N) := s • emb z with hAdef
  have hAf : ∀ e, ‖A e‖ ≤ 2 * ε₁ := by
    intro e
    by_cases he : inTreeT K.b e
    · simp only [hAdef, Pi.smul_apply, emb_tree z e he, smul_zero, norm_zero]; linarith
    · have := (hz ⟨e, he⟩).1
      simpa only [hAdef, Pi.smul_apply, emb_free z ⟨e, he⟩] using this
  have hAn : ‖A‖ ≤ 2 * ε₁ := (pi_norm_le_iff_of_nonneg (by linarith)).2 hAf
  have hAt : ∀ e, inTreeT K.b e → A e = 0 := fun e he => by
    simp only [hAdef, Pi.smul_apply, emb_tree z e he, smul_zero]
  have hBs : ∀ f, ‖(s • B) f‖ ≤ s * r₀ := fun f => by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left (hB f) hs0.le
  have hsr : s * r₀ ≤ 2 * ε₀ := (mul_le_mul_of_nonneg_right hss₁ hr₀).trans hs₁
  have hPhi := hcoer A (s • B) hAt (fun e => (hAf e).trans (by linarith))
    (fun f => (hBs f).trans hsr)
  have hsum : ∑ e, ‖A e‖ ^ 2 = (s * ‖z‖) ^ 2 := sum_norm_smul_emb_sq s z
  rw [hsum, Real.sqrt_sq (by positivity)] at hPhi
  have hsup0 : 0 ≤ ⨆ f, ‖(s • B) f‖ := Real.iSup_nonneg fun f => norm_nonneg _
  have hsup : (⨆ f, ‖(s • B) f‖) ≤ s * r₀ := Real.iSup_le hBs (by positivity)
  have hCs : C * (⨆ f, ‖(s • B) f‖) * (s * ‖z‖) ≤ |C| * (s * r₀) * (s * ‖z‖) := by
    have h1 : C * (⨆ f, ‖(s • B) f‖) ≤ |C| * (s * r₀) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hsup0).trans
        (mul_le_mul_of_nonneg_left hsup (abs_nonneg C))
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hPhi2 : s ^ 2 * (c₁ * ‖z‖ ^ 2 - |C| * r₀ * ‖z‖) ≤
      torusPhi K (W 0) (expField A) (expField (s • B)) := by
    have : s ^ 2 * (c₁ * ‖z‖ ^ 2 - |C| * r₀ * ‖z‖) =
      c₁ * (s * ‖z‖) ^ 2 - |C| * (s * r₀) * (s * ‖z‖) := by ring
    linarith
  have hPhi3 : c₁ / 2 * ‖z‖ ^ 2 - D ≤ s⁻¹ ^ 2 * torusPhi K (W 0) (expField A) (expField (s • B)) := by
    have h1 : c₁ * ‖z‖ ^ 2 - |C| * r₀ * ‖z‖ ≤
        s⁻¹ ^ 2 * torusPhi K (W 0) (expField A) (expField (s • B)) := by
      have h2 := mul_le_mul_of_nonneg_left hPhi2 (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 2)
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0.ne', one_pow, one_mul] at h2
    have h3 : 0 ≤ (c₁ * ‖z‖ - |C| * r₀) ^ 2 := sq_nonneg _
    have h4 : c₁ / 2 * ‖z‖ ^ 2 - D ≤ c₁ * ‖z‖ ^ 2 - |C| * r₀ * ‖z‖ := by
      have h5 : (c₁ / 2 * ‖z‖ ^ 2 - D) * (2 * c₁) ≤ (c₁ * ‖z‖ ^ 2 - |C| * r₀ * ‖z‖) * (2 * c₁) := by
        rw [sub_mul, hD]; nlinarith
      exact le_of_mul_le_mul_right h5 (by positivity)
    linarith
  have hWs : -CW ≤ ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
      s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField A) := by
    have h1 : ∀ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        -MW h ≤ s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField A) := fun h _ => by
      have hp0 : 0 ≤ s ^ (2 * (h : ℕ) - 2) := by positivity
      have hp1 : s ^ (2 * (h : ℕ) - 2) ≤ 1 := pow_le_one₀ hs0.le hs1
      have hb := hMW h A hAn
      have h2 : |s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField A)| ≤ MW h := by
        rw [abs_mul, abs_of_nonneg hp0]
        exact (mul_le_mul hp1 hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (neg_le_neg h2).trans (neg_abs_le _)
    have h2 := sum_le_sum h1
    rw [sum_neg_distrib] at h2
    have h3 : ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), MW h ≤ CW :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun h _ _ => hMW0 h
    linarith
  have hLs : ∑ e : FreeT K.b (K.fineSide Lc), Real.log (G.J ((s • (emb z : Field (Torus (K.fineSide Lc))
      (Lie N))) e.1) / G.J 0) ≤ nF * ML := by
    have h1 := sum_le_sum fun (e : FreeT K.b (K.fineSide Lc)) (_ : e ∈ univ) => hML _ (hAf e.1)
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    exact h1
  have hY : torusYs K W G s (emb z) B = s⁻¹ ^ 2 * torusPhi K (W 0) (expField A) (expField (s • B)) +
      ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField A) -
      ∑ e : FreeT K.b (K.fineSide Lc), Real.log (G.J ((s • (emb z : Field (Torus (K.fineSide Lc))
        (Lie N))) e.1) / G.J 0) := rfl
  rw [hY]
  linarith

end YMFlow.M2.Proofs.LaplaceAsymp
