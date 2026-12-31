module

public import SigmaModel.Proofs.Stiff.LocalMinimum.Force
public import SigmaModel.Proofs.Stiff.LocalMinimum.Uncut

/-!
# Uniform constants for the regular coordinate box
ConditionalLocalMinimum, P2:L2523–2536.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact Stiff CompactForce
open scoped Matrix

noncomputable section

private theorem absorb_distance {B r l : ℝ} (hB : 0 < B) (hr : 0 < r) (hl : 0 ≤ l) :
    (B+1)*Real.exp (-r*l)*(1+l) ≤ (B+1)*(1+2/r)*Real.exp (-(r/2)*l) := by
  have hh : 1+l ≤ (1+2/r)*Real.exp (r/2*l) := by
    have he := Real.add_one_le_exp (r/2*l)
    have h₁ := Real.one_le_exp_iff.mpr (show 0 ≤ r/2*l by positivity)
    have h₂ : l ≤ (2/r)*Real.exp (r/2*l) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    linarith
  calc
    _ ≤ ((B+1)*Real.exp (-r*l)) * ((1+2/r)*Real.exp (r/2*l)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (B+1)*(1+2/r)*Real.exp (-r*l + r/2*l) := by rw [Real.exp_add]; ring
    _ = _ := by rw [show -r*l + r/2*l = -(r/2)*l by ring]

theorem uniform_uncut {d L : ℕ} (hd : 2 ≤ d)
    {c B a r M M' : ℝ} (hB : 0 < B) (ha : 0 < a) (hr : 0 < r) (hM : 0 < M) :
    ∃ P J τ₀ : ℝ, 0 < P ∧ 0 < J ∧ 0 < τ₀ ∧
      ∀ (g : Grid) (D : ConditionalData g d), g.Legal → g.L = L → IsBump D.φ →
        D.Precision c B a → IsQuadratic c B r D.incoming.K →
        0 < D.tests.τ → D.tests.τ ≤ τ₀ →
        ∀ p, Pred.StepRegular D.tests.τ r D.b (fun _ => M) M' p D.incoming.U D.incoming.K →
        ∀ V ∈ chart (2*D.tests.τ), ∀ T : Config g.X (d+1),
          (∀ x, (T x : Amb (d+1)) = D.pred V x) →
          (∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖) →
          (∀ Y, ∑ x, g.Q D.φ Y x = 1) →
          (∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ D.tests.τ/16) →
            ∃ q : Config g.X (d+1), (∀ x, (q x : Amb (d+1)) = movingChart z x) ∧
              q ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ q Y ≠ 0) →
          UncutData D.φ T V D.incoming.K D.incoming.U D.tests.τ P (r/8) J := by
  obtain ⟨C, hC, hpred⟩ := weighted_prediction (a := a) hB (s := a/8) (by positivity) (by linarith)
  obtain ⟨H, hH, hmaj⟩ := majorant_uniform (s := a/8) (by positivity)
  obtain ⟨S, hS, hsum⟩ := CompactMinimumComparison.fine_exp_mass (c := r/2)
    (by positivity) L
  obtain ⟨J, hJ, hj⟩ := uniform_remainder_jets (M' := M') (by omega : 3 ≤ d+1) hr hM
  let P := 1 + C*H^2 + 2*C*H + (B+1)*(1+2/r)*(1+S)
  let τ₀ := min (1/4) (8*(P+1))⁻¹
  have hP : 1 ≤ P := by
    dsimp [P]
    have : 0 ≤ C*H^2 + 2*C*H + (B+1)*(1+2/r)*(1+S) := by positivity
    linarith
  refine ⟨P, J, τ₀, (by linarith), hJ, (by dsimp [τ₀]; positivity), ?_⟩
  intro g D hg hgL hφ hprecision hK hτ hτ₀ p hstep V hV T hT hp hrow hdomain
  let τ := D.tests.τ
  have hτ₁ : 2*τ ≤ 1 := by linarith [hτ₀.trans (min_le_left (1/4 : ℝ) (8*(P+1))⁻¹)]
  have hsmall : (P+1)^2*(2*τ)^2 ≤ 1/2 := by
    have h := hτ₀.trans (min_le_right (1/4 : ℝ) (8*(P+1))⁻¹)
    have h' := (le_inv_mul_iff₀ (show 0 < 8*(P+1) by positivity)).mp
      (show τ ≤ (8*(P+1))⁻¹ * 1 by simpa using h)
    have hh : (P+1)*(2*τ) ≤ 1/4 := by linarith
    have hh' := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow] at hh'
    norm_num at hh' ⊢
    linarith
  have hlocal (x : g.X) := hpred g D.φ D.incoming.K hprecision.2.2.2.2.1
    hprecision.2.2.2.2.2 (d+1) V x x
  have hmain (x : g.X) : g.majorant (a/8) V x ≤ H * (2*τ) :=
    hmaj g (d+1) V (2*τ) (by positivity) (fun e => (hV e).le) x
  have hnear (x : g.X) : ‖(T x : Amb (d+1)) - V (g.index x)‖ ≤ (C*H)*(2*τ) := by
    rw [hT]
    have hh := (hlocal x).1
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hmain x) hC.le).trans_eq (by ring))
  have hnoise : NoiseData g D.φ T V (2*τ) P := by
    refine ⟨by positivity, hτ₁, hP, hφ, hrow, fun x => (hnear x).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [P]
    have : 0 ≤ C*H^2 + (B+1)*(1+2/r)*(1+S) := by positivity
    nlinarith
  have hrad (x : g.X) : |‖g.predict D.φ D.incoming.K V x‖ - 1| ≤ P*(2*τ)^2 := by
    have hh := (hlocal x).2
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one] at hh
    refine hh.trans ?_
    calc
      _ ≤ C*(H*(2*τ))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (CompactLocalCentres.majorant_nonneg g _ V x) (hmain x) 2) hC.le
      _ = (C*H^2)*(2*τ)^2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [P]
        have : 0 ≤ 2*C*H + (B+1)*(1+2/r)*(1+S) := by positivity
        linarith
  have ha' (x y : g.X) :
      |g.A D.φ D.incoming.K x y| ≤ (B+1)*Real.exp (-r*siteDist (g.index x) (g.index y)) :=
    CompactMinimumComparison.A_entry hφ hg _ hB.le hr.le
      (fun i j => (hK.2.2.2 i j).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (siteDist i j)])) hB.le)) x y
  let D₁ := (B+1)*(1+2/r)
  have hentry (x y : g.X) :
      |g.A D.φ D.incoming.K x y| * (1 + siteDist (g.index x) (g.index y) : ℝ) ≤
        D₁*Real.exp (-(r/2)*siteDist (g.index x) (g.index y)) :=
    (mul_le_mul_of_nonneg_right (ha' x y) (by positivity)).trans
      (absorb_distance hB hr (Nat.cast_nonneg _))
  have hle : D₁*(1+S) ≤ P := by
    dsimp [P, D₁]
    have : 0 ≤ C*H^2 + 2*C*H := by positivity
    linarith
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  have hquad : QuadraticData g (g.A D.φ D.incoming.K) T
      (g.predict D.φ D.incoming.K V) (2*τ) P (r/8) := by
    refine ⟨by positivity, hτ₁, hP, hprecision.1, ?_, hrad, ?_, ?_, ?_⟩
    · intro x
      rw [hT, ConditionalData.pred, Grid.T, hat, smul_smul,
        mul_inv_cancel₀ (by linarith [hp x]), one_smul]
    · intro x y
      have hxy := chord_dist (q := V) (fun e => (hV e).le) (g.index y) (g.index x)
      rw [Bg.PathGeometry.dist_comm (g.index y) (g.index x)] at hxy
      have hx := hnear x
      have hy := hnear y
      rw [norm_sub_rev (T y : Amb (d+1))] at hy
      have h := norm_sub_le_norm_sub_add_norm_sub (T x : Amb (d+1))
        (V (g.index x) : Amb (d+1)) (T y : Amb (d+1))
      have h' := norm_sub_le_norm_sub_add_norm_sub (V (g.index x) : Amb (d+1))
        (V (g.index y) : Amb (d+1)) (T y : Amb (d+1))
      have hP' : 1+2*C*H ≤ P := by
        dsimp [P]
        have : 0 ≤ C*H^2 + D₁*(1+S) := by positivity
        dsimp [D₁] at this
        linarith
      have hh := mul_le_mul_of_nonneg_right hP' (show 0 ≤ 2*τ by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hP (show 0 ≤
        (2*τ)*(siteDist (g.index x) (g.index y) : ℝ) by positivity)]
    · intro x
      refine (Finset.sum_le_sum fun y _ => hentry x y).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hsum g hg hgL (g.index x)) hD₁).trans ?_
      exact (le_add_of_nonneg_left hD₁ : D₁*S ≤ D₁ + D₁*S).trans
        ((by ring : D₁ + D₁*S = D₁*(1+S)) ▸ hle)
    · intro x y
      refine (hentry x y).trans (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity))
      · exact (le_mul_of_one_le_right hD₁ (by linarith : 1 ≤ 1 + S)).trans hle
      · rw [Real.exp_le_exp]
        nlinarith [Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) (g.index y))]
  obtain ⟨hreg, _⟩ := step_remainder_regular hτ hr hM hstep
  exact ⟨hquad, hnoise, hsmall, hK.1, hprecision.2.2.2.1, hdomain,
    fun q hq => (CompactQuartic.smooth_at_config hreg.1 hq).of_le (by simp),
    hj g.fine τ D.b p D.incoming.U D.incoming.K hτ (by linarith) hstep⟩

end

end SigmaModel.ConditionalLocalMinimum

