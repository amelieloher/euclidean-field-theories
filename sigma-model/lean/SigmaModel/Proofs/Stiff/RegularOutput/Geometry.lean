module

public import SigmaModel.Statements.Stiff.RegularParts
public import SigmaModel.Proofs.Stiff.Taylor.Geometry
import SigmaModel.Proofs.Stiff.FrameTransport.Main
import SigmaModel.Proofs.Stiff.Interpolation.Geometry
import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Geometry for RegularOutput
The residual support lies in the smaller chart, P2:L2481.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor

namespace SigmaModel.RegularOutput

private theorem centre_close {g : Grid} {d j : ℕ} {D : ConditionalData g d}
    {Cc ac : ℝ} {Ader : ℕ → ℝ} {Sstar : Config g.Y (d+1) → Config g.X (d+1)}
    (hC : CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen
      D.tests.δ D.tests.σ Cc ac Ader j Sstar D.centres)
    (hCc : 0 < Cc) (hac : 0 < ac) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (hσ : D.tests.σ ≤ D.tests.τ / 256)
    (hsmall : Cc * (8 * CompactMargins.expMass ac + (8 * CompactMargins.expMass ac)^2)
      * D.tests.τ ≤ 1 / 128)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ)) (x : g.X) :
    ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2 * D.tests.σ < D.tests.τ / 32 := by
  let τ := D.tests.τ
  let m := 8 * CompactMargins.expMass ac
  let u := g.majorant ac V x
  have hm : 0 < m := by
    dsimp [m]
    exact mul_pos (by norm_num) (CompactMargins.expMass_pos hac)
  have hu0 : 0 ≤ u := by
    dsimp [u, Grid.majorant]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hu : u ≤ m * τ := (ConditionalInterpolation.majorant_le hac hτ.le hV x).trans_eq
    (by dsimp [m, τ]; ring)
  have hV4 : V ∈ chart (4 * τ) := fun e => (hV e).trans_le (by linarith)
  have hbound :
      ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ ≤ Cc * (τ^2 * u + u^2) :=
    (hC.2.2.2.2 V hV4 x).2.2
  have hpower : τ^2 * u ≤ τ * (m * τ) := by
    have hτsq : τ^2 ≤ τ := by
      nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
    exact mul_le_mul hτsq hu hu0 hτ.le
  have hsq := pow_le_pow_left₀ hu0 hu 2
  calc
    _ ≤ Cc * (τ * (m * τ) + (m * τ)^2) + 2 * D.tests.σ :=
      add_le_add (hbound.trans (mul_le_mul_of_nonneg_left (add_le_add hpower hsq) hCc.le)) le_rfl
    _ = (Cc * (m + m^2) * τ) * τ + 2 * D.tests.σ := by ring
    _ ≤ (1 / 128) * τ + 2 * (τ / 256) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hsmall hτ.le)
        (mul_le_mul_of_nonneg_left hσ (by norm_num))
    _ < τ / 32 := by change 0 < τ at hτ; linarith

private theorem residual_support {K : Consts} {d : ℕ} (G : Geo K d)
    (hclose : ∀ x, ‖(G.D.centres G.V x : Amb (d+1)) - G.D.pred G.V x‖ +
      2 * G.D.tests.σ < G.τ / 32)
    (q : Config G.g.X (d+1))
    (hq : ∀ x, residualChord q (G.D.centres G.V) x ≤ 2 * G.D.tests.σ) :
    q ∈ chart (G.τ / 2) ∧ ∀ Y, 1 / 2 < ‖G.g.mean G.D.φ q Y‖ := by
  have hnear (x : G.g.X) : ‖(q x : Amb (d+1)) - G.D.pred G.V x‖ < G.τ / 32 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1))
      (G.D.centres G.V x : Amb (d+1)) (G.D.pred G.V x)
    exact h.trans_lt ((add_le_add (hq x) le_rfl).trans_lt
      ((add_comm _ _).trans_lt (hclose x)))
  refine ⟨fun e => ?_, fun Y => ?_⟩
  · have hd := G.pred_step e.1 e.2
    change ‖G.D.pred G.V e.tip - G.D.pred G.V e.1‖ ≤ G.τ / 8 at hd
    rw [norm_sub_rev] at hd
    have hx := hnear e.1
    have hy := hnear e.tip
    rw [norm_sub_rev] at hy
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb (d+1))
      (G.D.pred G.V e.1) (q e.tip : Amb (d+1))
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (G.D.pred G.V e.1)
      (G.D.pred G.V e.tip) (q e.tip : Amb (d+1))
    have hτ := G.τ_pos
    unfold chord
    linarith
  · have hbound : ‖G.g.mean G.D.φ q Y - (G.V Y : Amb (d+1))‖ ≤
        G.τ / 32 + 4 * (G.τ * (K.B * K.S)) := by
      apply CompactMargins.mean_sub_le G.legal G.L10 G.bump
      intro x hx
      rw [← hx]
      have h := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1)) (G.D.pred G.V x)
        (G.V (G.g.index x) : Amb (d+1))
      exact h.trans (by linarith [hnear x, G.pred_near x])
    have hd := norm_sub_norm_le (G.V Y : Amb (d+1)) (G.g.mean G.D.φ q Y)
    rw [norm_sub_rev, ConditionalTaylor.norm_spin] at hd
    linarith [G.τ_le, G.τ_BS]

/-- Uniform radii and side threshold for the residual support in P2:L2481. -/
theorem support_bounds {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ {Cc ac : ℝ}, 0 < Cc → 0 < ac →
      ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
      ∀ {g : Grid} {d j : ℕ} {c : ℝ} {D : ConditionalData g d}
        {Ader : ℕ → ℝ} {Sstar : Config g.Y (d+1) → Config g.X (d+1)},
        g.L = L → g.Legal → IsBump D.φ → D.Precision c B a →
        CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen
          D.tests.δ D.tests.σ Cc ac Ader j Sstar D.centres →
        ConditionalRadii D.tests τ₀ σ₀ →
        ∀ V ∈ chart (2 * D.tests.τ),
          (∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32) ∧
          ∀ q : Config g.X (d+1), (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) →
            q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 1/2 < ‖g.mean D.φ q Y‖ := by
  obtain ⟨S, _, hmom⟩ := CompactForce.radial_moment (a / 2) (by positivity) 2
  let BS := B * max 1 S
  refine ⟨max 10 ⌈48 * BS⌉₊, le_max_left _ _, ?_⟩
  intro L hL Cc ac hCc hac
  let m := 8 * CompactMargins.expMass ac
  let Z := 16 + 128 * BS + 128 * BS^2
  have hm : 0 < m := mul_pos (by norm_num) (CompactMargins.expMass_pos hac)
  have hBS : 0 < BS := mul_pos hB (zero_lt_one.trans_le (le_max_left _ _))
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hZ1 : 1 < Z := by dsimp [Z]; nlinarith [sq_nonneg BS]
  have hF : 0 < 128 * (Cc * (m + m^2)) := by positivity
  refine ⟨min Z⁻¹ (128 * (Cc * (m + m^2)))⁻¹, 1/256,
    lt_min (inv_pos.mpr hZ) (inv_pos.mpr hF),
    (min_le_left _ _).trans_lt (inv_lt_one_of_one_lt₀ hZ1), by norm_num, by norm_num, ?_⟩
  intro g d j c D Ader Sstar hgL hg hφ hprec hC hrad V hV
  obtain ⟨hτ, hτ0, _, hσ, -, -⟩ := hrad
  have hτ1 : D.tests.τ ≤ 1 :=
    hτ0.trans ((min_le_left _ _).trans (inv_lt_one_of_one_lt₀ hZ1).le)
  have hsmall : Cc * (m + m^2) * D.tests.τ ≤ 1 / 128 := by
    have h := mul_le_mul_of_nonneg_right (hτ0.trans (min_le_right _ _)) hF.le
    rw [inv_mul_cancel₀ hF.ne'] at h
    nlinarith only [h]
  have hclose := centre_close hC hCc hac hτ hτ1 (by linarith only [hσ]) hsmall (V := V) hV
  have hV8 : V ∈ chart (8 * D.tests.τ) := fun e => (hV e).trans_le (by linarith)
  obtain ⟨T, hT, -⟩ := hC.1 V hV8
  obtain ⟨E, hE⟩ := ConditionalFrameTransport.exists_isFrame (d := d)
    (T := D.pred V) fun x => by
      change ‖g.T D.φ D.incoming.K V x‖ = 1
      rw [← hT x, ConditionalTaylor.norm_spin]
  let K : Consts :=
    ⟨B, a, max 1 S, 0, D.trunc, hB, ha, le_max_left _ _, le_rfl,
      by positivity, by norm_num, fun R _ x => (hmom R x).trans (le_max_right _ _)⟩
  have hgrad : 48 * K.B * K.S ≤ g.L := by
    change 48 * B * max 1 S ≤ g.L
    rw [mul_assoc, hgL]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 10 ⌈48 * BS⌉₊).trans hL)
  have hZτ : D.tests.τ * Z ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (hτ0.trans (min_le_left _ _)) hZ.le
    simpa only [inv_mul_cancel₀ hZ.ne'] using h
  let G : Geo K d :=
    ⟨g, D, V, E, hg, hgL ▸ (le_max_left 10 ⌈48 * BS⌉₊).trans hL, hgrad, hφ, rfl,
      hτ, hZτ, hprec.2.2.2.2.1, hprec.2.2.2.2.2, hV, hE⟩
  exact ⟨hclose, residual_support G hclose⟩

end SigmaModel.RegularOutput
