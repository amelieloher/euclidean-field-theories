module

public import SigmaModel.Proofs.Stiff.Convexity.Data
public import SigmaModel.Statements.Stiff.Convexity
public import SigmaModel.Proofs.Compact.Covariance.Prediction

/-!
# p.cpt.inverse, p.cpt.convex, u.clk.wall: conditional convexity

`ConditionalConvexity.Stmt`, P2:L2521–2564, from the mixed jet bounds `ConditionalTaylor`.

The convexity constant depends on the fixed data through the jet rate and the history
rate. The radius `τ₀` makes the remainder small against the coercivity `c/L²` of the
precision form and makes the minimiser smaller than `τ/128`. The strength `b₀` makes the
history term small. Then the minimiser of the regular potential is the minimum spin of the
incoming step, so the centres are within `√(kpen δ)/8` of it and every site term is flat
there.
-/

public section

namespace SigmaModel

open Finset MeasureTheory Set SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.ConditionalConvexity
open scoped ENNReal

namespace ConditionalConvexity

/-- A large strength makes an exponentially small quantity smaller than any margin. -/
theorem exists_strength (A : ℝ) {ch e : ℝ} (hch : 0 < ch) (he : 0 < e) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b, b₀ ≤ b → A * Real.exp (-ch * b) ≤ e := by
  refine ⟨max 1 (A/(e * ch)), le_max_left _ _, fun b hb => ?_⟩
  have h1 : A/(e * ch) ≤ b := (le_max_right _ _).trans hb
  rw [div_le_iff₀ (mul_pos he hch)] at h1
  have h2 := Real.add_one_le_exp (ch * b)
  have h3 : A ≤ e * Real.exp (ch * b) := by
    have h4 : e * (ch * b) ≤ e * Real.exp (ch * b) :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    exact h1.trans (le_of_eq_of_le (by ring) h4)
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact h3

/-- The smallness of the remainder and of the minimiser, from a small radius. -/
theorem small_radius {τ CT CL mc rc q : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCT : 0 < CT)
    (hCL : 0 < CL) (hmc : 0 ≤ mc) (hrc : 0 ≤ rc)
    (hε : τ ≤ min (1 / (2 * (mc+1))) (q / (rc+1)) / (CT+1))
    (hC : τ ≤ 1 / (128 * (CL+1))) :
    CT * τ^2 * mc ≤ 1/2 ∧ CT * τ^2 * rc ≤ q ∧ CL * τ^2 ≤ 1/128 := by
  have hτsq : τ^2 ≤ τ := by
    rw [sq]
    exact mul_le_of_le_one_left hτ.le hτ1
  rw [le_div_iff₀ (by linarith)] at hε hC
  have h1 : CT * τ^2 ≤ min (1 / (2 * (mc+1))) (q / (rc+1)) := by
    have h2 := mul_le_mul_of_nonneg_left hτsq hCT.le
    exact h2.trans (le_trans (by nlinarith only [hτ]) hε)
  have h0 : 0 ≤ CT * τ^2 := mul_nonneg hCT.le (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have h3 := h1.trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith only [h3, h0, hmc]
  · have h3 := h1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith only [h3, h0, hrc]
  · have h2 := mul_le_mul_of_nonneg_left hτsq hCL.le
    nlinarith only [h2, hC, hτ]

/-- The smallness of the history term. -/
theorem small_history {η mc rc q : ℝ} (hη : 0 ≤ η) (hmc : 0 ≤ mc) (hrc : 0 ≤ rc)
    (h : η ≤ min (1 / (2 * (mc+1))) (q / (rc+1))) : η * mc ≤ 1/2 ∧ η * rc ≤ q := by
  constructor
  · have h3 := h.trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith only [h3, hη, hmc]
  · have h3 := h.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith only [h3, hη, hrc]

end ConditionalConvexity

/-- p.cpt.inverse/convex from the jet bounds of the remainder. -/
theorem ConditionalConvexity.proof_of (hT : ConditionalTaylor.Stmt) :
    ConditionalConvexity.Stmt := by
  intro d hd φ _ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rate, hrate, hT⟩ := hT d hd c B a hc hB ha trunc
  have hr : 0 < min rate vh := lt_min hrate hvh
  obtain ⟨cstar, hcs, hcc4, hca, hcr⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ c/4 ∧ s ≤ a ∧
      s ≤ min rate vh / 8 :=
    ⟨min (min (c/4) a) (min rate vh / 8), lt_min (lt_min (by linarith) ha) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  refine ⟨cstar, B+1, hcs, by linarith, fun csp hcsp => ?_⟩
  obtain ⟨L₀, hL₀, hT⟩ := hT csp hcsp
  refine ⟨L₀, hL₀, fun L hL h8 M M' p Cc ac hM hM' _ _ _ => ?_⟩
  obtain ⟨CT, τT, hCT, hτT, _, hT⟩ := hT L hL h8 M M' hM hM'
  obtain ⟨_, τp, _, hτp, hpred⟩ :=
    CompactPredictionTransfer.proof (d+1) (by omega) a B ha hB
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = cstar / (L : ℝ)^2 := ⟨_, rfl⟩
  have hγ : 0 < γ := hγdef ▸ div_pos hcs (pow_pos hL0 2)
  have hrr : 0 < euclidRate (cstar / (L : ℝ)^2) (cstar / L) (B+1) :=
    lt_min (div_pos hcs hL0) (Real.sqrt_pos.mpr
      (div_pos (div_pos hcs (pow_pos hL0 2)) (by linarith)))
  obtain ⟨S1, hS1, hsum⟩ := CompactLocalCentres.exp_siteDist_sum hrr
  have hS10 : 0 < S1 := by linarith
  obtain ⟨CL₁, hCL₁def⟩ : ∃ C : ℝ, C = 2 / (cstar / (L : ℝ)^2) * S1 * CT := ⟨_, rfl⟩
  have hCL₁ : 0 < CL₁ := hCL₁def ▸
    mul_pos (mul_pos (div_pos two_pos (div_pos hcs (pow_pos hL0 2))) hS10) hCT
  have hmc : 0 ≤ momentConst L (min rate vh) := momentConst_nonneg L _
  have hrc : 0 ≤ ((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (min rate vh) :=
    mul_nonneg (sq_nonneg _) (latticeExpSum_nonneg _)
  obtain ⟨ε₀, hε₀def⟩ : ∃ e : ℝ, e = min (1 / (2 * (momentConst L (min rate vh) + 1)))
      (c / (L : ℝ)^2 / 4 /
        (((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (min rate vh) + 1)) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := hε₀def ▸ lt_min (div_pos one_pos (by linarith))
    (div_pos (div_pos (div_pos hc (pow_pos hL0 2)) (by norm_num)) (by linarith))
  obtain ⟨τ₀, hτ₀, hτ₀T, hτ₀p, hτ₀h, hτ₀e, hτ₀C⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ τT ∧ t ≤ τp/2 ∧
      t ≤ 1/2 ∧ t ≤ ε₀/(CT+1) ∧ t ≤ 1/(128*(CL₁+1)) :=
    ⟨min τT (min (τp/2) (min (1/2) (min (ε₀/(CT+1)) (1/(128*(CL₁+1)))))),
      lt_min hτT (lt_min (by linarith) (lt_min (by norm_num)
        (lt_min (div_pos hε₀ (by linarith)) (div_pos one_pos (by linarith))))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hKt : 0 < 4/γ * (S1/γ + (d : ℝ) * S1 + 2) := by
    have h1 := div_pos hS10 hγ
    have h2 : 0 ≤ (d : ℝ) * S1 := mul_nonneg (Nat.cast_nonneg _) hS10.le
    exact mul_pos (div_pos (by norm_num) hγ) (by linarith)
  obtain ⟨CL, hCL, hCL1⟩ : ∃ C : ℝ, 2 ≤ C ∧ CL₁ ≤ C :=
    ⟨max 2 CL₁, le_max_left _ _, le_max_right _ _⟩
  refine ⟨τ₀, 1/200, CL, 1 / (2 * (4/γ * (S1/γ + (d : ℝ) * S1 + 2))), hτ₀,
    by linarith, by norm_num, by norm_num, by linarith,
    div_pos one_pos (mul_pos two_pos hKt), ?_⟩
  intro tests hValid hRad penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨hτ, hτle, _, hσ, _, hkδ⟩ := hRad
  have hτ1 : tests.τ < 1 := by linarith
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := siteSpin_bounds (d := d) trunc hτ hτ1
  obtain ⟨b₀, hb₀, hbig⟩ := exists_strength (Ch * (K₁^2 + K₂ + K₁)) hch
    (lt_min hε₀ one_pos)
  refine ⟨b₀, hb₀, 1, le_rfl, ?_⟩
  intro g hgL D hDφ hDt hDtr _ _ _ hbD hInput V hV
  obtain ⟨hg, hbump, _, hPrec, hQuad, hReg, hτb, ⟨Sstar, hcc⟩, hHist⟩ := hInput
  subst hDt hDφ hgL
  have hpredx : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖ := fun x =>
    (hpred g D.φ D.incoming.K hg hPrec.2.2.2.2.1 hPrec.2.2.2.2.2 (2 * D.tests.τ)
      (by linarith) (by linarith) V (fun e => (hV e).le) x 0).2.1
  have hne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0 := by
    intro x h0
    have h1 := hpredx x
    rw [h0, norm_zero] at h1
    linarith
  have hnorm : ∀ x, ‖D.pred V x‖ = 1 := by
    intro x
    change ‖‖g.predict D.φ D.incoming.K V x‖⁻¹ • g.predict D.φ D.incoming.K V x‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]
  refine ⟨hpredx, ?_, fun E hE => ?_⟩
  · choose e he using fun x => exists_isometry_perp (D.pred V x) (hnorm x)
    exact ⟨fun x => e x, fun x => ⟨hnorm x, ⟨e x, rfl⟩, he x⟩⟩
  have hTay := hT g rfl hg D hbump hDtr hτ (hτle.trans hτ₀T) hτb hPrec hQuad p hReg V hV
  have hsm := small_radius hτ (by linarith) hCT hCL₁ hmc hrc
    (hε₀def ▸ hτle.trans hτ₀e) (hτle.trans hτ₀C)
  have hA : 0 ≤ Ch * (K₁^2 + K₂ + K₁) :=
    mul_nonneg hCh.le (by nlinarith only [sq_nonneg K₁, hK₁, hK₂])
  have hη : Ch * Real.exp (-ch * D.b) * (K₁^2 + K₂ + K₁) ≤ min ε₀ 1 := by
    refine le_of_eq_of_le ?_ (hbig D.b hbD)
    ring
  have hηs := small_history (η := Ch * Real.exp (-ch * D.b) * (K₁^2 + K₂ + K₁))
    (le_of_le_of_eq (mul_nonneg hA (Real.exp_pos (-ch * D.b)).le) (by ring)) hmc hrc
    (hε₀def ▸ hη.trans (min_le_left _ _))
  have key := data_conclusion hg D V (S1 := S1) (CL := CL) hc hB hr hvh hCT hcs hcr hca hcc4
    hne hτ hτ1 hReg hTay hPrec hS1
    (by
      intro y
      refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) (hsum g.fine y)
      rw [Bg.PathGeometry.dist_comm]
      rfl)
    (hCL₁def ▸ hsm.2.2) hsm.1 hsm.2.1 hCh (hb₀.trans hbD) hηs.1 hηs.2
    (hη.trans (min_le_right _ _)) hK₁ hK₂ (hDtr ▸ hK) hHist hV hcc hValid hσ hkδ hCL
    (hCL₁def ▸ hCL1) E hE
  subst hγdef
  exact key

end SigmaModel
