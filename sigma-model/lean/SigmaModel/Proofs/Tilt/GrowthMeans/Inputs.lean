module

public import SigmaModel.Proofs.Tilt.GrowthMeans.FixedData
public import SigmaModel.Proofs.Stiff.Taylor.Proof
public import SigmaModel.Proofs.Compact.GridFacts.Partition
public import SigmaModel.Proofs.Grad.Assembled.Closed.GradLocalTaylor
public import SigmaModel.Proofs.Grad.CoordinateMoments.Proof

/-!
# The regular inputs of TiltGrowthMeans at one coarse field, P2:L2500–2518, L3096–3139

The inverse estimates, the chart of the truncated spins and the coordinate moments, collected with
one order of constants: they precede the noise radius of the rules.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff Grad
open scoped RealInnerProductSpace ENNReal NNReal

/-- The regular inputs, with constants in the order of their sources. -/
theorem exists_regular_inputs (h₁ : ConditionalInverse.Stmt) {d : ℕ} (hd : 2 ≤ d)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {c B a vh csp : ℝ} (hc : 0 < c) (hB : 0 < B) (ha : 0 < a)
    (hvh : 0 < vh) (hcsp : 0 < csp)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ M0 M' p Cc ac : ℝ, 0 < M0 → 0 < M' → 0 < p → 0 < Cc →
    0 < ac →
    ∃ cstar Cstar α τ₀ σ₀ C1 Cr Cm : ℝ, 0 < cstar ∧ 0 < α ∧ α ≤ a/4 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
      0 < σ₀ ∧ 0 < C1 ∧ 0 < Cr ∧ 0 < Cm ∧
    ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
    ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2)
      (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
    ∃ b₀ : ℝ, ∃ N₀ : ℕ, ∃ Cp cp : ℝ≥0 → ℝ, 1 ≤ b₀ ∧ (∀ q, 0 < Cp q ∧ 0 < cp q) ∧
    ∀ (g : Grid), g.L = L → ∀ (b : ℝ) (I : Incoming g (d+1))
      (S : Config g.Y (d+1) → Config g.X (d+1))
      (Z : Config g.X (d+1) × Config g.Y (d+1) → ℝ), b₀ ≤ b →
      let W : ConditionalData g d := ⟨φ, tests, b, I, S, Z, trunc, radial, penCut, wallCut⟩
      W.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M0) Ader j →
      ∀ V ∈ chart tests.τ, RegularFacts W V cstar Cstar α C1 Cr Cm N₀ Cp cp := by
  obtain ⟨cstar, Cstar, hcs, hcsa, hCs, Hinv⟩ :=
    h₁ d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rate, hrate, Htay⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  obtain ⟨Bq, hBq, Lq, hLq, Hq⟩ := CompactGridPartition.proof φ hφ
  obtain ⟨Li, hLi, Hinv⟩ := Hinv csp hcsp
  obtain ⟨Lt, hLt, Htay⟩ := Htay csp hcsp
  refine ⟨max (max Li Lt) (max Lq ⌈8/csp⌉₊),
    hLi.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L hL M0 M' p Cc ac hM0 hM' hp hCc hac
  have hL1 : Li ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : Lt ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : Lq ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL4 : ⌈8/csp⌉₊ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLcsp : 8 ≤ (L : ℝ) * csp := by
    have h1 : 8/csp ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL4)
    exact (div_le_iff₀ hcsp).mp h1
  have hL2' : 2 ≤ L := le_trans (by omega : 2 ≤ Li) hL1
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨τi, σi, CL', cL', hτi, hτi1, hσi, hσi1, hCL', hcL', Hinv⟩ :=
    Hinv L hL1 hLcsp M0 M' p Cc ac hM0 hM' hp hCc hac
  obtain ⟨Ct', τt, hCt', hτt, hτt1, Htay⟩ := Htay L hL2 hLcsp M0 M' hM0 hM'
  have hBm0 : 0 < max B Cstar := hB.trans_le (le_max_left _ _)
  have hγ : 0 < min c cstar := lt_min hc hcs
  obtain ⟨α₁, c₁, C1, τg, hα₁, hc₁, hC1, hτg, Hg⟩ := GradLocalTaylor.proof d L hd hL2' trunc
    (fun _ => M0) M' p cstar (max B Cstar) (min c cstar) csp hcs hBm0 hγ hcsp
  obtain ⟨α₂, τm, Cm, hα₂, hτm, hCm, Hm⟩ := GradCoordinateMoments.proof_of
    GradLocalTaylor.proof d L hd hL2' trunc (fun _ => M0) M' p
    cstar (max B Cstar) (min c cstar) csp 1 hcs hBm0 hγ hcsp one_pos
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min α₁ (min α₂ (a/4)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hαdef]
    exact lt_min hα₁ (lt_min hα₂ (by positivity))
  have hαg : α ≤ α₁ := hαdef.le.trans (min_le_left _ _)
  have hαm : α ≤ α₂ := hαdef.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαa : α ≤ a/4 := hαdef.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Cr, hCr, Hg⟩ := Hg α hα0 hαg 6 (by norm_num)
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = min (min τi τt) (min τg τm) := ⟨_, rfl⟩
  have hτ₀0 : 0 < τ₀ := by
    rw [hτ₀]
    exact lt_min (lt_min hτi hτt) (lt_min hτg hτm)
  have hτ₀i : τ₀ ≤ τi := hτ₀.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₀t : τ₀ ≤ τt := hτ₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ₀g : τ₀ ≤ τg := hτ₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₀m : τ₀ ≤ τm := hτ₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨cstar, Cstar, α, τ₀, σi, C1, Cr, Cm, hcs, hα0, hαa, hτ₀0, hτ₀i.trans_lt hτi1, hσi,
    hC1, hCr, hCm, fun tests htests hrad penCut wallCut j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨hτ, hτle, hσ, hσle, hδ1, hδ2⟩ := hrad
  have hradi : ConditionalRadii tests τi σi := ⟨hτ, hτle.trans hτ₀i, hσ, hσle, hδ1, hδ2⟩
  obtain ⟨b₂, hb₂, N₀, hN₀, Cp, cp, hCp, Hinv⟩ := Hinv tests htests hradi penCut wallCut
    j Ader Ch ch 1 hCh hch one_pos
  obtain ⟨b₃, hb₃, Hg⟩ := Hg tests.τ hτ (hτle.trans hτ₀g)
  obtain ⟨b₄, hb₄, Hm⟩ := Hm α hα0 hαm tests.τ hτ (hτle.trans hτ₀m)
  refine ⟨b₂ + b₃ + b₄ + (tests.τ^2)⁻¹, N₀, Cp, cp, ?_, hCp,
    fun g hgL b I S Z hb => ?_⟩
  · have : 0 ≤ (tests.τ^2)⁻¹ := by positivity
    linarith
  intro W hI V hV
  have h20 : 0 ≤ (tests.τ^2)⁻¹ := by positivity
  have hbb2 : b₂ ≤ b := by linarith
  have hbb3 : b₃ ≤ b := by linarith
  have hbb4 : b₄ ≤ b := by linarith
  have hbτ : (tests.τ^2)⁻¹ ≤ b := by linarith
  have hV2 : V ∈ chart (2*tests.τ) := fun e => (hV e).trans (by linarith)
  obtain ⟨hpred, hex, hall⟩ :=
    Hinv g hgL W rfl rfl rfl rfl rfl HEq.rfl hbb2 hI V hV2
  obtain ⟨hleg, hbump, -, hprec, hquad, hreg, -⟩ := id hI
  have hQ : ∀ Y, ∑ x, g.Q W.φ Y x = 1 := (Hq g hleg (by rw [hgL]; exact hL3)).2.2.1
  refine ⟨hpred, hex, hQ, fun E hE => ?_⟩
  have F : FrameFacts W V E cstar Cstar 1 N₀ Cp cp := by
    obtain ⟨zstar, -, -, -, hNN, hcoup⟩ := hall E hE
    have h0 := hNN none (by simp)
    dsimp only at h0
    obtain ⟨hpot, -, -, -, hprob, -, hinvb⟩ := h0
    refine ⟨by rw [hgL]; exact hpot, hprob, hinvb, fun m hm => ?_, hcoup⟩
    have h2 := hNN (some m) (by
      rintro i hi
      cases hi
      exact hm)
    dsimp only at h2
    rw [hgL]
    exact h2.1
  have htay := Htay g hgL hleg W hφ rfl hτ (hτle.trans hτ₀t) hbτ hprec hquad p hreg V hV2 E hE
  have hchart : ∀ z, (∀ x, ‖W.q V E z x‖ = 1) ∧
      W.q V E z ∈ ambientChart (chart (W.tests.τ/2)) := fun z =>
    ⟨fun x => htay.1 z x, grad_chart_of_coord _ _ (htay.1 z) (fun q hq => (htay.2.1 z q hq).1)⟩
  have hgL0 : 0 < g.L := by omega
  have hRI : GradRegularInput W (fun _ => M0) M' p cstar (max B Cstar) (min c cstar) csp V E := by
    have hgr : (0 : ℝ) < g.L := by exact_mod_cast hgL0
    refine ⟨hleg, htests, hbump, hreg,
      grad_precision_mono W (min_le_left _ _) (le_max_left _ _)
        (show cstar ≤ a by linarith) hprec,
      grad_quad_mono (min_le_left _ _) (le_max_left _ _) hquad, hbτ, hQ, hchart,
      grad_posDef_of_precision W hc hgL0 hprec, hE, fun y => (hpred y).le, ?_,
      grad_inverseBound_mono le_rfl hCs.le (le_max_right _ _) F.inverse⟩
    exact grad_potential_mono (div_pos hγ (pow_pos hgr 2))
      (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) F.convex
  refine ⟨F, hchart, ?_⟩
  have g1 := Hg g W hgL rfl rfl hbb3 V hV E hRI
  have g2 := Hm g W hgL rfl rfl hbb4 V hV E hRI
  refine ⟨fun x => ?_, fun x => (g2.1 x).2, fun x y u s hu hs => ?_⟩
  · exact_mod_cast g1.2.2.1 x
  · have h := g2.2 x y u s hu hs
    rwa [one_mul] at h

end SigmaModel.TiltGrowthMeans
