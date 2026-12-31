module

public import SigmaModel.Statements.Gap.Split
public import SigmaModel.Statements.Stiff.Construction
import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# The residual controls of the chain at three components, P2:L2784–2798, L3842–3845
`GapChainResidual.Stmt` from the conditional data of the steps (`ChainConditional.Stmt`) and
from the estimates of the residual law (`DelResidualBridge.Stmt`).
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

namespace GapChainResidual

/-- The cutoff profiles of the conditional data are not read by their hypotheses, so they can be
prescribed. -/
theorem withProfiles {g : Grid} {d : ℕ} (W : ConditionalData g d)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (wallCut : PassProfile 1 2) {t : Tests} (ht : W.tests = t) (penCut : PassProfile (2*t.σ^2) (4*t.σ^2)) :
    ∃ W' : ConditionalData g d, W'.φ = W.φ ∧ W'.tests = t ∧ W'.b = W.b ∧
      W'.incoming = W.incoming ∧ W'.centres = W.centres ∧ W'.Z = W.Z ∧
      W'.trunc = trunc ∧ W'.radial = radial ∧ HEq W'.penCut penCut ∧ W'.wallCut = wallCut ∧
      ∀ (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ),
        W.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
          W'.Input c B a csp M' p Cc ac Ch ch vh M Ader j := by
  subst ht
  exact ⟨{ W with trunc := trunc, radial := radial, penCut := penCut, wallCut := wallCut },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h⟩

/-- P2:L2784–2798, L3842–3845. -/
theorem proof_of (cond : ChainConditional.Stmt) (bridge : DelResidualBridge.Stmt) :
    GapChainResidual.Stmt := by
  rintro ⟨kn, kL, kφ, kF, kκ, kh, kCL, kcsp, kη, kα, kA, kE, kcK, kM, kM', kp, kc, kB, kaP, kCc,
    kac, kC₁, kcρ, kρ⟩ _ hφ _ hcsp hη hα _ _ _ hc hB haP _ _ _ _
  dsimp only at hφ hcsp hη hα hc hB haP
  obtain ⟨vh, hvh, hcond⟩ := cond 2 le_rfl kφ hφ kα hα
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨L₀, hL₀, hbr⟩ := bridge kφ hφ kc kB kaP kcsp vh kη hc hB haP hcsp hvh hη
    trunc radial
  refine ⟨L₀, by omega, ?_⟩
  intro L hL _ core hcore hcL hNoise kpen ζ _ _ _ _
  simp only [Cal.RuleCore.starred, Prod.mk.injEq] at hcore
  obtain ⟨-, rfl, -, -, rfl, rfl, rfl, -, -, -, rfl, rfl, rfl⟩ := hcore
  by_cases hpos : (∀ m, 0 < core.M m) ∧ 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac ∧
    8 ≤ (L : ℝ) * core.csp
  swap
  · refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr hv => ?_⟩⟩
    refine absurd ?_ hpos
    subst hr
    obtain ⟨-, -, -, -, -, v6, -, v8, v9, v10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, v26,
      v27, -⟩ := hv
    refine ⟨v8, v9, v10, v26, v27, ?_⟩
    rw [← hcL]
    refine v6.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨τ₀, σ₀, hτ₀, hσ₀, -, hbr⟩ := hbr L hL p6 core.M core.M' core.p core.Cc core.ac p1 p2 p3
    p4 p5
  refine ⟨τ₀, hτ₀, fun τ hτ hττ => ⟨σ₀ * τ, mul_pos hσ₀ hτ, ?_⟩⟩
  intro r hr hv _ _ _ hrτ hrσ hδ hkδ
  have ht : r.t.Valid := hv.2.2.2.2.1
  have hmv : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, v32, v33, v34, -⟩ := hv
    exact ⟨v32, v33, v34⟩
  obtain ⟨Ch, ch, b₀, hCh, hch, -, hcond⟩ := hcond r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hmv.1
    hmv.2.1 hmv.2.2
  have hσ : 0 < r.t.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (by have := pow_pos hσ 2; linarith)
  have hrad : ConditionalRadii r.t τ₀ σ₀ := by
    refine ⟨by rw [hrτ]; exact hτ, by rw [hrτ]; exact hττ, hσ, by rw [hrτ]; exact hrσ, ?_, hkδ⟩
    rw [hrτ]; exact hδ
  obtain ⟨Ctail, ctail, rate, H₁, hCt, hct, hrate, -, hbr⟩ := hbr r.t ht hrad penCut wallCut r.j
    r.s₀ r.Ader Ch ch hCh hch
  refine ⟨Ch, ch, vh, Ctail, ctail, rate, hCh, hch, hvh, hCt, hct, hrate, ?_⟩
  intro L' q a hq q1 q2 q3 q4 q5 q6
  subst hq
  subst hr
  obtain rfl : L' = L := hcL
  refine ⟨max 1 (max b₀ (max (q.t.τ^2)⁻¹ H₁)), le_max_left _ _, ?_⟩
  intro H hH β R hs D hin hst i
  have hH' : b₀ ≤ H ∧ (q.t.τ^2)⁻¹ ≤ H ∧ H₁ ≤ H := by
    simp only [ge_iff_le, max_le_iff] at hH
    exact ⟨hH.2.1, hH.2.2.1, hH.2.2.2⟩
  obtain ⟨-, -, -, -, -, -, hh, hl, ho, hcl, hsym, hgd, -⟩ := hin
  have hb : H ≤ D.b i.val := hcl.2.2.1 i.val i.isLt.le
  let g := (q.schedule H β R).grid hs false i
  let := (D.steps false i).order
  let p := (D.steps false i).data
  obtain ⟨-, -, hstep, -⟩ := hh false
  obtain ⟨s1, s2, s3, -, s5, s6⟩ := hstep i
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, ⟨Sstar, hS⟩, -⟩ := ho false i
  obtain ⟨hreg, hinc⟩ := (hl i.castSucc).1 false
  have hAt : (g.A q.φ (D.incoming false i).K).transpose = g.A q.φ (D.incoming false i).K := by
    have hK : (D.incoming false i).K.transpose = (D.incoming false i).K := o2.1
    simp only [Grid.A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hK]
  have hinput := (hst.1 i).2
  obtain ⟨W, w1, w2, w3, w4, w5, w6, hW⟩ := hcond q.t ht g o1 p (D.incoming false i)
    ((D.laws false).centres i) (D.allocation false i) (Schedule.trialRatio D.b i)
    (hH'.1.trans (hb.trans_eq s5.symm)) (hH'.2.1.trans (hb.trans_eq s5.symm)) s1 s2 hinput
    (hsym.2.1 false i) s3 (hgd false i.succ).1 q.c q.B q.aPred q.csp q.M' q.power q.Cc q.ac
    q.M q.Ader q.j hc
    (by rw [show p.b = D.b i.val from s5]; exact hreg) o2 hAt o3 o4 o5 o6 o7
    ⟨Sstar, by rw [show p.b = D.b i.val from s5]; exact hS⟩
  obtain ⟨W', z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, hW'⟩ :=
    withProfiles W trunc radial wallCut w2 penCut
  have zb : W'.b = D.b i.val := z3.trans (w3.trans s5)
  have zI := z4.trans w4
  have zS := z5.trans w5
  refine ⟨W', z1.trans w1, z2, zb, zI, zS, z6.trans (w6.trans s6.symm), ?_, Sstar, ?_, ?_⟩
  · rw [q1, q2, q3]
    exact hW' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW
  · rw [zI, zb, zS]
    exact hS
  · rw [q4, q5, q6]
    refine hbr g rfl W' (z1.trans w1) z2 z7 z8 z9 z10 ?_ ?_ (hgd false i.castSucc).1
      (hgd false i.succ).1 ?_ ?_ Sstar ?_
    · rw [zb]; exact hH'.2.2.trans hb
    · exact hW' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW
    · rw [zI]; exact hinc
    · rw [zS]; exact fun V hV q hq => (s3.2.2.2.2.2.2.2.2.2.2.2.1 V hV q hq).1
    · rw [zI, zb, zS]; exact hS

end GapChainResidual

end SigmaModel
