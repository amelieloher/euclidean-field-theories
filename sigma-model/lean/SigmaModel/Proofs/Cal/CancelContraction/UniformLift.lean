module

public import SigmaModel.Proofs.Cal.CancelContraction.ResidualMoments
public import SigmaModel.Proofs.Grad.CompactLift.Limit
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Grad.FrameRule.FrameRule
public import SigmaModel.Proofs.Grad.HistoryCoupling.Joint
public import SigmaModel.Proofs.Grad.LocalFun.Velocity
public import SigmaModel.Proofs.Stiff.Taylor.Proof
public import SigmaModel.Proofs.Stiff.RegularOutput.Proof
public import SigmaModel.Proofs.Compact.GridFacts.Partition
public import SigmaModel.Statements.Grad.StepAssembly

/-!
# Pointwise coupled lift for CalCancelContraction, P2:L4850–4854 and P2:L4944–4947
-/

public section

namespace SigmaModel.CalCancelContraction

open MeasureTheory Compact Stiff Grad
open scoped NNReal ENNReal

/-- The regular and compact comparisons used on one step at the same base point. -/
structure LiftBounds {g : Grid} {d : ℕ}
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1))
    (E : Frame d g.X) (u : EuclidCoords g.X d → EuclidCoords g.X d)
    (ν : Measure (EuclidCoords g.X d × Grad.SpinVelocity g d))
    (a B c α C : ℝ) : Prop where
  coupling : GradCompactCoupling D V E w u a B c ν
  spin : ∀ x,
    (∫ z, ‖(z.2.1 x : Amb (d+1)) - D.pred V x‖ ∂ν) ≤
      B * Real.exp (-c * D.b) +
        2*C * (edgeAverage α (Bg.ambientConfig V) (g.index x)^3 + D.b^(-(1/2 : ℝ)))
  velocity : ∀ x,
    MemLp (fun z => z.2.2 x - meanGenerator D V w x (z.2.1 x : Amb (d+1))) 2 ν ∧
    euclidLp ν 2 (fun z => z.2.2 x - meanGenerator D V w x (z.2.1 x : Amb (d+1))) ≤
      C*localScale D α V x*edgeAverage α (generator V w) (g.index x) +
        (B+B^2)*Real.exp (-c*D.b)*D.H a w x

private theorem combine_moments {g : Grid} {d : ℕ}
    {D : ConditionalData g d} {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)}
    {E : Frame d g.X} {u : EuclidCoords g.X d → EuclidCoords g.X d}
    {ν : Measure (EuclidCoords g.X d × Grad.SpinVelocity g d)} {a B c α C Cr : ℝ}
    (hE : Stiff.IsFrame (D.pred V) E) (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ ≤ 1)
    (hb : 0 ≤ D.b)
    (ha : 0 < a) (hB : 0 < B) (hc : 0 < c) (hC : 0 < C)
    (h : GradCompactCoupling D V E w u a B c ν)
    (hG : ∀ x, ‖meanGenerator D V w x‖ ≤ B*D.H a w x)
    (hprob : IsProbabilityMeasure (euclidLaw D.b (D.W V E)))
    (hunit : ∀ z x, ‖D.q V E z x‖ = 1)
    (hcoord : ∀ x,
      MemLp (fun z => euclidSite z x) 2 (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) 2 (fun z => euclidSite z x) ≤
        C * (edgeAverage α (Bg.ambientConfig V) (g.index x)^3 + D.b^(-(1/2 : ℝ))))
    (hmem : ∀ x, MemLp (fun z => liftVelocity D V E w u z x) 2 (euclidLaw D.b (D.W V E)))
    (hvel : ∀ x, euclidLp (euclidLaw D.b (D.W V E)) 2
      (fun z => liftVelocity D V E w u z x -
        meanGenerator D V w x (D.q V E z x)) ≤
        Cr*localScale D α V x*edgeAverage α (generator V w) (g.index x))
    (hle : Cr ≤ C) :
    LiftBounds D V w E u ν a B c α C := by
  have := hprob
  refine ⟨h, fun x => ?_, ?_⟩
  · have hb := compact_prediction_first_moment h hE hτ hτ' x (hcoord x).1 (hcoord x).2
    simpa only [mul_assoc] using hb
  · refine GradCompactVelocityBound.proof g d D V E w u ν a B c α C ha hB hc hC h hG
      (fun x => ?_)
    let A := meanGenerator D V w x
    have hmem' : MemLp (fun z => A (D.q V E z x)) 2 (euclidLaw D.b (D.W V E)) := by
      refine MemLp.of_bound ?_ ‖A‖ (Filter.Eventually.of_forall fun z => ?_)
      · exact (A.continuous.comp
          (GradHistoryCoupling.continuous_q D V E hE x)).aestronglyMeasurable
      · exact (A.le_opNorm _).trans_eq (by rw [hunit z x, mul_one])
    have hscale : 0 ≤ localScale D α V x := by
      unfold localScale
      exact add_nonneg (Real.rpow_nonneg hb _) (GradCoordinateMoments.edgeAverage_nonneg _ _ _)
    have hedge := GradCoordinateMoments.edgeAverage_nonneg α (generator V w) (g.index x)
    exact ⟨(hmem x).sub hmem', (hvel x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hscale) hedge)⟩

/-- The pointwise compact lift, with constants in the same order as the conditional inverse.
The assumptions are the open statements for the inverse and the regular coordinate law. -/
theorem uniform_lift_of (inv : ConditionalInverse.Stmt) (loc : GradLocalTaylor.Stmt)
    (reg : GradRegularLift.Stmt) :
    ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
    ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
    ∃ rate : ℝ, 0 < rate ∧
    ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
    ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
    ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧
    ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
    ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2)
      j Ader Ch ch, 0 < Ch → 0 < ch →
    ∃ b₀ B' c' α C : ℝ, 1 ≤ b₀ ∧ 0 < B' ∧ 0 < c' ∧ 0 < α ∧ 0 < C ∧
    ∀ (g : Grid), g.L = L → ∀ (D : ConditionalData g d), D.φ = φ → D.tests = tests →
    D.trunc = trunc → D.radial = radial → D.wallCut = wallCut → HEq D.penCut penCut →
    b₀ ≤ D.b → D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    ∀ V ∈ chart D.tests.τ, ∀ w : g.Y → Amb (d+1), Tangent V w →
      ∃ E u ν, LiftBounds D V w E u ν rate B' c' α C ∧
        D.outputRegular 1 ∧
        (∀ V' ∈ chart (2*D.tests.τ), ∀ q,
          (∀ x, residualChord q (D.centres V') x ≤ 2*D.tests.σ) →
            q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 1/2 < ‖g.mean D.φ q Y‖) := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cs, Cs, hcs, hcsle, hCs, inv⟩ := inv d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨CE, hCE, frame⟩ := GradFrameRule.proof a B ha hB
  obtain ⟨tRate, htRate, tay⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  obtain ⟨_, _, Lq, hLq, part⟩ := CompactGridPartition.proof φ hφ
  let γ := min c cs
  let Bm := max B Cs
  have hγ : 0 < γ := lt_min hc hcs
  have hBm : 0 < Bm := hB.trans_le (le_max_left _ _)
  refine ⟨cs, hcs, ?_⟩
  intro csp hcsp
  obtain ⟨Li, hLi, inv⟩ := inv csp hcsp
  obtain ⟨Lt, _, tay⟩ := tay csp hcsp
  obtain ⟨Lo, _, out⟩ := RegularOutput.proof d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  refine ⟨max (max Li Lt) (max Lq Lo), by omega, ?_⟩
  intro L hL hsL M M' p Cc ac hM hM' hp hCc hac
  have hLi' : Li ≤ L := by omega
  have hLt' : Lt ≤ L := by omega
  have hLq' : Lq ≤ L := by omega
  have hLo' : Lo ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  obtain ⟨τi, σi, _, _, hτi, hτi1, hσi, _, _, _, inv⟩ :=
    inv L hLi' hsL M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨Ct, τt, _, hτt, _, tay⟩ := tay L hLt' hsL M M' hM hM'
  obtain ⟨τo, σo, hτo, _, hσo, _, out⟩ :=
    out L hLo' hsL (fun _ => M) (fun _ => hM) M' p Cc ac hM' hp hCc hac
  obtain ⟨αl, _, Cmin, τl, hαl, _, hCmin, hτl, loc⟩ :=
    loc d L hd hL2 trunc (fun _ => M) M' p cs Bm γ csp hcs hBm hγ hcsp
  obtain ⟨αr, τr, _, hαr, hτr, _, reg⟩ :=
    reg d L hd hL2 trunc (fun _ => M) M' p cs Bm γ csp 1 hcs hBm hγ hcsp one_pos
  let α := min αl αr
  obtain ⟨Cmom, hCmom, loc⟩ := loc α (lt_min hαl hαr) (min_le_left _ _) 2 le_rfl
  obtain ⟨Cvel, hCvel, reg⟩ := reg α (lt_min hαl hαr) (min_le_right _ _) 2 le_rfl
  let τ₀ := min (min τi τt) (min τo (min τl τr))
  let σ₀ := min σi σo
  refine ⟨τ₀, σ₀, lt_min (lt_min hτi hτt) (lt_min hτo (lt_min hτl hτr)),
    lt_min hσi hσo, ?_⟩
  intro tests ht hrad penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨hτ, hτ_le, hσ, hσ_le, hδ, hδ'⟩ := hrad
  have hτi' : tests.τ ≤ τi := hτ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτt' : tests.τ ≤ τt := hτ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτo' : tests.τ ≤ τo := hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτl' : tests.τ ≤ τl := hτ_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτr' : tests.τ ≤ τr := hτ_le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hri : ConditionalRadii tests τi σi := ⟨hτ, hτi', hσ,
    hσ_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le), hδ, hδ'⟩
  have hro : ConditionalRadii tests τo σo := ⟨hτ, hτo', hσ,
    hσ_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le), hδ, hδ'⟩
  obtain ⟨bi, hbi, N₀, _, Cp, cp, hCp, inv⟩ :=
    inv tests ht hri penCut wallCut j Ader Ch ch CE hCh hch hCE
  obtain ⟨bl, _, loc⟩ := loc tests.τ hτ hτl'
  obtain ⟨br, _, reg⟩ := reg tests.τ hτ hτr'
  obtain ⟨Bc, cc, hBc, hcc, lift⟩ := GradCompactLift.proof d hd trunc cs CE hcs hCE Cp cp hCp
  let b₀ := max bi (max bl br)
  let C := 1 + Cmin + Cmom + Cvel
  let B' := max CE Bc
  refine ⟨b₀, B', cc, α, C, hbi.trans (le_max_left _ _),
    hBc.trans_le (le_max_right _ _), hcc, lt_min hαl hαr, by dsimp [C]; positivity, ?_⟩
  intro g hg D hφD htD htr hra hwall hpen hbd hin V hV w hw
  have hb1 : bi ≤ D.b := (le_max_left _ _).trans hbd
  have hb2 : bl ≤ D.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hbd
  have hb3 : br ≤ D.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hbd
  have hV' : V ∈ chart tests.τ := htD ▸ hV
  have hV2 : V ∈ chart (2*tests.τ) := fun e => (hV' e).trans (by linarith)
  obtain ⟨hlegal, hbump, _, hprec, hquad, hreg, hbτ, _, _⟩ := id hin
  obtain ⟨hpred, ⟨E, hE⟩, hall⟩ :=
    inv g hg D hφD htD htr hra hwall hpen hb1 hin V hV2
  obtain ⟨zstar, _, _, _, hN, hcoup⟩ := hall E hE
  obtain ⟨hpot, _, _, _, _, _, hinvb⟩ := hN none (by simp)
  have hty := tay g hg hlegal D hbump htr (htD.symm ▸ hτ) (htD.symm ▸ hτt')
    hbτ hprec hquad p hreg V (htD.symm ▸ hV2) E hE
  have hcoord (z : EuclidCoords g.X d) :
      (∀ x, ‖D.q V E z x‖ = 1) ∧ D.q V E z ∈ ambientChart (chart (D.tests.τ/2)) :=
    ⟨hty.1 z, grad_chart_of_coord _ _ (hty.1 z) fun q hq => (hty.2.1 z q hq).1⟩
  have hQ : ∀ Y, ∑ x, g.Q D.φ Y x = 1 := by
    rw [hφD]
    exact (part g hlegal (hg ▸ hLq')).2.2.1
  have hpred' : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖ := fun x => by
    rw [hφD]
    exact (hpred x).le
  have hcs' : cs ≤ a := by linarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLg : (0 : ℝ) < g.L := by rw [hg]; exact hLr
  have hRI : GradRegularInput D (fun _ => M) M' p cs Bm γ csp V E := by
    refine ⟨hlegal, htD.symm ▸ ht, hbump, hreg,
      grad_precision_mono D (min_le_left _ _) (le_max_left _ _) hcs' hprec,
      grad_quad_mono (min_le_left _ _) (le_max_left _ _) hquad, hbτ, hQ, hcoord,
      grad_posDef_of_precision D hc (by omega) hprec, hE, hpred', ?_,
      grad_inverseBound_mono le_rfl hCs.le (le_max_right _ _) hinvb⟩
    refine grad_potential_mono (by positivity) ?_ hpot
    rw [hg]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  obtain ⟨u, hum, hur, hregular, _⟩ := reg g D hg (congrArg Tests.τ htD) htr hb3 V hV' E hRI w hw
  obtain ⟨hprob, _, hmoment, _⟩ := loc g D hg (congrArg Tests.τ htD) htr hb2 V hV' E hRI
  have hframe := frame cs hcs hcsle g d D hlegal hprec.2.2.2.2.2 V hpred' E hE w hw
  obtain ⟨hguard, hOut⟩ := out tests ht hro j Ader Ch ch hCh hch g hg D hφD htD hin
  have hOutput := (hOut 1 (by norm_num) (by norm_num)).1
  have hPos := hOutput.1 V (htD.symm ▸ hV2)
  have hres (V' : Config g.Y (d+1)) (hV' : V' ∈ chart (2*D.tests.τ))
      (q : Config g.X (d+1)) (hq : ∀ x, residualChord q (D.centres V') x ≤ 2*D.tests.σ) :
      q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 1/2 < ‖g.mean D.φ q Y‖ := by
    simpa only [htD, hφD] using (hguard V' (htD ▸ hV')).2 q (htD ▸ hq)
  obtain ⟨ν, hν⟩ := lift g D c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j htr hin V hV
    E hE (htD.symm ▸ (hguard V hV2).1) hcoord
    ⟨cs/(L:ℝ)^2, N₀, by positivity, fun m hm =>
      (hN (some m) (by rintro k hk; cases hk; exact hm)).1⟩
    hPos.2 ⟨N₀, hcoup⟩ w hw hframe.1 u hum hur
  have hν' : GradCompactCoupling D V E w u cs B' cc ν := by
    obtain ⟨hμ, hf, hq, ht, herror, hderiv⟩ := hν
    refine ⟨hμ, hf, hq, ht, fun x => ?_, hderiv⟩
    obtain ⟨hz, hs, hv, hl, hs', hv', hl'⟩ := herror x
    have hH : 0 ≤ D.H cs w x := by unfold ConditionalData.H; positivity
    have hmul := mul_le_mul_of_nonneg_right (le_max_right CE Bc) (Real.exp_nonneg (-cc * D.b))
    exact ⟨hz, hs, hv, hl, hs'.trans hmul,
      hv'.trans (mul_le_mul_of_nonneg_right hmul hH),
      hl'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hH)⟩
  have hce (x : g.X) : ‖meanGenerator D V w x‖ ≤ B' * D.H cs w x :=
    ((hframe.2 x).2.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by unfold ConditionalData.H; positivity))
  have hmoment' (x : g.X) := (hmoment x).2
  have hCmin' : Cmin ≤ C := by dsimp [C]; linarith
  have hCmom' : Cmom ≤ C := by dsimp [C]; linarith
  have hCvel' : Cvel ≤ C := by dsimp [C]; linarith
  have hbd0 : 0 ≤ D.b := zero_le_one.trans (hbi.trans hb1)
  refine ⟨E, u, ν, combine_moments hE (htD.symm ▸ hτ) (htD.symm ▸ hτi'.trans hτi1.le)
    hbd0 hcs (hBc.trans_le (le_max_right _ _)) hcc (by dsimp [C]; positivity)
    hν' hce hprob hty.1 (fun x => ⟨(hmoment x).1, (hmoment' x).trans ?_⟩)
    (fun x => (hregular x).2.1) (fun x => (hregular x).2.2.2.2.2.2) hCvel', hOutput, hres⟩
  have hpos := GradCoordinateMoments.edgeAverage_nonneg α (Bg.ambientConfig V) (g.index x)
  have hpow := Real.rpow_nonneg hbd0 (-(1/2 : ℝ))
  have h1 := mul_le_mul_of_nonneg_right hCmin' (pow_nonneg hpos 3)
  have h2 := mul_le_mul_of_nonneg_right hCmom' hpow
  rw [mul_add]
  exact add_le_add h1 h2

end SigmaModel.CalCancelContraction
