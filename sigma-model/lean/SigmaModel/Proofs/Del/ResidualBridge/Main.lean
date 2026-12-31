module

public import SigmaModel.Statements.Del.Residual
public import SigmaModel.Proofs.Del.ResidualBridge.Minimum
public import SigmaModel.Proofs.Del.ResidualBridge.Field
public import SigmaModel.Proofs.Stiff.DiskExtension.Main
public import SigmaModel.Proofs.Stiff.DiskExtension.Geometry
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# DelResidualBridge (P2:L3765–3848)

`DelResidualBridge.proof_of` derives the control of the compact residual law from
`ConditionalInverse`. The minimum spin is continuous and local (`Minimum`); the tangent
minimiser of the conditional potential represents it, so the uniform tails of the modified laws
pass to the residual law (`Tail`); the covariance bound comes from the convex extension of the
potential in the disk coordinates at the centres (`Potential`, `Covariance`, `Field`).

The statement gives the coincidence of the rule centres with the chart of radius `τ/4` only for
coarse fields in the chart of radius `τ`; the wall limit needs it on the chart of radius `2τ`,
where it is derived here from the bounds of the centres.
-/

public section

namespace SigmaModel.DelResidualBridge

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Hist
open SigmaModel.DiskRepresentation SigmaModel.GradResidualPoincare
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

/-- The running domain lies in the chart. -/
private theorem chart_of_Ecut {R n : ℕ} [NeZero R] {t : Tests}
    (hg : CutoffGuards (R := R) (n := n) t) {q : Config (Site R R) n}
    (hq : Ecut t.rate q < 8 * t.T) : q ∈ chart t.τ := by
  obtain ⟨hv, h8, -⟩ := hg
  have hτ : 0 < t.τ := hv.2.2.2.2.1
  have hp : 0 < Compact.p := by norm_num [Compact.p]
  intro e
  have h0 : 0 ≤ chord q e := norm_nonneg _
  exact (Real.rpow_lt_rpow_iff h0 hτ.le hp).1
    (((CompactMargins.chord_pow_le_Ecut q t.rate e).trans_lt hq).trans h8)

private theorem chart_mono {R n : ℕ} {r s : ℝ} (h : r ≤ s) {q : Config (Site R R) n}
    (hq : q ∈ chart r) : q ∈ chart s := fun e => (hq e).trans_le h

private theorem radii_mono {t : Tests} {τ₀ σ₀ τ₁ σ₁ : ℝ} (h : ConditionalRadii t τ₀ σ₀)
    (hτ : τ₀ ≤ τ₁) (hσ : σ₀ ≤ σ₁) : ConditionalRadii t τ₁ σ₁ :=
  ⟨h.1, h.2.1.trans hτ, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hσ h.1.le), h.2.2.2.2⟩

/-- The derivative constants of the input may be replaced by one which bounds them. -/
private theorem input_const {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh Mm : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hin : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j) (hM : ∀ m ≤ 8, M m ≤ Mm) :
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => Mm) Ader j := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hin
  refine ⟨q1, q2, q3, q4, q5, ⟨q6.1, q6.2.1, q6.2.2.1, fun m hm1 hm8 I v hv q hq => ?_⟩,
    q7, q8, q9⟩
  obtain ⟨u, w⟩ := q6.2.2.2 m hm1 hm8 I v hv q hq
  have hmM : M (max 4 m) ≤ Mm := hM _ (by omega)
  exact ⟨u.trans (mul_le_mul_of_nonneg_right hmM (Real.exp_pos _).le), w⟩

/-- The three assertions about the residual law at one coarse field of the chart. -/
private theorem control_at {g : Grid} {D : ConditionalData g 2}
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hin : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j) (hL : 10 ≤ g.L) (hvh : 0 ≤ vh)
    (hτ4 : D.tests.τ ≤ 1/4) (hστ : D.tests.σ ≤ D.tests.τ / 128) (hb : 0 < D.b)
    (hgeo : ∀ W ∈ chart (2 * D.tests.τ),
      (∀ x, ‖(D.centres W x : Amb 3) - W (g.index x)‖ ≤ 1/4) ∧
      ∀ (x : g.X) m, ‖(D.centres W (x + step g.fine g.fine m) : Amb 3) - D.centres W x‖ ≤
        D.tests.τ / 4)
    {V : Config g.Y 3} (hVτ : V ∈ chart D.tests.τ)
    (hclose : ∀ x,
      ‖(D.centres V x : Amb 3) - D.pred V x‖ + 2 * D.tests.σ < D.tests.τ / 32)
    {S : Config g.X 3}
    (hS : g.IsMinimum D.φ D.b D.tests.τ D.incoming.K D.incoming.U V S)
    (hframe : ∃ E : Frame 2 g.X, Stiff.IsFrame (D.pred V) E)
    {γ CL cL : ℝ} {N₀ : ℕ} (hγ : 0 < γ) (hCL : 0 ≤ CL)
    (hinv : ∀ E : Frame 2 g.X, Stiff.IsFrame (D.pred V) E →
      ∃ zstar : EuclidCoords g.X 2, (∀ z, D.W V E z ≤ D.W V E zstar → z = zstar) ∧
        (∀ x, ‖euclidSite zstar x‖ ≤ D.tests.τ / 32) ∧
        ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ ∧
          IsProbabilityMeasure (euclidLaw D.b (D.WM V E m)) ∧
          ∀ x u, 0 ≤ u → euclidLaw D.b (D.WM V E m) {z | u < ‖euclidSite (z - zstar) x‖} ≤
            ENNReal.ofReal (CL * Real.exp (-cL * D.b * u^2)))
    {K : ℝ} (hK : 0 < K)
    (hspin : ∀ (T : Amb 3) (e : Amb 2 →ₗᵢ[ℝ] Amb 3), ‖T‖ = 1 → (∀ a, ⟪T, e a⟫ = 0) →
      ∀ z : Amb 2, ∃ A : Amb 2 →L[ℝ] Amb 3,
        HasFDerivAt (fun y => spinAt T e (cutCoord D.trunc D.tests.τ y)) A z ∧
        ∀ v, ⟪spinAt T e (cutCoord D.trunc D.tests.τ z), A v⟫ = 0 ∧ ‖A v‖ ≤ K * ‖v‖)
    {cs Cs : ℝ} (hcs : 0 < cs) (hCs : 0 < Cs)
    (hext : ∀ E : Frame 2 g.X, Stiff.IsFrame (fun x => (D.centres V x : Amb 3)) E →
      EuclidPotential (centreExtension D V E) (cs / (g.L : ℝ)^2) ∧
      ConditionalRange cs Cs (centreExtension D V E) ∧
      ∀ z ∈ diskDomain D.tests.σ,
        centreExtension D V E z = diskBase D V E (Function.Embedding.refl g.X) z)
    {C ct rate : ℝ} (hC1 : CL ≤ C)
    (hC2 : 4 * K^2 * (2 * (g.L : ℝ)^2 / cs * Real.exp (8 * covRate cs Cs)) ≤ C)
    (hct : ct = cL / K^2) (hrate : rate ≤ covRate cs Cs) :
    IsProbabilityMeasure (compactResidual D V) ∧
    (∀ x u, 0 ≤ u → compactResidual D V {q | u < dist (q x) (S x)} ≤
      ENNReal.ofReal (C * Real.exp (-ct * D.b * u^2))) ∧
    ∀ f h : Config g.X 3 → ℂ, Measurable f → Measurable h →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension h) (ambientChart (chart D.tests.τ)) →
      D.b * ‖histCov (compactResidual D V) h f‖ ≤
        C * ∑ x, ∑ y, Real.exp (-rate * siteDist (g.index x) (g.index y)) *
          Real.sqrt (∫ q, complexSiteSq h q x ∂compactResidual D V) *
          Real.sqrt (∫ q, complexSiteSq f q y ∂compactResidual D V) := by
  have hin' := hin
  obtain ⟨hg, hφ, hvalid, _, _, hstep, _, _, hhist⟩ := hin'
  have hτ : 0 < D.tests.τ := hvalid.2.2.2.2.1
  have hτ1 : D.tests.τ < 1 := by linarith
  have hσ : 0 < D.tests.σ := hvalid.2.2.2.2.2.2.2.2.2.2.1
  have hV2 : V ∈ chart (2 * D.tests.τ) := chart_mono (by linarith) hVτ
  have hV4 : V ∈ chart (4 * D.tests.τ) := chart_mono (by linarith) hVτ
  obtain ⟨e, he⟩ := exists_frames (D.centres V)
  have H : Setting D V e := setting_of hg hL hφ he hvalid hτ4 hστ hb hV4 (hgeo V hV2).1
    (hgeo V hV2).2 hstep.1 ⟨Ch, ch, vh, hvh, hhist⟩
  refine ⟨isProbabilityMeasure_compactResidual H, fun x u hu => ?_, fun f h _ _ hf hh => ?_⟩
  swap
  · exact covariance_at H hg he hστ hτ1 (hgeo V hV2).2 hK.le hspin hcs hCs hext hC2 hrate
      f h hf hh
  obtain ⟨E, hE⟩ := hframe
  obtain ⟨zstar, huniq, hz, hN⟩ := hinv E hE
  have hSeq := minimum_eq_spin D V E hE hτ zstar hz huniq S hS
  have hchart : ∀ W ∈ chart (2 * D.tests.τ), ∀ q : Config g.X 3,
      (∀ x, residualChord q (D.centres W) x ≤ 2 * D.tests.σ) → q ∈ chart (D.tests.τ / 2) := by
    intro W hW q hq b
    have q1 : ‖(q b.1 : Amb 3) - D.centres W b.1‖ ≤ 2 * D.tests.σ := hq b.1
    have q2 : ‖(q b.tip : Amb 3) - D.centres W b.tip‖ ≤ 2 * D.tests.σ := hq b.tip
    have q3 : ‖(D.centres W b.tip : Amb 3) - D.centres W b.1‖ ≤ D.tests.τ / 4 :=
      (hgeo W hW).2 b.1 b.2
    rw [norm_sub_rev] at q2 q3
    have s1 := norm_sub_le_norm_sub_add_norm_sub (q b.1 : Amb 3) (D.centres W b.1 : Amb 3)
      (q b.tip : Amb 3)
    have s2 := norm_sub_le_norm_sub_add_norm_sub (D.centres W b.1 : Amb 3)
      (D.centres W b.tip : Amb 3) (q b.tip : Amb 3)
    change ‖(q b.1 : Amb 3) - q b.tip‖ < D.tests.τ / 2
    linarith
  have htail := residual_tail (le_refl 2) hin hchart hV2 H hE hclose hτ1 hγ
    (fun m hm => (hN m hm).1) hz hCL hK
    (fun T e' hT horth z => by
      obtain ⟨A', hA1, hA2⟩ := hspin T e' hT horth z
      exact ⟨A', hA1, fun v => (hA2 v).2⟩)
    (fun m hm => (hN m hm).2) S hSeq x u hu
  rw [hct]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hC1 (Real.exp_nonneg _)

/-- The rule centres are close to the coarse spins and vary little along bonds on the chart of
radius `2τ`, and they are close to the prediction on the chart of radius `τ`. -/
private theorem centres_facts {g : Grid} {D : ConditionalData g 2} {φ : ℝ → ℝ}
    (hDφ : D.φ = φ) {Cc ac Cg Dm : ℝ} {Ader : ℕ → ℝ} {j : ℕ}
    {Sstar : Config g.Y 3 → Config g.X 3}
    (hgeo : ∀ W : Config g.Y 3, (∀ e, chord W e ≤ 2 * D.tests.τ) → ∀ S : g.X → Amb 3,
      (∀ x, ‖S x - g.T φ D.incoming.K W x‖ ≤
        Cc * (D.tests.τ^2 * g.majorant ac W x + g.majorant ac W x^2)) →
      (∀ x, ‖S x - W (g.index x)‖ ≤ Cg * D.tests.τ) ∧
      (∀ x, ‖S x - g.predict φ D.incoming.K W x‖ ≤ Cg * D.tests.τ^2) ∧
      ∀ (x : g.X) m, ‖S (x + step g.fine g.fine m) - S x‖ ≤ D.tests.τ / 4)
    (hcen : CompactCentreEstimates g φ D.incoming D.b D.tests.τ D.tests.kpen D.tests.δ
      D.tests.σ Cc ac Ader j Sstar D.centres)
    (hnear : ∀ V ∈ chart (8 * D.tests.τ), ∀ x,
      ‖(Sstar V x : Amb 3) - g.T φ D.incoming.K V x‖ ≤ Dm * D.tests.τ^3)
    (hτ : 0 < D.tests.τ) (hτ4 : D.tests.τ ≤ 1/4) (hστ : D.tests.σ ≤ D.tests.τ / 128)
    (hCgτ : D.tests.τ * (4 * (Cg+1)) ≤ 1)
    (hDmτ : D.tests.τ * (100 * (Dm+1)) ≤ 1) :
    (∀ W ∈ chart (2 * D.tests.τ),
      (∀ x, ‖(D.centres W x : Amb 3) - W (g.index x)‖ ≤ 1/4) ∧
      ∀ (x : g.X) m, ‖(D.centres W (x + step g.fine g.fine m) : Amb 3) - D.centres W x‖ ≤
        D.tests.τ / 4) ∧
    ∀ V ∈ chart D.tests.τ, ∀ x,
      ‖(D.centres V x : Amb 3) - D.pred V x‖ + 2 * D.tests.σ < D.tests.τ / 32 := by
  refine ⟨fun W hW => ?_, fun V hV x => ?_⟩
  · have hW4 : W ∈ chart (4 * D.tests.τ) := chart_mono (by linarith) hW
    obtain ⟨g1, _, g3⟩ := hgeo W (fun e => (hW e).le) (fun x => (D.centres W x : Amb 3))
      fun x => (hcen.2.2.2.2 W hW4 x).2.2
    refine ⟨fun x => (g1 x).trans ?_, g3⟩
    linarith only [hCgτ, hτ]
  have c1 := hcen.2.2.2.2 V (chart_mono (by linarith) hV) x
  have c2 : ‖(Sstar V x : Amb 3) - D.pred V x‖ ≤ Dm * D.tests.τ ^ 3 := by
    have h := hnear V (chart_mono (by linarith) hV) x
    rw [← hDφ] at h
    exact h
  have c3 := norm_sub_le_norm_sub_add_norm_sub (D.centres V x : Amb 3) (Sstar V x : Amb 3)
    (D.pred V x)
  have c4 : Dm * D.tests.τ ^ 3 ≤ D.tests.τ / 100 := by
    have h : Dm * D.tests.τ ≤ 1/100 := by linarith only [hDmτ, hτ]
    have h' : D.tests.τ ^ 2 ≤ D.tests.τ := by
      rw [sq]
      exact mul_le_of_le_one_left hτ.le (by linarith only [hτ4])
    calc Dm * D.tests.τ ^ 3 = (Dm * D.tests.τ) * D.tests.τ ^ 2 := by ring
      _ ≤ (1/100) * D.tests.τ := mul_le_mul h h' (sq_nonneg _) (by norm_num)
      _ = D.tests.τ / 100 := by ring
  linarith only [c1.1, c1.2.1, c2, c3, c4, hστ, hτ]

end SigmaModel.DelResidualBridge

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Hist
open SigmaModel.DiskRepresentation SigmaModel.GradResidualPoincare SigmaModel.DelResidualBridge
open MeasureTheory Set Finset

/-- `DelResidualBridge` from `ConditionalInverse`. P2:L3765–3848. -/
theorem DelResidualBridge.proof_of (inv : ConditionalInverse.Stmt) : DelResidualBridge.Stmt := by
  intro φ hφ c B a csp vh agr hc hB ha hcsp hvh hagr trunc radial
  obtain ⟨cs, Cs, hcs, _, _, hinv⟩ := inv 2 le_rfl φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨L₁, hL₁, hinvL⟩ := hinv csp hcsp
  obtain ⟨cs', Cs', hcs', hCs', hext⟩ :=
    CentreDiskExtension.proof 2 le_rfl c B a vh hc hB ha hvh trunc
  obtain ⟨L₂, _, hextL⟩ := hext csp hcsp
  obtain ⟨L₃, _, hmin⟩ := minimum_control φ hφ c B a csp agr hc hB ha hcsp hagr
  obtain ⟨L₄, _, hgeo⟩ := CentreDiskExtension.centre_geometry 3 le_rfl a B ha hB
  obtain ⟨K, hK, hspin⟩ := exists_spin_derivative (d := 2) trunc
  refine ⟨max (max L₁ L₂) (max L₃ L₄), by omega, fun L hL hLc M M' power Cc ac hM hM' hpow
    hCc hac => ?_⟩
  obtain ⟨Mm, hMm⟩ : ∃ t, t = ∑ m ∈ Finset.range 9, M m := ⟨_, rfl⟩
  have hMm0 : 0 < Mm := by
    rw [hMm]
    exact sum_pos (fun m _ => hM m) ⟨0, by simp⟩
  have hMle : ∀ m ≤ 8, M m ≤ Mm := fun m hm => by
    rw [hMm]
    exact single_le_sum (f := M) (fun k _ => (hM k).le) (Finset.mem_range.mpr (by omega))
  obtain ⟨τ₁, σ₁, CL, cL, hτ₁, _, hσ₁, _, hCL, hcL, hinv'⟩ :=
    hinvL L (by omega) hLc Mm M' power Cc ac hMm0 hM' hpow hCc hac
  obtain ⟨τ₂, σ₂, hτ₂, hσ₂, _, hext'⟩ :=
    hextL L (by omega) hLc Mm M' power Cc ac hMm0 hM' hpow hCc hac
  obtain ⟨Dm, τ₃, Cl, ηl, hDm, hτ₃, hCl, hηl, hmin'⟩ := hmin L (by omega) M M' hM hM'
  obtain ⟨Cg, τ₄, hCg, hτ₄, hgeo'⟩ := hgeo Cc ac hCc hac
  obtain ⟨τ₀, hτ₀def⟩ : ∃ t, t = min (min (min τ₁ τ₂) (min τ₃ τ₄))
    (min (1/4) (min (1/(100*(Dm+1))) (1/(4*(Cg+1))))) := ⟨_, rfl⟩
  obtain ⟨σ₀, hσ₀def⟩ : ∃ t, t = min (min σ₁ σ₂) (1/128 : ℝ) := ⟨_, rfl⟩
  have hτ₀ : 0 < τ₀ := by
    rw [hτ₀def]
    exact lt_min (lt_min (lt_min hτ₁ hτ₂) (lt_min hτ₃ hτ₄))
      (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hσ₀ : 0 < σ₀ := by
    rw [hσ₀def]
    exact lt_min (lt_min hσ₁ hσ₂) (by norm_num)
  have hσ₀128 : σ₀ ≤ 1/128 := hσ₀def.le.trans (min_le_right _ _)
  have hσ₀1 : σ₀ ≤ σ₁ := hσ₀def.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ₀2 : σ₀ ≤ σ₂ := hσ₀def.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hA : τ₀ ≤ min (min τ₁ τ₂) (min τ₃ τ₄) := hτ₀def.le.trans (min_le_left _ _)
  have hB' : τ₀ ≤ min (1/4) (min (1/(100*(Dm+1))) (1/(4*(Cg+1)))) :=
    hτ₀def.le.trans (min_le_right _ _)
  have h1 : τ₀ ≤ τ₁ := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : τ₀ ≤ τ₂ := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : τ₀ ≤ τ₃ := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : τ₀ ≤ τ₄ := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h5 : τ₀ ≤ 1/4 := hB'.trans (min_le_left _ _)
  have h6 : τ₀ ≤ 1/(100*(Dm+1)) := hB'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h7 : τ₀ ≤ 1/(4*(Cg+1)) := hB'.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τ₀, σ₀, hτ₀, hσ₀, hσ₀128.trans_lt (by norm_num), fun tests htests hrad penCut
    wallCut j s₀ Ader Ch ch hCh hch => ?_⟩
  obtain ⟨b₀, _, N₀, _, _, _, _, hinv''⟩ := hinv' tests htests (radii_mono hrad h1 hσ₀1)
    penCut wallCut j Ader Ch ch 1 hCh hch one_pos
  obtain ⟨b₁, _, hext''⟩ := hext' tests htests (radii_mono hrad h2 hσ₀2) j Ader Ch ch hCh hch
  have hr0 : 0 < covRate cs' Cs' := covRate_pos hcs' hCs'
  obtain ⟨C, hCdef⟩ : ∃ t, t = max Cl (max CL
    (4 * K^2 * (2 * (L:ℝ)^2 / cs' * Real.exp (8 * covRate cs' Cs')))) := ⟨_, rfl⟩
  have hCl' : Cl ≤ C := hCdef.symm.le.trans' (le_max_left _ _)
  have hCL' : CL ≤ C := hCdef.symm.le.trans' ((le_max_left _ _).trans (le_max_right _ _))
  have hCK : 4 * K^2 * (2 * (L:ℝ)^2 / cs' * Real.exp (8 * covRate cs' Cs')) ≤ C :=
    hCdef.symm.le.trans' ((le_max_right _ _).trans (le_max_right _ _))
  have hC0 : 0 < C := hCl.trans_le hCl'
  refine ⟨C, cL / K^2, min ηl (covRate cs' Cs'), max (max b₀ b₁) 1, hC0,
    div_pos hcL (pow_pos hK 2), lt_min hηl hr0, le_max_right _ _, ?_⟩
  intro g _ hgL D hDφ hDt hDtr hDr hDp hDw hDb hin hcg hcc hinc _ Sstar hcen
  have hin' : D.Input c B a csp M' power Cc ac Ch ch vh (fun _ => Mm) Ader j :=
    input_const hin hMle
  have hin0 := hin
  obtain ⟨hg, _, _, hprec, hquad, hstep, hbτ, _, _⟩ := hin0
  have hrad' : ConditionalRadii D.tests τ₀ σ₀ := by
    rw [hDt]
    exact hrad
  have hτ : 0 < D.tests.τ := hrad'.1
  have hττ : D.tests.τ ≤ τ₀ := hrad'.2.1
  have hστ : D.tests.σ ≤ D.tests.τ / 128 := by
    have h := mul_le_mul_of_nonneg_right hσ₀128 hτ.le
    linarith [hrad'.2.2.2.1]
  have hb : 0 < D.b := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hDb)
  have hDmτ : D.tests.τ * (100 * (Dm+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hττ.trans h6)
  have hCgτ : D.tests.τ * (4 * (Cg+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hττ.trans h7)
  have hPB : g.PredictionBound φ D.incoming.K a B := by
    rw [← hDφ]
    exact hprec.2.2.2.2.2
  have hcenT : CompactCentreEstimates g φ D.incoming D.b D.tests.τ D.tests.kpen D.tests.δ
      D.tests.σ Cc ac Ader j Sstar D.centres := by
    rw [hDt]
    exact hcen
  have hinc' : IncrementMatch true D.tests.τ 1 agr s₀ D.incoming.U D.incoming.U := by
    rw [hDt]
    exact hinc
  have hcc' : CutoffGuards (R := g.coarse) (n := 3) D.tests := by
    rw [hDt]
    exact hcc
  obtain ⟨hcont, hnear, hloc⟩ := hmin' g D.incoming D.tests.τ D.b power s₀ hg hgL hτ
    (hττ.trans h3) hbτ hstep hquad hPB hinc' Sstar hcenT.1
  refine ⟨hcont, fun V V' hV hV' A hA0 hVV x => ?_, fun V hV => ?_⟩
  · have hV4 : V ∈ chart (4 * D.tests.τ) :=
      chart_mono (by linarith) (chart_of_Ecut hcc' hV)
    have hV4' : V' ∈ chart (4 * D.tests.τ) :=
      chart_mono (by linarith) (chart_of_Ecut hcc' hV')
    refine (hloc V hV4 V' hV4' A hA0 hVV x).trans ?_
    refine mul_le_mul hCl' (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC0.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
  intro μ
  have hVτ : V ∈ chart D.tests.τ := chart_of_Ecut hcc' hV
  have hV8 : V ∈ chart (8 * D.tests.τ) := chart_mono (by linarith) hVτ
  have hP : ∀ x, ∑ Y, g.P φ D.incoming.K x Y = 1 := by
    rw [← hDφ]
    exact hprec.2.2.2.2.1
  have hg4 : L₄ ≤ g.L := by omega
  obtain ⟨hgeoV, hcloseV⟩ := centres_facts hDφ
    (hgeo' g hg hg4 φ D.incoming.K hP hPB D.tests.τ hτ (hττ.trans h4)) hcenT hnear hτ
    (hττ.trans h5) hστ hCgτ hDmτ
  have hV2t : V ∈ chart (2 * tests.τ) := by
    rw [← hDt]
    exact chart_mono (by linarith) hVτ
  obtain ⟨_, ⟨E, hE⟩, hall⟩ := hinv'' g hgL D hDφ hDt hDtr hDr hDw hDp
    ((le_max_left _ _).trans ((le_max_left _ _).trans hDb)) hin' V hV2t
  have hMin : g.IsMinimum D.φ D.b D.tests.τ D.incoming.K D.incoming.U V (Sstar V) := by
    rw [hDφ]
    exact hcenT.1 V hV8
  have hγ : 0 < cs / (L:ℝ)^2 := by
    have : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hdata : ∀ E' : Frame 2 g.X, Stiff.IsFrame (D.pred V) E' →
      ∃ zstar : EuclidCoords g.X 2, (∀ z, D.W V E' z ≤ D.W V E' zstar → z = zstar) ∧
        (∀ x, ‖euclidSite zstar x‖ ≤ D.tests.τ / 32) ∧
        ∀ m ≥ N₀, EuclidPotential (D.WM V E' m) (cs / (L:ℝ)^2) ∧
          IsProbabilityMeasure (euclidLaw D.b (D.WM V E' m)) ∧
          ∀ x u, 0 ≤ u → euclidLaw D.b (D.WM V E' m) {z | u < ‖euclidSite (z - zstar) x‖} ≤
            ENNReal.ofReal (CL * Real.exp (-cL * D.b * u^2)) := by
    intro E' hE'
    obtain ⟨zstar, _, huniq, hzb, hN, _⟩ := hall E' hE'
    refine ⟨zstar, huniq, fun x => ?_, fun m hm => ?_⟩
    · have h := (hzb x).2
      rw [← hDt] at h
      linarith
    · have h := hN (some m) (fun m' h => by cases h; exact hm)
      exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hsp : ∀ (T : Amb 3) (e : Amb 2 →ₗᵢ[ℝ] Amb 3), ‖T‖ = 1 → (∀ a, inner ℝ T (e a) = 0) →
      ∀ z : Amb 2, ∃ A : Amb 2 →L[ℝ] Amb 3,
        HasFDerivAt (fun y => spinAt T e (cutCoord D.trunc D.tests.τ y)) A z ∧
        ∀ v, inner ℝ (spinAt T e (cutCoord D.trunc D.tests.τ z)) (A v) = 0 ∧
          ‖A v‖ ≤ K * ‖v‖ := by
    rw [hDtr]
    exact hspin D.tests.τ hτ (lt_of_le_of_lt (hττ.trans h5) (by norm_num))
  have hex : ∀ E' : Frame 2 g.X,
      Stiff.IsFrame (fun x => (D.centres V x : Amb 3)) E' →
      EuclidPotential (centreExtension D V E') (cs' / (g.L : ℝ)^2) ∧
      ConditionalRange cs' Cs' (centreExtension D V E') ∧
      ∀ z ∈ diskDomain D.tests.σ,
        centreExtension D V E' z = diskBase D V E' (Function.Embedding.refl g.X) z := by
    intro E' hE'
    have hb1 : b₁ ≤ D.b := (le_max_right _ _).trans ((le_max_left _ _).trans hDb)
    have h := hext'' g hgL D hDt hDtr hb1 hin' V hV2t E' hE'
    rw [← hgL, ← hDt] at h
    exact h
  have hCKg : 4 * K^2 * (2 * (g.L : ℝ)^2 / cs' * Real.exp (8 * covRate cs' Cs')) ≤ C := by
    rw [hgL]
    exact hCK
  have hL10 : 10 ≤ g.L := by omega
  exact control_at hin hL10 hvh.le (hττ.trans h5) hστ hb hgeoV hVτ (hcloseV V hVτ) hMin
    ⟨E, hE⟩ hγ
    hCL.le hdata hK hsp hcs' hCs' hex hCL' hCKg rfl (min_le_right _ _)

end SigmaModel
