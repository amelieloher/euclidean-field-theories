module

public import SigmaModel.Proofs.Stiff.RegularSize.LawMoments
public import SigmaModel.Proofs.Stiff.RegularSize.ModifiedMoments
public import SigmaModel.Proofs.Stiff.RegularFamily.Main
public import SigmaModel.Proofs.Stiff.RegularOutput.Proof
public import SigmaModel.Proofs.Stiff.WallDerivatives.Proof
import SigmaModel.Proofs.Stiff.Inverse.Centre
import SigmaModel.Proofs.Stiff.Inverse.Range

/-! # Wall family and law inputs for RegularSizeEstimate (P2:L2505–2564). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory
open scoped ENNReal

/-- The data needed for response trees and the passage to the exact integral
at one field, after all radii and profiles have been specified. -/
structure WallField {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (n : ℕ) (γ r B η T S : ℝ) : Prop where
  potential : EuclidPotential (D.WM V E n) γ
  range : ConditionalRange r B (D.WM V E n)
  probability : IsProbabilityMeasure (euclidLaw D.b (D.WM V E n))
  family : ∃ U : Set (g.Y × Fin (d+1) → ℝ),
    fieldCoord V ∈ U ∧ EuclidFamily U (D.ambientFamily V E (some n)) γ
  mixed : ∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) z,
    euclidJet (D.ambientFamily V E (some n)) J C (fieldCoord V) z =
      conditionalJet (D.family V E (some n)) V z
        (fun i : Fin (mixedLabels J C).length => ((mixedLabels J C).get i).1)
        (fun i => ((mixedLabels J C).get i).2)
  pure : ∀ (m : ℕ) (I : Fin m → g.Y × Fin (d+1)),
    euclidParamPartial (fun θ => euclidFreeEnergy D.b (D.ambientFamily V E (some n) θ))
        (List.ofFn I) (fieldCoord V) =
      jet (D.logIntegral V E (some n)) V (fun i => (I i).1)
        (fun i => EuclideanSpace.single (I i).2 1)
  moments : LawMoments (euclidLaw D.b (D.WM V E n)) D.tests.τ η T S
  penalty : ∀ k, 1 ≤ k → k ≤ 8 → ∀ (I : Fin k → g.X ⊕ g.Y)
      (v : Fin k → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
    let f := fun z => conditionalJet (fun V' => D.J V' (D.localFrame V E V') n) V z I v
    let μ := euclidLaw D.b (D.WM V E n)
    MemLp f 16 μ ∧ euclidLp μ 16 f ≤ D.tests.τ * Real.exp (-η * diameter (blockLabel g ∘ I))

private theorem family_mass_mono {g : Grid} {d : ℕ} {U : Set (g.Y × Fin (d+1) → ℝ)}
    {W : (g.Y × Fin (d+1) → ℝ) → EuclidCoords g.X d → ℝ} {γ γ' : ℝ}
    (h : EuclidFamily U W γ) (hγ : 0 < γ') (hm : γ' ≤ γ) : EuclidFamily U W γ' :=
  ⟨h.1, fun θ hθ => ConditionalInverse.potential_mass_mono hγ hm (h.2.1 θ hθ), h.2.2⟩

theorem radii_mono {tests : Tests} {t s t' s' : ℝ}
    (h : ConditionalRadii tests t s) (ht : t ≤ t') (hs : s ≤ s') :
    ConditionalRadii tests t' s' :=
  ⟨h.1, h.2.1.trans ht, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hs h.1.le), h.2.2.2.2⟩

/-- Assemble the wall input on the enlarged chart. The rate available for
the added wall term precedes L, and its size is absorbed into the radius
at the inverse temperature threshold. -/
theorem prepare_wall_fields (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ)
    {c B a vh : ℝ} (hc : 0 < c) (hB : 0 < B) (ha : 0 < a) (hvh : 0 < vh)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)) :
    ∃ γ r R : ℝ, 0 < γ ∧ 0 < r ∧ 0 < R ∧
    ∀ η, 0 < η → η ≤ min r (min a vh)/16 →
    ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
      ∀ (M : ℕ → ℝ), (∀ k, 0 < M k) → ∀ M' p Cc ac : ℝ,
        0 < M' → 0 < p → 0 < Cc → 0 < ac →
      ∃ T τ₀ σ₀ : ℝ, 0 < T ∧ 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
      ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
      ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2)
        (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∃ N₀ : ℕ,
      ∀ (g : Grid), g.L = L → ∀ D : ConditionalData g d,
        D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
        HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
        D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
        (∀ V ∈ chart (2*tests.τ), ∀ q : Config g.X (d+1),
          (∀ x, residualChord q (D.centres V) x ≤ 2*tests.σ) → q ∈ chart (tests.τ/2)) ∧
        ∀ V ∈ chart (2*tests.τ),
          (∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*tests.σ < tests.τ/32) ∧
          ∃ E : Frame d g.X, Stiff.IsFrame (D.pred V) E ∧
          ∀ n ≥ N₀,
            WallField D V E n (γ/(L : ℝ)^2) r R η T
              (((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (η/2)) := by
  obtain ⟨r, R, hr, hR, hconv⟩ := ConditionalConvexity.proof d hd φ hφ c B a vh
    hc hB ha hvh trunc radial
  obtain ⟨γ', hγ', hFam⟩ := RegularFamily.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  let γ := min r γ'
  have hγ : 0 < γ := lt_min hr hγ'
  refine ⟨γ, r, R, hγ, hr, hR, ?_⟩
  intro η hη hηR csp hcsp
  obtain ⟨Lc, hLc, hconv⟩ := hconv csp hcsp
  obtain ⟨Lf, _, hFam⟩ := hFam csp hcsp
  obtain ⟨Lw, _, hWall⟩ := ConditionalWallDerivatives.proof d hd trunc radial c B a csp vh
    hc hB ha hcsp hvh
  obtain ⟨Lo, _, hOut⟩ := RegularOutput.proof d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  refine ⟨Lc+Lf+Lw+Lo, by omega, ?_⟩
  intro L hL hLcsp M hM M' p Cc ac hM' hp hCc hac
  let Mc := 1 + ∑ k ∈ Finset.range 9, M k
  have hMc : 0 < Mc := by
    dsimp [Mc]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (hM k).le)
  have hMc' (k : ℕ) (hk : k ≤ 8) : M k ≤ Mc := by
    have hh := Finset.single_le_sum (s := Finset.range 9) (fun k _ => (hM k).le)
      (Finset.mem_range.mpr (show k < 9 by omega))
    dsimp only [Mc]
    linarith
  obtain ⟨τc, σc, CL, cL, hτc, hτc', hσc, hσc', hCL, hcL, hconv⟩ :=
    hconv L (by omega) hLcsp Mc M' p Cc ac hMc hM' hp hCc hac
  obtain ⟨τf, σf, hτf, _, hσf, _, hFam⟩ :=
    hFam L (by omega) hLcsp M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τw, σw, hτw, _, hσw, _, hWall⟩ :=
    hWall L (by omega) hLcsp M M' p Cc ac hM' hp hCc hac
  obtain ⟨τo, σo, hτo, _, hσo, _, hOut⟩ :=
    hOut L (by omega) hLcsp M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨T, τm, hT, hτm, _, hMom⟩ := prepare_law_moments L hη hCL.le hcL
  let τ₀ := min τc (min τf (min τw (min τo τm)))
  let σ₀ := min σc (min σf (min σw σo))
  have hτ₀c : τ₀ ≤ τc := min_le_left _ _
  have hσ₀c : σ₀ ≤ σc := min_le_left _ _
  refine ⟨T, τ₀, σ₀, hT, lt_min hτc (lt_min hτf (lt_min hτw (lt_min hτo hτm))),
    hτ₀c.trans_lt hτc', lt_min hσc (lt_min hσf (lt_min hσw hσo)), hσ₀c.trans_lt hσc', ?_⟩
  intro tests hv hrad penCut wallCut j Ader Ch ch hCh hch
  have hradc := radii_mono hrad hτ₀c hσ₀c
  have htf : τ₀ ≤ τf := (min_le_right τc _).trans (min_le_left τf _)
  have htw : τ₀ ≤ τw := (min_le_right τc _).trans ((min_le_right τf _).trans (min_le_left τw _))
  have hto : τ₀ ≤ τo := (min_le_right τc _).trans
    ((min_le_right τf _).trans ((min_le_right τw _).trans (min_le_left τo τm)))
  have htm : τ₀ ≤ τm := (min_le_right τc _).trans
    ((min_le_right τf _).trans ((min_le_right τw _).trans (min_le_right τo τm)))
  have hsf : σ₀ ≤ σf := (min_le_right σc _).trans (min_le_left σf _)
  have hsw : σ₀ ≤ σw := (min_le_right σc _).trans ((min_le_right σf _).trans (min_le_left σw σo))
  have hso : σ₀ ≤ σo := (min_le_right σc _).trans ((min_le_right σf _).trans (min_le_right σw σo))
  have hradf := radii_mono hrad htf hsf
  have hradw := radii_mono hrad htw hsw
  have hrado := radii_mono hrad hto hso
  obtain ⟨bc, hbc, Nc, _, hconv⟩ := hconv tests hv hradc penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨bf, _, Nf, _, hFam⟩ := hFam tests hv hradf penCut wallCut j Ader Ch ch hCh hch
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hγL : 0 < r/(L : ℝ)^2 := by positivity
  obtain ⟨Cw, cw, hCw, hcw, hWall⟩ := hWall tests hv hradw penCut wallCut j Ader Ch ch hCh hch
    (r/(L : ℝ)^2) R r CL cL hγL hR hr hCL hcL 16 (by norm_num)
  obtain ⟨bw, _, hSmall⟩ := wall_exponential_below_radius hCw.le hcw hrad.1
  obtain ⟨bm, _, hMom⟩ := hMom tests.τ hrad.1 (hrad.2.1.trans htm)
  let b₀ := max bc (max bf (max bw bm))
  let N₀ := max Nc Nf
  refine ⟨b₀, hbc.trans (le_max_left _ _), N₀, ?_⟩
  intro g hg D hDφ hDt hDtr hDr hDp hDw hb hD
  have hbc' : bc ≤ D.b := (le_max_left _ _).trans hb
  have hbf : bf ≤ D.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbw : bw ≤ D.b := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hbm : bm ≤ D.b := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hreg : Pred.StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K :=
    hD.2.2.2.2.2.1
  have hreg' : Pred.StepRegular D.tests.τ csp D.b (fun _ => Mc) M' p D.incoming.U D.incoming.K := by
    refine ⟨hreg.1, hreg.2.1, hreg.2.2.1, fun m hm hm₈ I v hv q hq => ?_⟩
    obtain ⟨h₁, h₂⟩ := hreg.2.2.2 m hm hm₈ I v hv q hq
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (hMc' _ (max_le (by decide) hm₈))
      (Real.exp_nonneg _)), h₂⟩
  have hD' : D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => Mc) Ader j :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hreg', hD.2.2.2.2.2.2⟩
  have hOut := (hOut tests hv hrado j Ader Ch ch hCh hch g hg D hDφ hDt hD).1
  refine ⟨fun V hV q hq => ((hOut V hV).2 q hq).1, ?_⟩
  intro V hV
  obtain ⟨_, ⟨E, hE⟩, hconv⟩ :=
    hconv g hg D hDφ hDt hDtr hDr hDw hDp hbc' hD' V hV
  obtain ⟨zstar, hmin, huniq, hstar, hlaw⟩ := hconv E hE
  have hstar' (x : g.X) : ‖euclidSite zstar x‖ ≤ tests.τ/64 := (hstar x).2.le
  have htau : 0 < D.tests.τ := hDt ▸ hrad.1
  have hz (x : g.X) : ‖euclidSite zstar x‖ ≤ D.tests.τ/32 := by
    rw [hDt]
    linarith [hstar' x, hrad.1]
  obtain ⟨Sstar, hCtr⟩ := hD.2.2.2.2.2.2.2.1
  have hV4 : V ∈ chart (4*D.tests.τ) := fun e => (hV e).trans_le (by rw [hDt]; linarith [hrad.1])
  have hnear (x : g.X) : ‖euclidSite zstar x - D.centreCoord V E x‖ ≤
      Real.sqrt (D.tests.kpen * D.tests.δ)/4 := by
    refine (ConditionalInverse.centre_near_minimum hE htau huniq hz
      (hCtr.1 V (fun e => (hV4 e).trans_le (by linarith))) (fun y => (hCtr.2.2.2.2 V hV4 y).1)
      x).trans ?_
    linarith [Real.sqrt_nonneg (D.tests.kpen*D.tests.δ)]
  refine ⟨(hOut V hV).1, E, hE, ?_⟩
  intro n hn
  have hNc : Nc ≤ n := (le_max_left _ _).trans hn
  have hNf : Nf ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hpot, hrng, _, _, hprob, htail⟩ := hlaw (some n) (fun m hm => by cases hm; exact hNc)
  obtain ⟨⟨U, hU, hF⟩, hmix, hpure⟩ := hFam g hg D hDφ hDt hDtr hDr hDp hDw hbf hD V hV E hE
    (some n) (fun m hm => by cases hm; exact hNf)
  let μ := euclidLaw D.b (D.WM V E n)
  let _ : IsProbabilityMeasure μ := hprob
  have hbτ : (tests.τ^2)⁻¹ ≤ D.b := hDt ▸ hD.2.2.2.2.2.2.1
  have hmom := hMom D.b hbm hbτ g d hg hD.1 μ zstar hstar' htail
  have hpen := (hWall g hg D hDt hDtr hDr hDp hDw hD V hV E hE n hpot hrng zstar hmin
    (by simpa only [hDt] using hnear) htail).2
  refine ⟨ConditionalInverse.potential_mass_mono (by positivity)
      (by dsimp [γ]; gcongr; exact min_le_left _ _) hpot,
    hrng, hprob, ⟨U, hU, family_mass_mono hF (by positivity)
      (by dsimp [γ]; gcongr; exact min_le_right _ _)⟩, hmix, hpure, hDt.symm ▸ hmom, ?_⟩
  intro k hk hk₈ I v hv
  obtain ⟨hm, hbd⟩ := hpen k hk hk₈ I v hv
  refine ⟨by simpa only [ENNReal.coe_ofNat] using hm, ?_⟩
  rw [hDt]
  refine hbd.trans ?_
  rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  have he : Real.exp (-(min r (min a vh) * diameter (blockLabel g ∘ I) / 16)) ≤
      Real.exp (-η * diameter (blockLabel g ∘ I)) := by
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right hηR (Nat.cast_nonneg (diameter (blockLabel g ∘ I)))
      linarith)
  exact mul_le_mul (hSmall D.b hbw) he (Real.exp_nonneg _) hrad.1.le

end SigmaModel.RegularSizeEstimate
