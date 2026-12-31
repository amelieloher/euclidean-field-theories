module

public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Moments
public import SigmaModel.Proofs.Stiff.Interpolation.Closed.ConditionalInterpolation
public import SigmaModel.Proofs.Stiff.FrameFieldDifference.Proof
public import SigmaModel.Proofs.Stiff.WallDerivatives.Second
public import SigmaModel.Proofs.Stiff.ClockAssembly.Rules

/-!
# PenaltyPairMoments
P2:L2688–2693. Differentiating the interpolation parameter brings in a difference of centre
coordinates. Finite centre range and frame decay control that difference. The site envelopes
use powers of the smoothed wall, so the law's wall moments apply uniformly in its index.
-/

public section

namespace SigmaModel.PenaltyPairMoments

open MeasureTheory Compact Stiff ConditionalTaylor ConditionalWallDerivatives
open scoped ENNReal NNReal

noncomputable section

private theorem centre_small {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {Cc ac : ℝ} {Ader : ℕ → ℝ} {j : ℕ} {Sstar : Config g.Y (d+1) → Config g.X (d+1)}
    (hcent : CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen D.tests.δ
      D.tests.σ Cc ac Ader j Sstar D.centres)
    (hCc : 0 < Cc) (hac : 0 < ac) (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ ≤ 1)
    (hcap : D.tests.τ ≤ (1+16*Cc*((8*CompactMargins.expMass ac) +
      (8*CompactMargins.expMass ac)^2))⁻¹)
    (V : Config g.Y (d+1)) (hV : V ∈ chart (2*D.tests.τ)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (D.pred V) E) (x : g.X) :
    ‖D.centreCoord V E x‖ ≤ 1/16 := by
  let τ := D.tests.τ
  let G := 8*CompactMargins.expMass ac
  let m := g.majorant ac V x
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (by norm_num) (CompactMargins.expMass_pos hac).le
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hm : m ≤ G*τ := (majorant_le hac (by positivity : 0 ≤ 2*τ) V hV x).trans_eq (by
    dsimp [G]
    ring)
  have hV₄ : V ∈ chart (4*τ) := fun e => (hV e).trans_le (by linarith)
  have h0 := (hcent.2.2.2.2 V hV₄ x).2.2
  have hbound : τ^2*m+m^2 ≤ (G+G^2)*τ := by
    have h1 : τ^2 ≤ 1 := by nlinarith
    have h2 : m^2 ≤ (G*τ)^2 := pow_le_pow_left₀ hm0 hm 2
    have h3 : τ^2 ≤ τ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hm0, mul_le_mul_of_nonneg_left h3 (sq_nonneg G)]
  have hden : 0 < 1+16*Cc*(G+G^2) := by positivity
  have hprod : τ*(1+16*Cc*(G+G^2)) ≤ 1 :=
    (le_div_iff₀ hden).mp (by simpa only [one_div] using hcap)
  exact (centreCoord_le D V E hE x).trans (h0.trans
    ((mul_le_mul_of_nonneg_left hbound hCc.le).trans (by nlinarith)))

private theorem centre_convex {g : Grid} {d : ℕ} (A : Endpoints g d)
    (h₀ : ∀ x, ‖A.D.centreCoord A.V₀ A.E₀ x‖ ≤ 1/16)
    (h₁ : ∀ x, ‖A.D.centreCoord A.V₁ A.E₁ x‖ ≤ 1/16)
    (x : g.X) (z : EuclidCoords g.X d) : ‖A.centre x (A.base z)‖ < 1/2 := by
  rw [A.centre_base]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr A.t_le),
    Real.norm_of_nonneg A.t_nonneg]
  have h := add_le_add (mul_le_mul_of_nonneg_left (h₀ x) (sub_nonneg.mpr A.t_le))
    (mul_le_mul_of_nonneg_left (h₁ x) A.t_nonneg)
  linarith

private theorem raise_budget {g : Grid} {d : ℕ} {V W : Config g.Y (d+1)}
    {F : (PairLabel g d → ℝ) → EuclidCoords g.X d → ℝ} {t : ℝ}
    {μ : Measure (EuclidCoords g.X d)} {p : ℝ≥0} {X Y r : ℝ} (hXY : X ≤ Y)
    (h : PairJetBounds V W F t μ p X X r) : PairJetBounds V W F t μ p Y Y r := by
  intro J C hm
  refine ⟨fun hm8 => ?_, fun hm7 => ?_⟩
  · obtain ⟨hmem, hn⟩ := (h J C hm).1 hm8
    exact ⟨hmem, fun y hY w hW => (hn y hY w hW).trans
      (mul_le_mul_of_nonneg_right hXY (Real.exp_nonneg _))⟩
  · obtain ⟨hmem, hn⟩ := (h J C hm).2 hm7
    exact ⟨hmem, fun y hY w hW v hV => (hn y hY w hW v hV).trans
      (mul_le_mul_of_nonneg_right hXY (Real.exp_nonneg _))⟩

end

private theorem assemble (hF : FrameFieldDifference.Stmt) : PenaltyPairMoments.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨r, hr, Lf, hLf, hF⟩ := hF d hd c B a hc hB ha
  obtain ⟨_, _, _, _, hI⟩ :=
    ConditionalInterpolation.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  refine ⟨r/4, by positivity, fun csp hcsp => ?_⟩
  obtain ⟨Li, hLi, hI⟩ := hI csp hcsp
  refine ⟨max Lf Li, by omega, fun L hL h8 M hM p₁ hp₁ M' p Cc ac hM' hp hCc hac => ?_⟩
  obtain ⟨Cf, τF, hCf, hτF, hτF₁, hF⟩ := hF L (by omega)
  let LM : ℝ := 1 + ∑ k ∈ Finset.range 9, M k
  have hLM : 0 < LM := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (hM k).le)
  have hMr (k : ℕ) (hk : k ≤ 8) : M k ≤ LM :=
    (Finset.single_le_sum (fun k _ => (hM k).le) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨τI, σI, hτI, hσI, hσI₁, hI⟩ := hI L (by omega) h8 LM M' p Cc ac hLM hM' hp hCc hac
  let G := 8*CompactMargins.expMass ac
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (CompactMargins.expMass_pos hac).le
  let τC := (1+16*Cc*(G+G^2))⁻¹
  have hτC : 0 < τC := by dsimp [τC]; positivity
  let τ₀ := min τF (min τI τC)
  have hτ₀F : τ₀ ≤ τF := min_le_left _ _
  have hτ₀I : τ₀ ≤ τI := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀C : τ₀ ≤ τC := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ₀, σI, lt_min hτF (lt_min hτI hτC), hτ₀F.trans_lt hτF₁, hσI, hσI₁, ?_⟩
  intro tests ht hrad penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨b₀, _, _, hb₀, _, _, Cp, hCp, hI⟩ :=
    hI tests ht ⟨hrad.1, hrad.2.1.trans hτ₀I, hrad.2.2⟩ penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨T, hT, hsum⟩ := site_sums (r/4) (by positivity) L
  obtain ⟨Γ, hΓ, hprof⟩ := profile_jets ht penCut wallCut
  let Cs := max 1 |Ader 8| * Real.exp (r * (16*j))
  let Cd := 2 * Real.exp (r * (2*j)) * Cs
  let Cfr := 2*(1+Cf)
  let Ccjet := d * (2^8 * Cfr * Cs) + 2^8 * (d * (2^8 * Cfr * Cs + 2^8 * Cfr * Cd))
  have hCcjet : 0 ≤ Ccjet := by dsimp [Ccjet, Cfr, Cs, Cd]; positivity
  obtain ⟨H, n, _, hchord⟩ := radial_chord_bd d radial hCcjet
  let P := 8*n+9
  let q : ℝ≥0 := p₁ * (P : ℝ≥0)
  have hq : 2 ≤ q := hp₁.trans
    (le_mul_of_one_le_right (show 0 ≤ p₁ by positivity) (by dsimp [P]; norm_cast; omega))
  let K := Cp q
  have hK : 0 ≤ K := (hCp q).le
  let H₀ := JetData.compConst 8 Γ H
  have hH₀ : 0 ≤ H₀ := JetData.compConst_nonneg hΓ _
  let C₀ := H₀ * (1+3*K)^P * T
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨b₀, C₀+1, P, hb₀, by positivity, ?_⟩
  intro g hgL D hDφ hDt hDtr hDra hDpc hDw hb hin V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hmatch t ht₀ ht₁ N
  have hτ : 0 < D.tests.τ := hDt ▸ hrad.1
  have hτ' : D.tests.τ ≤ τ₀ := hDt ▸ hrad.2.1
  have hτ₁ : D.tests.τ ≤ 1 := hτ'.trans (hτ₀F.trans hτF₁.le)
  have hb₁ : 1 ≤ D.b := hb₀.trans hb
  have hV (V : Config g.Y (d+1)) (h : V ∈ chart (2*tests.τ)) :
      V ∈ chart (2*D.tests.τ) := by rwa [hDt]
  have hV₄ (V : Config g.Y (d+1)) (h : V ∈ chart (2*tests.τ)) :
      V ∈ chart (4*D.tests.τ) := fun e => ((hV V h) e).trans_le (by linarith)
  let A : Endpoints g d := ⟨D, V₀, V₁, E₀, E₁, hE₀, hE₁, t, ht₀, ht₁, r, hr⟩
  have hfr := hF g hgL hin.1 D hin.2.1 hτ (hτ'.trans hτ₀F) hin.2.2.2.1
    V₀ (hV _ hV₀) V₁ (hV _ hV₁) E₀ E₁ hE₀ hE₁ hmatch
  have hfA : A.FrameBounds Cf := ⟨hCf.le, fun x hx => ((hfr x).1 hx).2,
    fun x m hm hm8 y u hu e he => ((hfr x).2 m hm hm8 y u hu).2 e he⟩
  obtain ⟨Sstar, hcent⟩ := hin.2.2.2.2.2.2.2.1
  have hsmall (V : Config g.Y (d+1)) (hv : V ∈ chart (2*tests.τ)) (E : Frame d g.X)
      (he : Stiff.IsFrame (D.pred V) E) := centre_small hcent hCc hac hτ hτ₁
        (hτ'.trans hτ₀C) V (hV _ hv) E he
  have hprofD : ∀ N s m, 1 ≤ m → m ≤ 8 →
      |iteratedDeriv m (siteProfile D.tests D.penCut D.wallCut N D.b) s| ≤
        Γ * (1 + wallApprox D.tests D.wallCut N s)^9 := by
    intro N s m hm hm8
    cases hDt
    rw [eq_of_heq hDpc, hDw]
    exact hprof N _ hb₁ s m hm hm8
  obtain ⟨S⟩ := A.site_estimates (M := Ccjet) (H := H) (n := n)
    hcent.2.1 (hcent.2.2.2.1 8) hac (hV₄ _ hV₀) (hV₄ _ hV₁)
    hfA hτ₁ (centre_convex A (hsmall _ hV₀ _ hE₀) (hsmall _ hV₁ _ hE₁)) rfl
    (by
      intro Q y v w h₁ h₂ h₃ h₄
      change Q.Bd y 8 (fun p => radialChord D.radial (w p) (v p)) 0 _ 0
      rw [hDra]
      exact hchord h₁ h₂ h₃ h₄)
    hΓ hb₁ hin.2.2.1 hprofD N
  let μ := euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ (some N) t)
  obtain ⟨_, _, hμ, _, hI₀⟩ := hI g hgL D hDφ hDt hDtr hDra hDpc hDw hb
    (ClockSupply.input_mono (fun k hk _ => hMr k hk) hin)
    V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ t ht₀ ht₁ (some N)
  let : IsProbabilityMeasure μ := hμ
  have hMom (x : g.X) :
      MemLp (fun z => euclidSite z x) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (fun z => euclidSite z x) ≤ K ∧
      MemLp (A.wallValue N x) (q : ℝ≥0∞) μ ∧ euclidLp μ q (A.wallValue N x) ≤ K*(1+D.b) := by
    obtain ⟨hZ, hZn, hW⟩ := hI₀ q hq x
    have he : A.wallValue N x = fun z => 1 + wallApprox tests wallCut N
        (radialChord radial (euclidSite z x)
          ((1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x)) := by
      funext z
      unfold Endpoints.wallValue Endpoints.chord
      rw [A.centre_base]
      change 1 + wallApprox D.tests D.wallCut N
        (radialChord D.radial (euclidSite z x) _) = _
      rw [hDt, hDw, hDra]
    rw [he]
    exact ⟨hZ, hZn, hW N rfl⟩
  have hp₁' : 1 ≤ p₁ := (show (1 : ℝ≥0) ≤ 2 by norm_num).trans hp₁
  have h := A.pairJetBounds S hH₀ μ hp₁' hK hb₁ hin.2.2.1 hMom
    (fun y => (hsum g hgL hin.1 y).1)
  exact raise_budget (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg (zero_le_one.trans hb₁) _)) h

end SigmaModel.PenaltyPairMoments

namespace SigmaModel

/-- Uniform mixed penalty and wall moments, including decay from the marked parameter. -/
theorem PenaltyPairMoments.proof : PenaltyPairMoments.Stmt :=
  PenaltyPairMoments.assemble FrameFieldDifference.proof

end SigmaModel
