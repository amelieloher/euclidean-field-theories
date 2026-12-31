module

public import SigmaModel.Statements.Stiff.Locality
public import SigmaModel.Proofs.Stiff.RegularPairMoments.Assembly
public import SigmaModel.Proofs.Stiff.Interpolation.Proof
public import SigmaModel.Proofs.Stiff.RegularFamily.Main

/-!
# RegularPairMoments
P2:L2690–2691 for the regular interpolation (with the jets of P2:L2643–2646): the moments of the
mixed derivatives of the interpolated family without the wall.

`RegularPotentialJets` and `RegularPotentialDifference` are hypotheses. `ConditionalInterpolation`
(through `ConditionalTaylor`) and `RegularFamily` are used as proved. The constant `K` comes from
the two jet constants and from a universal bound of the site moments: the coordinates are at most
`τ/32` off the tail, and the strength absorbs the tail.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.RegularPairMoments

open SigmaModel.Compact SigmaModel.Stiff

private theorem stepRegular_le {g : Grid} {n : ℕ} {τ csp b M' p C : ℝ} {M : ℕ → ℝ}
    {U : Config g.X n → ℝ} {K : Matrix g.X g.X ℝ}
    (h : Pred.StepRegular τ csp b M M' p U K) (hM : ∀ k ≤ 8, M k ≤ C) :
    Pred.StepRegular τ csp b (fun _ => C) M' p U K := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun m hm hm₈ I v hv q hq => ?_⟩
  obtain ⟨hb, hcmp⟩ := h.2.2.2 m hm hm₈ I v hv q hq
  exact ⟨hb.trans (mul_le_mul_of_nonneg_right (hM _ (max_le (by norm_num) hm₈))
    (Real.exp_nonneg _)), hcmp⟩

private theorem radii_mono {t : Tests} {τ₀ σ₀ τ₁ σ₁ : ℝ} (h : ConditionalRadii t τ₀ σ₀)
    (hτ : τ₀ ≤ τ₁) (hσ : σ₀ ≤ σ₁) : ConditionalRadii t τ₁ σ₁ :=
  ⟨h.1, h.2.1.trans hτ, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hσ h.1.le), h.2.2.2.2⟩

/-- The exponential mass of the fine sites seen from one block. -/
private theorem fine_mass {g : Grid} (hg : g.Legal) {r B : ℝ}
    (h : ∀ (R : ℕ) [NeZero R] (x : Site R R), ∑ y, Real.exp (-r * siteDist x y) ≤ B)
    (Y : g.Y) :
    ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ ((g.L+1 : ℕ) : ℝ)^2 * B :=
  (CompactMinimumComparison.block_sum_le g hg (fun Z => Real.exp (-r * siteDist Y Z))
    (fun _ => Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h g.coarse Y) (by positivity))

end SigmaModel.RegularPairMoments

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.RegularPairMoments

/-- P2:L2690–2691 for the regular interpolation, given the jets of the regular potential at one
field and their difference at two fields. -/
theorem RegularPairMoments.proof_of (h₁ : RegularPotentialJets.Stmt)
    (h₂ : RegularPotentialDifference.Stmt) : RegularPairMoments.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  have hd0 : 0 < d := by omega
  obtain ⟨rJ, hrJ, hJ⟩ := h₁ d hd c B a hc hB ha trunc
  obtain ⟨rD, hrD, hDf⟩ := h₂ d hd c B a hc hB ha trunc
  obtain ⟨cs, Cs, _, _, hCI⟩ := ConditionalInterpolation.proof_of ConditionalTaylor.proof
    d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cF, _, hF⟩ := RegularFamily.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rate, hratedef⟩ : ∃ rate : ℝ, rate = min rJ rD := ⟨_, rfl⟩
  have hrate : 0 < rate := hratedef ▸ lt_min hrJ hrD
  have hrateJ : rate ≤ rJ := hratedef ▸ min_le_left _ _
  have hrateD : rate ≤ rD := hratedef ▸ min_le_right _ _
  refine ⟨rate, hrate, fun csp hcsp => ?_⟩
  obtain ⟨LJ, hLJ, hJ⟩ := hJ csp hcsp
  obtain ⟨LD, _, hDf⟩ := hDf csp hcsp
  obtain ⟨LI, _, hCI⟩ := hCI csp hcsp
  obtain ⟨LF, _, hF⟩ := hF csp hcsp
  refine ⟨max (max LJ LD) (max LI LF), hLJ.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun L hL h8 M hM p₁ hp₁ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨CJ, τJ, hCJ, hτJ, hτJ1, hJ⟩ := hJ L hL.1.1 h8 M hM
  obtain ⟨CD, τD, hCD, hτD, _, hDf⟩ := hDf L hL.1.2 h8 M hM
  obtain ⟨B₁, hB₁, hmass⟩ := CompactMinimumComparison.graph_exp_mass hrate
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ((L+1 : ℕ) : ℝ)^2 * B₁ := ⟨_, rfl⟩
  have hS : 0 < S := hSdef ▸ by positivity
  obtain ⟨BW, hBWdef⟩ : ∃ BW : ℝ, BW = 1 + 2^2 * S := ⟨_, rfl⟩
  have hBW : 0 < BW := hBWdef ▸ by positivity
  refine ⟨2 * BW * (CJ + CD), by positivity, fun M' p Cc ac hM' hp hCc hac => ?_⟩
  obtain ⟨MC, hMCdef⟩ : ∃ MC : ℝ, MC = 1 + ∑ k ∈ Finset.range 9, M k := ⟨_, rfl⟩
  have hMC : 0 < MC := by
    have h := Finset.sum_nonneg (s := Finset.range 9) fun k _ => (hM k).le
    rw [hMCdef]
    linarith
  have hMle (k : ℕ) (hk : k ≤ 8) : M k ≤ MC := by
    have h := Finset.single_le_sum (s := Finset.range 9) (fun j _ => (hM j).le)
      (Finset.mem_range.mpr (show k < 9 by omega))
    rw [hMCdef]
    linarith
  obtain ⟨τI, σI, hτI, hσI, hσI', hCI⟩ :=
    hCI L hL.2.1 h8 MC M' p Cc ac hMC hM' hp hCc hac
  obtain ⟨τF, σF, hτF, _, hσF, _, hF⟩ := hF L hL.2.2 h8 M hM M' p Cc ac hM' hp hCc hac
  refine ⟨min (min τJ τD) (min τI τF), min σI σF,
    lt_min (lt_min hτJ hτD) (lt_min hτI hτF),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hτJ1, lt_min hσI hσF,
    (min_le_left _ _).trans_lt hσI', fun tests hv hr pen wall j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨bI, C, c₁, hbI, hC, hc₁, Cp, _, hCI⟩ := hCI tests hv
    (radii_mono hr ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _))
    pen wall j Ader Ch ch hCh hch
  obtain ⟨bF, _, N₀, _, hF⟩ := hF tests hv
    (radii_mono hr ((min_le_right _ _).trans (min_le_right _ _)) (min_le_right _ _))
    pen wall j Ader Ch ch hCh hch
  have hτ : 0 < tests.τ := hr.1
  have hτ1 : tests.τ < 1 :=
    (hr.2.1.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt hτJ1
  have hc' : 0 < c₁ * tests.τ^2 := mul_pos hc₁ (pow_pos hτ 2)
  have h1p : (1 : ℝ≥0) ≤ p₁ := one_le_two.trans hp₁
  have h2p : (1 : ℝ≥0) ≤ 2*p₁ := one_le_mul one_le_two h1p
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ≥0, q = 2*(2*p₁) := ⟨_, rfl⟩
  have hq : 1 ≤ q := hqdef ▸ one_le_mul one_le_two h2p
  have h2q : (2 : ℝ≥0) ≤ 2*q := le_mul_of_one_le_right (by positivity) hq
  have h2qr : (0 : ℝ) < ((2*q : ℝ≥0) : ℝ) := by
    exact_mod_cast two_pos.trans_le h2q
  obtain ⟨bT, hbT⟩ := tail_cost_small (K := Cp (2*q)) (C := C) hc' h2qr
  obtain ⟨bc, _, hcut⟩ := RegularSizeEstimate.cutLoss_moment hτ hτ1.le hC.le hc' (2*p₁) h2p
  refine ⟨max (max bI bF) (max bT bc), hbI.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun g hgL D hDφ hDt htr hra hpen hwall hb hIn V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hMF t ht0 ht1 => ?_⟩
  simp only [max_le_iff] at hb
  have hIn₀ := hIn
  obtain ⟨hlegal, hbump, hvalid, hprec, hquad, hreg, hbτ, hcent, hhist⟩ := hIn
  have hIn' : D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => MC) Ader j :=
    ⟨hlegal, hbump, hvalid, hprec, hquad, stepRegular_le hreg hMle, hbτ, hcent, hhist⟩
  obtain ⟨-, -, hprob, htail, hmom⟩ := hCI g hgL D hDφ hDt htr hra hpen hwall hb.1.1 hIn'
    V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ t ht0 ht1 none
  have : IsProbabilityMeasure (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ none t)) := hprob
  obtain ⟨⟨U₀, hU₀, hfam₀⟩, hid₀, -⟩ := hF g hgL D hDφ hDt htr hra hpen hwall hb.1.2 hIn₀
    V₀ hV₀ E₀ hE₀ none (fun _ h => by simp at h)
  obtain ⟨⟨U₁, hU₁, hfam₁⟩, hid₁, -⟩ := hF g hgL D hDφ hDt htr hra hpen hwall hb.1.2 hIn₀
    V₁ hV₁ E₁ hE₁ none (fun _ h => by simp at h)
  obtain ⟨O, hO, hint⟩ := pair_interpolated D V₀ V₁ E₀ E₁ hfam₀.1.1 hfam₁.1.1
    hfam₀.1.2.1 hfam₁.1.2.1 hU₀ hU₁
  -- the tail of one site, also on the sphere
  have htail' (x : g.X) := closed_tail hd0 D.b _ x (r := tests.τ/32)
    (m := ENNReal.ofReal (C * Real.exp (-(c₁ * tests.τ^2) * D.b))) (by
      refine (htail x rfl).trans_eq ?_
      congr 3
      ring)
  have hsite (x : g.X) :
      MemLp (fun z => ‖euclidSite z x‖) ((2*(2*p₁) : ℝ≥0) : ℝ≥0∞)
        (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ none t)) ∧
      euclidLp (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ none t)) (2*(2*p₁))
        (fun z => ‖euclidSite z x‖) ≤ 2 := by
    obtain ⟨hm, hK, -⟩ := hmom (2*q) h2q x
    obtain ⟨hmem, hbound⟩ := moment_of_small_tail hq _ x (r := tests.τ/32) (by positivity)
      (mul_nonneg hC.le (Real.exp_nonneg _)) hm hK
      ((measure_mono fun z (hz : tests.τ/32 < ‖euclidSite z x‖) => hz.le).trans (htail' x))
    rw [← hqdef]
    refine ⟨hmem, hbound.trans ?_⟩
    have h := hbT D.b hb.2.1
    linarith
  have hweight (Y : g.Y) := RegularSizeEstimate.siteWeight_moment h2p
    (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ none t)) (r := rate) (K := 2) (S := S) (Y := Y)
    hsite (by rw [hSdef, ← hgL]; exact fine_mass hlegal hmass Y)
  rw [← hBWdef] at hweight
  have hDτ : D.tests.τ = tests.τ := by rw [hDt]
  have hτD0 : 0 < D.tests.τ := hDτ ▸ hτ
  have hDbump : IsBump D.φ := hDφ ▸ hφ
  have hVD (V : Config g.Y (d+1)) (hV : V ∈ chart (2*tests.τ)) : V ∈ chart (2*D.tests.τ) :=
    hDτ ▸ hV
  have hττ : D.tests.τ ≤ min (min τJ τD) (min τI τF) := hDτ ▸ hr.2.1
  have hτJ' : D.tests.τ ≤ τJ := hττ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτD' : D.tests.τ ≤ τD := hττ.trans ((min_le_left _ _).trans (min_le_right _ _))
  refine pairJetBounds_of_pointwise hint ht0 ht1 (hO t) _ (τ := tests.τ) (rate := rate)
    (A := CJ) (A' := CD * (1+M')) (B := BW) hrate.le hCJ.le (by positivity)
    (fun m hm I => hcut D.b hb.2.2 g d _ htail' m hm I) hweight ?_ ?_ hτ.le ?_ ?_
  · intro J C hm1 hm8 z i I E
    have hn := (RegularSizeEstimate.mixed_basis_labels J C).2.1
    have hE (V : Config g.Y (d+1)) (hV : V ∈ chart (2*tests.τ)) (E' : Frame d g.X)
        (hE' : Stiff.IsFrame (D.pred V) E') :
        |conditionalJet (D.family V E' none) V z I
          (fun k => ((mixedLabels J C).get k).2)| ≤ E := by
      have h := hJ g hgL hlegal D hDbump htr hτD0 hτJ' hbτ hprec hquad M' p hM' hreg V
        (hVD V hV) E' hE' z _ hm1 hm8 I (fun k => ((mixedLabels J C).get k).2) hn i
      rw [hDτ] at h
      refine h.trans ?_
      dsimp only [E]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (siteWeight_antitone hrateJ _ _)
        (mul_nonneg hCJ.le (cutLoss_nonneg hτ.le _ _))) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _)
        (mul_nonneg (mul_nonneg hCJ.le (cutLoss_nonneg hτ.le _ _)) (siteWeight_nonneg _ _ _))
      exact mul_le_mul_of_nonneg_right (neg_le_neg hrateJ) (Nat.cast_nonneg _)
    exact ⟨(congrArg abs (hid₀ J C z)).trans_le (hE V₀ hV₀ E₀ hE₀),
      (congrArg abs (hid₁ J C z)).trans_le (hE V₁ hV₁ E₁ hE₁)⟩
  · intro J C hm1 hm7 z i I
    have hn := (RegularSizeEstimate.mixed_basis_labels J C).2.1
    have h := hDf g hgL hlegal D hDbump htr hτD0 hτD' hbτ hprec hquad M' p hM' hreg V₀
      (hVD V₀ hV₀) V₁ (hVD V₁ hV₁) E₀ E₁ hE₀ hE₁ hMF z _ hm1 hm7 I
      (fun k => ((mixedLabels J C).get k).2) hn i
    rw [hDτ] at h
    rw [hid₀ J C z, hid₁ J C z]
    refine h.trans ?_
    have hA : 0 ≤ CD * (1+M') * cutLoss tests.τ z I :=
      mul_nonneg (by positivity) (cutLoss_nonneg hτ.le _ _)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (siteWeight_antitone hrateD _ _) hA)
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (mul_nonneg hA (siteWeight_nonneg _ _ _))
    have hch : 0 ≤ changedDist V₀ V₁ (blockLabel g (I i)) :=
      Real.iInf_nonneg fun _ => Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (neg_le_neg hrateD) (add_nonneg (Nat.cast_nonneg _) hch)
  · have h : 0 ≤ BW * CD := mul_nonneg hBW.le hCD.le
    linear_combination 2 * h
  · have h : 0 ≤ BW * CJ * (1+M') := by
      have := hBW.le
      have := hCJ.le
      have := hM'.le
      positivity
    linear_combination 2 * h

end SigmaModel
