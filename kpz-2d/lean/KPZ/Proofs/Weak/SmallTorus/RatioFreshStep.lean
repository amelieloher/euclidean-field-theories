module

public import KPZ.Proofs.Sec08.RemovalRatio.RevealEstimate
public import KPZ.Proofs.Sec08.RemovalRatio.Reweight
public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.RemovalRatio.Annealed
import KPZ.Proofs.Sec08.RemovalRatio.Doubling
import KPZ.Proofs.Sec08.RemovalRatio.FrozenMoments
import KPZ.Proofs.Sec08.RemovalRatio.Moments
import KPZ.Proofs.Sec08.RemovalRatio.PairDoubling
import KPZ.Proofs.Weak.SmallTorus.RatioReveal
import KPZ.Proofs.Weak.SmallTorus.RatioPairDoubling

/-!
# The one-step doubling bound after freezing

Copy of `lean/KPZ/Proofs/Sec08/RemovalRatio/FreshStep.lean` (original paper)
for tori of side `1 ≤ l` in place of `8 ≤ l`, in the namespace `KPZ.Removal.SmallTorus` under the
same names, for paper 1, Lemma A.5 (`l.removal`). The
hypothesis on `l` enters only through `KPZ.Weak.TwoPaths.Stmt` (paper 1, Lemma A.4 for `1 ≤ l`,
`0 < t ≤ 1`), applied at times `r ≤ 1` (original paper: `r ≤ 4`, with `Moments.partKernel.Stmt`).

Apply weighted Jensen to the pair law, then the annealed bridge estimate
(Step 2 of the proof of Lemma 8.5).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal.SmallTorus

/-- Average a squared mass times the new pair test after applying Jensen inside
the normalized pair law. -/
private theorem ratio_fresh_weighted_moment {Ω : Type} [MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {A : Set ℝ} (hA : MeasurableSet A) (hAf : volume A < ⊤)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    {W : Path × Ω → ℝ≥0∞} (hW : Measurable W)
    (hWfix : ∀ X, (fun ω => W (X, ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal (weight η d v ξ A X ω))
    {F : Path × Path → ℝ≥0∞} (hF : Measurable F) {m : ℝ} (hm : 1 ≤ m) :
    let Q (ω : Ω) := ∫⁻ X, W (X, ω) ∂μ
    let L (ω : Ω) := reweightedLaw μ (fun X => W (X, ω))
    (∫⁻ ω, Q ω ^ 2 * (∫⁻ p, F p ∂(L ω).prod (L ω)) ^ m ∂P) ≤
      ∫⁻ p : Path × Path, ENNReal.ofReal (Real.exp (∫ t in A,
        periodize l (pairPotential η d v) ((p.1 - p.2) t))) * F p ^ m ∂(μ.prod μ) := by
  intro Q L
  have hpos (X : Path) : ∀ᵐ ω ∂P, W (X, ω) ≠ 0 := (hWfix X).mono fun ω h =>
    h.trans_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hQ := ratio_freshMass_pos_finite μ hW
    (ratio_freshMean hξ η hd hv hdl hA hAf hWfix) hpos
  let w (p : Ω × (Path × Path)) := W (p.2.1, p.1) * W (p.2.2, p.1)
  have hw : Measurable w := (hW.comp (measurable_snd.fst.prodMk measurable_fst)).mul
    (hW.comp (measurable_snd.snd.prodMk measurable_fst))
  have hL (ω : Ω) : IsProbabilityMeasure ((L ω).prod (L ω)) := by
    let _ := reweightedLaw_probability μ (fun X => W (X, ω))
    exact inferInstanceAs (IsProbabilityMeasure ((reweightedLaw μ _).prod (reweightedLaw μ _)))
  have hnorm : ∀ᵐ ω ∂P, Q ω ^ 2 • (L ω).prod (L ω) =
      (μ.prod μ).withDensity (fun p => w (ω, p)) := by
    filter_upwards [hQ] with ω h
    exact reweightedLaw_prod_cancel μ (hW.comp measurable_prodMk_right) (Q ω) rfl h.1 h.2
  let G (p : Path × Path) := ENNReal.ofReal (Real.exp (∫ t in A,
    periodize l (pairPotential η d v) ((p.1 - p.2) t))) * F p ^ m
  have hpair : (∫⁻ p, ∫⁻ ω, w (ω, p) * F p ^ m ∂P ∂(μ.prod μ)) ≤
      ∫⁻ p, 1 * G p ∂(μ.prod μ) := by
    apply lintegral_mono
    intro p
    have h := ratio_freshPair hξ η hd hv hdl hA hAf hWfix p (F p ^ m)
    change (∫⁻ ω, (W (p.1, ω) * W (p.2, ω)) * F p ^ m ∂P) ≤ 1 * G p
    rw [h, one_mul]
  simpa only [one_mul, G] using
    ratio_doubling P (μ.prod μ) (fun ω => (L ω).prod (L ω)) hL hw hnorm hF hm 1 hpair

/-- Replace a measurable active subset of two bands by the full bands. -/
private theorem ratio_active_two_bands {w : Plane → ℝ} (hw : Continuous w)
    {K : ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwK : ∀ x, w x ≤ K)
    {A : Set ℝ} {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hA : A ⊆ Set.Icc a b ∪ Set.Icc c d) (X : Path) :
    ENNReal.ofReal (Real.exp (∫ t in A, w (X t))) ≤
      interaction w a b X * interaction w c d X := by
  let S := Set.Ioc a b ∪ Set.Ioc c d
  have hS : S =ᵐ[(volume : Measure ℝ)] Set.Icc a b ∪ Set.Icc c d :=
    Ioc_ae_eq_Icc.union Ioc_ae_eq_Icc
  have hA' : A ∩ S =ᵐ[(volume : Measure ℝ)] A := by
    refine (EventuallyEqSet.inter EventuallyEq.rfl hS).trans ?_
    rw [Set.inter_eq_left.2 hA]
  rw [← setIntegral_congr_set hA']
  exact ratio_interaction_two_bands hw hw0 hwK hab hbc hcd Set.inter_subset_right X

/-- The frozen one-step estimate on `Q_r² J_{2r}^m` in Step 2 of the proof of Lemma 8.5. -/
public theorem ratio_frozen_doubling (hK : KPZ.Weak.TwoPaths.Stmt) (η : Mollifier)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (m : ℝ) (hm : 1 ≤ m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {s h r : ℝ}, 0 < r → r ≤ 1 → 3 * r ≤ h → ∀ q : Option Plane,
      ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
      μ.map (Path.clamp s (s + 2 * h)) =
        tiltedBridgeKernel s h q ∘ₘ μ.map (fun X => (X s, X (s + 2 * h))) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsWhiteNoise l ξ P →
      ∀ {A : Set ℝ}, MeasurableSet A → volume A < ⊤ →
        A ⊆ Set.Icc s (s + r) ∪ Set.Icc (s + 2 * h - r) (s + 2 * h) →
      ∀ {W : Path × Ω → ℝ≥0∞}, Measurable W →
        (∀ X, (fun ω => W (X, ω)) =ᵐ[P]
          fun ω => ENNReal.ofReal (weight η d v ξ A X ω)) →
      let Q (ω : Ω) := ∫⁻ X, W (X, ω) ∂μ
      let L (ω : Ω) := reweightedLaw μ (fun X => W (X, ω))
      (∫⁻ ω, Q ω ^ 2 * (∫⁻ p, pathProfilePair d l (2 * r) (s + r) (s + 2 * h - r) p
        ∂(L ω).prod (L ω)) ^ m ∂P) ≤
        C * ∫⁻ p, pathProfilePair d l r s (s + 2 * h) p ∂(μ.prod μ) := by
  obtain ⟨C, hC, hbound⟩ := ratio_reveal_integral hK η C₀ hC₀ m hm
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl hdl s h r hr hr4 hhr q μ _ hμ Ω _ P _ ξ hξ A hA hAf hAs W hW hWfix
  dsimp only
  let F := pathProfilePair d l (2 * r) (s + r) (s + 2 * h - r)
  have hF : Measurable F := measurable_pathProfilePair _ _ _ _ _
  refine (ratio_fresh_weighted_moment hξ η hw.d_pos hw.v_pos.le hdl hA hAf μ hW hWfix hF hm).trans ?_
  refine _root_.LE.le.trans ?_ (hbound hw hl hdl hr hr4 hhr q μ hμ)
  have hwP := ratio_pairPotential_bounds η hw.d_pos hw.v_pos.le
    (zero_lt_one.trans_le hl) hdl
  exact lintegral_mono fun p => mul_le_mul_left
    (ratio_active_two_bands hwP.1 (fun z => (hwP.2 z).1) (fun z => (hwP.2 z).2)
      (by linarith : s ≤ s + r) (by linarith : s + r ≤ s + 2 * h - r)
      (by linarith : s + 2 * h - r ≤ s + 2 * h) hAs (p.1 - p.2)) _

/-- A frozen middle-half mass has second moment controlled by the final endpoint test. -/
public theorem ratio_frozen_middle (hK : KPZ.Weak.TwoPaths.Stmt) (η : Mollifier)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {s h : ℝ}, 0 < h → h ≤ 1 → ∀ q : Option Plane,
      ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
      μ.map (Path.clamp s (s + 2 * h)) =
        tiltedBridgeKernel s h q ∘ₘ μ.map (fun X => (X s, X (s + 2 * h))) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsWhiteNoise l ξ P →
      ∀ {A : Set ℝ}, MeasurableSet A → volume A < ⊤ → A ⊆ Set.Icc s (s + 2 * h) →
      ∀ {W : Path × Ω → ℝ≥0∞}, Measurable W →
        (∀ X, (fun ω => W (X, ω)) =ᵐ[P]
          fun ω => ENNReal.ofReal (weight η d v ξ A X ω)) →
      (∫⁻ ω, (∫⁻ X, W (X, ω) ∂μ) ^ 2 ∂P) ≤
        C * ∫⁻ p, pathProfilePair d l h s (s + 2 * h) p ∂(μ.prod μ) := by
  obtain ⟨C, hC, hbound⟩ := ratio_middle_integral hK η C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl hdl s h hh hh1 q μ _ hμ Ω _ P _ ξ hξ A hA hAf hAs W hW hWfix
  have hJ := ratio_fresh_weighted_moment hξ η hw.d_pos hw.v_pos.le hdl hA hAf μ hW hWfix
    (F := 1) measurable_const (m := 1) le_rfl
  have he (ω : Ω) : (∫⁻ _ : Path × Path, (1 : ℝ≥0∞)
      ∂(reweightedLaw μ (fun X => W (X, ω))).prod (reweightedLaw μ (fun X => W (X, ω)))) = 1 := by
    let _ := reweightedLaw_probability μ (fun X => W (X, ω))
    rw [lintegral_one, measure_univ]
  simp only [Pi.one_apply, he, ENNReal.one_rpow, mul_one] at hJ
  refine hJ.trans (_root_.LE.le.trans ?_ (hbound hw hl hdl hh hh1 q μ hμ))
  have hAs' : A ⊆ Set.Icc s (s + h) ∪ Set.Icc (s + h) (s + 2 * h) := by
    intro t ht
    obtain ⟨ha, hb⟩ := hAs ht
    by_cases hs : t ≤ s + h
    · exact Or.inl ⟨ha, hs⟩
    · exact Or.inr ⟨(le_of_not_ge hs), hb⟩
  have hwP := ratio_pairPotential_bounds η hw.d_pos hw.v_pos.le
    (zero_lt_one.trans_le hl) hdl
  exact lintegral_mono fun p => ratio_active_two_bands hwP.1 (fun z => (hwP.2 z).1)
    (fun z => (hwP.2 z).2) (by linarith : s ≤ s + h) le_rfl
    (by linarith : s + h ≤ s + 2 * h) hAs' (p.1 - p.2)

end KPZ.Removal.SmallTorus
