module

public import SigmaModel.Statements.Cost.Printed
public import SigmaModel.Proofs.Cost.LiftOne.Pairing
import all SigmaModel.Proofs.Cost.LiftOne.Proof
public import SigmaModel.Proofs.Cost.LiftOne.Support
public import SigmaModel.Proofs.Cost.LiftOne.Collar
public import SigmaModel.Proofs.Cost.LiftOne.Period
public import SigmaModel.Proofs.Cost.LiftOne.Summation
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Cost.LiftTwo.Bound

/-! `CostLabelOneLiftAt` and `CostLabelTwoLiftAt`: the proofs of `Proofs/Cost/LiftOne/Proof.lean`
and `Proofs/Cost/LiftTwo/Proof.lean`; the lift takes the lower bound of `q` of the copy. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

open FormCalc

section
open CostLiftOne

theorem CostLabelOneLiftAt.proof_of {n : ℕ} (hn : 3 ≤ n) {q₀ : ℝ → ℝ → ℝ}
    (hq₂ : ∀ p m : ℝ, 2 ≤ p → 1 < m → m < p → 2 ≤ q₀ p m)
    (hCopy : CostLabelOneCopyAt n q₀)
    (hGradient : LiftGradient.Stmt) (hSmooth : LiftOneSmooth.Stmt) :
    CostLabelOneLiftAt n q₀ := by
  classical
  intro φ Ag Fclass hφ
  obtain ⟨Lc, hLc, hcopy⟩ := hCopy φ Ag Fclass hφ
  obtain ⟨Lg, hgrad⟩ := hGradient n hn φ Ag Fclass
  refine ⟨max Lc Lg, hLc.trans (le_max_left _ _), ?_⟩
  intro L instL hLmax hdy K A σpoly hreg d c₀ C₀ hσ hc₀ hcC
    P D H M₀ p₀ hA hP hH hM hp₀
  have hL : 2 ≤ L := hLc.trans ((le_max_left _ _).trans hLmax)
  obtain ⟨ρ, H₀, hρ, hρ', hH₀, hgrad⟩ := hgrad L hL
    ((le_max_right _ _).trans hLmax) σpoly A d c₀ C₀ hσ hA hc₀ hcC
  obtain ⟨Cnorm, hCnorm, hnorm⟩ := delta_norm n ρ H₀ hρ hρ' hH₀
  obtain ⟨Cseries, hCseries, hseries⟩ := CostLabelLiftSeries.proof ρ (1/2) (increment n L)
    hρ hρ' (by norm_num) (le_max_left _ _)
  obtain ⟨Csupp, hCsupp, hcollar⟩ := collar_scale n L hL M₀ hM.le
  obtain ⟨T, hT, hperiod⟩ := period_size n L hL M₀ hM.le
  have hcopy := hcopy L ((le_max_left _ _).trans hLmax) hdy K A σpoly hreg
    P D H M₀ p₀ hA hP hH hM hp₀
  intro p m hp hm hmp q hq
  have hq₀ : 2 ≤ q₀ p m := hq₂ p m hp hm hmp
  obtain ⟨Cc, Pc, hCc, hPc, hcopy⟩ := hcopy p m hp hm hmp q hq
  refine ⟨Cc * max 1 Cnorm * Cseries, Csupp, by positivity, hCsupp, ?_⟩
  intro Jorder Cjet
  obtain ⟨bg, hbg, hgrad⟩ := hgrad Jorder Cjet
  obtain ⟨br, hbr, hrange⟩ := LiftOneRange.proof n hn L hL φ Ag Fclass σpoly A d Cjet Jorder
  obtain ⟨E, hsm⟩ := hSmooth n hn L hL φ Ag Fclass σpoly A d c₀ C₀ 2 hc₀ hcC (by norm_num) 0
  obtain ⟨Csm, bs, hCsm, hbs, hsm⟩ := hsm Jorder Cjet
  refine ⟨max Pc 31, hPc.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bc, hBc, hcopy⟩ := hcopy Pper ((le_max_left _ _).trans hPper)
  let Bmin := 2 + Bc + T + increment n L + 4*M₀ + bg + br + bs
  have hbg0 := (Real.exp_pos 1).trans hbg
  have hbr0 := (Real.exp_pos 1).trans hbr
  have hbs0 := (Real.exp_pos 1).trans hbs
  have hinc : 0 ≤ increment n L := le_max_left _ _
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro s β b B Y κ Cf J t instt hform hκ hfree X j m₀ k hkm hbig hHist hmargin hpast U hU
  have hmj : m₀ < j := hmargin.1
  have hjN : j ≤ s.N := hmargin.2.1
  have hJ := hHist.2.1.le
  have hmJ := hHist.2.2.2.2.1
  have hsc := hHist.1
  have hbig' : 2 + Bc + T + increment n L + 4*M₀ + bg + br + bs ≤ B j := hbig
  have hBj : 1 ≤ B j := by linarith
  have scales := scaleBounds hn hL hH hsc hjN hBj
  have hkJ : k ≤ J := by omega
  have hc : X.IsCompatible K.grid J := hHist.2.1.compatible
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hg : K.grid = g := hreg.2.1
  have hc' : X.IsCompatible g J := hg ▸ hc
  have hsteps := (Tools.chainSetup hn hL (congrArg StepScales.L hsc.1)
    (by rw [congrArg StepScales.H hsc.1]; exact hH) hJ
    (fun i hi => (hsc.2.2.2 i (hi.trans hJ)).1) hc
    (fun i _ => by rw [hg]; exact hreg.1)).steps
  have hsize i (hi : i ≤ m₀) : Real.log (b i)^30 ≤ (t i : ℝ) := by
    apply (hperiod j m₀ β b B scales hmj.le (by linarith) Pper
      ((le_max_right _ _).trans hPper) hmargin.2.2.2.2 i hi).trans
    have hside := rectangular_side hc' i (by omega)
    obtain ⟨u, hu⟩ := hmargin.2.2.1
    have hmul : L^i * t i = L^i * (L^(j-i)*u) := by
      rw [← hside, hu, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ j)]
    have htu : t i = L^(j-i)*u := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hmul
    exact_mod_cast Nat.le_of_dvd (NeZero.pos (t i)) ⟨u, htu⟩
  have hlocal (i : ℕ) (hi : i < k) :
      LiftSmoothKernel ((U i).kernel X i) ∧
        LiftStepMajorized X (g i) i ((U i).kernel X i) ρ H₀ ∧
        ∀ x y q V, (U i).kernel X i q V x y ≠ 0 →
          X.liftParentDist (g i) i x.1 y.1 ≤ Real.log (b i)^18 := by
    obtain ⟨hmatch, hord, hupper, hloc, hspec⟩ := hU i (hi.trans_le hkm)
    obtain ⟨hR, hlev, hb, hbnext, -, -⟩ := hmatch
    have hgrid : (U i).grid = g i := by rw [LiftStepData.grid, hR, hlev, hg]
    have hbl : B j - M₀ ≤ b i := scales.b_lower (by omega)
    have hBG : bg ≤ (U i).strength := by rw [hb]; linarith
    have hBR : br ≤ (U i).strength := by rw [hb]; linarith
    have hBS : bs ≤ (U i).strength := by rw [hb]; linarith
    have hpatch : LiftPatchPeriod (U i) X i := by
      refine ⟨by rw [hgrid]; exact hc' i (by omega), ?_⟩
      rw [hb]
      intro z hz hpz
      exact (hsize i (by omega)).trans (DriftMapFold.square_long (t i) z hz hpz)
    have hratio := scales.ratio hM.le (by linarith) (by omega : i < j)
    have hmajor := hgrad (U i) hBG hord hupper hloc hspec
      (by rw [hb, hbnext]; exact hratio.1) (by rw [hb, hbnext]; exact hratio.2) X i hpatch
    rw [hgrid] at hmajor
    have hpos V : (liftGaussianCov (Real.log (U i).strength) (U i).upper
        ((U i).chart.precision V)).PosDef := by
      rw [hupper]
      exact (LiftGaussian.proof c₀ C₀ hc₀ hcC _ _ (hspec V)).1
    refine ⟨(hsm (U i) hBS hord hloc hupper hspec (by rw [hb, hbnext]; linarith [hratio.1])
      (by rw [hb, hbnext]; exact hratio.2) X i hpatch).1, hmajor, ?_⟩
    intro x y q V hne
    by_contra! hfar
    apply hne
    exact (hrange (U i) hBR hord hloc hpos X i hpatch x y).1 (by rwa [hgrid, hb]) q V
  have hSmooth' i (hi : i < k) := (hlocal i hi).1
  have hMaj i (hi : i < k) := (hlocal i hi).2.1
  have hker : ∀ i < k, ∀ (st : X.LocHistory J n) a b',
      X.liftHistoryStep U st i a b' ≠ 0 →
        X.liftParentDist (g i) i a.1 b'.1 ≤ Real.log (b i)^18 := by
    intro i hi st a b' hne
    rw [TorusChain.liftHistoryStep, dite_eq_left (show i < J by omega)] at hne
    exact (hlocal i hi).2.2 a b' _ _ hne
  intro a r hr Q w inner μ ν Λ v hv F hF hSupp V dV hV hdV hGraph hNorm W
  let Test : CostLabelOne.OneTest n (t 0) β r m Q :=
    ⟨v, hv, V, dV, hV, hdV, hGraph, hNorm⟩
  have hq2 : 2 ≤ q := hq₀.trans hq
  have hqc : 1 ≤ q := by linarith
  have hroom (i : ℕ) (hi : i ≤ k) :
      (∑ l ∈ Finset.Ico i k, (L : ℝ)^l * (L+Real.log (b l)^18)) + 10*(L : ℝ)^i ≤ w :=
    (hcollar j β b B scales i k hi (by omega)).trans (Nat.le_ceil _)
  have hSupp' (α : Λ) (st : X.LocHistory J n) (hα : F α st ≠ 0)
      (x : X.Grp 0) (hx : owner (φ := φ) (L := L) k x = α.1) : x ∈ inner := by
    apply hSupp α st hα
    change cast (congrArg X.Grp (Nat.zero_add k)) (X.liftAncestor K.grid 0 k x) = α.1
    rw [hg]
    exact hx
  obtain ⟨hsupF, hsupD⟩ := support_all U F hkJ (by omega) hc'
    (fun i => Real.log (b i)^18) (fun i hi => pow_nonneg
      (Real.log_nonneg (scales.nominal i (by omega))) _) hker a (L^j) w hroom hSupp'
  have hdMom i (hi : i < k) := hnorm L φ hφ hL X J k hkJ
    (fun l hl => hc' l (hl.trans_le hkJ)) U hSmooth' hMaj μ q hqc F
    (fun α => (hF α).2) i hi
  have hdF i (hi : i < k) α :
      X.IsLocFuture i (delta U K.grid k F i α) ∧
        MemLp (delta U K.grid k F i α) (ENNReal.ofReal q) μ := by
    rw [hg]
    exact ⟨delta_future U g hkJ F (fun a => (hF a).1) hSmooth' hi α, (hdMom i hi).1 α⟩
  have applyCopy (i : ℕ) (hi : i ≤ k)
      (G : LiftLabel (X.Grp i) n → X.LocHistory J n → ℝ)
      (hG : ∀ α, X.IsLocFuture i (G α) ∧ MemLp (G α) (ENNReal.ofReal q) μ)
      (hsup : ∀ α st, G α st ≠ 0 → ∀ x : X.Grp 0, owner (φ := φ) (L := L) i x = α.1 →
        x ∈ copyInterior (L := L) a (L^j) i) :
      |costBoxPairing β Q v (copyHat K.grid b i G) V| ≤
        Cc * (L : ℝ)^i * Real.sqrt (B i / β) * Bg.MixedNorm.squareNorm μ q G := by
    let e : LiftLabel (X.Grp (0+i)) n ≃ LiftLabel (X.Grp i) n :=
      Equiv.prodCongr (Equiv.cast (congrArg X.Grp (Nat.zero_add i))) (Equiv.refl _)
    have hsup' (α : LiftLabel (X.Grp (0+i)) n) (st : X.LocHistory J n)
        (hα : G (e α) st ≠ 0) :
        X.liftResamplingSites K.grid i {α.1} ⊆ copyInterior (L := L) a (L^j) i := by
      intro x hx
      apply hsup (e α) st hα x
      have he : X.liftAncestor K.grid 0 i x = α.1 := by
        simpa only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton] using hx
      change cast (congrArg X.Grp (Nat.zero_add i)) (X.liftAncestor g 0 i x) = (e α).1
      rw [← hg, he]
      rfl
    have hr' : (L : ℝ)^i ≤ r := (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ L by omega)) hi).trans hr
    have hc' := hcopy s β b B Y κ Cf J t hform hκ hfree j m₀ i (hi.trans hkm)
      (by linarith) hHist hmargin hpast a r hr' v hv (fun α => G (e α))
      (fun α => hG (e α)) hsup' V dV hV hdV hGraph hNorm
    rw [copyHat_eq]
    have he : Bg.MixedNorm.squareNorm μ q (fun α => G (e α)) =
        Bg.MixedNorm.squareNorm μ q G := squareNorm_equiv μ q e G
    rw [← he]
    exact hc'
  have h₀ := applyCopy k le_rfl F hF hsupF
  have ha (i : Fin k) : |costBoxPairing β Q v (copyHat K.grid b i
      (delta U K.grid k F i)) V| ≤
      Cc * (L : ℝ)^i.val * Real.sqrt (B i / β) *
        (Cnorm * ρ^(k-i.val-1) * (L : ℝ)^(k-i.val) * Bg.MixedNorm.squareNorm μ q F) := by
    have hpa := applyCopy i i.isLt.le (delta U K.grid k F i) (hdF i i.isLt)
      (by rw [hg]; exact hsupD i i.isLt)
    refine hpa.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hg]
    exact (hdMom i i.isLt).2
  have hlaw : ∀ i < k, (K.grid i).IsLawful := fun i hi => by
    rw [hg]
    exact ordinaryGrid_isLawful φ (by omega)
  have hsum := sum_pair U F hn hkJ hc hlaw hsteps hq2 hF hdF Test _ _ h₀ ha
  refine hsum.trans (sum_budget hL scales.beta_pos hCc hCnorm.le hρ
    (Real.sqrt_nonneg _) B (fun i hi => scales.strength i (hi.trans (by omega))) ?_)
  exact hseries k B (scales.strength k (by omega)) (fun i hi =>
    ⟨scales.monotone i k hi (by omega), scales.growth i k hi (by omega)⟩)

end

section
open CostLiftTwo

theorem CostLabelTwoLiftAt.proof_of {n : ℕ} (hn : 3 ≤ n) {q₀ : ℝ → ℝ → ℝ}
    (hq₂ : ∀ p m : ℝ, 2 ≤ p → 1 < m → m < p → 2 ≤ q₀ p m)
    (hCopy : CostLabelTwoCopyAt n q₀)
    (hGradient : LiftGradient.Stmt) (hSmooth : LiftOneSmooth.Stmt) :
    CostLabelTwoLiftAt n q₀ := by
  classical
  intro φ hbump Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Lc, hLc, hcopy⟩ := hCopy φ hbump Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Lg, hgrad⟩ := hGradient n hn φ Ag Fclass
  refine ⟨max Lc Lg, hLc.trans (le_max_left _ _), ?_⟩
  intro L _ hLmax hdy K A σ hA hreg κ Cf O ε P D M₀ hP hM
  have hL : 2 ≤ L := by omega
  obtain ⟨H₀, hH₀, hcopy⟩ := hcopy L ((le_max_left _ _).trans hLmax) hdy K A σ
    hA hreg κ Cf O ε P D M₀ hP hM
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH d c₀ C₀ hσ hc hcC p₀ hp₀ Cstar hCstar
  have hHtwo : 2 ≤ H := hH₀.trans hH
  obtain ⟨ρ, Hg, hρ, hρ', hHg, hgrad⟩ := hgrad L hL
    ((le_max_right _ _).trans hLmax) σ A d c₀ C₀ hσ hA hc hcC
  have hcopy := hcopy H hH p₀ hp₀ Cstar hCstar
  intro p m hp hm hmp q hq
  have hq₀ : 2 ≤ q₀ p m := hq₂ p m hp hm hmp
  have hcopy := hcopy p m hp hm hmp
  obtain ⟨Ccopy, Pcopy, hCcopy, hPcopy, hcopy⟩ := hcopy q hq
  obtain ⟨Cnorm, hCnorm, hnorm⟩ := difference_moments (n := n) φ hbump hL ρ Hg hρ hρ' hHg
  let c := 2 * stiffGamma n L
  have hc' : 0 ≤ c := by dsimp [c]; linarith [SpinPredictionBounds.gamma_pos hn hL]
  obtain ⟨M, hM', hseries⟩ := CostLabelLiftSeries.proof ρ (1+Cstar) c hρ hρ'
    (by linarith) hc'
  obtain ⟨Csupp, hCsupp, hcollar⟩ := range_sum L hL c hc'
  obtain ⟨Tpatch, hTpatch, hpatch⟩ := patch_sides hL hn φ M₀ hM.le
  refine ⟨Ccopy*(1+Cnorm)*M, Csupp, by positivity, hCsupp, ?_⟩
  intro Jorder Cjet
  obtain ⟨bgrad, hbgrad, hgrad⟩ := hgrad Jorder Cjet
  obtain ⟨brange, hbrange, hrange⟩ :=
    LiftOneRange.proof n hn L hL φ Ag Fclass σ A d Cjet Jorder
  obtain ⟨_, hsmooth⟩ := hSmooth n hn L hL φ Ag Fclass σ A d c₀ C₀ 2 hc hcC (by norm_num) 0
  obtain ⟨_, bsmooth, _, hbsmooth, hsmooth⟩ := hsmooth Jorder Cjet
  refine ⟨max 2 Pcopy, by linarith [le_max_left (2 : ℝ) Pcopy], ?_⟩
  intro Pper hPper
  obtain ⟨Bcopy, hBcopy, hcopy⟩ := hcopy Pper ((le_max_right _ _).trans hPper)
  let Bmin := 1+Bcopy+Tpatch+2*M₀+4+bgrad+brange+bsmooth+2*(2*M₀+c)
  have hbg : 0 ≤ bgrad := (Real.exp_pos 1).le.trans hbgrad.le
  have hbr : 0 ≤ brange := (Real.exp_pos 1).le.trans hbrange.le
  have hbs : 0 ≤ bsmooth := (Real.exp_pos 1).le.trans hbsmooth.le
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro β b B Y s setup J t _ X j m₀ k hkm hbig had hR hmJ hmarginJ hmargin hpast hHigher
    U hFamily a r hr Q w innerSquare μ ν Λ v hv F hAlt hF hSupp V hV hClass hE W
  have hgrid : K.grid = fun _ => ordinaryGrid φ L := setup.grid
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hj := hmargin.1
  have hjN := hmargin.2.1
  have hkJ : k ≤ J := by omega
  have hβ : 0 < β := by linarith [setup.beta_ge]
  have hrem (i : ℕ) (hi : i ≤ j) := (setup.strength i (hi.trans hjN)).2.1
  have hanti (i l : ℕ) (hi : i ≤ l) (hl : l ≤ j) : B l ≤ B i :=
    SpinPredictionBounds.remaining_anti hn hL (hrem i (hi.trans hl)) (hrem l hl) hi
  have hBbig (i : ℕ) (hi : i ≤ j) : Bmin ≤ B i :=
    hbig.trans (hanti i j hi le_rfl)
  have hbB (i : ℕ) (hi : i ≤ j) := SpinPredictionBounds.log_comparison hM.le
    (show 2*M₀+4 ≤ B i by
      have h := hBbig i hi
      dsimp [Bmin] at h
      linarith) (setup.strength i (hi.trans hjN)).2.2
  have hB (i : ℕ) (hi : i ≤ j) : 1 ≤ B i := (hbB i hi).2.1.le
  have hspacing (i l : ℕ) (hi : i ≤ l) (hl : l ≤ j) :
      B l ≤ B i ∧ B i ≤ B l + c * ((l-i : ℕ) : ℝ) := by
    have h := (SpinPredictionBounds.remaining_spacing hn hL
      (hrem i (hi.trans hl)) (hrem l hl) hi (hB l hl)).2
    exact ⟨hanti i l hi hl, by dsimp [c]; linarith⟩
  have hreg' (i : ℕ) (hi : i < J) : (g i).IsRegular Ag ∧ 0 < b i :=
    ⟨hreg.1, zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hHtwo
      (setup.strength i (hi.le.trans had.le)).1)⟩
  have hcompat : X.IsCompatible g J := by simpa only [hgrid] using had.compatible
  have hpatch' (i : ℕ) (hi : i < m₀) : LiftPatchPeriod (U i) X i := by
    obtain ⟨hmatch, _, _, _, _⟩ := hFamily i hi
    have hgr : (U i).grid = g i := by rw [LiftStepData.grid,hmatch.1,hmatch.2.1,hgrid]
    have hside := hpatch β b B s.N J m₀ j t
      Pper ((le_max_left _ _).trans hPper) hmJ.le (by
        have h := hBbig m₀ hj.le
        dsimp [Bmin] at h
        linarith) (fun i hi => (setup.strength i hi).2) hmargin hcompat i hi.le
    refine ⟨by rw [hgr]; exact hcompat i (by omega), ?_⟩
    rw [hmatch.2.2.1]
    exact Periods.long_square _ _ _ hside hside
  have hstrength (i : ℕ) (hi : i < m₀) :
      bgrad ≤ (U i).strength ∧ brange ≤ (U i).strength ∧ bsmooth ≤ (U i).strength ∧
      (U i).strength/2 ≤ (U i).nextStrength ∧ (U i).nextStrength ≤ 2*(U i).strength := by
    have hmatch := (hFamily i hi).1
    rw [hmatch.2.2.1, hmatch.2.2.2.1]
    have hbig' := hBbig i (by omega)
    have ha := abs_le.mp (setup.strength i (by omega)).2.2
    have hb := abs_le.mp (setup.strength (i+1) (by omega)).2.2
    have hsp := hspacing i (i+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, mul_one] at hsp
    dsimp [Bmin] at hbig'
    exact ⟨by linarith,by linarith,by linarith,by linarith [hsp.2],by linarith [hsp.1]⟩
  have hmajor (i : ℕ) (hi : i < k) : LiftStepMajorized X (g i) i ((U i).kernel X i) ρ Hg := by
    obtain ⟨hmatch,horder,hupper,hloc,hspec⟩ := hFamily i (hi.trans_le hkm)
    have hs := hstrength i (hi.trans_le hkm)
    have hg' : (U i).grid = g i := by rw [LiftStepData.grid,hmatch.1,hmatch.2.1,hgrid]
    rw [← hg']
    exact hgrad (U i) hs.1 horder hupper hloc hspec hs.2.2.2.1 hs.2.2.2.2
      X i (hpatch' i (hi.trans_le hkm))
  have hsm (i : ℕ) (hi : i < k) : LiftSmoothKernel ((U i).kernel X i) := by
    obtain ⟨hmatch,horder,hupper,hloc,hspec⟩ := hFamily i (hi.trans_le hkm)
    exact (hsmooth (U i) (hstrength i (hi.trans_le hkm)).2.2.1 horder hloc hupper
      hspec (by linarith [(hstrength i (hi.trans_le hkm)).2.2.2.1])
      (hstrength i (hi.trans_le hkm)).2.2.2.2 X i (hpatch' i (hi.trans_le hkm))).1
  have hstep (i : ℕ) (hi : i < k) (ω : X.LocHistory J n) a' b'
      (he : X.liftHistoryStep U ω i a' b' ≠ 0) :
      X.liftParentDist (g i) i a'.1 b'.1 ≤ Real.log (b i)^18 := by
    obtain ⟨hmatch,horder,hupper,hloc,hspec⟩ := hFamily i (hi.trans_le hkm)
    have hgr : (U i).grid = g i := by rw [LiftStepData.grid,hmatch.1,hmatch.2.1,hgrid]
    have hpos (Z) : (liftGaussianCov (Real.log (U i).strength) (U i).upper
        ((U i).chart.precision Z)).PosDef := by
      rw [hupper]
      exact (LiftGaussian.proof c₀ C₀ hc hcC _ _ (hspec Z)).1
    have hh := (hrange (U i) (hstrength i (hi.trans_le hkm)).2.1 horder hloc hpos
      X i (hpatch' i (hi.trans_le hkm)) a' b').1
    by_contra! hbad
    apply he
    rw [hmatch.2.2.1,hgr] at hh
    simp only [TorusChain.liftHistoryStep, dite_eq_left (show i < J by omega)]
    exact hh hbad _ _
  let C : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ :=
    fun ω => Matrix.of fun a b' => F a b' ω
  have hAltC : ∀ ω, PinAlternating (C ω) := fun ω a b' => hAlt a b' ω
  have hF' : ∀ a b', X.IsLocFuture k (fun ω => C ω a b') ∧
      MemLp (fun ω => C ω a b') (ENNReal.ofReal q) (X.locHistoryLaw g b β J) := by
    intro a b'
    simpa only [C,Matrix.of_apply,μ,hgrid] using hF a b'
  have hMom := fun i (hi : i < k) => hnorm X J U k hkJ g rfl
    (fun l hl => hcompat l (hl.trans_le hkJ)) hsm hmajor
    (X.locHistoryLaw g b β J) q (by linarith) C (fun a b' => (hF' a b').2) i hi
  have hcol := hcollar k B b (hB k (by omega)) (fun l hl => hspacing l k hl (by omega))
    (fun i hi => ⟨(hbB i (by omega)).1.le, by linarith [(hbB i (by omega)).2.2.1]⟩)
  have hcol' : (∑ i ∈ Finset.range k, (L : ℝ)^i*((L : ℝ)+Real.log (b i)^18)) +
      10*(L : ℝ)^k ≤ w := hcol.trans (Nat.le_ceil _)
  have hSupport (ω) (a' b') (he : C ω a' b' ≠ 0) (x : Site (t 0) (t 0))
      (hx : microAncestor (X := X) g k x = a'.1 ∨ microAncestor (X := X) g k x = b'.1) :
      x ∈ inner a (L^j) w := by
    have hs := hSupp a' b' ω he
    apply hs
    change cast (congrArg X.Grp (Nat.zero_add k)) (X.liftAncestor K.grid 0 k x) ∈
      ({a'.1,b'.1} : Set (X.Grp k))
    rw [hgrid]
    simpa [microAncestor] using hx
  have hs := collar_bound φ hL U (fun l hl => hcompat l (hl.trans_le hkJ))
    (fun i => Real.log (b i)^18) (fun i hi => by positivity) hstep C hAltC a (L^j) w
    hcol' hSupport
  have hCopyAbs (i : ℕ) (hi : i ≤ k) (G : X.LocHistory J n →
      Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
      (ha : ∀ ω, PinAlternating (G ω))
      (hf : ∀ a b', X.IsLocFuture i (fun ω => G ω a b') ∧
        MemLp (fun ω => G ω a b') (ENNReal.ofReal q) (X.locHistoryLaw g b β J))
      (hsupp : ∀ ω c d, G ω c d ≠ 0 → ∀ x : Site (t 0) (t 0),
        microAncestor (X := X) g i x = c.1 ∨ microAncestor (X := X) g i x = d.1 →
        x ∈ inner a (L^j) (10*L^i)) :
      |costBoxPairing β Q v (copyHat g b i G) V| ≤ Ccopy*((L : ℝ)^i)^2*(B i/β)*B i^Cstar*
        pairNorm (X.locHistoryLaw g b β J) q (fun a b' ω => G ω a b') := by
    let G' (c d : LiftLabel (X.Grp (0+i)) n) ω := G ω (depthLabel i c) (depthLabel i d)
    have hfg (c d) : X.IsLocFuture i (G' c d) ∧
        MemLp (G' c d) (ENNReal.ofReal q) (X.locHistoryLaw K.grid b β J) := by
      rw [hgrid]
      exact hf (depthLabel i c) (depthLabel i d)
    have hsg (c d) (ω) (he : G' c d ω ≠ 0) :
        X.liftResamplingSites K.grid i {c.1,d.1} ⊆ inner a (L^j) (10*L^i) := by
      intro x hx
      rw [hgrid, resampling_depth g i c d] at hx
      exact hsupp ω _ _ he x hx
    have h := hcopy β b B Y setup J t j m₀ i (hi.trans hkm) (by
      dsimp [Bmin] at hbig; linarith) had hR hmJ hmarginJ hmargin hpast hHigher a r
      ((pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hi).trans hr)
      v hv G' (fun c d ω => ha ω _ _) hfg hsg V hV hClass hE
    rw [hgrid] at h
    have he : (fun η I => X.liftHat g b (fun ω => costTwoAction (X.liftCopy g 0 i)
        (Matrix.of fun c d => G' c d ω) (ω 0) I) η) = copyHat g b i G :=
      (copyHat_eq g b i G).symm
    rw [he, pairNorm_depth] at h
    exact h
  have hEst := estimate hn hL hR hβ (hq₀.trans hq) hCcopy hCnorm.le φ b B Ag ρ hρ
    (fun i hi => hB i (by omega)) (hseries k B (hB k (by omega))
      (fun i hi => hspacing i k hi (by omega))) hcompat hkJ hreg' U a (L^j) C hAltC
    hF' hsm hMom hs.1 hs.2 v hv V hV hClass hE hCopyAbs
  simpa only [W,hgrid,μ,C,Matrix.of_apply,mul_assoc] using hEst

end

end SigmaModel
