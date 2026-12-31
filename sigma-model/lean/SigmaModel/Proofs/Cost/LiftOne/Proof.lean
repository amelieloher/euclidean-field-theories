module

public import SigmaModel.Proofs.Cost.LiftOne.Pairing
public import SigmaModel.Proofs.Cost.LiftOne.Support
public import SigmaModel.Proofs.Cost.LiftOne.Collar
public import SigmaModel.Proofs.Cost.LiftOne.Period
public import SigmaModel.Proofs.Cost.LiftOne.Summation
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Lift.OneRange.Proof

/-! CostLabelOneLift, L4799–L4809 and L4915. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

open FormCalc CostLiftOne

theorem CostLabelOneLift.proof_of (hCopy : CostLabelOneCopy.Stmt)
    (hGradient : LiftGradient.Stmt)
    (hSmooth : LiftOneSmooth.Stmt) : CostLabelOneLift.Stmt := by
  classical
  intro n hn φ Ag Fclass hφ
  obtain ⟨Lc, hLc, hcopy⟩ := hCopy n hn φ Ag Fclass hφ
  obtain ⟨Lg, hgrad⟩ := hGradient n hn φ Ag Fclass
  refine ⟨max Lc Lg, hLc.trans (le_max_left _ _), ?_⟩
  intro L instL hLmax hdy K A σpoly hreg d c₀ C₀ hσ hc₀ hcC
    P D H M₀ p p₀ hA hP hH hM hp hp₀ m hm hmp
  have hL : 2 ≤ L := hLc.trans ((le_max_left _ _).trans hLmax)
  obtain ⟨ρ, H₀, hρ, hρ', hH₀, hgrad⟩ := hgrad L hL
    ((le_max_right _ _).trans hLmax) σpoly A d c₀ C₀ hσ hA hc₀ hcC
  obtain ⟨Cnorm, hCnorm, hnorm⟩ := delta_norm n ρ H₀ hρ hρ' hH₀
  obtain ⟨Cseries, hCseries, hseries⟩ := CostLabelLiftSeries.proof ρ (1/2) (increment n L)
    hρ hρ' (by norm_num) (le_max_left _ _)
  obtain ⟨Csupp, hCsupp, hcollar⟩ := collar_scale n L hL M₀ hM.le
  obtain ⟨T, hT, hperiod⟩ := period_size n L hL M₀ hM.le
  obtain ⟨q₀, hq₀, hcopy⟩ := hcopy L ((le_max_left _ _).trans hLmax) hdy K A σpoly hreg
    P D H M₀ p p₀ hA hP hH hM hp hp₀ m hm hmp
  refine ⟨q₀, hq₀, ?_⟩
  intro q hq
  obtain ⟨Cc, Pc, hCc, hPc, hcopy⟩ := hcopy q hq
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

end SigmaModel
