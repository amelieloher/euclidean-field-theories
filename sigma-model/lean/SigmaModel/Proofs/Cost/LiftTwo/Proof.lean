module

public import SigmaModel.Proofs.Cost.LiftTwo.Bound
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Lift.OneRange.Proof

/-! CostLabelTwoLift, L4802–L4808 and L4915.
The copy estimate is applied to the signed differences of the degree-two lift. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel

open FormCalc CostLiftTwo

theorem CostLabelTwoLift.proof_of (hCopy : CostLabelTwoCopy.Stmt)
    (hGradient : LiftGradient.Stmt) (hSmooth : LiftOneSmooth.Stmt) :
    CostLabelTwoLift.Stmt := by
  classical
  intro n hn φ hbump Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Lc, hLc, hcopy⟩ := hCopy n hn φ hbump Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Lg, hgrad⟩ := hGradient n hn φ Ag Fclass
  refine ⟨max Lc Lg, hLc.trans (le_max_left _ _), ?_⟩
  intro L _ hLmax hdy K A σ hA hreg κ Cf O ε P D M₀ hP hM
  have hL : 2 ≤ L := by omega
  obtain ⟨H₀, hH₀, hcopy⟩ := hcopy L ((le_max_left _ _).trans hLmax) hdy K A σ
    hA hreg κ Cf O ε P D M₀ hP hM
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH d c₀ C₀ hσ hc hcC p p₀ hp hp₀ Cstar hCstar m hm hmp
  have hHtwo : 2 ≤ H := hH₀.trans hH
  obtain ⟨ρ, Hg, hρ, hρ', hHg, hgrad⟩ := hgrad L hL
    ((le_max_right _ _).trans hLmax) σ A d c₀ C₀ hσ hA hc hcC
  obtain ⟨q₀, hq₀, hcopy⟩ := hcopy H hH p p₀ hp hp₀ Cstar hCstar m hm hmp
  refine ⟨q₀, hq₀, ?_⟩
  intro q hq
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

end SigmaModel
