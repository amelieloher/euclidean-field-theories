module

public import SigmaModel.Statements.Cost.Printed
import all SigmaModel.Proofs.Cost.LabelOne.Proof
public import SigmaModel.Proofs.Cost.LabelOne.PlaneBound
public import SigmaModel.Proofs.Cost.LabelOne.Hat
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Loc.Reflection.Density

public import SigmaModel.Proofs.Cost.LabelTwo.SinglePlane
public import SigmaModel.Proofs.Cost.LabelTwo.PlaneSum

/-! `CostLabelOneCopyAt` and `CostLabelTwoCopyAt`: the proofs of `Proofs/Cost/LabelOne/Proof.lean`
and `Proofs/Cost/LabelTwo/Proof.lean`, with the explicit lower bounds of `q` used there. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel

open FormCalc CostTuples CostBudget CostLabelOne CostLabelTwo

theorem CostLabelOneCopyAt.proof_of (hRes : LiftResample.Stmt) {n : ℕ} (hn : 3 ≤ n) :
    CostLabelOneCopyAt n (fun p m => 2 * coefficientOrder p m) := by
  classical
  intro φ Ag Fclass hbump
  obtain ⟨L₀, hL₀⟩ := hRes n hn φ Ag Fclass hbump
  refine ⟨max 2 L₀, le_max_left _ _, ?_⟩
  intro L _ hLmax hdy K A σ hreg P D H M₀ p₀ hA hP hH hM₀ hp₀ p m hp hm hmp
  have hL : 2 ≤ L := (le_max_left _ _).trans hLmax
  let q₁ := coefficientOrder p m
  have hq₁ : 2 ≤ q₁ := coefficientOrder_ge hm hmp
  obtain ⟨C, Pmin, hC, hPmin, hR⟩ := hL₀ L hL
    ((le_max_right _ _).trans hLmax) hdy K A σ hreg P D H M₀ hP hH hM₀ q₁ 3 hq₁ (by norm_num)
  intro q hq
  let C' := (Fintype.card (Bg.RotPlane n) : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1)) *
    scaleConstant n L * (1 + 10 * C)
  refine ⟨C', Pmin, ?_, hPmin, ?_⟩
  · have hs : 0 ≤ scaleConstant n L := Real.sqrt_nonneg _
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 ≤ (n : ℝ) - 1 := by linarith
    dsimp [C']
    positivity
  · intro Pper hPper
    obtain ⟨B₀, hB₀, hRes'⟩ := hR Pper hPper
    refine ⟨max 2 B₀, by have := le_max_left 2 B₀; linarith, ?_⟩
    intro s β b B Y κ Cf J t _ hform hκ hfree X j m₀ k hkm hbig hHist hmargin hpast
    have hn0 : 0 < n := by omega
    have hLreal : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hj : m₀ < j := hmargin.1
    have hjN : j ≤ s.N := hmargin.2.1
    have hJ : J ≤ s.N := hHist.2.1.le
    have hmJ : m₀ < J := hHist.2.2.2.2.1
    have hsc := hHist.1
    have hβ : 0 < β := by linarith [hsc.2.1]
    have hk : k ≤ J := by omega
    have hX : X.IsCompatible K.grid J := hHist.2.1.compatible
    have hGrid := hreg.2.1
    have hX' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by rwa [hGrid] at hX
    have hsL : s.L = L := congrArg StepScales.L hsc.1
    have hsH : s.H = H := congrArg StepScales.H hsc.1
    have hSteps := (Tools.chainSetup hn hL hsL (by rwa [hsH]) hJ
      (fun i hi => (hsc.2.2.2 i (hi.trans hJ)).1) hX
      (fun i _ => by rw [hGrid]; exact hreg.1)).steps
    have hSteps' : ∀ i < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b i := by
      simpa [hGrid] using hSteps
    have hrem (l : ℕ) (hl : l ≤ j) := (hsc.2.2.2 l (hl.trans hjN)).2.1
    have hBj : 2 ≤ B j := (le_max_left _ _).trans hbig
    have hBlarge (l : ℕ) (hl : l ≤ j) : B j ≤ B l :=
      remaining_le hn (hrem l hl) (hrem j le_rfl) (pow_le_pow_right₀ hLreal hl)
    have hB (l : ℕ) (hl : l ≤ j) : 1 ≤ B l := by linarith [hBlarge l hl]
    have hB0 : B 0 = β := by
      apply isRemaining_unique hn (hrem 0 (Nat.zero_le _))
      simp only [pow_zero, IsRemaining, Real.log_one, sub_zero, le_refl, true_and]
      exact ⟨(hrem 0 (Nat.zero_le _)).2.1, (hrem 0 (Nat.zero_le _)).2.1, trivial⟩
    have hmarg := LocReflectionProof.rectangular_marginal_zero t t K.grid b β hn0
    have hres := hRes' s β b B Y κ Cf J m₀ t t hform hκ hfree hHist
      ((le_max_right _ _).trans (hbig.trans (hBlarge m₀ hj.le)))
    intro a r hr Q w inner μ ν Λ copy v hv F hF hSupp V dV hV hdV hGraph hNorm U
    have hQ : inner ⊆ Q := inner_subset a (L ^ j) w
    have hsup (α : Λ) : ¬ cell φ L t k α.1 ⊆ Q → F α = 0 := by
      intro hbad
      funext ω
      by_contra hh
      apply hbad
      have hsub := hSupp α ω hh
      rw [hGrid] at hsub
      rw [cell_eq_resampling]
      exact hsub.trans hQ
    have hμ : IsProbabilityMeasure μ :=
      (LocHistoryMarginals.proof n hn K.grid Ag b β J X hX hSteps).1
    let : IsProbabilityMeasure μ := hμ
    let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn0 β (t 0) (t 0)
    let S : OneTest n (t 0) β r m Q := ⟨v, hv, V, dV, hV, hdV, hGraph, hNorm⟩
    have hresB (l : ℕ) (hl : l ≤ k) (y : X.Grp (0 + l)) (α : Λ) :
        eLpNorm (X.liftHat K.grid b (F α) - liftExteriorAvg β (cell φ L t l y)
            (X.liftHat K.grid b (F α))) (ENNReal.ofReal q₁) ν ≤
          ENNReal.ofReal (C * (1 + ((k - l : ℕ) : ℝ)) ^ (-(3 : ℝ))) *
            eLpNorm (F α) (ENNReal.ofReal (2 * q₁)) μ := by
      have h := hres l k hl hkm {y} (by simp) (F α) (hF α).1
        ((hF α).2.mono_exponent (ENNReal.ofReal_le_ofReal hq))
      have hb := h.2
      rw [hmarg] at hb
      rw [cell_eq_resampling, ← hGrid]
      exact hb
    let hl (l : ℕ) := (L : ℝ) ^ l * B l ^ (-p₀)
    have hh (l : ℕ) (h : l ≤ k) : 0 < hl l ∧ hl l ≤ r := by
      have hBl := hB l (by omega)
      have hpow : B l ^ (-p₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hBl (by linarith)
      refine ⟨by dsimp [hl]; positivity, ?_⟩
      calc
        hl l ≤ (L : ℝ) ^ l := by
          dsimp [hl]
          simpa using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (L : ℝ) ^ l)
        _ ≤ (L : ℝ) ^ k := pow_le_pow_right₀ hLreal h
        _ ≤ r := hr
    have hDiv (l : ℕ) (h : l ≤ k) : L ^ l ∣ t 0 :=
      (pow_dvd_pow L (by omega : l ≤ j)).trans hmargin.2.2.1
    have htrace (l : ℕ) (h : l ≤ k) (o : Site (t 0) (t 0)) :
        eLpNorm (traceRatio (n := n) β (hl l) o (L ^ l)) (ENNReal.ofReal p) ν ≤
          ENNReal.ofReal (2 * (B l / β)) :=
      (hpast l (by omega)).2 (t 0) hHist.2.2.1 (hDiv l h) o
    have hr0 : 0 < r := (pow_pos (by positivity : 0 < (L : ℝ)) k).trans_le hr
    have hF' : ∀ α, Measurable (F α) ∧ MemLp (F α) (ENNReal.ofReal q)
        (X.locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) := by
      intro α
      rw [← hGrid]
      exact ⟨(hF α).1.1, (hF α).2⟩
    have hdec' : ∀ l ≤ k, ∀ (y : X.Grp (0 + l)) (α : Λ),
        eLpNorm (X.liftHat (fun _ => ordinaryGrid φ L) b (F α) -
          liftExteriorAvg β (cell φ L t l y)
            (X.liftHat (fun _ => ordinaryGrid φ L) b (F α))) (ENNReal.ofReal q₁) ν ≤
          ENNReal.ofReal (C * (1 + ((k - l : ℕ) : ℝ)) ^ (-(3 : ℝ))) *
            eLpNorm (F α) (ENNReal.ofReal (2 * q₁))
              (X.locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) := by
      rw [← hGrid]
      exact hresB
    have hb := copy_bound hn hL hHist.2.2.1 hβ hr0 S hm hmp hq hC.le hX' hk Ag b hSteps'
      B (fun l h => hB l (by omega)) (fun l h => hrem l (by omega))
      hB0 hl hh hDiv htrace F hF' hsup hdec'
    simpa only [C', U, copy, μ, ← hGrid, S] using hb

theorem CostLabelTwoCopyAt.proof_of (hExt : CostTwoExterior.Stmt) (hRes : LiftResample.Stmt)
    {n : ℕ} (hn : 3 ≤ n) :
    CostLabelTwoCopyAt n (fun p m => 2 * (2 / (m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ)))) := by
  intro φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨L₀, res⟩ := hRes n hn φ Ag Fclass hφ
  refine ⟨max 3 L₀, le_max_left _ _, ?_⟩
  intro L _ hL hdy K A σpoly hA hRules κ Cfree O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  refine ⟨2, le_rfl, ?_⟩
  intro H hH p₀ hp₀ Cstar hCstar p m hp hm hmp
  let q₂ := 2 / (m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ))
  have hq₂ : 2 * m ≤ q₂ := exteriorMoment_ge p m hp hm hmp
  have hq₂' : 2 ≤ q₂ := by linarith
  intro q hq
  obtain ⟨Cres, Pmin, hCres, hPmin, res'⟩ :=
    res L hL₂ ((le_max_right _ _).trans hL) hdy K A σpoly hRules P D H M₀ hP hH
      hM₀ q₂ (Cstar + 4) hq₂' (by positivity)
  obtain ⟨Cplane, hCplane, plane⟩ :=
    singlePlaneEstimate hExt n L hn hL₂ p p₀ Cstar m Cres hp hp₀ hCstar hm hmp hCres.le
  let C := 2 * Cplane * (Fintype.card (Bg.RotPlane n) : ℝ) ^ 2
  refine ⟨C, Pmin, by positivity, hPmin, ?_⟩
  intro Pper hPper
  obtain ⟨Bmin, hBmin, res''⟩ := res' Pper hPper
  refine ⟨Bmin, hBmin, ?_⟩
  intro β b B Y s setup J t _ X j m₀ k hkm hBj hadm ht hm₀ hmargin htarget hpast htrace
  have hβ : 0 < β := by linarith [setup.beta_ge]
  have hkj : k ≤ j := hkm.trans htarget.1.le
  have hB (l : ℕ) (hl : l ≤ j) : IsRemaining n β ((L : ℝ) ^ l) (B l) :=
    (setup.strength l (hl.trans htarget.2.1)).2.1
  have hBm : Bmin ≤ B m₀ := hBj.trans
    (SpinPredictionBounds.remaining_anti hn hL₂ (hB m₀ htarget.1.le) (hB j le_rfl) htarget.1.le)
  have hBk : 1 ≤ B k := (hBmin.le.trans hBj).trans
    (SpinPredictionBounds.remaining_anti hn hL₂ (hB k hkj) (hB j le_rfl) hkj)
  have hist := setup.liftRegularHistory rfl hadm ht ht hm₀ hmargin
  have resHere := res'' s β b B Y κ Cfree J m₀ t t setup.form setup.base setup.tower hist hBm
  have hg : K.grid = fun _ => ordinaryGrid φ L := setup.grid
  have hX : X.IsCompatible (fun _ => ordinaryGrid φ L) J := hg ▸ hadm.compatible
  have hreg (l : ℕ) (hl : l < J) : (K.grid l).IsRegular Ag ∧ 0 < b l := by
    refine ⟨by rw [hg]; exact hRules.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH
      (setup.strength l (hl.le.trans hadm.le)).1)
  have hkJ : k ≤ J := by omega
  intro a r hr Q w inner μ ν Λ h v hv F hAlt hF hSupport V hV hClass hEnergy
  let T : PairTest n (t 0) β r m Q := ⟨v, V, hv, hV, hClass, hEnergy⟩
  have hμ : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X hadm.compatible hreg).1
  have hq₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    exact ENNReal.one_le_ofReal.mpr (by linarith)
  let half (τ σ : Bg.RotPlane n) (x y : X.Grp (0 + k)) (ω : X.LocHistory J n) :=
    F (x, τ) (y, σ) ω / 2
  have hhalf (τ σ : Bg.RotPlane n) (x y : X.Grp (0 + k)) :
      X.IsLocFuture k (half τ σ x y) ∧ MemLp (half τ σ x y) (ENNReal.ofReal q) μ := by
    have hf := hF (x, τ) (y, σ)
    refine ⟨⟨hf.1.1.div_const 2, fun ω ω' he => congrArg (fun z : ℝ => z / 2) (hf.1.2 he)⟩,
      hf.2.of_le (hf.1.1.div_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)⟩
    simp only [half, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have hhalf_norm (τ σ : Bg.RotPlane n) (x y : X.Grp (0 + k)) :
      lpNorm (half τ σ x y) (ENNReal.ofReal q) μ ≤
        lpNorm (F (x, τ) (y, σ)) (ENNReal.ofReal q) μ := by
    simp only [← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hF (x, τ) (y, σ)).2.eLpNorm_ne_top
      (eLpNorm_mono (hhalf τ σ x y).2.aestronglyMeasurable (fun ω => by
        simp only [half, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact div_le_self (abs_nonneg _) (by norm_num)))
  have hcollar (x : Site (t 0) (t 0)) (hx : x ∈ inner)
      (y : Site (t 0) (t 0)) (hy : siteMaxDist y x ≤ L ^ k) : y ∈ Q :=
    near_inner_mem (t := t) hx (hy.trans (by dsimp [w]; omega))
  have hsupport (τ σ : Bg.RotPlane n) (x y : X.Grp (0 + k)) (ω : X.LocHistory J n)
      (hf : half τ σ x y ω ≠ 0) :
      square (blockOrigin (φ := φ) (L := L) k x) (L ^ k) ⊆ inner ∧
      square (blockOrigin (φ := φ) (L := L) k y) (L ^ k) ⊆ inner := by
    have hne : F (x, τ) (y, σ) ω ≠ 0 := fun hf' => hf (by simp [half, hf'])
    have hsub := hSupport (x, τ) (y, σ) ω hne
    classical
    constructor
    · intro z hz
      apply hsub
      simp only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hg, (mem_blockSquare (by omega : 0 < L) hX hkJ x z).1 hz]
      simp
    · intro z hz
      apply hsub
      simp only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hg, (mem_blockSquare (by omega : 0 < L) hX hkJ y z).1 hz]
      simp
  let data (τ σ : Bg.RotPlane n) :=
    copyDataOfHistory hn hL₂ K.grid Ag b β q₂ q (Cstar + 4) Cres hg hX hkJ hreg
      (by linarith) hq (by positivity) hCres.le Q inner hcollar (half τ σ)
      (fun x y => ⟨(hhalf τ σ x y).1.1, (hhalf τ σ x y).2⟩) (hsupport τ σ)
      (fun l hl S hS x y =>
        (resHere l k hl hkm S hS (half τ σ x y) (hhalf τ σ x y).1
          ((hhalf τ σ x y).2.mono_exponent (ENNReal.ofReal_le_ofReal hq))).2)
  have hpBound (τ σ : Bg.RotPlane n) :
      |T.planePair τ σ (data τ σ).raw| ≤
        Cplane * ((L : ℝ) ^ k) ^ 2 * (B k / β) * B k ^ Cstar * (2 * pairNorm μ q F) := by
    have hh := plane B hβ hBk (fun l hl => hB l (hl.trans hkj))
      (fun l hl a => htrace l (hl.trans hkm) (t 0) ht
        ⟨t l, side_eq hX (hl.trans hkJ)⟩ a) ht hr (data τ σ) T τ σ
    have hN := plane_majorant_le μ q F τ σ (data τ σ).bound
      (fun x y => ⟨lpNorm_nonneg, hhalf_norm τ σ x y⟩)
    exact hh.trans (mul_le_mul_of_nonneg_left hN (by positivity))
  let W (z : Bg.RotPlane n × Bg.RotPlane n) :=
    orderedPairField (planeGen z.1.1.1 z.1.1.2) (planeGen z.2.1.1 z.2.1.2)
      (data z.1 z.2).raw
  have hW := forward_copy_plane_sum hn K.grid Ag b β hreg F
    (fun α α' => (hF α α').2.integrable hq₁)
  have hU : (fun η I => X.liftHat K.grid b
      (fun ω => costTwoAction h (Matrix.of fun α α' => F α α' ω) (ω 0) I) η) =ᵐ[ν]
        fun η I => ∑ z, W z η I := by
    have he (z : Bg.RotPlane n × Bg.RotPlane n) :
        (fun x y => X.liftHat K.grid b
          (fun ω => F (X.liftAncestor K.grid 0 k x, z.1)
            (X.liftAncestor K.grid 0 k y, z.2) ω / 2)) = (data z.1 z.2).raw := by
      funext x y
      change X.liftHat K.grid b
          (fun ω => F (X.liftAncestor K.grid 0 k x, z.1)
            (X.liftAncestor K.grid 0 k y, z.2) ω / 2) =
        X.liftHat K.grid b (half z.1 z.2
          (X.liftAncestor (fun _ => ordinaryGrid φ L) 0 k x)
          (X.liftAncestor (fun _ => ordinaryGrid φ L) 0 k y))
      rw [← hg]
    refine hW.trans (Filter.Eventually.of_forall fun η => ?_)
    funext I
    apply Finset.sum_congr rfl
    intro z _
    change _ = orderedPairField (planeGen z.1.1.1 z.1.1.2) (planeGen z.2.1.1 z.2.1.2)
      (data z.1 z.2).raw η I
    rw [he z]
  intro U
  rw [pairing_congr_ae (by omega : 0 < n) hU]
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β _ _
  have hq₂lp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q₂ := by simpa using ENNReal.ofReal_le_ofReal hq₂'
  rw [T.pairing_sum (by omega) Finset.univ W
    (fun z _ => orderedPairField_measurable _ _ _ (fun x y => (data z.1 z.2).measurable _ _))
    (fun z _ => orderedPairField_memLp z.1 z.2 _
      (fun x y => (data z.1 z.2).measurable _ _)
      (fun x y => ((data z.1 z.2).moments _ _).1.mono_exponent hq₂lp))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z : Bg.RotPlane n × Bg.RotPlane n,
        Cplane * ((L : ℝ) ^ k) ^ 2 * (B k / β) * B k ^ Cstar * (2 * pairNorm μ q F) :=
      Finset.sum_le_sum fun z _ => hpBound z.1 z.2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
      unfold C
      ring

end SigmaModel
