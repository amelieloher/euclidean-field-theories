module

public import SigmaModel.Statements.Cost.Labels
public import SigmaModel.Proofs.Cost.LabelTwo.SinglePlane
public import SigmaModel.Proofs.Cost.LabelTwo.PlaneSum
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! # CostLabelTwoCopy

The copy estimate of l.cost.labels/ii, L4827–L4911. The exterior estimate at
L4827–L4865 and the resampling estimate at L4884–L4892 are the open inputs.
The first separation counts and the coefficient telescope supply the relative
bound, uniformly in the ratio of the stiffnesses. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel

open FormCalc CostLabelTwo

theorem CostLabelTwoCopy.proof_of (hExt : CostTwoExterior.Stmt) (hRes : LiftResample.Stmt) :
    CostLabelTwoCopy.Stmt := by
  intro n hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨L₀, res⟩ := hRes n hn φ Ag Fclass hφ
  refine ⟨max 3 L₀, le_max_left _ _, ?_⟩
  intro L _ hL hdy K A σpoly hA hRules κ Cfree O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  refine ⟨2, le_rfl, ?_⟩
  intro H hH p p₀ hp hp₀ Cstar hCstar m hm hmp
  let q₂ := 2 / (m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ))
  have hq₂ : 2 * m ≤ q₂ := exteriorMoment_ge p m hp hm hmp
  have hq₂' : 2 ≤ q₂ := by linarith
  refine ⟨2 * q₂, by linarith, ?_⟩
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

