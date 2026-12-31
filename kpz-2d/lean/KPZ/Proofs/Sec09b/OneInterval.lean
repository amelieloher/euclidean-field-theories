module

public import KPZ.Statements.Sec09b.Decomposition
import KPZ.Proofs.Sec09b.OneInterval.Bridge
import KPZ.Proofs.Sec09b.OneInterval.Weights
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Sanity
import KPZ.Proofs.Common.Bridge

/-!
# One interval seen from the others

For Section 9.4, construct the prior from the exterior weight, then
restore the middle weight under the conditional bridge. Normalizing the resulting
integral gives the sampled law on the interval.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Foundations.Measurability OneIntervalProof

private theorem fixedBridgeKernel {Ω : Type} [MeasurableSpace Ω] (t : ℝ) :
    bridgeKernel 0 t ∘ₖ Kernel.const Ω (Measure.dirac (0, 0)) =
      Kernel.const Ω (bridge 0 t 0 0) := by
  ext ω S hS
  rw [Kernel.comp_apply' _ _ _ hS, Kernel.const_apply, lintegral_dirac, Kernel.const_apply,
    bridgeKernel_apply]

private theorem priorVersion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (η : Mollifier) {d v t a b : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ht : 0 < t) :
    ∃ κ : Ω → Measure (Plane × Plane),
      (∀ B : Set (Plane × Plane), MeasurableSet B →
        Measurable[offSlabSigma ξ a b] fun ω => κ ω B) ∧
      ∀ᵐ ω ∂P, intervalPrior η d v ξ t a b ω = κ ω := by
  let μ := bridge 0 t 0 0
  let E := intervalFreeSet t a b
  let Q : Path → Plane × Plane := fun X => (X a, X b)
  have hQ : Measurable Q :=
    (ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)
  have hE : MeasurableSet E := (measurableEndsRemoved t a b).diff measurableSet_Icc
  have hsub : E ∩ Icc 0 t ⊆ (Icc a b)ᶜ := fun _ h => h.1.2
  obtain ⟨W, hW, _, heq⟩ := Removal.slab_version hξ η hd hv (by simp) ht hE hsub
    (Kernel.const Ω (Measure.dirac (0, 0)))
  have hreg : (Icc a b)ᶜ ×ˢ (univ : Set Plane) = (timeSlab a b)ᶜ := by
    ext p
    simp [timeSlab]
  rw [hreg] at hW
  simp only [fixedBridgeKernel, Kernel.const_apply] at heq
  let κ (ω : Ω) : Measure (Plane × Plane) :=
    (((∫⁻ X, W (X, ω) ∂μ)⁻¹) • μ.withDensity (fun X => W (X, ω))).map Q
  refine ⟨κ, ?_, ?_⟩
  · intro B hB
    let : MeasurableSpace Ω := offSlabSigma ξ a b
    change Measurable fun ω => κ ω B
    have hm : Measurable fun ω => ∫⁻ X, W (X, ω) ∂μ := hW.lintegral_prod_left'
    simp only [κ, Measure.map_apply hQ hB, Measure.smul_apply, withDensity_apply _ (hQ hB),
      smul_eq_mul]
    exact hm.inv.mul (hW.lintegral_prod_left' (μ := μ.restrict (Q ⁻¹' B)))
  · filter_upwards [heq] with ω hω
    have hω' : (fun X => ENNReal.ofReal (weight η d v ξ (E ∩ Icc 0 t) X ω)) =ᵐ[μ]
        fun X => W (X, ω) := Filter.EventuallyEq.symm hω
    have hmass : mass η d v ξ E 0 t (Kernel.const Ω (Measure.dirac (0, 0))) ω =
        ∫⁻ X, W (X, ω) ∂μ := by
      rw [mass, Kernel.const_apply, lintegral_dirac]
      exact lintegral_congr_ae hω'
    unfold intervalPrior
    rw [show intervalFreeSet t a b = E from rfl, hmass]
    unfold κ
    rw [withDensity_congr_ae hω']

private theorem restoredTest {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (η : Mollifier) {d v t a b : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    let E := endsRemovedSet t a b
    let F := intervalFreeSet t a b
    let J := Icc (a + 1) (b - 1) ∩ Icc a b
    let W (I : Set ℝ) (ω : Ω) (X : Path) := ENNReal.ofReal (weight η d v ξ I X ω)
    let M (ω : Ω) := mass η d v ξ F 0 t (Kernel.const Ω (Measure.dirac (0, 0))) ω
    (∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤) →
    ∀ᵐ ω ∂P, ∀ {G : Path → ℝ≥0∞}, Measurable G →
      (∫⁻ X, W E ω X * G (Path.clamp a b X) ∂bridge 0 t 0 0) =
        M ω * ∫⁻ z, (∫⁻ X, G X * W J ω X ∂bridge a b z.1 z.2)
          ∂intervalPrior η d v ξ t a b ω := by
  intro E F J W M hfinite
  let μ := bridge 0 t 0 0
  let L := E ∩ Iio a
  let R := E ∩ Ioi b
  let Q : Path → Plane × Plane := fun X => (X a, X b)
  let prior := intervalPrior η d v ξ t a b
  have hE : MeasurableSet E := measurableEndsRemoved t a b
  have hF : MeasurableSet F := hE.diff measurableSet_Icc
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Icc
  have hEs : E ⊆ Icc 0 t := endsRemoved_subset
  have hFs : F ⊆ Icc 0 t := sdiff_subset.trans hEs
  have hQ : Measurable Q :=
    (ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)
  have hW' {I : Set ℝ} (hI : MeasurableSet I) (hbd : Bornology.IsBounded I) (ω : Ω) :
      Measurable (W I ω) := ENNReal.measurable_ofReal.comp
    (measurable_weight_path η hd hv (by simp) hξ.toIsWhiteNoise.measurable_uncurry hI hbd ω)
  have hbd (I : Set ℝ) (hsub : I ⊆ Icc 0 t) : Bornology.IsBounded I :=
    (Metric.isBounded_Icc 0 t).subset hsub
  have hprior (ω : Ω) : prior ω = ((M ω)⁻¹ • μ.withDensity (W F ω)).map Q := by
    unfold prior intervalPrior
    rw [inter_eq_left.2 (show intervalFreeSet t a b ⊆ Icc 0 t from hFs)]
  have hpriorIntegral (ω : Ω) {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ z, f z ∂prior ω) = (M ω)⁻¹ * ∫⁻ X, W F ω X * f (Q X) ∂μ := by
    rw [hprior, lintegral_map hf hQ, lintegral_smul_measure, smul_eq_mul]
    exact congrArg ((M ω)⁻¹ * ·) (lintegral_withDensity_eq_lintegral_mul μ
      (hW' hF (hbd F hFs) ω) (show Measurable (fun X => f (Q X)) from hf.comp hQ))
  have hGMeas {G : Path → ℝ≥0∞} (hG : Measurable G) :
      Measurable fun z : Plane × Plane => ∫⁻ X, G X ∂bridge a b z.1 z.2 := by
    simpa only [bridgeKernel_apply] using hG.lintegral_kernel (κ := bridgeKernel a b)
  have hBridge : ∀ᵐ ω ∂P, ∀ {G : Path → ℝ≥0∞}, Measurable G →
      (∫⁻ X, W F ω X * G (Path.clamp a b X) ∂μ) =
        ∫⁻ X, W F ω X * (∫⁻ Y, G Y ∂bridge a b (X a) (X b)) ∂μ := by
    filter_upwards [exterior_weight_ae hξ η hd hv ha hab hb] with ω hω G hG
    calc
      _ = ∫⁻ X, (W L ω (Path.clamp 0 a X) * W R ω (Path.clamp b t X)) *
          G (Path.clamp a b X) ∂μ :=
        lintegral_congr_ae (hω.mono fun X hX => congrArg (· * _) hX)
      _ = ∫⁻ X, (W L ω (Path.clamp 0 a X) * W R ω (Path.clamp b t X)) *
          (∫⁻ Y, G Y ∂bridge a b (X a) (X b)) ∂μ :=
        lintegral_middle ha hab hb 0 0 (hW' (hE.inter measurableSet_Iio)
          (hbd L (inter_subset_left.trans hEs)) ω) hG (hW' (hE.inter measurableSet_Ioi)
          (hbd R (inter_subset_left.trans hEs)) ω)
      _ = _ := lintegral_congr_ae (hω.mono fun X hX => congrArg (· * _) hX.symm)
  filter_upwards [hBridge, restored_weight_ae hξ η hd hv ha hab hb, hfinite]
    with ω hω hrest hgood G hG
  have hWJ := hW' hJ ((Metric.isBounded_Icc a b).subset inter_subset_right) ω
  change (∫⁻ X, W E ω X * G (Path.clamp a b X) ∂μ) =
    M ω * ∫⁻ z, (∫⁻ X, G X * W J ω X ∂bridge a b z.1 z.2) ∂prior ω
  rw [hpriorIntegral ω (hGMeas (show Measurable (fun X => G X * W J ω X) from hG.mul hWJ)),
    ENNReal.mul_inv_cancel_left hgood.1 hgood.2]
  calc
    _ = ∫⁻ X, W F ω X * (G (Path.clamp a b X) * W J ω (Path.clamp a b X)) ∂μ := by
      refine lintegral_congr_ae (hrest.mono fun X hX => ?_)
      dsimp only
      rw [show W E ω X = W F ω X * W J ω (Path.clamp a b X) from hX]
      ac_rfl
    _ = _ := hω (hG.mul hWJ)

/-- The prior, the mass after restoring the interval, and its sampled path. -/
public theorem intervalDecomposition : IntervalDecomposition.Stmt := by
  intro η d v hd hv Ω mΩ P _ ξ hξ s hs n j hj
  dsimp only
  let t : ℝ := n * s
  let a : ℝ := j * s
  let b : ℝ := (j + 1) * s
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  let μ := bridge 0 t 0 0
  let E := endsRemovedSet t a b
  let F := intervalFreeSet t a b
  let J := Icc (a + 1) (b - 1) ∩ Icc a b
  let Q : Path → Plane × Plane := fun X => (X a, X b)
  let W (I : Set ℝ) (ω : Ω) (X : Path) := ENNReal.ofReal (weight η d v ξ I X ω)
  let M (I : Set ℝ) (ω : Ω) := mass η d v ξ I 0 t ν ω
  let prior := intervalPrior η d v ξ t a b
  let Z (ω : Ω) := ∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂prior ω
  have hs' : 0 < s := by linarith
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hs'.le
  have hab : a < b := mul_lt_mul_of_pos_right (lt_add_one _) hs'
  have hb : b ≤ t := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) hs'.le
  have ht := ha.trans_lt (hab.trans_le hb)
  have hE : MeasurableSet E := measurableEndsRemoved t a b
  have hF : MeasurableSet F := hE.diff measurableSet_Icc
  have hEs : E ⊆ Icc 0 t := endsRemoved_subset
  have hFs : F ⊆ Icc 0 t := sdiff_subset.trans hEs
  have hQ : Measurable Q :=
    (ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)
  have hW {I : Set ℝ} (hI : MeasurableSet I) (hbd : Bornology.IsBounded I) :
      Measurable fun p : Ω × Path => W I p.1 p.2 := by
    have hm : Measurable fun p : Path × Ω => weight η d v ξ I p.1 p.2 :=
      measurable_weight η hd hv (by simp) hξ.toIsWhiteNoise.measurable_uncurry hI hbd
    have hswap : Measurable (Prod.swap : Ω × Path → Path × Ω) := measurable_swap
    change Measurable (ENNReal.ofReal ∘ ((fun p : Path × Ω => weight η d v ξ I p.1 p.2) ∘
      Prod.swap))
    exact ENNReal.measurable_ofReal.comp (hm.comp hswap)
  have hW' {I : Set ℝ} (hI : MeasurableSet I) (hbd : Bornology.IsBounded I) (ω : Ω) :
      Measurable (W I ω) := ENNReal.measurable_ofReal.comp
    (measurable_weight_path η hd hv (by simp) hξ.toIsWhiteNoise.measurable_uncurry hI hbd ω)
  have hbd (I : Set ℝ) (hsub : I ⊆ Icc 0 t) : Bornology.IsBounded I :=
    (Metric.isBounded_Icc 0 t).subset hsub
  have hmass {I : Set ℝ} (hI : I ⊆ Icc 0 t) (ω : Ω) :
      M I ω = ∫⁻ X, W I ω X ∂μ := by
    change mass η d v ξ I 0 t (Kernel.const Ω (Measure.dirac (0, 0))) ω = _
    rw [mass, Kernel.const_apply, lintegral_dirac, inter_eq_left.2 hI]
  have hMm {I : Set ℝ} (hI : MeasurableSet I) (hIs : I ⊆ Icc 0 t) : Measurable (M I) := by
    rw [show M I = fun ω => ∫⁻ X, W I ω X ∂μ from funext (hmass hIs)]
    exact (hW hI (hbd I hIs)).lintegral_prod_right'
  have hfinite {I : Set ℝ} (hI : MeasurableSet I) (hIs : I ⊆ Icc 0 t) :
      ∀ᵐ ω ∂P, M I ω ≠ 0 ∧ M I ω ≠ ⊤ := by
    obtain ⟨hpos, hone⟩ := Foundations.massMeanOne η d v ⊤ hd hv (by simp)
      Ω P ξ hξ.toIsWhiteNoise I hI 0 t ht (Measure.dirac (0, 0)) inferInstance
    filter_upwards [ae_lt_top (hMm hI hIs) (hone.trans_ne ENNReal.one_ne_top)] with ω hω
    exact ⟨(hpos ω).ne', hω.ne⟩
  have hprior (ω : Ω) : prior ω = ((M F ω)⁻¹ • μ.withDensity (W F ω)).map Q := by
    unfold prior intervalPrior
    rw [inter_eq_left.2 (show intervalFreeSet t a b ⊆ Icc 0 t from hFs)]
  have hTest := restoredTest hξ η hd hv ha hab hb (hfinite hF hFs)
  have hMassRestore : ∀ᵐ ω ∂P, M E ω = M F ω * Z ω := by
    filter_upwards [hTest] with ω hω
    simpa only [hmass hEs, Z, twoEndedMass_eq, W, one_mul, mul_one] using
      hω (measurable_const (a := (1 : ℝ≥0∞)))
  refine ⟨⟨?_, priorVersion hξ η hd hv ht⟩, hMassRestore, ?_⟩
  · filter_upwards [hfinite hF hFs] with ω hω
    change IsProbabilityMeasure (prior ω)
    constructor
    rw [hprior, Measure.map_apply hQ MeasurableSet.univ, preimage_univ, Measure.smul_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul, ← hmass hFs,
      ENNReal.inv_mul_cancel hω.1 hω.2]
  · intro Φ hΦ
    let T (p : Ω × Path) := Φ (p.1, Path.clamp a b p.2)
    have hT : Measurable T :=
      hΦ.comp (measurable_fst.prodMk ((KPZ.measurable_clamp a b).comp measurable_snd))
    have hdensity : Measurable fun p : Ω × Path => (M E p.1)⁻¹ * W E p.1 p.2 :=
      ((hMm hE hEs).comp measurable_fst).inv.mul (hW hE (hbd E hEs))
    have hsample : sampledLaw η d v P ξ E 0 t ν =
        (P.prod μ).withDensity (fun p => (M E p.1)⁻¹ * W E p.1 p.2) := by
      change sampledLaw η d v P ξ E 0 t (Kernel.const Ω (Measure.dirac (0, 0))) = _
      rw [sampledLaw, fixedBridgeKernel, Measure.compProd_const, inter_eq_left.2 hEs]
    change (∫⁻ p, T p ∂sampledLaw η d v P ξ E 0 t ν) =
      ∫⁻ ω, (∫⁻ z, (∫⁻ X, Φ (ω, X) * W J ω X ∂bridge a b z.1 z.2) ∂prior ω) / Z ω ∂P
    rw [hsample, lintegral_withDensity_eq_lintegral_mul _ hdensity hT,
      lintegral_prod _ (hdensity.mul hT).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hTest, hMassRestore, hfinite hF hFs] with ω hω hM hFω
    let G (X : Path) := Φ (ω, X)
    have hG : Measurable G := hΦ.comp measurable_prodMk_left
    change (∫⁻ X, ((M E ω)⁻¹ * W E ω X) * G (Path.clamp a b X) ∂μ) = _
    simp_rw [mul_assoc]
    have hInt : Measurable (fun X => W E ω X * G (Path.clamp a b X)) :=
      (hW' hE (hbd E hEs) ω).mul (hG.comp (KPZ.measurable_clamp a b))
    have hRestored : (∫⁻ X, W E ω X * G (Path.clamp a b X) ∂μ) =
        M F ω * ∫⁻ z, (∫⁻ X, G X * W J ω X ∂bridge a b z.1 z.2) ∂prior ω := hω hG
    rw [lintegral_const_mul _ hInt, hRestored, hM, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hFω.1) (Or.inl hFω.2)]
    rw [mul_comm (M F ω)⁻¹, mul_assoc, ENNReal.inv_mul_cancel_left hFω.1 hFω.2]

end KPZ
