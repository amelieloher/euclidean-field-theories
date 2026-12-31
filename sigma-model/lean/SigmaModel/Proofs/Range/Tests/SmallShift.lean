module

public import SigmaModel.Statements.Range.Tests
import SigmaModel.Proofs.Range.Tests.Bridge
import SigmaModel.Proofs.Point.Tests.Closed.RangeTests
import SigmaModel.Proofs.Point.SlowTests.Cylinder

/-! # RelaxSmallShiftTests, P2:L6355, L774–782
The conversion of the common Paper 1 tests
uses the proved mass-pairing bridge.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace SigmaModel

namespace RangeSmallShift

variable {n R : ℕ} [NeZero R] {μ : Measure (Config (Site R R) n)}
variable [IsProbabilityMeasure μ]

omit [NeZero R] in
private theorem mean0 (K : LocalFun (Site 0 0) n) (KR : LocalFun (Site R R) n)
    (h : ∀ q, KR.val q = K.val (q ∘ toTorus R) -
      ∫ η, K.val (η ∘ toTorus R) ∂μ) :
    ∫ q, KR.val q ∂μ = 0 := by
  have hi : Integrable KR.val μ := (PointSlow.val_memLp μ KR).integrable (by norm_num)
  have hi' : Integrable (fun q : Config (Site R R) n => K.val (q ∘ toTorus R)) μ := by
    refine (hi.add (integrable_const (∫ η, K.val (η ∘ toTorus R) ∂μ))).congr ?_
    exact Filter.Eventually.of_forall fun q => by simp [h q]
  simp_rw [h]
  rw [integral_sub hi' (integrable_const _)]
  simp

omit [NeZero R] in
private theorem test_norm (K : LocalFun (Site R R) n)
    (h : (∫ q, ‖K.val q‖ ^ 2 ∂μ) ≤ 1) :
    ‖(PointSlow.cylinderPair μ K).fst‖ ≤ 1 := by
  have h1 : ‖(PointSlow.cylinderPair μ K).fst‖ ^ 2 = ∫ q, ‖K.val q‖ ^ 2 ∂μ := by
    have he : ⟪(PointSlow.cylinderPair μ K).fst, (PointSlow.cylinderPair μ K).fst⟫_ℂ =
        ((∫ q, ‖K.val q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [L2.inner_def]
      refine Eq.trans ?_ integral_ofReal
      refine integral_congr_ae ?_
      filter_upwards [PointSlow.cylinderPair_val μ K] with q hq
      rw [hq]
      simp [inner_self_eq_norm_sq_to_K]
    rw [inner_self_eq_norm_sq_to_K] at he
    have h2 := congrArg Complex.re he
    simpa [← Complex.ofReal_pow] using h2
  nlinarith [norm_nonneg (PointSlow.cylinderPair μ K).fst]

private theorem test_energy (F G : LocalFun (Site R R) n) :
    ‖(PointSlow.cylinderPair μ F).snd‖ ^ 2 + ‖(PointSlow.cylinderPair μ G).snd‖ ^ 2 =
      ∫ q, ∑ x, (‖F.grad q x‖ ^ 2 + ‖G.grad q x‖ ^ 2) ∂μ := by
  rw [PointSlow.cylinderPair_energy, PointSlow.cylinderPair_energy]
  have hsum (K : LocalFun (Site R R) n) (q : Config (Site R R) n) :
      ∑ x ∈ K.sites, ‖K.grad q x‖ ^ 2 = ∑ x, ‖K.grad q x‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [PointSlow.grad_off K q hx]
  simp_rw [hsum, Finset.sum_add_distrib]
  have hi (K : LocalFun (Site R R) n) :
      Integrable (fun q => ∑ x, ‖K.grad q x‖ ^ 2) μ := by
    have hc : Continuous fun q : Config (Site R R) n => ∑ x, ‖K.grad q x‖ ^ 2 :=
      continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad K x).norm.pow 2
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hi F) (hi G)]

end RangeSmallShift

theorem RelaxSmallShiftTests.proof : RelaxSmallShiftTests.Stmt := by
  intro n hn a ha
  obtain ⟨C₀, c, C, β₀, h2, hc, hC, hβ₀, H⟩ := RangeTests.proof n hn a ha
  refine ⟨C₀, c, C, β₀, h2, hc, hC, hβ₀, fun β z hβ hz hz' => ?_⟩
  have hβ0 : 0 < β := hβ₀.trans_le hβ
  obtain ⟨F, G, hF, hG, hs, hd, hR⟩ := H β z hβ hz hz'
  refine ⟨F, G, hF, hG, hs, hd, fun R _ h3 haR => ?_⟩
  intro μ hprob
  obtain ⟨hgeo, FR, GR, hFs, hGs, hFv, hGv, hre, hinv, hFn, hGn, hen, hpair⟩ :=
    hR R h3 haR
  have e1 := PointSlow.cylinderPair_val μ FR
  have e2 := PointSlow.cylinderPair_val μ GR
  have e3 := PointSlow.cylinderPair_grad μ FR
  have e4 := PointSlow.cylinderPair_grad μ GR
  refine ⟨hgeo, PointSlow.cylinderPair μ FR, PointSlow.cylinderPair μ GR, ?_,
    e1.trans (Filter.Eventually.of_forall hFv), e2.trans (Filter.Eventually.of_forall hGv)⟩
  refine ⟨hF.image _, hG.image _,
    ⟨FR, hFs, fun q => (hre q).1, fun g q => (hinv g q).1,
      RangeSmallShift.mean0 F FR hFv, e1, e3⟩,
    ⟨GR, hGs, fun q => (hre q).2, fun g q => (hinv g q).2,
      RangeSmallShift.mean0 G GR hGv, e2, e4⟩,
    PointSlow.cylinderPair_mem μ FR, PointSlow.cylinderPair_mem μ GR,
    RangeSmallShift.test_norm FR hFn, RangeSmallShift.test_norm GR hGn, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    rw [hgeo x' (Finset.mem_union_left _ hx') y' (Finset.mem_union_right _ hy')]
    exact hs x' hx' y' hy'
  · intro x hx y hy
    rw [← Finset.image_union] at hx hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    rw [hgeo x' hx' y' hy']
    exact hd x' hx' y' hy'
  · exact (RangeSmallShift.test_energy FR GR).le.trans hen
  · intro v hv hv'
    have h := hpair v hv (hv'.trans (min_le_right _ _))
    have hb := @RelaxMassPairingBridge.proof n R _ hn h3 β hβ0 hprob
      FR GR (PointSlow.cylinderPair μ FR) (PointSlow.cylinderPair μ GR) e1 e2 e3 e4 v hv
    rw [← hb]
    exact h

end SigmaModel
