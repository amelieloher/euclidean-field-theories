module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Statements.Euclid.Parameters
public import SigmaModel.Statements.Euclid.Gibbs
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleSecond
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Gaussian
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Envelopes
import SigmaModel.Proofs.Compact.Minimum.Chart
import SigmaModel.Proofs.Euclid.Gibbs.Normalize
import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral

/-!
# `RegularJetEstimate`: the pole chart and the scaled potential

P2:L2708–2737. In the pole chart the free energy of the regular potential at strength `b`, with
the coarse field at scale `b^(-1/2)`, is `1/b` times the free energy at strength one of
`scaledW`, up to a constant. This carries smoothness and the derivatives at the constant field.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The free energy at strength `b` in the pole chart of the coarse field. -/
theorem normalizedExtension_logIntegral_chartField (D : ConditionalData g d)
    (u : g.Y → Amb d) :
    normalizedExtension (D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none)
        (chartField u) = euclidFreeEnergy D.b (D.poleW u) := by
  have h : ∀ y, chartField u y ≠ 0 := fun y => driftChart_ne_zero (u y)
  have h1 : normalizedExtension (D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none)
      (chartField u) = D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none
        (fun y => unitSpin (chartField u y) (h y)) := by
    unfold normalizedExtension
    rw [dite_eq_left h]
  have h2 : D.poleW u = D.family (fun _ => poleSpin d) (poleFrame d g.X) none
      (fun y => unitSpin (chartField u y) (h y)) := by
    funext z
    unfold ConditionalData.poleW normalizedExtension
    exact dite_eq_left h
  rw [h1, h2]
  rfl

/-- The substitution `z = y / √b` in the partition function. -/
theorem partition_scaledW (D : ConditionalData g d) (θ : g.Y × Fin d → ℝ) :
    euclidPartition 1 (D.scaledW θ) =
      Real.exp (D.b * D.poleW 0 0) *
        (|(((Real.sqrt D.b)⁻¹ ^ Module.finrank ℝ (EuclidCoords g.X d))⁻¹)| *
          euclidPartition D.b (D.poleW ((Real.sqrt D.b)⁻¹ • coordField θ))) := by
  set s := (Real.sqrt D.b)⁻¹ with hs
  unfold euclidPartition
  rw [← smul_eq_mul (a := |((s ^ Module.finrank ℝ (EuclidCoords g.X d))⁻¹)|),
    ← Measure.integral_comp_smul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  unfold ConditionalData.scaledW
  dsimp only
  rw [← hs]
  ring

/-- The free energy of the pole chart is `1/b` times that of the scaled potential. -/
theorem freeEnergy_scaledW (D : ConditionalData g d) (hb : 0 < D.b)
    (θ : g.Y × Fin d → ℝ) (hZ : 0 < euclidPartition 1 (D.scaledW θ)) :
    euclidFreeEnergy D.b (D.poleW ((Real.sqrt D.b)⁻¹ • coordField θ)) =
      (D.poleW 0 0 + D.b⁻¹ * Real.log
        |(((Real.sqrt D.b)⁻¹ ^ Module.finrank ℝ (EuclidCoords g.X d))⁻¹)|) +
      D.b⁻¹ * euclidFreeEnergy 1 (D.scaledW θ) := by
  have h := partition_scaledW D θ
  set k := |(((Real.sqrt D.b)⁻¹ ^ Module.finrank ℝ (EuclidCoords g.X d))⁻¹)| with hk
  set Z := euclidPartition D.b (D.poleW ((Real.sqrt D.b)⁻¹ • coordField θ)) with hZdef
  have hk0 : 0 < k := by
    rw [hk, abs_pos]
    exact inv_ne_zero (pow_ne_zero _ (inv_ne_zero (Real.sqrt_ne_zero'.mpr hb)))
  have hZ0 : 0 < Z := by
    have h1 : 0 < Real.exp (D.b * D.poleW 0 0) * (k * Z) := h ▸ hZ
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 (Real.exp_nonneg _)) hk0.le
  unfold euclidFreeEnergy
  rw [h, ← hZdef, Real.log_mul (Real.exp_ne_zero _) (mul_ne_zero hk0.ne' hZ0.ne'),
    Real.log_exp, Real.log_mul hk0.ne' hZ0.ne']
  field_simp
  ring

/-- Expansion of a multilinear form in the coordinate directions of a field. -/
theorem abs_apply_single_le {Y : Type} [Fintype Y] [DecidableEq Y] {d m : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => (Y × Fin d → ℝ)) ℝ)
    (I : Fin m → Y) (v : Fin m → Amb d) (hv : ∀ i, ‖v i‖ ≤ 1) {B : ℝ}
    (hT : ∀ label : Fin m → Y × Fin d, |T (fun i => Pi.single (label i) 1)| ≤ B) :
    |T (fun i => (fieldEquiv Y d).symm (Pi.single (I i) (v i)))| ≤ (d : ℝ)^m * B := by
  have h1 : (fun i => (fieldEquiv Y d).symm (Pi.single (I i) (v i))) =
      fun i => ∑ k : Fin d, (v i k) • (Pi.single (I i, k) (1 : ℝ) : Y × Fin d → ℝ) := by
    funext i c
    rw [fieldEquiv_symm_apply, Finset.sum_apply]
    obtain ⟨y, k⟩ := c
    by_cases hy : y = I i
    · subst hy
      simp [Pi.single_apply, Prod.ext_iff]
    · simp [Prod.ext_iff, hy]
  rw [h1, T.map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ k : Fin m → Fin d,
      |T (fun i => (v i (k i)) • (Pi.single (I i, k i) (1 : ℝ) : Y × Fin d → ℝ))| ≤ B := by
    intro k
    rw [T.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
    have h3 : ∏ i, |v i (k i)| ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v i) (k i)).trans (hv i)
    calc (∏ i, |v i (k i)|) * |T (fun i => Pi.single (I i, k i) 1)|
        ≤ 1 * B := mul_le_mul h3 (hT fun i => (I i, k i)) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  refine (Finset.sum_le_sum fun k _ => h2 k).trans_eq ?_
  simp

/-- Smoothness at the constant field of the free energy at strength `b`, and its pole jets of
even order in terms of the derivatives of the free energy of the scaled potential. -/
theorem freeEnergy_pole (D : ConditionalData g d) (hb : 0 < D.b)
    {U : Set (g.Y × Fin d → ℝ)} {γ : ℝ} (hfam : EuclidFamily U D.scaledW γ) (h0 : 0 ∈ U) :
    ContDiffAt ℝ (⊤ : ℕ∞)
        (normalizedExtension (D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none))
        (fun _ : g.Y => (poleSpin d : Amb (d+1))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => euclidFreeEnergy 1 (D.scaledW θ)) U ∧
      ∀ k : ℕ, 1 ≤ k → ∀ (I : Fin (2*k) → g.Y) (v : Fin (2*k) → Amb d),
        poleJet (D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none) I v =
          D.b⁻¹ * D.b^k *
            iteratedFDeriv ℝ (2*k) (fun θ => euclidFreeEnergy 1 (D.scaledW θ)) 0
              (fun i => (fieldEquiv g.Y d).symm (Pi.single (I i) (v i))) := by
  set A := D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none with hA
  set f := fun θ => euclidFreeEnergy 1 (D.scaledW θ) with hf
  have hU : IsOpen U := hfam.1.1
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    (EuclidLogDerivative.proof d γ 1 U D.scaledW one_pos hfam).1
  set s := (Real.sqrt D.b)⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hb)
  set L : (g.Y → Amb d) →L[ℝ] (g.Y × Fin d → ℝ) :=
    s⁻¹ • ((fieldEquiv g.Y d).symm : (g.Y → Amb d) →L[ℝ] (g.Y × Fin d → ℝ)) with hL
  set G := fun u : g.Y → Amb d => normalizedExtension A (chartField u) with hG
  set c := D.poleW 0 0 + D.b⁻¹ * Real.log
    |((s ^ Module.finrank ℝ (EuclidCoords g.X d))⁻¹)| with hc
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h0' : (0 : g.Y → Amb d) ∈ L ⁻¹' U := by simpa using h0
  have he : ∀ u ∈ L ⁻¹' U, G u = c + D.b⁻¹ • f (L u) := by
    intro u hu
    have hu' : u = s • coordField (L u) := by
      have h1 : coordField (L u) = s⁻¹ • u := by
        rw [← fieldEquiv_apply]
        change fieldEquiv g.Y d (s⁻¹ • (fieldEquiv g.Y d).symm u) = s⁻¹ • u
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
      rw [h1, smul_inv_smul₀ hs0]
    have hZ : 0 < euclidPartition 1 (D.scaledW (L u)) :=
      (EuclidNormalize.proof d γ 1 (D.scaledW (L u)) one_pos (hfam.2.1 _ hu)).2.1
    change normalizedExtension A (chartField u) = _
    rw [hA, normalizedExtension_logIntegral_chartField]
    conv_lhs => rw [hu']
    rw [freeEnergy_scaledW D hb (L u) hZ, smul_eq_mul]
  have heq : G =ᶠ[𝓝 0] fun u => c + D.b⁻¹ • f (L u) :=
    Filter.eventuallyEq_of_mem (hpre.mem_nhds h0') he
  have hfL : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ L) (L ⁻¹' U) :=
    hfs.comp L.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  have hfL0 : ContDiffAt ℝ (⊤ : ℕ∞) (f ∘ L) 0 := hfL.contDiffAt (hpre.mem_nhds h0')
  have hGs : ContDiffAt ℝ (⊤ : ℕ∞) G 0 :=
    (contDiffAt_const.add (hfL0.const_smul D.b⁻¹)).congr_of_eventuallyEq heq
  refine ⟨contDiffAt_of_chart A hGs, hfs, fun k hk I v => ?_⟩
  have hm : ((2*k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  change iteratedFDeriv ℝ (2*k) G 0 (fun i => Pi.single (I i) (v i)) = _
  have h1 : iteratedFDeriv ℝ (2*k) G 0 = D.b⁻¹ • iteratedFDeriv ℝ (2*k) (f ∘ L) 0 := by
    rw [(heq.iteratedFDeriv ℝ (2*k)).eq_of_nhds]
    have h2 : ContDiffAt ℝ (2*k : ℕ) (fun u => D.b⁻¹ • (f ∘ L) u) 0 :=
      (hfL0.const_smul D.b⁻¹).of_le hm
    change iteratedFDeriv ℝ (2*k) (fun u => c + D.b⁻¹ • (f ∘ L) u) 0 = _
    rw [fun_iteratedFDeriv_add_apply contDiffAt_const h2,
      iteratedFDeriv_const_of_ne (by omega : 2*k ≠ 0),
      iteratedFDeriv_const_smul_apply' (hfL0.of_le hm)]
    simp
  have h3 : iteratedFDeriv ℝ (2*k) (f ∘ L) 0 =
      (iteratedFDeriv ℝ (2*k) f 0).compContinuousLinearMap (fun _ => L) := by
    have h4 := L.iteratedFDerivWithin_comp_right (f := f) (s := U) (x := 0) (i := 2*k) hfs
      hU.uniqueDiffOn hpre.uniqueDiffOn (by simpa using h0) hm
    rwa [iteratedFDerivWithin_of_isOpen _ hpre h0',
      iteratedFDerivWithin_of_isOpen _ hU (by simpa using h0), map_zero] at h4
  have h5 : (fun i => L (Pi.single (I i) (v i))) =
      fun i => s⁻¹ • (fieldEquiv g.Y d).symm (Pi.single (I i) (v i)) := rfl
  have h6 : s⁻¹ ^ (2*k) = D.b ^ k := by
    rw [hs, inv_inv, pow_mul, Real.sq_sqrt hb.le]
  rw [h1, h3, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, h5,
    ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h6]
  ring

/-- The normalized extension of a multiple is the multiple of the normalized extension. -/
theorem normalizedExtension_const_mul {X : Type*} {n : ℕ} (c : ℝ) (U : Config X n → ℝ) :
    normalizedExtension (fun V => c * U V) = fun v => c * normalizedExtension U v := by
  funext v
  unfold normalizedExtension
  by_cases h : ∀ x, v x ≠ 0
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, mul_zero]

/-- The output of the step is smooth at the constant field. -/
theorem contDiffAt_output (D : ConditionalData g d) (θ : ℝ) (hτ : 0 < D.tests.τ)
    (h : D.outputRegular θ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => θ * D.output θ V))
      (fun _ : g.Y => (poleSpin d : Amb (d+1))) := by
  have hopen : IsOpen (ambientChart
      (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ))) :=
    CompactMinimumTools.isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)
  have hmem : (fun _ : g.Y => (poleSpin d : Amb (d+1))) ∈
      ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) := by
    have hne : ∀ _y : g.Y, (poleSpin d : Amb (d+1)) ≠ 0 := fun _ h0 => by
      have h1 := norm_poleSpin (d := d)
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨hne, ?_⟩
    have h2 : (fun y : g.Y => unitSpin (poleSpin d : Amb (d+1)) (hne y)) =
        fun _ => poleSpin d := by
      funext y
      apply Subtype.ext
      change hat (poleSpin d : Amb (d+1)) = _
      rw [hat, norm_poleSpin, inv_one, one_smul]
    rw [h2]
    exact pole_mem_chart (by linarith)
  rw [normalizedExtension_const_mul]
  exact contDiffAt_const.mul (h.2.contDiffAt (hopen.mem_nhds hmem))

end SigmaModel.RegularJetEstimate
