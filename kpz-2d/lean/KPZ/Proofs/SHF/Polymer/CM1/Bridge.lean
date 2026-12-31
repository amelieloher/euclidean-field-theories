module

public import KPZ.Proofs.SHF.Polymer.GapIntegrand
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.SHF.Polymer.PiLintegral
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# (CM1) at limit points, step 1: the Fubini bridge

Source: `paper-shf/sections/07-polymer.tex:8-12` ((e.flow.gaps)), `03-junction.tex` (e.ZP) and
Corollary 3.5 (`c.multi`), `07-polymer.tex:30-33` ((e.N.junction): "By Corollary 3.5 with
`f = g = p_1` …").

The flow with gaps `𝒵^ς_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)` is written in two ways in the Lean:
* `gapIntegral` (`Defs/SHF/Polymer.lean`): the integral of `gapIntegrand` against the product
  `⊗_i 𝒵_{I_i}` of the pieces, a measure on `(ℝ² × ℝ²)^{m+1}`, in the variables
  `(x_0, x_1), (x'_1, x_2), …, (x'_m, x_{m+1})`;
* Corollary 3.5 (`Multi.partPlane.Stmt`): the integral over `(ℝ²)^{m+2}` of
  `∏_i F_i(x) · p_b(x_0) ψ(x) p_b(x_{m+1})`, with `F_0 = 𝒵_{I_0}(x_0, x_1)` and
  `F_i = ∫ p_ς(x' - x_i) 𝒵_{I_i}(x', x_{i+1}) dx'` (`multiIntegrand`).
`integral_gapIntegrand_eq` says that they agree when the pieces have densities `k i` and the chain
of heat kernels is integrable against their product. The proof: the product of the measures with
densities is the measure with the product density (`pi_withDensity`), the change of variables
`z ↦ ((x_0, …, x_{m+1}), (x'_1, …, x'_m))` preserves the Lebesgue measure (`gapEquiv`), and
Fubini.
-/

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction
open Filter

namespace KPZ.SHF.PolymerProof.CM1

variable {m : ℕ}

/-- The change of variables `z ↦ (gapPositions z, (z_{j+1}.1)_j)`. -/
noncomputable def gapEquiv (m : ℕ) :
    (Fin (m + 1) → Plane × Plane) ≃ᵐ (Fin (m + 2) → Plane) × (Fin m → Plane) :=
  ((((MeasurableEquiv.arrowProdEquivProdArrow Plane Plane (Fin (m + 1))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0)
      (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Plane) MeasurableEquiv.prodComm)).trans
    (MeasurableEquiv.prodAssoc.symm.trans (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0).symm (MeasurableEquiv.refl _)))

theorem gapEquiv_apply (z : Fin (m + 1) → Plane × Plane) :
    gapEquiv m z = (gapPositions z, fun j => (z j.succ).1) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change (MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0).symm ((z 0).1, fun c => (z c).2) i =
    gapPositions z i
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero', gapPositions]

theorem measurePreserving_gapEquiv :
    MeasurePreserving (gapEquiv m) (Measure.pi fun _ => (volume : Measure (Plane × Plane)))
      ((volume : Measure (Fin (m + 2) → Plane)).prod (volume : Measure (Fin m → Plane))) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow Plane Plane (Fin (m + 1))
    (fun _ => (volume : Measure Plane)) (fun _ => (volume : Measure Plane))
  have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure Plane))
    0).prod (MeasurePreserving.id (Measure.pi fun _ : Fin (m + 1) => (volume : Measure Plane)))
  have h3 := measurePreserving_prodAssoc (volume : Measure Plane)
    (Measure.pi fun _ : Fin m => (volume : Measure Plane))
    (Measure.pi fun _ : Fin (m + 1) => (volume : Measure Plane))
  have h4 := (MeasurePreserving.id (volume : Measure Plane)).prod
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin m => (volume : Measure Plane))
      (ν := Measure.pi fun _ : Fin (m + 1) => (volume : Measure Plane)))
  have h5 := (measurePreserving_prodAssoc (volume : Measure Plane)
    (Measure.pi fun _ : Fin (m + 1) => (volume : Measure Plane))
    (Measure.pi fun _ : Fin m => (volume : Measure Plane))).symm
  have h6 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure Plane))
    0).symm.prod (MeasurePreserving.id (Measure.pi fun _ : Fin m => (volume : Measure Plane)))
  exact (((h1.trans h2).trans h3).trans h4).trans (h5.trans h6)


section Bridge

variable (b ς : ℝ) (k : Fin (m + 1) → Plane × Plane → ℝ≥0∞) (ψ : (Fin (m + 2) → Plane) → ℝ)

/-- The integrand of `𝒵^ς(p_b ⊗ ψ ⊗ p_b)` in the form of Corollary 3.5 (`Multi.partPlane`), for the
densities `k i` of the pieces. -/
@[expose] public noncomputable def multiIntegrand (x : Fin (m + 2) → Plane) : ℝ :=
  (∏ i : Fin (m + 1), if i.val = 0 then (k i (x i.castSucc, x i.succ)).toReal
    else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) * (k i (x', x i.succ)).toReal) *
    (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))))

/-- The integrand over the positions and the starting points `x'_j` after the gaps. -/
noncomputable def bridgeH (x : Fin (m + 2) → Plane) (x' : Fin m → Plane) : ℝ :=
  ((k 0 (x (0 : Fin (m + 1)).castSucc, x (0 : Fin (m + 1)).succ)).toReal *
    ∏ j : Fin m, (heatKernel ς (x' j - x j.succ.castSucc) * (k j.succ (x' j, x j.succ.succ)).toReal)) *
    (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))))

/-- The integrand against the product of the Lebesgue measures on the pairs. -/
noncomputable def bridgeG (z : Fin (m + 1) → Plane × Plane) : ℝ :=
  (∏ i, (k i (z i)).toReal) * gapIntegrand b ς ψ z

theorem multiIntegrand_eq (x : Fin (m + 2) → Plane) :
    multiIntegrand b ς k ψ x = ∫ x' : Fin m → Plane, bridgeH b ς k ψ x x' := by
  have hprod : (∏ j : Fin m, ∫ x' : Plane, heatKernel ς (x' - x j.succ.castSucc) *
      (k j.succ (x', x j.succ.succ)).toReal) = ∫ x' : Fin m → Plane, ∏ j : Fin m,
        (heatKernel ς (x' j - x j.succ.castSucc) * (k j.succ (x' j, x j.succ.succ)).toReal) := by
    rw [volume_pi]
    exact (integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure Plane))
      (fun (j : Fin m) (y : Plane) => heatKernel ς (y - x j.succ.castSucc) *
        (k j.succ (y, x j.succ.succ)).toReal)).symm
  unfold multiIntegrand bridgeH
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false]
  rw [hprod, ← integral_const_mul, ← integral_mul_const]

theorem gapPositions_succ_castSucc (z : Fin (m + 1) → Plane × Plane) (j : Fin m) :
    gapPositions z j.succ.castSucc = (z j.castSucc).2 := by
  rw [← Fin.succ_castSucc]
  exact Fin.cons_succ _ _ _

theorem bridgeH_gapEquiv (z : Fin (m + 1) → Plane × Plane) :
    bridgeH b ς k ψ (gapEquiv m z).1 (gapEquiv m z).2 = bridgeG b ς k ψ z := by
  rw [gapEquiv_apply]
  unfold bridgeH bridgeG gapIntegrand
  simp only [gapPositions_succ_castSucc]
  have h0 : gapPositions z (0 : Fin (m + 1)).castSucc = (z 0).1 := Fin.cons_zero _ _
  have h1 : gapPositions z (0 : Fin (m + 1)).succ = (z 0).2 := Fin.cons_succ _ _ _
  have h2 : ∀ j : Fin m, gapPositions z j.succ.succ = (z j.succ).2 := fun j => Fin.cons_succ _ _ _
  have h3 : gapPositions z 0 = (z 0).1 := Fin.cons_zero _ _
  have h4 : gapPositions z (Fin.last (m + 1)) = (z (Fin.last m)).2 := by
    rw [← Fin.succ_last]
    exact Fin.cons_succ _ _ _
  simp only [h0, h1, h2, h3, h4, Prod.mk.eta, Finset.prod_mul_distrib, Fin.prod_univ_succ]
  ring

public theorem chainWeight_ne_zero {b ς : ℝ} (hb : 0 < b) (hς : 0 < ς)
    (z : Fin (m + 1) → Plane × Plane) : chainWeight m b b ς 0 0 z ≠ 0 := by
  rw [← ofReal_chainR hb hς]
  refine (ENNReal.ofReal_pos.2 ?_).ne'
  unfold chainR
  have hk := fun (s : ℝ) (hs : 0 < s) x => Foundations.HeightHeat.kernel_pos hs x
  exact mul_pos (mul_pos (hk b hb _) (Finset.prod_pos fun i _ => hk ς hς _)) (hk b hb _)

variable {b ς k}

/-- **The Fubini bridge.** If the chain of heat kernels is integrable against the product of the
pieces `k i (x, y) dx dy`, then `∫ gapIntegrand d(⊗_i k_i)` is the integral of Corollary 3.5's
integrand `multiIntegrand`. -/
public theorem integral_gapIntegrand_eq (hb : 0 < b) (hς : 0 < ς) (hk : ∀ i, Measurable (k i))
    [∀ i, SigmaFinite ((volume : Measure (Plane × Plane)).withDensity (k i))]
    (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ)
    (hfin : ∫⁻ z, chainWeight m b b ς 0 0 z
      ∂(Measure.pi fun i => (volume : Measure (Plane × Plane)).withDensity (k i)) ≠ ⊤) :
    ∫ z, gapIntegrand b ς ψ z
        ∂(Measure.pi fun i => (volume : Measure (Plane × Plane)).withDensity (k i)) =
      ∫ x, multiIntegrand b ς k ψ x := by
  set μ := Measure.pi fun _ : Fin (m + 1) => (volume : Measure (Plane × Plane)) with hμ
  set D : (Fin (m + 1) → Plane × Plane) → ℝ≥0∞ := fun z => ∏ i, k i (z i) with hD
  have hDm : Measurable D :=
    Finset.measurable_prod (f := fun i (z : Fin (m + 1) → Plane × Plane) => k i (z i)) _
      fun i _ => (hk i).comp (measurable_pi_apply i)
  have hcwm := measurable_chainWeight m b b ς 0 0
  have hpi : (Measure.pi fun i => (volume : Measure (Plane × Plane)).withDensity (k i)) =
      μ.withDensity D := pi_withDensity (fun _ => volume) hk
  rw [hpi, lintegral_withDensity_eq_lintegral_mul _ hDm hcwm] at hfin
  rw [hpi]
  have hDfin : ∀ᵐ z ∂μ, D z < ⊤ := by
    filter_upwards [ae_lt_top (hDm.mul hcwm) hfin] with z hz
    refine lt_top_iff_ne_top.2 fun h => ?_
    simp only [Pi.mul_apply, h, ENNReal.top_mul (chainWeight_ne_zero hb hς z), lt_self_iff_false]
      at hz
  rw [integral_withDensity_eq_integral_toReal_smul hDm hDfin]
  have hGm : Measurable (bridgeG b ς k ψ) :=
    (Finset.measurable_prod (f := fun i (z : Fin (m + 1) → Plane × Plane) => (k i (z i)).toReal) _
      fun i _ => ((hk i).comp (measurable_pi_apply i)).ennreal_toReal).mul
      (continuous_gapIntegrand b ς ψ.continuous).measurable
  have hGi : Integrable (bridgeG b ς k ψ) μ := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    have hle : ∀ z, ‖bridgeG b ς k ψ z‖ₑ ≤ ENNReal.ofReal ‖ψ‖ * ((D * chainWeight m b b ς 0 0) z) := by
      intro z
      rw [← ofReal_norm, Real.norm_eq_abs]
      unfold bridgeG
      have hp : 0 ≤ ∏ i, (k i (z i)).toReal := Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg
      rw [abs_mul, abs_of_nonneg hp, ← ENNReal.toReal_prod]
      calc ENNReal.ofReal ((D z).toReal * |gapIntegrand b ς ψ z|)
          ≤ ENNReal.ofReal ((D z).toReal * (‖ψ‖ * chainR b ς z)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_gapIntegrand_le hb hς ψ z)
              ENNReal.toReal_nonneg)
        _ = ENNReal.ofReal ‖ψ‖ * (ENNReal.ofReal (D z).toReal * chainWeight m b b ς 0 0 z) := by
            rw [← ofReal_chainR hb hς, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_mul (norm_nonneg _)]
            ring_nf
        _ ≤ _ := by
            gcongr
            exact mul_le_mul_left ENNReal.ofReal_toReal_le _
    calc ∫⁻ z, ‖bridgeG b ς k ψ z‖ₑ ∂μ
        ≤ ∫⁻ z, ENNReal.ofReal ‖ψ‖ * ((D * chainWeight m b b ς 0 0) z) ∂μ := lintegral_mono hle
      _ = ENNReal.ofReal ‖ψ‖ * ∫⁻ z, (D * chainWeight m b b ς 0 0) z ∂μ :=
          lintegral_const_mul _ (hDm.mul hcwm)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin)
  have hmp := measurePreserving_gapEquiv (m := m)
  have hHi : Integrable (fun p : (Fin (m + 2) → Plane) × (Fin m → Plane) =>
      bridgeH b ς k ψ p.1 p.2) ((volume : Measure (Fin (m + 2) → Plane)).prod volume) := by
    rw [← hmp.integrable_comp_emb (gapEquiv m).measurableEmbedding]
    refine hGi.congr (Eventually.of_forall fun z => ?_)
    exact (bridgeH_gapEquiv b ς k ψ z).symm
  calc ∫ z, (D z).toReal • gapIntegrand b ς ψ z ∂μ
      = ∫ z, bridgeH b ς k ψ (gapEquiv m z).1 (gapEquiv m z).2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change (D z).toReal • gapIntegrand b ς ψ z =
          bridgeH b ς k ψ (gapEquiv m z).1 (gapEquiv m z).2
        rw [bridgeH_gapEquiv, smul_eq_mul, hD]
        simp only [ENNReal.toReal_prod, bridgeG]
    _ = ∫ p : (Fin (m + 2) → Plane) × (Fin m → Plane), bridgeH b ς k ψ p.1 p.2
          ∂((volume : Measure (Fin (m + 2) → Plane)).prod volume) :=
        hmp.integral_comp' (fun p => bridgeH b ς k ψ p.1 p.2)
    _ = ∫ x, ∫ x', bridgeH b ς k ψ x x' := integral_prod _ hHi
    _ = ∫ x, multiIntegrand b ς k ψ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (multiIntegrand_eq b ς k ψ x).symm

end Bridge

end KPZ.SHF.PolymerProof.CM1
