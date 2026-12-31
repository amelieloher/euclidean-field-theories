module

public import SigmaModel.Proofs.Reflection.Neighbour.Local

/-!
# The mean of a tilted sphere law

The conditional two-spin calculation for `PlaneAngularWitness` (L6625–L6631)
uses the Gibbs density at L203–L209 and L239–L241.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.ReflectionNeighbour

@[expose] noncomputable def spinWeight {n : ℕ} (β : ℝ) (v u : Sph n) : ℝ :=
  Real.exp (β * ⟪(u : Amb n), (v : Amb n)⟫)

theorem spinWeight_eq {n : ℕ} (β : ℝ) (v u : Sph n) :
    spinWeight β v u = Real.exp (β * ⟪(u : Amb n), (v : Amb n)⟫) := rfl

noncomputable def spinMass {n : ℕ} (β : ℝ) (v : Sph n) : ℝ :=
  ∫ u, spinWeight β v u ∂sphUnif n

private noncomputable def spinMoment {n : ℕ} (β : ℝ) (v : Sph n) : Amb n :=
  ∫ u : Sph n, spinWeight β v u • (u : Amb n) ∂sphUnif n

noncomputable def tiltedMean {n : ℕ} (β : ℝ) (v : Sph n) : Amb n :=
  (spinMass β v)⁻¹ • spinMoment β v

theorem spinWeight_continuous {n : ℕ} (β : ℝ) :
    Continuous (Function.uncurry (spinWeight (n := n) β)) := by
  exact (continuous_const.mul
    ((continuous_subtype_val.comp continuous_snd).inner
      (continuous_subtype_val.comp continuous_fst))).rexp

theorem spinMass_pos {n : ℕ} (hn : 0 < n) (β : ℝ) (v : Sph n) : 0 < spinMass β v := by
  let := isProbabilityMeasure_sphUnif hn
  exact integral_exp_pos
    (continuous_const.mul (continuous_subtype_val.inner continuous_const))

theorem tiltedMean_continuous {n : ℕ} (hn : 0 < n) (β : ℝ) :
    Continuous (tiltedMean (n := n) β) := by
  let := isProbabilityMeasure_sphUnif hn
  have hm : Continuous (spinMass (n := n) β) := by
    change Continuous (fun v : Sph n => ∫ u, spinWeight β v u ∂sphUnif n)
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := sphUnif n)
        (spinWeight_continuous (n := n) β) isCompact_univ
  have hM : Continuous (spinMoment (n := n) β) := by
    have h := (spinWeight_continuous (n := n) β).smul
      (continuous_subtype_val.comp continuous_snd)
    change Continuous (fun v : Sph n => ∫ u, spinWeight β v u • (u : Amb n) ∂sphUnif n)
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := sphUnif n)
        (f := fun v u : Sph n => spinWeight β v u • (u : Amb n)) h isCompact_univ
  exact (hm.inv₀ fun v => (spinMass_pos hn β v).ne').smul hM

private theorem spinWeight_rotate {n : ℕ} (β : ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v u : Sph n) :
    spinWeight β (rotSpin g v) (rotSpin g u) = spinWeight β v u := by
  unfold spinWeight
  rw [show ⟪(rotSpin g u : Amb n), (rotSpin g v : Amb n)⟫ =
    ⟪(u : Amb n), (v : Amb n)⟫ from g.inner_map_map _ _]

theorem tiltedMean_rotate {n : ℕ} (hn : 0 < n) (β : ℝ)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Sph n) :
    tiltedMean β (rotSpin g v) = g (tiltedMean β v) := by
  let := isProbabilityMeasure_sphUnif hn
  have h := Bg.SphereUniform.proof n g
  have hmap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Sph n → E) (hf : Continuous f) :
      (∫ u, f (rotSpin g u) ∂sphUnif n) = ∫ u, f u ∂sphUnif n := by
    rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]
  have hW (w : Sph n) : Continuous (spinWeight β w) :=
    (spinWeight_continuous β).comp (continuous_const.prodMk continuous_id)
  have hz : spinMass β (rotSpin g v) = spinMass β v := by
    unfold spinMass
    calc
      _ = ∫ u, spinWeight β (rotSpin g v) (rotSpin g u) ∂sphUnif n :=
        (hmap _ (hW (rotSpin g v))).symm
      _ = _ := by simp only [spinWeight_rotate]
  have hM : spinMoment β (rotSpin g v) = g (spinMoment β v) := by
    unfold spinMoment
    have hcv : Continuous (fun u : Sph n => spinWeight β v u • (u : Amb n)) :=
      (hW v).smul continuous_subtype_val
    have hcg : Continuous (fun u : Sph n => spinWeight β (rotSpin g v) u • (u : Amb n)) :=
      (hW (rotSpin g v)).smul continuous_subtype_val
    calc
      _ = ∫ u, spinWeight β (rotSpin g v) (rotSpin g u) • (rotSpin g u : Amb n) ∂sphUnif n :=
        (hmap _ hcg).symm
      _ = ∫ u : Sph n, g (spinWeight β v u • (u : Amb n)) ∂sphUnif n := by
        apply integral_congr_ae
        refine .of_forall fun u => ?_
        change spinWeight β (rotSpin g v) (rotSpin g u) • (rotSpin g u : Amb n) =
          g (spinWeight β v u • (u : Amb n))
        rw [spinWeight_rotate]
        exact (g.map_smul _ _).symm
      _ = _ := g.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
        (compact_integrable hcv)
  rw [tiltedMean, hz, hM, tiltedMean, map_smul]

theorem tiltedMean_ne_zero {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (v : Sph n) :
    tiltedMean β v ≠ 0 := by
  let := isProbabilityMeasure_sphUnif hn
  have hv : (v : Amb n) ≠ 0 := by
    intro h
    have hnorm : ‖(v : Amb n)‖ = 1 := by simp
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  suffices hM : spinMoment β v ≠ 0 from
    smul_ne_zero (inv_ne_zero (spinMass_pos hn β v).ne') hM
  have hW : Continuous (spinWeight β v) :=
    (spinWeight_continuous β).comp (continuous_const.prodMk continuous_id)
  have hEq : ⟪(v : Amb n), spinMoment β v⟫ =
      ∫ u : Sph n, Real.exp (β * ⟪(u : Amb n), (v : Amb n)⟫) * ⟪(u : Amb n), (v : Amb n)⟫
        ∂sphUnif n := by
    have hi : Integrable (fun u : Sph n => spinWeight β v u • (u : Amb n)) (sphUnif n) :=
      compact_integrable (hW.smul continuous_subtype_val)
    change innerSL ℝ (v : Amb n) (∫ u, spinWeight β v u • (u : Amb n) ∂sphUnif n) = _
    rw [← (innerSL ℝ (v : Amb n)).integral_comp_comm hi]
    apply integral_congr_ae
    refine .of_forall fun u => ?_
    change ⟪(v : Amb n), spinWeight β v u • (u : Amb n)⟫ = _
    rw [real_inner_smul_right, real_inner_comm (u : Amb n) (v : Amb n)]
    rfl
  have hp := (spin_field_integral hn hβ (v : Amb n)).2 hv
  rw [← hEq] at hp
  intro hz
  rw [hz, inner_zero_right] at hp
  exact (lt_irrefl 0) hp

theorem pair_spin_integral {n : ℕ} (hn : 0 < n) (β c : ℝ) (v w : Sph n) :
    (∫ p : Sph n × Sph n, spinWeight β v p.1 * spinWeight β w p.2 *
      (⟪(p.1 : Amb n), (p.2 : Amb n)⟫ - c) ∂(sphUnif n).prod (sphUnif n)) =
      (spinMass β v * spinMass β w) * (⟪tiltedMean β v, tiltedMean β w⟫ - c) := by
  let := isProbabilityMeasure_sphUnif hn
  let V (u : Sph n) : Amb n := spinWeight β v u • (u : Amb n)
  let W (u : Sph n) : Amb n := spinWeight β w u • (u : Amb n)
  have hW (z : Sph n) : Continuous (spinWeight β z) :=
    (spinWeight_continuous β).comp (continuous_const.prodMk continuous_id)
  have hV : Continuous V := (hW v).smul continuous_subtype_val
  have hW' : Continuous W := (hW w).smul continuous_subtype_val
  let P := (sphUnif n).prod (sphUnif n)
  have hinner :
      (∫ p : Sph n × Sph n, ⟪V p.1, W p.2⟫ ∂P) = ⟪spinMoment β v, spinMoment β w⟫ := by
    rw [integral_prod _ (compact_integrable ((hV.comp continuous_fst).inner
      (hW'.comp continuous_snd)))]
    have hsect (u : Sph n) : (∫ z, ⟪V u, W z⟫ ∂sphUnif n) = ⟪V u, spinMoment β w⟫ :=
      (innerSL ℝ (V u)).integral_comp_comm (compact_integrable hW')
    change (∫ u, (∫ z, ⟪V u, W z⟫ ∂sphUnif n) ∂sphUnif n) = _
    calc
      _ = ∫ u, ⟪spinMoment β w, V u⟫ ∂sphUnif n :=
        integral_congr_ae (.of_forall fun u => (hsect u).trans (real_inner_comm _ _))
      _ = ⟪spinMoment β w, spinMoment β v⟫ :=
        (innerSL ℝ (spinMoment β w)).integral_comp_comm (compact_integrable hV)
      _ = _ := real_inner_comm _ _
  have he : (fun p : Sph n × Sph n => spinWeight β v p.1 * spinWeight β w p.2 *
      (⟪(p.1 : Amb n), (p.2 : Amb n)⟫ - c)) =
      fun p => ⟪V p.1, W p.2⟫ - c * (spinWeight β v p.1 * spinWeight β w p.2) := by
    funext p
    simp only [V, W, real_inner_smul_left, real_inner_smul_right]
    ring
  let H (p : Sph n × Sph n) := ⟪V p.1, W p.2⟫
  let K (p : Sph n × Sph n) := c * (spinWeight β v p.1 * spinWeight β w p.2)
  have hHi : Integrable H P :=
    compact_integrable ((hV.comp continuous_fst).inner (hW'.comp continuous_snd))
  have hKi : Integrable K P := compact_integrable
    (continuous_const.mul ((hW v).comp continuous_fst |>.mul ((hW w).comp continuous_snd)))
  rw [he]
  change (∫ p, H p - K p ∂P) = _
  rw [integral_sub hHi hKi]
  change (∫ p : Sph n × Sph n, ⟪V p.1, W p.2⟫ ∂P) -
    (∫ p : Sph n × Sph n, c * (spinWeight β v p.1 * spinWeight β w p.2) ∂P) = _
  rw [hinner, integral_const_mul]
  unfold P
  rw [integral_prod_mul]
  change ⟪spinMoment β v, spinMoment β w⟫ - c * (spinMass β v * spinMass β w) = _
  simp only [tiltedMean, real_inner_smul_left, real_inner_smul_right]
  field_simp [(spinMass_pos hn β v).ne', (spinMass_pos hn β w).ne']

end SigmaModel.ReflectionNeighbour
