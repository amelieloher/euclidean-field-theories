module

public import KPZ.Proofs.Sec11.Kernels.GridFamily
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Spatial interpolation and measurability for the moduli. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

private def spatialDomain (M τ : ℝ) : Set ((Plane × Plane) × (Plane × Plane)) :=
  {z | ‖z.1.1‖ < M ∧ ‖z.1.2‖ < M ∧ ‖z.2.1‖ < M ∧ ‖z.2.2‖ < M ∧
    ‖z.1.1 - z.2.1‖ + ‖z.1.2 - z.2.2‖ ≤ τ}

private theorem modulus_as_subtype (M τ : ℝ) (f g : Plane → Plane → ℝ) :
    kernelModulus M τ f g =
      ⨆ z : spatialDomain M τ, ENNReal.ofReal |f z.1.1.1 z.1.1.2 - g z.1.2.1 z.1.2.2| := by
  refine le_antisymm (iSup_le fun x => iSup_le fun y => iSup_le fun x' => iSup_le fun y' =>
    iSup_le fun h => ?_) (iSup_le fun z => ?_)
  · exact le_iSup_of_le ⟨((x, y), (x', y')), h⟩ le_rfl
  · exact le_iSup_of_le z.1.1.1 (le_iSup_of_le z.1.1.2
      (le_iSup_of_le z.1.2.1 (le_iSup_of_le z.1.2.2 (le_iSup_of_le z.2 le_rfl))))

public theorem measurable_modulus (W : KernelScale Cw) {s t s' t' M τ : ℝ}
    (hM : 0 < M) (hτ : 0 ≤ τ) (ha : W.T * s + 2 ≤ W.T * t) (hb : W.T * s' + 2 ≤ W.T * t') :
    Measurable (fun ω => kernelModulus M τ (fun x y => W.landscape η s t x y ω)
      (fun x y => W.landscape η s' t' x y ω)) := by
  have hn : Nonempty (spatialDomain M τ) := ⟨⟨((0, 0), (0, 0)), by
    simpa [spatialDomain] using And.intro hM hτ⟩⟩
  simp_rw [modulus_as_subtype]
  obtain ⟨hm, hc⟩ := endpoint_regular W η s t ha
  obtain ⟨hm', hc'⟩ := endpoint_regular W η s' t' hb
  refine measurable_iSup_continuous (fun z => ?_) (fun ω => ?_)
  · exact ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hm z.1.1.1 z.1.1.2).sub (hm' z.1.2.1 z.1.2.2)))
  · exact ENNReal.continuous_ofReal.comp
      ((((hc ω).comp (continuous_fst.comp continuous_subtype_val)).sub
        ((hc' ω).comp (continuous_snd.comp continuous_subtype_val))).abs)

public theorem modulus_le {M τ D : ℝ} {f g : Plane → Plane → ℝ}
    (h : ∀ x y x' y' : Plane, ‖x‖ < M → ‖y‖ < M → ‖x'‖ < M → ‖y'‖ < M →
      ‖x - x'‖ + ‖y - y'‖ ≤ τ → |f x y - g x' y'| ≤ D) :
    kernelModulus M τ f g ≤ ENNReal.ofReal D := by
  exact iSup_le fun x => iSup_le fun y => iSup_le fun x' => iSup_le fun y' =>
    iSup_le fun h' => ENNReal.ofReal_le_ofReal (h x y x' y' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2)

private theorem round_endpoints {T M : ℝ} (hT : 1 ≤ T) (hh : 8 * T⁻¹ ≤ 1) {w : Fin 4 → ℝ}
    (hx : ‖(endpointCoordinates w).1‖ < M) (hy : ‖(endpointCoordinates w).2‖ < M)
    {m : Fin 4 → ℤ} (hm : ∀ i, |m i - floorCoords T⁻¹ w i| ≤ 1) :
    OnGrid T (M + 1) (gridEndpoints T m).1 (gridEndpoints T m).2 ∧
      ‖(gridEndpoints T m).1‖ < M + 1 ∧ ‖(gridEndpoints T m).2‖ < M + 1 ∧
      ‖(gridEndpoints T m).1 - (endpointCoordinates w).1‖ +
      ‖(gridEndpoints T m).2 - (endpointCoordinates w).2‖ ≤ 8 * T⁻¹ := by
  have ht := zero_lt_one.trans_le hT
  have hul (i : Fin 4) : |latticeCoords T⁻¹ (floorCoords T⁻¹ w) i - w i| ≤ T⁻¹ := by
    obtain ⟨h₁, h₂⟩ := floorCoords_bounds (inv_pos.2 ht) w i
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hum (i : Fin 4) : |latticeCoords T⁻¹ m i - latticeCoords T⁻¹ (floorCoords T⁻¹ w) i| ≤ T⁻¹ := by
    have hc : |(m i : ℝ) - floorCoords T⁻¹ w i| ≤ 1 := by exact_mod_cast hm i
    rw [latticeCoords, latticeCoords, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ht)]
    exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) hc
  have hu (i : Fin 4) : |latticeCoords T⁻¹ m i - w i| ≤ 2 * T⁻¹ := by
    rw [show latticeCoords T⁻¹ m i - w i =
      (latticeCoords T⁻¹ m i - latticeCoords T⁻¹ (floorCoords T⁻¹ w) i) +
        (latticeCoords T⁻¹ (floorCoords T⁻¹ w) i - w i) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hum i) (hul i)).trans_eq (by ring))
  have hd := endpointCoordinates_dist (by positivity) hu
  change ‖(gridEndpoints T m).1 - (endpointCoordinates w).1‖ +
    ‖(gridEndpoints T m).2 - (endpointCoordinates w).2‖ ≤ 4 * (2 * T⁻¹) at hd
  refine ⟨⟨m, grid_contains_neighbors hT (hx.trans (lt_add_one _)) (hy.trans (lt_add_one _)) m hm,
    rfl⟩, ?_, ?_, by linarith⟩
  · have hnx := norm_le_norm_sub_add (gridEndpoints T m).1 (endpointCoordinates w).1
    linarith only [hnx, hd, hx, hh, norm_nonneg ((gridEndpoints T m).2 - (endpointCoordinates w).2)]
  · have hny := norm_le_norm_sub_add (gridEndpoints T m).2 (endpointCoordinates w).2
    linarith only [hny, hd, hy, hh, norm_nonneg ((gridEndpoints T m).1 - (endpointCoordinates w).1)]

public theorem round_base {T M : ℝ} (hT : 1 ≤ T) (hh : 8 * T⁻¹ ≤ 1) {w : Fin 4 → ℝ}
    (hx : ‖(endpointCoordinates w).1‖ < M) (hy : ‖(endpointCoordinates w).2‖ < M) :
    let xy := gridEndpoints T (floorCoords T⁻¹ w)
    OnGrid T (M + 1) xy.1 xy.2 ∧ ‖xy.1‖ < M + 1 ∧ ‖xy.2‖ < M + 1 ∧
      ‖xy.1 - (endpointCoordinates w).1‖ + ‖xy.2 - (endpointCoordinates w).2‖ ≤ 8 * T⁻¹ :=
  round_endpoints hT hh hx hy (fun i => by simp)

public theorem grid_interpolation {T M d B : ℝ} (hT : 1 ≤ T) (hh : 8 * T⁻¹ ≤ 1)
    (hd : 16 * T⁻¹ ≤ d) {f g : Plane × Plane → ℝ}
    (hf : ConvexOn ℝ univ fun w => f (endpointCoordinates w) + T * ∑ i, (w i)^2)
    (hg : ConvexOn ℝ univ fun w => g (endpointCoordinates w) + T * ∑ i, (w i)^2)
    (hff : ∀ x y x' y' : Plane, ‖x‖ < M + 1 → ‖y‖ < M + 1 → ‖x'‖ < M + 1 → ‖y'‖ < M + 1 →
      OnGrid T (M + 1) x y → OnGrid T (M + 1) x' y' →
      ‖x - x'‖ + ‖y - y'‖ ≤ d → |f (x, y) - f (x', y')| ≤ B)
    (hgg : ∀ x y x' y' : Plane, ‖x‖ < M + 1 → ‖y‖ < M + 1 → ‖x'‖ < M + 1 → ‖y'‖ < M + 1 →
      OnGrid T (M + 1) x y → OnGrid T (M + 1) x' y' →
      ‖x - x'‖ + ‖y - y'‖ ≤ d → |g (x, y) - g (x', y')| ≤ B)
    (hfg : ∀ x y x' y' : Plane, ‖x‖ < M + 1 → ‖y‖ < M + 1 → ‖x'‖ < M + 1 → ‖y'‖ < M + 1 →
      OnGrid T (M + 1) x y → OnGrid T (M + 1) x' y' →
      ‖x - x'‖ + ‖y - y'‖ + 16 * T⁻¹ ≤ d + 16 * T⁻¹ →
        |f (x, y) - g (x', y')| ≤ B)
    {x y x' y' : Plane} (hx : ‖x‖ < M) (hy : ‖y‖ < M) (hx' : ‖x'‖ < M) (hy' : ‖y'‖ < M)
    (hd' : ‖x - x'‖ + ‖y - y'‖ + 16 * T⁻¹ ≤ d) :
    |f (x, y) - g (x', y')| ≤ 3 * B + 18 * T⁻¹ := by
  obtain ⟨w, hw⟩ := endpointCoordinates_surjective (x, y)
  obtain ⟨v, hv⟩ := endpointCoordinates_surjective (x', y')
  let u := gridEndpoints T (floorCoords T⁻¹ w)
  let u' := gridEndpoints T (floorCoords T⁻¹ v)
  have ht := zero_lt_one.trans_le hT
  have hb (w : Fin 4 → ℝ) (hx : ‖(endpointCoordinates w).1‖ < M)
      (hy : ‖(endpointCoordinates w).2‖ < M)
      (F : Plane × Plane → ℝ)
      (hF : ConvexOn ℝ univ fun w => F (endpointCoordinates w) + T * ∑ i, (w i)^2)
      (hFF : ∀ x y x' y' : Plane, ‖x‖ < M + 1 → ‖y‖ < M + 1 → ‖x'‖ < M + 1 → ‖y'‖ < M + 1 →
        OnGrid T (M + 1) x y → OnGrid T (M + 1) x' y' →
        ‖x - x'‖ + ‖y - y'‖ ≤ d → |F (x, y) - F (x', y')| ≤ B) :
      |F (endpointCoordinates w) - F (gridEndpoints T (floorCoords T⁻¹ w))| ≤ B + 9 * T⁻¹ := by
    obtain ⟨hg₀, hx₀, hy₀, _⟩ := round_base hT hh hx hy
    have h := interpolate_neighbors ht (inv_pos.2 ht) hF w B (fun m hm => by
      obtain ⟨hgm, hxm, hym, _⟩ := round_endpoints hT hh hx hy hm
      have hsum : ‖(gridEndpoints T m).1 - (gridEndpoints T (floorCoords T⁻¹ w)).1‖ +
          ‖(gridEndpoints T m).2 - (gridEndpoints T (floorCoords T⁻¹ w)).2‖ ≤ d := by
        refine (endpointCoordinates_dist (inv_nonneg.2 ht.le) (fun i => ?_)).trans (by
          linarith [inv_nonneg.2 ht.le])
        have hc : |(m i : ℝ) - floorCoords T⁻¹ w i| ≤ 1 := by exact_mod_cast hm i
        rw [latticeCoords, latticeCoords, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ht)]
        exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) hc
      exact hFF _ _ _ _ hxm hym hx₀ hy₀ hgm hg₀ hsum)
    change |F (endpointCoordinates w) - F (gridEndpoints T (floorCoords T⁻¹ w))| ≤ _ at h
    convert h using 1
    field_simp [ht.ne']
  have hxw : ‖(endpointCoordinates w).1‖ < M := by rw [hw]; exact hx
  have hyw : ‖(endpointCoordinates w).2‖ < M := by rw [hw]; exact hy
  have hxv : ‖(endpointCoordinates v).1‖ < M := by rw [hv]; exact hx'
  have hyv : ‖(endpointCoordinates v).2‖ < M := by rw [hv]; exact hy'
  have ha := hb w hxw hyw f hf hff
  have hc := hb v hxv hyv g hg hgg
  rw [hw] at ha
  rw [hv] at hc
  obtain ⟨hu, hux, huy, hdu⟩ := round_base hT hh hxw hyw
  obtain ⟨hu', hux', huy', hdu'⟩ := round_base hT hh hxv hyv
  change ‖u.1 - (endpointCoordinates w).1‖ + ‖u.2 - (endpointCoordinates w).2‖ ≤ _ at hdu
  change ‖u'.1 - (endpointCoordinates v).1‖ + ‖u'.2 - (endpointCoordinates v).2‖ ≤ _ at hdu'
  rw [hw] at hdu
  rw [hv] at hdu'
  have hhx : ‖u.1 - u'.1‖ ≤ ‖u.1 - x‖ + ‖x - x'‖ + ‖u'.1 - x'‖ := by
    have H := dist_triangle u.1 x u'.1
    have H' := dist_triangle x x' u'.1
    simp only [dist_eq_norm] at H H'
    rw [norm_sub_rev x' u'.1] at H'
    linarith
  have hhy : ‖u.2 - u'.2‖ ≤ ‖u.2 - y‖ + ‖y - y'‖ + ‖u'.2 - y'‖ := by
    have H := dist_triangle u.2 y u'.2
    have H' := dist_triangle y y' u'.2
    simp only [dist_eq_norm] at H H'
    rw [norm_sub_rev y' u'.2] at H'
    linarith
  have hab := hfg u.1 u.2 u'.1 u'.2 hux huy hux' huy' hu hu' (by linarith only [hhx, hhy, hdu, hdu', hd'])
  have ht₁ := abs_sub_le (f (x, y)) (f u) (g (x', y'))
  have ht₂ := abs_sub_le (f u) (g u') (g (x', y'))
  rw [abs_sub_comm (g u') (g (x', y'))] at ht₂
  change |f (x, y) - f u| ≤ _ at ha
  change |g (x', y') - g u'| ≤ _ at hc
  linarith only [ht₁, ht₂, hab, ha, hc]

end KPZ.KernelEstimates
