module

public import SigmaModel.Proofs.Moves.Bridge

/-!
# Patch locality for `HistoryRuleAreas` (P2:L1724, L1839–1845)

Patch-preserving equivalences have patch-preserving inverses. Their radial
derivatives at configurations that agree on the patch have equal determinants.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.HistoryRuleAreas

/-- An equivalence that fixes the complement and acts locally on a set of coordinates
has an inverse with the same properties. -/
theorem symm_preserves_patch {I S : Type*} (A : Set I) (F : (I → S) ≃ (I → S))
    (hfix : ∀ q i, i ∉ A → F q i = q i)
    (hlocal : ∀ q r, (∀ i ∈ A, q i = r i) → ∀ i ∈ A, F q i = F r i) :
    (∀ q i, i ∉ A → F.symm q i = q i) ∧
      (∀ q r, (∀ i ∈ A, q i = r i) → ∀ i ∈ A, F.symm q i = F.symm r i) := by
  classical
  have hfix' q i hi := hfix (F.symm q) i hi
  simp only [Equiv.apply_symm_apply] at hfix'
  refine ⟨fun q i hi => (hfix' q i hi).symm, ?_⟩
  intro q r hagree i hi
  let w j := if j ∈ A then F.symm r j else F.symm q j
  have hw : F w = q := by
    funext j
    by_cases hj : j ∈ A
    · rw [hlocal w (F.symm r) (fun k hk => ite_eq_left hk) j hj, F.apply_symm_apply]
      exact (hagree j hj).symm
    · rw [hfix w j hj]
      simpa only [w, ite_eq_right hj] using (hfix' q j hj).symm
  have hw' : w = F.symm q := F.injective (hw.trans (F.apply_symm_apply q).symm)
  exact (congrFun hw' i).symm.trans (ite_eq_left hi)

private theorem radialMap_sub_eq {I : Type*} {n : ℕ} (A : Set I)
    (F : Config I n → Config I n) (hfix : ∀ q i, i ∉ A → F q i = q i)
    (hlocal : ∀ q r, (∀ i ∈ A, q i = r i) → ∀ i ∈ A, F q i = F r i)
    {v w : I → Amb n} (hv : v ∈ ambientChart (Set.univ : Set (Config I n)))
    (hw : w ∈ ambientChart (Set.univ : Set (Config I n))) (h : ∀ i ∈ A, v i = w i) :
    radialMap F v - v = radialMap F w - w := by
  have vne := hv.1
  have wne := hw.1
  have hspin : ∀ i ∈ A, unitSpin (v i) (vne i) = unitSpin (w i) (wne i) := by
    intro i hi
    apply Subtype.ext
    change ‖v i‖⁻¹ • v i = ‖w i‖⁻¹ • w i
    rw [h i hi]
  funext i
  simp only [Pi.sub_apply, radialMap, normalizedExtension, dite_eq_left vne, dite_eq_left wne]
  by_cases hi : i ∈ A
  · rw [hlocal _ _ hspin i hi, h i hi]
  · rw [hfix _ i hi, hfix _ i hi]
    change ‖v i‖ • (‖v i‖⁻¹ • v i) - v i = ‖w i‖ • (‖w i‖⁻¹ • w i) - w i
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (vne i)),
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (wne i)), one_smul, one_smul, sub_self, sub_self]

/-- The area Jacobian only reads the coordinates of the patch on which the map acts. -/
theorem areaJac_eq_of_agree {I : Type*} [Fintype I] {n : ℕ} (A : Set I)
    (F : Config I n → Config I n) (hfix : ∀ q i, i ∉ A → F q i = q i)
    (hlocal : ∀ q r, (∀ i ∈ A, q i = r i) → ∀ i ∈ A, F q i = F r i)
    {q r : Config I n}
    (hq : DifferentiableAt ℝ (radialMap F) (Bg.ambientConfig q))
    (hr : DifferentiableAt ℝ (radialMap F) (Bg.ambientConfig r))
    (hagree : ∀ i ∈ A, q i = r i) : areaJac F q = areaJac F r := by
  let E := I → Amb n
  let displacement (a v : E) := radialMap F (a + v) - (a + v)
  have hchart (s : Config I n) :
      ∀ᶠ v : E in nhds 0, Bg.ambientConfig s + v ∈
        ambientChart (Set.univ : Set (Config I n)) := by
    have hc : Continuous (fun v : E => Bg.ambientConfig s + v) :=
      continuous_const.add continuous_id
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [add_zero] using isOpen_chart.mem_nhds (ambient_mem_chart s)
  have he : displacement (Bg.ambientConfig q) =ᶠ[nhds 0]
      displacement (Bg.ambientConfig r) := by
    filter_upwards [hchart q, hchart r] with v hv hw
    apply radialMap_sub_eq A F hfix hlocal hv hw
    intro i hi
    exact congrArg (fun s : Sph n => (s : Amb n) + v i) (hagree i hi)
  have hd (a : E) (ha : DifferentiableAt ℝ (radialMap F) a) :
      fderiv ℝ (displacement a) 0 =
        fderiv ℝ (radialMap F) a - ContinuousLinearMap.id ℝ E := by
    have hd₀ : HasFDerivAt (fun v : E => radialMap F v - v)
        (fderiv ℝ (radialMap F) (a + 0) - ContinuousLinearMap.id ℝ E) (a + 0) := by
      rw [add_zero]
      exact ha.hasFDerivAt.sub (hasFDerivAt_id a)
    have hd₁ := hd₀.comp (0 : E) ((hasFDerivAt_id (0 : E)).const_add a)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, add_zero, displacement]
      using hd₁.fderiv
  have hder := he.fderiv_eq (𝕜 := ℝ)
  rw [hd _ hq, hd _ hr] at hder
  have hder' : fderiv ℝ (radialMap F) (Bg.ambientConfig q) =
      fderiv ℝ (radialMap F) (Bg.ambientConfig r) := sub_left_inj.mp hder
  exact congrArg (fun D : E →L[ℝ] E => |LinearMap.det D.toLinearMap|) hder'

end SigmaModel.HistoryRuleAreas
