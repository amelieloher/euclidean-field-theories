module

public import SigmaModel.Proofs.Geom.Energy.Anisotropic
public import SigmaModel.Proofs.Geom.Energy.CutoffBasics
public import SigmaModel.Proofs.Geom.Profile.Tail

/-! InsertionCutoffEnergy, P2:L3982, L4141–4152, L4508–4510. -/

public section

open MeasureTheory Filter Set

namespace SigmaModel

noncomputable section

namespace InsertionEnergyAux

private theorem density_nonneg (q : E2 → Amb 3) (x : E2) :
    0 ≤ insertionEnergyDensity q x := by
  unfold insertionEnergyDensity
  positivity

private theorem density_le (q : E2 → Amb 3) (x : E2) {M : ℝ}
    (hM : 0 ≤ M) (h : ‖fderiv ℝ q x‖ ≤ M) :
    insertionEnergyDensity q x ≤ M ^ 2 := by
  unfold insertionEnergyDensity
  have he (i : Fin 2) : ‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ≤ M := by
    calc
      _ ≤ ‖fderiv ℝ q x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ q x‖ := by simp
      _ ≤ M := h
  rw [Fin.sum_univ_two]
  nlinarith [sq_le_sq₀ (norm_nonneg _) hM |>.mpr (he 0),
    sq_le_sq₀ (norm_nonneg _) hM |>.mpr (he 1)]

private theorem uncut_tail_density (A : E2 ≃L[ℝ] E2) {K t : ℝ}
    (hK : 1 ≤ K) (hA : ‖A.toContinuousLinearMap‖ ≤ K)
    (hA' : ‖A.symm.toContinuousLinearMap‖ ≤ K) (ht : 0 < t)
    (x : E2) (hx : 0 < ‖x‖) :
    insertionEnergyDensity (insertionProfile (fun _ => 1) 1 t A) x ≤
      4 * K ^ 6 * t ^ 2 / ‖x‖ ^ 4 := by
  have hbound (i : Fin 2) : ‖A (EuclideanSpace.single i 1)‖ ≤ K := by
    simpa using (A.toContinuousLinearMap.le_opNorm (EuclideanSpace.single i 1)).trans
      (by simpa using hA)
  have hsum : ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2 ≤ 2 * K ^ 2 := by
    rw [Fin.sum_univ_two]
    nlinarith [(sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ K)).mpr (hbound 0),
      (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ K)).mpr (hbound 1)]
  have hlow : ‖x‖ ≤ K * ‖A x‖ := calc
    ‖x‖ = ‖A.symm (A x)‖ := by rw [A.symm_apply_apply]
    _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A x‖ :=
      A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right hA' (norm_nonneg _)
  have hden : ‖x‖ ^ 4 ≤ K ^ 4 * (‖A x‖ ^ 2 + t ^ 2) ^ 2 := by
    calc
      ‖x‖ ^ 4 ≤ (K * ‖A x‖) ^ 4 := pow_le_pow_left₀ hx.le hlow _
      _ = K ^ 4 * (‖A x‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith [sq_nonneg t]
  rw [uncut_density A t ht]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    (2 * t ^ 2 * ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2) * ‖x‖ ^ 4
        ≤ (2 * t ^ 2 * (2 * K ^ 2)) * ‖x‖ ^ 4 := by gcongr
    _ ≤ (2 * t ^ 2 * (2 * K ^ 2)) * (K ^ 4 * (‖A x‖ ^ 2 + t ^ 2) ^ 2) := by
      gcongr
    _ = _ := by ring

private theorem inner_density_eq {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (A : E2 ≃L[ℝ] E2) {x : E2} (hx : ‖x‖ < R) :
    insertionEnergyDensity (insertionProfile ψ R t A) x =
      insertionEnergyDensity (insertionProfile (fun _ => 1) 1 t A) x := by
  have he : insertionProfile ψ R t A =ᶠ[nhds x] insertionProfile (fun _ => 1) 1 t A := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
    have hy' : ψ (‖y‖ / R) = 1 := hψ.2.2.1 _ ((div_le_iff₀ hR).2 (by linarith))
    simp [insertionProfile, hy']
  unfold insertionEnergyDensity
  rw [he.fderiv_eq]

end InsertionEnergyAux

open InsertionEnergyAux

theorem InsertionCutoffEnergy.proof : InsertionCutoffEnergy.Stmt := by
  intro ψ hψ K hK
  obtain ⟨M, hM, htail⟩ := InsertionProfileTail.proof ψ hψ K hK
  let B := M ^ 2 + 4 * K ^ 6
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨4 * B * Real.pi, by positivity, ?_⟩
  intro A hA hA' D t hD ht
  let R := D * t
  have hR : 0 < R := by dsimp [R]; positivity
  have htR : t ≤ R := by dsimp [R]; nlinarith
  let q := insertionProfile ψ R t A
  let u := insertionProfile (fun _ => 1) 1 t A
  have hq := cutoff_integrable hψ hR ht A
  obtain ⟨_, hu, _⟩ := InsertionAnisotropicEnergy.proof A t ht
  refine ⟨hq, hu, ?_⟩
  let g := fun x : E2 => 4 * B * t ^ 2 / (‖x‖ ^ 2 + R ^ 2) ^ 2
  have hpoint (x : E2) : |insertionEnergyDensity q x - insertionEnergyDensity u x| ≤ g x := by
    by_cases hx : ‖x‖ < R
    · rw [show insertionEnergyDensity q x = insertionEnergyDensity u x from
        inner_density_eq hψ hR t A hx, sub_self, abs_zero]
      dsimp [g]
      positivity
    · have hr : R ≤ ‖x‖ := le_of_not_gt hx
      have hx0 : 0 < ‖x‖ := hR.trans_le hr
      have hq' := (htail A hA hA' R t htR ht x (htR.trans hr)).2
      have hqbd := density_le q x (by positivity) hq'
      have hubd := uncut_tail_density A hK hA hA' ht x hx0
      have hsum : |insertionEnergyDensity q x - insertionEnergyDensity u x| ≤
          B * t ^ 2 / ‖x‖ ^ 4 := by
        have hqbd' : insertionEnergyDensity q x ≤ M ^ 2 * t ^ 2 / ‖x‖ ^ 4 := by
          convert hqbd using 1
          ring
        calc
          _ ≤ insertionEnergyDensity q x + insertionEnergyDensity u x :=
            abs_sub_le_iff.mpr ⟨by linarith [density_nonneg u x],
              by linarith [density_nonneg q x]⟩
          _ ≤ M ^ 2 * t ^ 2 / ‖x‖ ^ 4 + 4 * K ^ 6 * t ^ 2 / ‖x‖ ^ 4 :=
            add_le_add hqbd' hubd
          _ = _ := by dsimp [B]; ring
      refine hsum.trans ?_
      dsimp [g]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hs : ‖x‖ ^ 2 + R ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ‖x‖ ^ 2 + R ^ 2) hs 2
      nlinarith [mul_le_mul_of_nonneg_left hh
        (show 0 ≤ B * t ^ 2 by positivity)]
  have heq : g = fun x => (4 * B * t ^ 2 / R ^ 2) *
      (R ^ 2 / (‖x‖ ^ 2 + R ^ 2) ^ 2) := by
    funext x
    dsimp [g]
    field_simp
  obtain ⟨hi, he⟩ := uncut_radial R hR
  have hg : Integrable g := by rw [heq]; exact hi.const_mul _
  have hgi : (∫ x, g x) = 4 * B * Real.pi / D ^ 2 := by
    rw [heq, integral_const_mul, he]
    dsimp [R]
    field_simp
  change |insertionEnergy q - insertionEnergy u| ≤ _
  rw [insertionEnergy, insertionEnergy, ← integral_sub hq hu]
  calc
    _ ≤ ∫ x, |insertionEnergyDensity q x - insertionEnergyDensity u x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => insertionEnergyDensity q x - insertionEnergyDensity u x)
    _ ≤ ∫ x, g x := integral_mono (hq.sub hu).abs hg hpoint
    _ = _ := hgi

end
end SigmaModel
