module

public import SigmaModel.Proofs.Ends.SquareReplacement.Rule
public import SigmaModel.Proofs.Ends.SquareReplacement.Pullback
import SigmaModel.Proofs.Hist.Data.Basic

/-! Uniform map and weight derivatives for `CompactSquareReplacement` (P2:L1722, L1760). -/

public section

open SigmaModel.Compact SigmaModel.MovesMixture Set Filter

namespace SigmaModel.CompactSquareReplacement
noncomputable section

private def identityFamily : SiteFamily ℝ 3 where
  g _ := Equiv.refl _
  G p := hat p.2
  V := {p | p.2 ≠ 0}
  K := {0}
  isOpen_V := isOpen_ne.preimage continuous_snd
  smooth := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    have hn : p.2 ≠ 0 := hp
    have hn' : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    exact (((contDiffAt_norm ℝ hn).comp p contDiffAt_snd).inv hn').smul contDiffAt_snd
  compact := isCompact_singleton
  spec _ _ _ hu := ⟨hu, rfl⟩
  inverse p hp := ⟨p, hp, rfl⟩

private theorem identity_bounds (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : Type) [Fintype Z],
      smoothBound (fun q : Config Z 3 => fun z => (q z : Amb 3)) k C := by
  obtain ⟨C, hC, h⟩ := identityFamily.exists_smoothBound k
  exact ⟨C, hC, fun Z _ => h Z id (fun _ => 0) (fun _ => rfl) (fun _ _ => rfl)⟩

private theorem areaJac_site_rot {Z : Type} [Fintype Z]
    (a : Z → Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    (ha : ∀ z, LinearMap.det (a z).toLinearEquiv.toLinearMap = 1)
    (q : Config Z 3) : areaJac (fun s z => rotSpin (a z) (s z)) q = 1 := by
  let L : (Z → Amb 3) →L[ℝ] (Z → Amb 3) := ContinuousLinearMap.pi fun z =>
    (a z).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj z)
  let F : Config Z 3 → Config Z 3 := fun s z => rotSpin (a z) (s z)
  have hrad : EqOn (radialMap F) L (ambientChart univ) := by
    intro v hv
    funext z
    rw [radialMap, normalizedExtension, dite_eq_left hv.1]
    change ‖v z‖ • a z (‖v z‖⁻¹ • v z) = a z (v z)
    rw [map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv.1 z)), one_smul]
  have he : radialMap F =ᶠ[nhds (fun z => (q z : Amb 3))] L := Filter.eventually_of_mem
    (isOpen_ambientChart_univ'.mem_nhds (coe_mem_ambientChart q)) hrad
  change areaJac F q = 1
  rw [areaJac, he.fderiv_eq, L.fderiv]
  have hdet : LinearMap.det L.toLinearMap = ∏ z, LinearMap.det (a z).toLinearEquiv.toLinearMap := by
    exact LinearMap.det_pi fun z => (a z).toLinearEquiv.toLinearMap
  rw [hdet]
  simp [ha]

variable {R : ℕ} [NeZero R]

private def stateIsos (y : Site R R) (r : ℕ) (O : ball y r → G) :
    (Site R R ⊕ Empty) → Amb 3 ≃ₗᵢ[ℝ] Amb 3 :=
  Sum.elim (isos y r O) Empty.elim

omit [NeZero R] in
private theorem stateMap_eq (y : Site R R) (r D : ℕ)
    (w : Config (Site R R ⊕ Site R R) 3 → ℝ) (O : ball y r → G) :
    stateMap ((rule y r D w).map O) = fun q x => rotSpin (stateIsos y r O x) (q x) := by
  funext q x
  rcases x with x | x
  · exact isos_apply y r O (q ∘ Sum.inl) x
  · exact x.elim

omit [NeZero R] in
private theorem stateMap_symm_eq (y : Site R R) (r D : ℕ)
    (w : Config (Site R R ⊕ Site R R) 3 → ℝ) (O : ball y r → G) :
    stateMap ((rule y r D w).map O).symm =
      stateMap ((rule y r D w).map (fun x => (O x)⁻¹)) := by
  funext q x
  rcases x with x | x
  · change (turn y r O).symm (q ∘ Sum.inl) x = turn y r (fun z => (O z)⁻¹) (q ∘ Sum.inl) x
    rw [turn_symm]
  · exact x.elim

theorem exists_rule_smooth :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℕ) [NeZero R] (y : Site R R) (r D : ℕ)
      (w : Config (Site R R ⊕ Site R R) 3 → ℝ), (rule y r D w).SmoothMaps C := by
  choose C hC h using identity_bounds
  refine ⟨max 1 (C 10), le_max_left _ _, fun R _ y r D w => ?_⟩
  have hj (k : ℕ) (O : ball y r → G) :
      smoothBound (fun q x => (stateMap ((rule y r D w).map O) q x : Amb 3)) k (C k) := by
    rw [stateMap_eq]
    exact smoothBound_coordinatePullback (h k (Site R R ⊕ Empty)) id (stateIsos y r O)
  have ha (O : ball y r → G) (q : Config (Site R R ⊕ Empty) 3) :
      areaJac (stateMap ((rule y r D w).map O)) q = 1 := by
    rw [stateMap_eq]
    refine areaJac_site_rot _ (fun x => ?_) q
    rcases x with x | x
    · exact isos_det y r O x
    · exact x.elim
  refine ⟨fun (O : ball y r → G) => ?_, fun k => ⟨C k, fun (O : ball y r → G) => ?_⟩⟩
  · dsimp only
    rw [stateMap_symm_eq]
    have hlo : (max 1 (C 10))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    have hhi : 1 ≤ max 1 (C 10) := le_max_left _ _
    exact ⟨Hist.smoothBound_mono (hj 10 O) (le_max_right _ _),
      Hist.smoothBound_mono (hj 10 _) (le_max_right _ _),
      fun q => by simp only [ha, hlo, hhi, and_self]⟩
  · rw [stateMap_symm_eq]
    exact ⟨hj k O, hj k _⟩

theorem rule_weights {y : Site R R} {r D : ℕ} {w : Config (Site R R ⊕ Site R R) 3 → ℝ}
    {Bw : ℕ → ℝ} (hw : SquareWeight w y r D Bw) {B : ℝ} (hB : 1 ≤ B) (h9 : Bw 9 ≤ B) :
    (rule y r D w).WeightBounds 1 B := by
  have hj (k : ℕ) (O : ball y r → G) :
      smoothBound (fun q => (rule y r D w).fail (splitState q, O)) k (Bw k) := by
    let p : Site R R ⊕ Site R R → Site R R ⊕ Empty := Sum.elim Sum.inl Sum.inl
    let a : Site R R ⊕ Site R R → Amb 3 ≃ₗᵢ[ℝ] Amb 3 :=
      Sum.elim (fun _ => LinearIsometryEquiv.refl ℝ _) (isos y r O)
    have he (q : Config (Site R R ⊕ Empty) 3) :
        (rule y r D w).fail (splitState q, O) = w (fun x => rotSpin (a x) (q (p x))) := by
      apply congrArg w
      funext x
      rcases x with x | x
      · exact Subtype.ext rfl
      · exact isos_apply y r O (q ∘ Sum.inl) x
    simp only [he]
    exact smoothBound_coordinatePullback (hw.2.2.2 k) p a
  rw [MoveRule.WeightBounds, Real.one_rpow, mul_one]
  exact ⟨smoothBound_const 1 _ 9 (by simpa using hB),
    fun s O => (hw.1 _).2.trans hB, fun O => Hist.smoothBound_mono (hj 9 O) h9,
    fun k => ⟨Bw k, hj k⟩⟩

end
end SigmaModel.CompactSquareReplacement
