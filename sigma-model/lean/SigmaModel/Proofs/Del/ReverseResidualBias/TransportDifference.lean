module

public import SigmaModel.Proofs.Del.ReverseResidualBias.TransportSmooth
public import SigmaModel.Proofs.Del.ReverseResidualBias.LocalDerivative
public import SigmaModel.Proofs.Grad.ProjectionVariance.Restrict
public import SigmaModel.Proofs.Compact.PassExtension.Ambient

/-!
# Jets of differences taken across the restricted transport

P2:L3829–3835. On the change set use the two chart bounds. Outside the
change set the transport preserves the selected velocity and the two
inputs agree on a ball about its site.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

/-- A fine derivative of a transported difference has decay about the centre of the
change. The two first jets must agree exponentially on matching balls. -/
theorem transported_difference_jet {g : Grid}
    (G : State g.X g.Y 3 → ℝ) {S : Set (State g.X g.Y 3)} (hs : IsOpen S)
    (hG : SmoothOn G S) (T : Config g.X 3 → Config g.X 3)
    (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3) (hT : ∀ q x, T q x = rotSpin (O x) (q x))
    (o : g.Y) (radius : ℕ)
    (hId : ∀ x, radius < siteDist o (g.index x) → O x = LinearIsometryEquiv.refl ℝ _)
    (q : Config g.X 3) (V V' : Config g.Y 3)
    (hsrc : (T q,V) ∈ S) (htrg : (q,V') ∈ S)
    (hag : ∀ z, radius < siteDist o (blockLabel g z) →
      joinState (q,V') z = joinState (T q,V) z)
    {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hval : ∀ r ∈ S, ∀ (x : g.X) (v : Amb 3), ‖v‖ ≤ 1 → |jointJet G r ![.inl x] ![v]| ≤ B)
    (hloc : ∀ (x : g.X) (v : Amb 3), ‖v‖ ≤ 1 →
      ∀ l : ℕ, (∀ z, siteDist (blockLabel g z) (g.index x) ≤ l →
        joinState (q,V') z = joinState (T q,V) z) →
      |jointJet G (q,V') ![.inl x] ![v] - jointJet G (T q,V) ![.inl x] ![v]| ≤
        B * Real.exp (-ρ * l))
    (x : g.X) (v : Amb 3) (hv : ‖v‖ ≤ 1) :
    DifferentiableAt ℝ (normalizedExtension (fun q' => G (q',V') - G (T q',V)))
      (Bg.ambientConfig q) ∧
    |jet (fun q' => G (q',V') - G (T q',V)) q ![x] ![v]| ≤
      3 * B * Real.exp (ρ * (radius + 1)) * Real.exp (-ρ * siteDist o (g.index x)) := by
  have hj (r : State g.X g.Y 3) (hr : r ∈ S) :
      DifferentiableAt ℝ (normalizedExtension (G ∘ splitState)) (Bg.ambientConfig (joinState r)) :=
    by
      have hh := hG.contDiffAt ((HistoryPartitionSmooth.isOpen_chartSet hs).mem_nhds
        (CompactLocalCentres.ambientChart_coe _ _ (show splitState (joinState r) ∈ S from hr)))
      exact hh.differentiableAt (by simp)
  have hd {s : Config g.X 3} {Y : Config g.Y 3} (hr : (s,Y) ∈ S) :
      DifferentiableAt ℝ (normalizedExtension (fun q' => G (q',Y))) (Bg.ambientConfig s) := by
    have hopen : IsOpen ((fun q' : Config g.X 3 => (q',Y)) ⁻¹' S) :=
      hs.preimage (continuous_id.prodMk continuous_const)
    have hf := GradProjectionVariance.contDiffOn_restrict
      (H := G ∘ splitState) Y hG
      (D' := (fun q' : Config g.X 3 => (q',Y)) ⁻¹' S) (fun q' hq' => hq')
    exact (hf.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ hopen).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ _ hr))).differentiableAt (by simp)
  let f (q' : Config g.X 3) := G (q',V')
  let h (q' : Config g.X 3) := G (q',V)
  obtain ⟨L, hnormL, hread, -, hnorm⟩ := sitewise_linear_lift T O hT
  have hExt : normalizedExtension (h ∘ T) =ᶠ[𝓝 (Bg.ambientConfig q)]
      normalizedExtension h ∘ L := by
    filter_upwards [CompactPass.nonzero_nhds (w := Bg.ambientConfig q)
      (fun x => CompactLocalCentres.spin_ne_zero (q x))] with w hw
    have hn : ∀ z, L w z ≠ 0 := by
      intro z
      rw [← norm_ne_zero_iff, hnormL]
      exact norm_ne_zero_iff.mpr (hw z)
    simp only [normalizedExtension, Function.comp_apply, dite_eq_left hw, dite_eq_left hn]
    rw [hnorm w hw hn]
  have hsmooth : DifferentiableAt ℝ (normalizedExtension (h ∘ T)) (Bg.ambientConfig q) := by
    have hd' := (hread q).symm ▸ hd hsrc
    exact (hd'.comp _ L.differentiableAt).congr_of_eventuallyEq hExt
  have hext : normalizedExtension (fun q' => G (q',V') - G (T q',V)) =
      normalizedExtension f - normalizedExtension (h ∘ T) := by
    funext w
    simp only [Pi.sub_apply, normalizedExtension]
    by_cases hn : ∀ x, w x ≠ 0
    · simp only [dite_eq_left hn, f, h, Function.comp_apply]
    · simp only [dite_eq_right hn, sub_zero]
  have hsplit : jet (fun q' => G (q',V') - G (T q',V)) q ![x] ![v] =
      jet f q ![x] ![v] - jet (h ∘ T) q ![x] ![v] := by
    unfold jet
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
    have hdf : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig q) := hd htrg
    change fderiv ℝ _ (Bg.ambientConfig q) _ = _
    rw [hext, fderiv_sub hdf hsmooth, sub_apply]
    rfl
  have hdf : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig q) := hd htrg
  refine ⟨hext.symm ▸ hdf.sub hsmooth, ?_⟩
  rw [hsplit, sitewise_first_jet T O hT q (hd hsrc), fine_jet_eq_joint G q V' (hj _ htrg),
    fine_jet_eq_joint G (T q) V (hj _ hsrc)]
  change |jointJet G (q,V') ![.inl x] ![v] - jointJet G (T q,V) ![.inl x] ![O x v]| ≤ _
  have nh : ‖O x v‖ ≤ 1 := by simpa using hv
  by_cases hh : radius < siteDist o (g.index x)
  · rw [hId x hh]
    change |jointJet G (q,V') ![.inl x] ![v] - jointJet G (T q,V) ![.inl x] ![v]| ≤ _
    have hb := (abs_sub _ _).trans (add_le_add (hval _ htrg x v hv) (hval _ hsrc x v hv))
    have he := comparison_decay (blockLabel g) o (g.index x) radius hρ
      (add_nonneg hB hB) hB hb _ _ hag (hloc x v hv)
    exact he.trans_eq (by ring)
  · have hh' : (siteDist o (g.index x) : ℝ) ≤ radius := by exact_mod_cast le_of_not_gt hh
    have h1 : 1 ≤ Real.exp (ρ * (radius+1)) * Real.exp (-ρ * siteDist o (g.index x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hh' hρ])
    have hh := (abs_sub _ _).trans (add_le_add (hval _ htrg x v hv) (hval _ hsrc x _ nh))
    rw [mul_assoc]
    exact hh.trans ((by linarith : B+B ≤ 3*B).trans (le_mul_of_one_le_right (by positivity) h1))

end SigmaModel.DelReverseResidualBias
