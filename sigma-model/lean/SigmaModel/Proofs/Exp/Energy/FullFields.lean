module

public import SigmaModel.Proofs.Exp.Energy.Regional
public import SigmaModel.Proofs.Exp.Energy.ResidualAlgebra
public import SigmaModel.Proofs.Obs.TorusStep.TorusStep

/-! Global fields used to apply the exact identities in EnergyLowerAt (L1262–L1266). -/

public section

namespace SigmaModel.EnergyLowerAt

open ObsFold

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (T : Periods G) (T' : Periods G')

/-- A row of the energy applied to a spin field on its full carrier. -/
@[expose] noncomputable def fullRows (root : EdgeOf G → EdgeOf G → ℝ)
    (c₀ : ℝ) (q : Config G n) (ρ : RowOf G) : Amb n :=
  if ρ.1 = 0 then √c₀ • T.diff q ρ.2 else act root (T.diff q) ρ.2

private theorem grad_act (q : Config G n) (e : EdgeOf G) :
    act (gradKer T.step) (fun x => (q x : Amb n)) e = T.diff q e := by
  classical
  unfold act gradKer Periods.diff Periods.tip
  simp only [sub_smul]
  let a (x : G) : Amb n := (if x = e.1 + T.step e.2 then (1 : ℝ) else 0) • (q x : Amb n)
  let b (x : G) : Amb n := (if x = e.1 then (1 : ℝ) else 0) • (q x : Amb n)
  have ha : Summable a := summable_of_ne_finset_zero (s := {e.1 + T.step e.2}) (by
    intro x hx
    simp [a, Finset.notMem_singleton.mp hx])
  have hb : Summable b := summable_of_ne_finset_zero (s := {e.1}) (by
    intro x hx
    simp [b, Finset.notMem_singleton.mp hx])
  change (∑' x, (a x - b x)) = _
  rw [ha.tsum_sub hb]
  rw [tsum_eq_single (e.1 + T.step e.2), tsum_eq_single e.1]
  · simp [a, b]
  · intro x hx
    simp [b, hx]
  · intro x hx
    simp [a, hx]

theorem fullRows_act (root : EdgeOf G → EdgeOf G → ℝ) (c₀ : ℝ) {B : ℝ}
    (hK : RowAbs root B) (q : Config G n) (ρ : RowOf G) :
    act (rowKer T.step c₀ root) (fun x => (q x : Amb n)) ρ =
      fullRows T root c₀ q ρ := by
  classical
  have hgrad := rowAbs_of_weighted (ObsEnergy.grad_bound T (a := 0) le_rfl) le_rfl
    (fun _ _ => ObsEnergy.dist_nonneg T _ _)
  have hunit : ∀ x, ‖(q x : Amb n)‖ ≤ 1 := by simp
  by_cases h : ρ.1 = 0
  · unfold act fullRows
    simp only [rowKer, h, ite_true, mul_smul]
    have hs := (act_summable hgrad hunit ρ.2).of_norm
    rw [hs.tsum_const_smul]
    exact congrArg (√c₀ • ·) (grad_act T q ρ.2)
  · unfold fullRows
    rw [ite_eq_right h]
    have h' : rowKer T.step c₀ root ρ = kerMul root (gradKer T.step) ρ.2 := by
      funext x
      simp [rowKer, h]
    change (∑' x, rowKer T.step c₀ root ρ x • (q x : Amb n)) = _
    rw [h']
    change act (kerMul root (gradKer T.step)) (fun x => (q x : Amb n)) ρ.2 = _
    rw [act_comp hK hgrad hunit (by norm_num)]
    unfold act
    exact tsum_congr fun e => congrArg (root ρ.2 e • ·) (grad_act T q e)

theorem fullRows_bound (root : EdgeOf G → EdgeOf G → ℝ) (c₀ : ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hc₀ : c₀ ≤ 1) (hK : RowAbs root B)
    (q : Config G n) (ρ : RowOf G) :
    ‖fullRows T root c₀ q ρ‖ ≤ 2 * B := by
  unfold fullRows
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := mul_le_mul (Real.sqrt_le_one.mpr hc₀) (chord_le_two T q ρ.2)
      (norm_nonneg _) (by norm_num)
    linarith
  · exact (act_bound hK (by norm_num) (chord_le_two T q) ρ.2).trans (by ring_nf; rfl)

/-- The literal block average. -/
@[expose] noncomputable def blockMean (g : StepGrid) (q : Config G n) (Y : G') : Amb n :=
  g.mean fun k => (q (T.siteOf g T' Y k) : Amb n)

theorem blockMean_act {g : StepGrid} (hg : g.IsLawful) (hc : T.IsCoarse g T')
    (q : Config G n) (Y : G') :
    act (foldKernel T'.lift T.proj g.avg) (fun x => (q x : Amb n)) Y =
      blockMean T T' g q Y := by
  classical
  let e := ObsEnergy.blockSiteEquiv hg hc
  unfold act
  rw [← e.tsum_eq]
  let f (p : G' × g.block) : Amb n :=
    foldKernel T'.lift T.proj g.avg Y (e p) • (q (e p) : Amb n)
  change (∑' p, f p) = _
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s := {Y} ×ˢ (Finset.univ : Finset g.block))
    rintro ⟨Z, k⟩ hp
    have hne : Z ≠ Y := by
      intro h
      apply hp
      simp [h]
    simp [f, e, ObsEnergy.avg_at_site, hne]
  rw [hf.tsum_prod, tsum_eq_single Y]
  · simp only [tsum_fintype, f, e]
    have h (k : g.block) : foldKernel T'.lift T.proj g.avg Y
        (ObsEnergy.blockSiteEquiv hg hc (Y, k)) = g.weight k := by
      rw [ObsEnergy.avg_at_site, ite_eq_left rfl]
    unfold blockMean StepGrid.mean
    rw [Finset.sum_subtype (F := inferInstanceAs (Fintype g.block))
      g.block (fun _ => Iff.rfl) (fun k => g.weight k • (q (T.siteOf g T' Y k) : Amb n))]
    apply Finset.sum_congr rfl
    intro k _
    rw [h, ObsEnergy.blockSiteEquiv_apply]
  · intro Z hZ
    simp [f, e, ObsEnergy.avg_at_site, hZ]

theorem chosen_norm {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G') (A : G' → Option Lattice)
    (q : Config G n) (Y : G') : ‖X.chosen A q Y‖ ≤ 1 := by
  unfold StepOn.chosen
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖X.g.mean fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  · simp

theorem rowKer_rowAbs (root : EdgeOf G → EdgeOf G → ℝ) (c₀ : ℝ)
    (hroot : AbsBound root) : ∃ B, 0 ≤ B ∧ RowAbs (rowKer T.step c₀ root) B := by
  have hg := ObsEnergy.grad_bound T (a := 0) le_rfl
  have hg' : AbsBound (gradKer T.step) :=
    AbsBound.of_weighted le_rfl (fun _ _ => ObsEnergy.dist_nonneg T _ _) hg
  obtain ⟨b, hb, hrow⟩ := rowAbs_of_absBound (hroot.mul hg').2
  let B := max (√c₀ * 2 * Real.exp 0) b
  refine ⟨B, hb.trans (le_max_right _ _), ?_⟩
  intro ρ
  by_cases hρ : ρ.1 = 0
  · simp only [rowKer, hρ, ite_true, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := hg.1 ρ.2
    simp only [zero_mul, Real.exp_zero, one_mul] at h
    refine ⟨h.1.mul_left _, ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)).trans ?_
    simp only [Real.exp_zero, mul_one, B]
    exact le_max_left _ _
  · simpa only [rowKer, hρ, ite_false] using
      And.intro (hrow ρ.2).1 ((hrow ρ.2).2.trans (le_max_right _ _))

theorem full_adjoint_identity (O : StepOps G G') (c₀ : ℝ) (q : Config G n)
    (V : Config G' n) (hex : O.IsExact T.step T'.step c₀)
    (hroot : AbsBound O.root) (hroot' : AbsBound O.root')
    (hM₁ : AbsBound (fun ρ r => O.isoM (Sum.inl ρ) r))
    (hM₂ : AbsBound (fun Y r => O.isoM (Sum.inr Y) r))
    (hQ : AbsBound O.avg) (r : RowOf G') :
    act (fun r ρ => O.isoM (Sum.inl ρ) r) (fullRows T O.root c₀ q) r +
      act (fun r Y => O.isoM (Sum.inr Y) r)
        (fun Y => (V Y : Amb n) - act O.avg (fun x => (q x : Amb n)) Y) r =
      fullRows T' O.root' c₀ V r := by
  obtain ⟨_, _, hr⟩ := rowAbs_of_absBound hroot
  obtain ⟨_, _, hr'⟩ := rowAbs_of_absBound hroot'
  obtain ⟨_, _, hM₁'⟩ := rowAbs_of_absBound hM₁.transpose
  obtain ⟨_, _, hM₂'⟩ := rowAbs_of_absBound hM₂.transpose
  obtain ⟨_, _, hDR⟩ := rowKer_rowAbs T O.root c₀ hroot
  obtain ⟨b, hb, hQ'⟩ := rowAbs_of_absBound hQ
  have hq : ∀ x, ‖(q x : Amb n)‖ ≤ 1 := by simp
  have hv : ∀ Y, ‖(V Y : Amb n)‖ ≤ 1 := by simp
  have hq' (Y : G') : ‖act O.avg (fun x => (q x : Amb n)) Y‖ ≤ b * 1 :=
    act_bound hQ' (by norm_num) hq Y
  have hf : fullRows T O.root c₀ q =
      act (rowKer T.step c₀ O.root) (fun x => (q x : Amb n)) :=
    funext fun ρ => (fullRows_act T O.root c₀ hr q ρ).symm
  unfold kerT at hM₁' hM₂'
  rw [hf, act_field_sub hM₂' hv hq']
  rw [← act_comp hM₁' hDR hq (by norm_num), ← act_comp hM₂' hQ' hq (by norm_num)]
  have he : kerMul (fun r ρ => O.isoM (Sum.inl ρ) r) (rowKer T.step c₀ O.root) =
      kerMul (fun r Y => O.isoM (Sum.inr Y) r) O.avg :=
    funext fun r => funext (hex.isoM_fine r)
  rw [he]
  have hM : (fun r Y => O.isoM (Sum.inr Y) r) = rowKer T'.step c₀ O.root' :=
    funext fun r => funext fun Y => hex.isoM_coarse Y r
  rw [hM, fullRows_act T' _ _ hr']
  abel

end SigmaModel.EnergyLowerAt
