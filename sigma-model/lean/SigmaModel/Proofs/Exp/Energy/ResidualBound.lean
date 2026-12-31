module

public import SigmaModel.Proofs.Exp.Energy.StepBounds
public import SigmaModel.Proofs.Exp.Energy.MeanRegion
public import SigmaModel.Proofs.Exp.Energy.Assembly
public import SigmaModel.Proofs.Exp.Energy.AssignedCount

/-! Bounds of the regional adjoint and isometry residuals (EnergyLowerAt, L1262–L1292). -/

public section

namespace SigmaModel.EnergyLowerAt

open scoped RealInnerProductSpace

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (s : StepState n G G') (A : G' → Option Lattice)

private theorem blockMean_bound {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (Y : G') :
    ‖blockMean X.T X.T' X.g s.q Y‖ ≤ 1 := by
  unfold blockMean StepGrid.mean
  refine (norm_sum_le _ _).trans ?_
  have h (k : Lattice) : ‖X.g.weight k • (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)‖ =
      X.g.weight k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg k)]
    simp
  simp only [h]
  rw [Finset.sum_subtype X.g.block (fun _ => Iff.rfl)]
  exact (ObsEnergy.grid_weight_sum hg).le

theorem full_Z_norm {c B D τ : ℝ} (hb : StepBounds X c B D τ)
    (hB : 1 ≤ B) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hcc : 0 ≤ c)
    (hc₀ : X.S.c₀ ≤ 1) (hu' : 0 ≤ X.u')
    (r : RowOf G') :
    ‖fullZeta X s A r -
      act (kerT X.ker.isoM) (act X.ker.isoM (fullZeta X s A)) r -
      act (kerT X.ker.isoN) (act X.ker.isoN (fullZeta X s A)) r‖ ≤ 8 * B * D ^ 2 * τ := by
  have hζ := fullZeta_bound X s A hB (by positivity : 0 ≤ c / (X.g.side : ℝ)) hc₀ hu' hb.root'
  exact (cut_isometry_error hb.approxM hb.approxN (by linarith) hτ (by positivity)
    hb.exact.isometry (fullZeta X s A) hζ r).trans (by ring_nf; rfl)

/-- The long-chord contribution at an output row. -/
@[expose] noncomputable def meanLongAt (r : RowOf G') : ℝ :=
  ∑ Y ∈ meanBlocks X s, |X.ker.isoM (Sum.inr Y.val) r| * meanLong X s Y

private theorem correction_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) {c B D τ C : ℝ} (hb : StepBounds X c B D τ)
    (hc' : 0 ≤ c) (_hC : 0 ≤ C) (_hu : 0 ≤ X.u)
    (hmean : ∀ Y ∈ meanBlocks X s,
      ‖blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y‖ ≤
        256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y)
    (r : RowOf G') (hr : X.Near s.m 5 (outputPlace X r)) :
    ‖act (fun r Y => X.ker.isoM (Sum.inr Y) r)
        (fun Y => blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y) r‖ ≤
      256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLongAt X s r := by
  classical
  let inj (Y : meanBlocks X s) : G' := Y.val.val
  have hi : Function.Injective inj := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hsupport (Y : G') (hY : X.ker.isoM (.inr Y) r ≠ 0) : Y ∈ Set.range inj := by
    have hd := hb.M₂.range Y r hY
    have hn : X.Near s.m 9 (X.g.blockPlace (X.T'.lift Y)) := by
      apply near_transfer hr
      exact hd.trans (by
        have h : (cutRange X.M : ℝ) ≤ X.M := by
          exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
        linarith [Nat.cast_nonneg (α := ℝ) X.M])
    have hmem := placed_block hg hc hP Y
      (near_mono (X := X) (s := s) (by norm_num : (9 : ℝ) ≤ 40) _ hn)
    exact ⟨⟨⟨Y, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩, rfl⟩
  rw [act_finite_support inj hi _ _ r hsupport]
  have hcol := rowAbs_of_col_weighted hb.M₂.kept (by positivity)
    (fun _ _ => place_nonneg X.T _ _)
  have hcol' : (∑ Y : meanBlocks X s, |X.ker.isoM (.inr (inj Y)) r|) ≤ B := by
    calc
      _ = ∑ Y ∈ (Finset.univ : Finset (meanBlocks X s)).image inj,
          |X.ker.isoM (.inr Y) r| := by rw [Finset.sum_image hi.injOn]
      _ ≤ _ := by
        simpa only [Real.norm_eq_abs, kerT] using
          ((hcol r).1.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans (hcol r).2
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y : meanBlocks X s, |X.ker.isoM (.inr (inj Y)) r| *
        (256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y.val) := by
      apply Finset.sum_le_sum
      intro Y _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hmean _ Y.property) (abs_nonneg _)
    _ = (∑ Y : meanBlocks X s, |X.ker.isoM (.inr (inj Y)) r|) *
        (256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2) + C / X.g.side * meanLongAt X s r := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, meanLongAt]
      rw [Finset.sum_subtype (meanBlocks X s) (fun _ => Iff.rfl)
        (fun Y => C / X.g.side * (|X.ker.isoM (.inr Y.val) r| * meanLong X s Y.val))]
      congr 1
      apply Finset.sum_congr rfl
      intro Y _
      dsimp [inj]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcol' (by positivity :
        0 ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2)
      linarith only [h]

theorem full_U_norm {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hc : X.T.IsCoarse X.g X.T') (hP : X.IsPlaced s)
    {c B D τ C : ℝ} (hb : StepBounds X c B D τ)
    (hc' : 0 ≤ c) (_hB : 1 ≤ B) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hc₀ : X.S.c₀ ≤ 1) (hu : 0 ≤ X.u)
    (hmean : ∀ Y ∈ meanBlocks X s,
      ‖blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y‖ ≤
        256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y)
    (r : RowOf G') (hr : X.Near s.m 5 (outputPlace X r)) :
    ‖act (kerT X.ker.isoM) (fullMiddle X s A) r -
      fullRows X.T' X.ker.root' X.S.c₀ s.V r‖ ≤
      8 * D ^ 2 * τ + 256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLongAt X s r := by
  have he : act (X.O.fold X.T X.T').avg (fun x => (s.q x : Amb n)) =
      blockMean X.T X.T' X.g s.q := by
    rw [hb.avg_eq]
    exact funext (blockMean_act X.T X.T' hg.lawful hc _)
  have hv (ρ : RowOf G ⊕ G') : ‖fullMiddle X s A ρ‖ ≤ 2 * D := by
    cases ρ with
    | inl e => exact fullRows_bound X.T X.ker.root X.S.c₀ hD hc₀ hb.approxRoot.cutRow s.q e
    | inr Y =>
      change ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ≤ _
      exact (norm_sub_le _ _).trans
        (by
          have h := chosen_norm X A s.q Y
          have hV : ‖(s.V Y : Amb n)‖ = 1 := by simp
          linarith)
  have h := cut_adjoint_error X.T X.T' (X.O.fold X.T X.T') X.ker X.S.c₀ s.q s.V
    (X.chosen A s.q) hD hτ hc₀ hb.exact hb.approxRoot hb.approxRoot' hb.approxM₁ hb.approxM₂
    hb.avg (by rw [he]; exact blockMean_bound X s hg) (chosen_norm X A s.q) r
  rw [he] at h
  have hsplit := act_sum_row hb.approxM.cutCol hv r
  change act (kerT X.ker.isoM) (fullMiddle X s A) r =
    act (fun r ρ => X.ker.isoM (.inl ρ) r) (fullRows X.T X.ker.root X.S.c₀ s.q) r +
    act (fun r Y => X.ker.isoM (.inr Y) r) (fun Y => (s.V Y : Amb n) - X.chosen A s.q Y) r
      at hsplit
  rw [hsplit]
  let z := act (fun r Y => X.ker.isoM (.inr Y) r)
    (fun Y => blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y) r
  have hs := correction_bound X s A hg.lawful hc hP hb hc' hC hu hmean r hr
  generalize hP' : act (fun r ρ => X.ker.isoM (.inl ρ) r)
    (fullRows X.T X.ker.root X.S.c₀ s.q) r +
    act (fun r Y => X.ker.isoM (.inr Y) r) (fun Y => (s.V Y : Amb n) - X.chosen A s.q Y) r -
      fullRows X.T' X.ker.root' X.S.c₀ s.V r = v at *
  change ‖v - z‖ ≤ _ at h
  change ‖z‖ ≤ _ at hs
  calc
    ‖v‖ = ‖(v - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith only [h, hs])

private theorem row_sum_on_assigned {c B D τ : ℝ} (hb : StepBounds X c B D τ)
    (hc : 0 ≤ c) (Y : s.B) :
    ∑ f ∈ coarseAssigned X s, ∑ i : Fin 2, |X.ker.isoM (Sum.inr Y.val) (i, f.val)| ≤ B := by
  classical
  let S : Finset ((X.T'.bondsIn s.B) × Fin 2) := coarseAssigned X s ×ˢ Finset.univ
  let inj (p : X.T'.bondsIn s.B × Fin 2) : RowOf G' := (p.2, p.1.val)
  have hi : Function.Injective inj := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg (fun r : RowOf G' => r.2) h))
      (congrArg (fun r : RowOf G' => r.1) h)
  have hrow := rowAbs_of_weighted hb.M₂.kept (by positivity : 0 ≤ c / (X.g.side : ℝ))
    (fun _ _ => place_nonneg X.T _ _)
  calc
    _ = ∑ p ∈ S, |X.ker.isoM (Sum.inr Y.val) (inj p)| := by rw [Finset.sum_product]
    _ = ∑ r ∈ S.image inj, |X.ker.isoM (Sum.inr Y.val) r| := by rw [Finset.sum_image hi.injOn]
    _ ≤ _ := by
      simpa only [Real.norm_eq_abs] using
        ((hrow Y).1.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans (hrow Y).2

private theorem sum_meanLongAt {c B D τ : ℝ} (hb : StepBounds X c B D τ) (hc : 0 ≤ c) :
    ∑ f ∈ coarseAssigned X s, ∑ i : Fin 2, meanLongAt X s (i, f.val) ≤
      B * ∑ Y ∈ meanBlocks X s, meanLong X s Y := by
  classical
  simp only [meanLongAt]
  calc
    _ = ∑ Y ∈ meanBlocks X s, (∑ f ∈ coarseAssigned X s, ∑ i : Fin 2,
        |X.ker.isoM (Sum.inr Y.val) (i, f.val)|) * meanLong X s Y := by
      simp only [Finset.sum_mul]
      calc
        _ = ∑ f ∈ coarseAssigned X s, ∑ Y ∈ meanBlocks X s, ∑ i : Fin 2,
            |X.ker.isoM (Sum.inr Y.val) (i, f.val)| * meanLong X s Y := by
          exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Y _
      exact mul_le_mul_of_nonneg_right (row_sum_on_assigned X s hb hc Y) (meanLong_nonneg X s Y)

private theorem neg_inner_bound {v w : Amb n} {a b : ℝ} (ha : 0 ≤ a)
    (hv : ‖v‖ ≤ a) (hw : ‖w‖ ≤ b) : -⟪v, w⟫ ≤ a * b :=
  (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hv hw (norm_nonneg _) ha))

theorem one_bond_residual {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hc : X.T.IsCoarse X.g X.T') (hP : X.IsPlaced s) (hm : X.IsMarked s A)
    {c B D τ C R : ℝ} (hb : StepBounds X c B D τ)
    (hc' : 0 ≤ c) (hB : 1 ≤ B) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hR : 0 < R) (hrate : 2 / R ≤ c) (hR' : X.S.rStar = R)
    (hc₀ : X.S.c₀ ≤ 1) (hu : 0 ≤ X.u) (hu₀ : X.u ≤ X.u') (hu' : X.u' ≤ 2 * X.u)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (hmean : ∀ Y ∈ meanBlocks X s,
      ‖blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y‖ ≤
        256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y)
    (f : X.T'.bondsIn s.B) (hf : f ∈ coarseAssigned X s) :
    -((data X s A).U f + (data X s A).Z f) ≤
      16 * B * X.u * ((8 + 4 * B) * D ^ 2 * τ + 256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2) +
        8 * B * X.u * (C / X.g.side) * ∑ i : Fin 2, meanLongAt X s (i, f.val) := by
  classical
  let ζ := (data X s A).ζ
  have hn : X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2)) :=
    (Finset.mem_filter.mp hf).2
  have hζ (i : Fin 2) : ‖ζ (i, f)‖ ≤ 8 * B * X.u := by
    have hh := local_zeta_bound X s A hg.lawful hc hm hc' hR hrate (hu.trans hu₀) hR' hc₀ hB
      hb.root' (i, f) (near_mono (X := X) (s := s) (by norm_num : (5 : ℝ) ≤ 9) _ hn)
    nlinarith only [hh, mul_le_mul_of_nonneg_left hu' (show 0 ≤ 4 * B by linarith)]
  have hU (i : Fin 2) :
      ‖(∑ ρ, (data X s A).isoM (Sum.inl ρ) (i, f) • (data X s A).X ρ) +
        (∑ Y, (data X s A).isoM (Sum.inr Y) (i, f) • (data X s A).obs Y) -
        (data X s A).X' (i, f)‖ ≤
        8 * D ^ 2 * τ + 256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
          C / X.g.side * meanLongAt X s (i, f.val) := by
    rw [regional_U_resid X s A hg.lawful hc hP hM hb.geometry hb.root hb.root' (i, f) hn]
    exact full_U_norm X s A hg hc hP hb hc' hB hD hτ hC hc₀ hu hmean _ hn
  have hZ (i : Fin 2) :
      ‖ζ (i, f) - (∑ ρ, (data X s A).isoM ρ (i, f) • (data X s A).zw ρ) -
        (∑ h, (data X s A).isoN h (i, f) • (data X s A).Nζ h)‖ ≤ 8 * B * D ^ 2 * τ := by
    rw [show ζ = (data X s A).ζ from rfl,
      regional_Z_resid X s A hg.lawful hc hP hM hb.geometry (i, f) hn]
    exact full_Z_norm X s A hb hB hD hτ hc' hc₀ (hu.trans hu₀) _
  have hU' : -(data X s A).U f ≤
      ∑ i : Fin 2, (8 * B * X.u) * (8 * D ^ 2 * τ + 256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
        C / X.g.side * meanLongAt X s (i, f.val)) := by
    rw [EnergyData.U, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => neg_inner_bound (by positivity) (hζ i) (hU i)
  have hZ' : -(data X s A).Z f ≤
      (∑ i : Fin 2, (8 * B * X.u) * (8 * B * D ^ 2 * τ)) / 2 := by
    rw [EnergyData.Z, ← neg_div, ← Finset.sum_neg_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      neg_inner_bound (by positivity) (hζ i) (hZ i)) (by norm_num)
  simp only [Fin.sum_univ_two] at hU' hZ' ⊢
  linarith only [hU', hZ']

open Classical in
/-- Sum the adjoint and isometry losses, using the count of coarse rows and the unique block
assignment of internal long chords. -/
theorem residual_loss {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hc : X.T.IsCoarse X.g X.T') (hP : X.IsPlaced s) (hm : X.IsMarked s A)
    {c B D τ C R Ccount : ℝ} (hb : StepBounds X c B D τ)
    (hc' : 0 ≤ c) (hB : 1 ≤ B) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hR : 0 < R) (hrate : 2 / R ≤ c) (hR' : X.S.rStar = R)
    (hc₀ : X.S.c₀ ≤ 1) (hu : 0 ≤ X.u) (hu₀ : X.u ≤ X.u') (hu' : X.u' ≤ 2 * X.u)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hCount : 0 ≤ Ccount)
    (hcard : ((coarseAssigned X s).card : ℝ) ≤ Ccount * (X.M : ℝ) ^ 2 * s.m.card)
    (hmean : ∀ Y ∈ meanBlocks X s,
      ‖blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y‖ ≤
        256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y) :
    -(assignedResidual X s A) ≤
      (8 * B ^ 2 * C / X.g.side) * X.u * (∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖) +
      (16 * B * Ccount * ((8 + 4 * B) * D ^ 2 + 256 * B * (X.g.side : ℝ) ^ 2)) *
        (X.M : ℝ) ^ 2 * s.m.card * (X.u * τ + X.u ^ 3) := by
  let a := (8 + 4 * B) * D ^ 2
  let b := 256 * B * (X.g.side : ℝ) ^ 2
  let L := ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖
  have hLong := sum_meanLong_bound X s A hg.lawful hc hP hm hu hM
  have hsum := (sum_meanLongAt X s hb hc').trans
    (mul_le_mul_of_nonneg_left hLong (by linarith : 0 ≤ B))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hbb : 0 ≤ b := by dsimp [b]; positivity
  have hcoeff : 0 ≤ 16 * B * X.u * (a * τ + b * X.u ^ 2) := by positivity
  have hcoeff' : 0 ≤ 8 * B * X.u * (C / X.g.side) := by positivity
  have h := Finset.sum_le_sum (fun f hf =>
    one_bond_residual X s A hg hc hP hm hb hc' hB hD hτ hC hR hrate hR' hc₀ hu hu₀ hu' hM
      hmean f hf)
  change (∑ f ∈ coarseAssigned X s, -((data X s A).U f + (data X s A).Z f)) ≤
    ∑ f ∈ coarseAssigned X s, (16 * B * X.u * (a * τ + b * X.u ^ 2) +
      8 * B * X.u * (C / X.g.side) * ∑ i : Fin 2, meanLongAt X s (i, f.val)) at h
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at h
  unfold assignedResidual
  rw [Finset.sum_add_distrib]
  refine h.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hcard hcoeff
  have h₂ := mul_le_mul_of_nonneg_left hsum hcoeff'
  have h₃ : X.u * (a * τ + b * X.u ^ 2) ≤ (a + b) * (X.u * τ + X.u ^ 3) := by
    nlinarith only [mul_nonneg (mul_nonneg ha hu) (sq_nonneg X.u),
      mul_nonneg (mul_nonneg hbb hu) hτ]
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 16 * B * Ccount * (X.M : ℝ) ^ 2 * s.m.card by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  change Ccount * (X.M : ℝ) ^ 2 * s.m.card * (16 * B * X.u * (a * τ + b * X.u ^ 2)) +
    8 * B * X.u * (C / X.g.side) * (B * L) ≤ _
  calc
    _ = 16 * B * Ccount * (X.M : ℝ) ^ 2 * s.m.card * (X.u * (a * τ + b * X.u ^ 2)) +
        (8 * B ^ 2 * C / X.g.side) * X.u * L := by ring
    _ ≤ 16 * B * Ccount * (X.M : ℝ) ^ 2 * s.m.card *
        ((a + b) * (X.u * τ + X.u ^ 3)) + (8 * B ^ 2 * C / X.g.side) * X.u * L :=
      add_le_add h₄ le_rfl
    _ = _ := by dsimp [a, b, L]; ring

end SigmaModel.EnergyLowerAt

