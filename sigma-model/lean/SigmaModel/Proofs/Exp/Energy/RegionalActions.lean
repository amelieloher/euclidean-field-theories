module

public import SigmaModel.Proofs.Exp.Energy.FullFields
public import SigmaModel.Proofs.Exp.Energy.FiniteActions

/-! Local and full actions agree at supported rows (EnergyLowerAt, L1262–L1266). -/

public section

namespace SigmaModel.EnergyLowerAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
  (A : G' → Option Lattice)

@[expose] def fineTag : Fin 2 × X.edges s.B → RowOf G := fun r => (r.1, r.2.val)

@[expose] def coarseTag : Fin 2 × X.T'.bondsIn s.B → RowOf G' := fun r => (r.1, r.2.val)

@[expose] def middleTag : (Fin 2 × X.edges s.B) ⊕ s.B → RowOf G ⊕ G' :=
  Sum.map (fineTag X s) Subtype.val

@[expose] def defectTag : (Fin 2 × X.T'.bondsIn s.B) ⊕ X.T'.plaquettesIn s.B →
    RowOf G' ⊕ G' := Sum.map (coarseTag X s) Subtype.val

theorem fineTag_inj : Function.Injective (fineTag X s) := by
  intro r t h
  exact Prod.ext (congrArg (fun x : RowOf G => x.1) h)
    (Subtype.ext (congrArg (fun x : RowOf G => x.2) h))

theorem coarseTag_inj : Function.Injective (coarseTag X s) := by
  intro r t h
  exact Prod.ext (congrArg (fun x : RowOf G' => x.1) h)
    (Subtype.ext (congrArg (fun x : RowOf G' => x.2) h))

theorem middleTag_inj : Function.Injective (middleTag X s) :=
  (fineTag_inj X s).sumMap Subtype.val_injective

theorem defectTag_inj : Function.Injective (defectTag X s) :=
  (coarseTag_inj X s).sumMap Subtype.val_injective

/-- Place of an isometry row. -/
@[expose] def middlePlace : RowOf G ⊕ G' → Lattice :=
  Sum.elim (fun r => X.T.bondPlace r.2) (fun Y => X.g.blockPlace (X.T'.lift Y))

/-- Place of a defect row. -/
@[expose] def defectPlace : RowOf G' ⊕ G' → Lattice :=
  Sum.elim (fun r => X.g.coarsePlace (X.T'.lift r.2.1, r.2.2))
    (fun Y => X.g.plaquettePlace (X.T'.lift Y))

/-- Place of a coarse row. -/
@[expose] def outputPlace (r : RowOf G') : Lattice :=
  X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)

/-- Regional output field extended by zero. -/
@[expose] noncomputable def fullZeta : RowOf G' → Amb n :=
  extendFinite (coarseTag X s) (data X s A).ζ

theorem fullZeta_at (r : Fin 2 × X.T'.bondsIn s.B) :
    fullZeta X s A (coarseTag X s r) = (data X s A).ζ r :=
  extendFinite_at (coarseTag X s) (coarseTag_inj X s) _ r

theorem regional_zw (ρ : (Fin 2 × X.edges s.B) ⊕ s.B) :
    act X.ker.isoM (fullZeta X s A) (middleTag X s ρ) = (data X s A).zw ρ := by
  rw [fullZeta, act_extendFinite _ (coarseTag_inj X s)]
  rfl

theorem regional_Nζ (ρ : (Fin 2 × X.T'.bondsIn s.B) ⊕ X.T'.plaquettesIn s.B) :
    act X.ker.isoN (fullZeta X s A) (defectTag X s ρ) = (data X s A).Nζ ρ := by
  rw [fullZeta, act_extendFinite _ (coarseTag_inj X s)]
  rfl

theorem middleTag_range (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (ρ : RowOf G ⊕ G') (h : X.Near s.m 10 (middlePlace X ρ)) :
    ρ ∈ Set.range (middleTag X s) := by
  cases ρ with
  | inl e =>
    have hnear : X.Near s.m 30 (X.T.bondPlace e.2) := near_mono
      (X := X) (s := s) (by norm_num : (10 : ℝ) ≤ 30) _ h
    exact ⟨Sum.inl (e.1, ⟨e.2, placed_fine hg hc hP hM _ hnear⟩), rfl⟩
  | inr Y =>
    have hnear : X.Near s.m 40 (X.g.blockPlace (X.T'.lift Y)) := near_mono
      (X := X) (s := s) (by norm_num : (10 : ℝ) ≤ 40) _ h
    exact ⟨Sum.inr ⟨Y, placed_block hg hc hP _ hnear⟩, rfl⟩

theorem coarseTag_range (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) ≤ X.M)
    (r : RowOf G') (h : X.Near s.m 10 (outputPlace X r)) :
    r ∈ Set.range (coarseTag X s) := by
  have hnear : X.Near s.m 30 (X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)) :=
    near_mono (X := X) (s := s) (by norm_num : (10 : ℝ) ≤ 30) _ h
  exact ⟨(r.1, ⟨r.2, placed_coarse hg hc hP hM _ hnear⟩), rfl⟩

private theorem coarse_corner_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (Y Z : G') (h : X.T'.dist Z Y ≤ 2) :
    X.T.placeDist (X.g.blockPlace (X.T'.lift Z)) (X.g.plaquettePlace (X.T'.lift Y)) ≤
      3 * X.g.side := by
  have he := coarse_place_eq X.T X.T' hg hc Z Y
  have h₀ := place_triangle X.T (X.g.blockPlace (X.T'.lift Z))
    (X.g.blockPlace (X.T'.lift Y)) (X.g.plaquettePlace (X.T'.lift Y))
  rw [he, place_symm X.T (X.g.blockPlace (X.T'.lift Y))] at h₀
  have h₁ := (place_plane_le X.T _ _).trans (plaquette_base_dist X.g hg (X.T'.lift Y))
  have hs := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) X.g.side)
  linarith

theorem defectTag_range (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) ≤ X.M)
    (ρ : RowOf G' ⊕ G') (h : X.Near s.m 10 (defectPlace X ρ)) :
    ρ ∈ Set.range (defectTag X s) := by
  classical
  cases ρ with
  | inl r =>
    obtain ⟨r', hr⟩ := coarseTag_range X s hg hc hP hM r h
    exact ⟨Sum.inl r', congrArg Sum.inl hr⟩
  | inr Y =>
    have hcorner (Z : G') (hZ : X.T'.dist Z Y ≤ 2) : Z ∈ s.B := by
      apply placed_block hg hc hP
      apply near_transfer h
      exact (coarse_corner_bound X hg hc Y Z hZ).trans (by linarith)
    have hstep (Z : G') (μ : Fin 2) : X.T'.dist (Z + X.T'.step μ) Z ≤ 1 := by
      rw [ObsEnergy.dist_symm, ← ObsEnergy.unit_length μ]
      exact ObsEnergy.dist_le X.T' (by simp [Periods.step])
    have hYY : X.T'.dist Y Y ≤ 2 := by
      exact (ObsEnergy.dist_le X.T' (z := 0) (by simp)).trans (by simp [euclNorm])
    have h₀ := hcorner (Y + X.T'.step 0) ((hstep Y 0).trans (by norm_num))
    have h₁ := hcorner (Y + X.T'.step 1) ((hstep Y 1).trans (by norm_num))
    have h₂ := hcorner (Y + X.T'.step 0 + X.T'.step 1) (by
      have hh := ObsEnergy.dist_triangle X.T' (Y + X.T'.step 0 + X.T'.step 1)
        (Y + X.T'.step 0) Y
      linarith [hstep (Y + X.T'.step 0) 1, hstep Y 0])
    have hmem : Y ∈ X.T'.plaquettesIn s.B := by
      simp only [Periods.plaquettesIn, Finset.mem_filter]
      exact ⟨hcorner Y hYY, h₀, h₁, h₂⟩
    exact ⟨Sum.inr ⟨Y, hmem⟩, rfl⟩

theorem regional_fine_X (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M) {c B : ℝ}
    (hroot : CutBounds (fun e f : EdgeOf G => X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f))
      (X.O.fold X.T X.T').root X.ker.root c B B (cutRange X.M))
    (r : Fin 2 × X.edges s.B) (hr : X.Near s.m 9 (X.T.bondPlace r.2)) :
    (data X s A).X r = fullRows X.T X.ker.root X.S.c₀ s.q (fineTag X s r) := by
  rcases r with ⟨i, e⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rfl
  · simp only [EnergyData.X, fullRows, fineTag, one_ne_zero, ite_false]
    change (∑ f : X.edges s.B, X.ker.root e f • X.T.diff s.q f) =
      act X.ker.root (X.T.diff s.q) e
    symm
    apply act_finite_support (fun f : X.edges s.B => f.val) Subtype.val_injective
    intro f hf
    have hdist := hroot.range e.val f hf
    have hnear : X.Near s.m 30 (X.T.bondPlace f) := by
      apply near_transfer hr
      rw [place_symm X.T]
      exact hdist.trans (by
        have h : (cutRange X.M : ℝ) ≤ X.M := by
          exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
        linarith)
    exact ⟨⟨f, placed_fine hg hc hP hM f hnear⟩, rfl⟩

theorem regional_coarse_X (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) ≤ X.M) {c B : ℝ}
    (hroot : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' c B B (cutRange X.M))
    (r : Fin 2 × X.T'.bondsIn s.B) (hr : X.Near s.m 9 (outputPlace X (coarseTag X s r))) :
    (data X s A).X' r = fullRows X.T' X.ker.root' X.S.c₀ s.V (coarseTag X s r) := by
  rcases r with ⟨i, e⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rfl
  · simp only [EnergyData.X', fullRows, coarseTag, one_ne_zero, ite_false]
    change (∑ f : X.T'.bondsIn s.B, X.ker.root' e f • X.T'.diff s.V f) =
      act X.ker.root' (X.T'.diff s.V) e
    symm
    apply act_finite_support (fun f : X.T'.bondsIn s.B => f.val) Subtype.val_injective
    intro f hf
    have hdist := hroot.range e.val f hf
    have hnear : X.Near s.m 30 (X.g.coarsePlace (X.T'.lift f.1, f.2)) := by
      apply near_transfer hr
      rw [place_symm X.T]
      exact hdist.trans (by
        have h : (cutRange X.M : ℝ) ≤ X.M := by
          exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
        linarith)
    exact ⟨⟨f, placed_coarse hg hc hP hM f hnear⟩, rfl⟩

/-- Full vector of fine rows and block discrepancies for the adjoint term. -/
@[expose] noncomputable def fullMiddle : RowOf G ⊕ G' → Amb n :=
  Sum.elim (fullRows X.T X.ker.root X.S.c₀ s.q)
    (fun Y => (s.V Y : Amb n) - X.chosen A s.q Y)

/-- Locality of the three cut maps needed for the adjoint and defect. -/
structure CutGeometry : Prop where
  root : ∀ e f, X.ker.root e f ≠ 0 → X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) ≤
    cutRange X.M
  root' : ∀ (e f : EdgeOf G'), X.ker.root' e f ≠ 0 →
    X.T.placeDist (outputPlace X (0, e)) (outputPlace X (0, f)) ≤ cutRange X.M
  M : ∀ ρ r, X.ker.isoM ρ r ≠ 0 →
    X.T.placeDist (middlePlace X ρ) (outputPlace X r) ≤ cutRange X.M
  N : ∀ ρ r, X.ker.isoN ρ r ≠ 0 →
    X.T.placeDist (defectPlace X ρ) (outputPlace X r) ≤ cutRange X.M

private theorem cut_le_M : (cutRange X.M : ℝ) ≤ X.M := by
  exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)

private theorem near_M_row (hgeom : CutGeometry X) {r : RowOf G'} {ρ : RowOf G ⊕ G'}
    (hr : X.Near s.m 5 (outputPlace X r)) (h : X.ker.isoM ρ r ≠ 0) :
    X.Near s.m 9 (middlePlace X ρ) := by
  apply near_transfer hr
  exact (hgeom.M ρ r h).trans (by linarith [cut_le_M X, Nat.cast_nonneg (α := ℝ) X.M])

private theorem near_N_row (hgeom : CutGeometry X) {r : RowOf G'} {ρ : RowOf G' ⊕ G'}
    (hr : X.Near s.m 5 (outputPlace X r)) (h : X.ker.isoN ρ r ≠ 0) :
    X.Near s.m 9 (defectPlace X ρ) := by
  apply near_transfer hr
  exact (hgeom.N ρ r h).trans (by linarith [cut_le_M X, Nat.cast_nonneg (α := ℝ) X.M])

theorem regional_Z_resid (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hgeom : CutGeometry X)
    (r : Fin 2 × X.T'.bondsIn s.B) (hr : X.Near s.m 5 (outputPlace X (coarseTag X s r))) :
    (data X s A).ζ r -
      ∑ ρ, (data X s A).isoM ρ r • (data X s A).zw ρ -
      ∑ h, (data X s A).isoN h r • (data X s A).Nζ h =
      fullZeta X s A (coarseTag X s r) -
        act (kerT X.ker.isoM) (act X.ker.isoM (fullZeta X s A)) (coarseTag X s r) -
        act (kerT X.ker.isoN) (act X.ker.isoN (fullZeta X s A)) (coarseTag X s r) := by
  have h₁ : act (kerT X.ker.isoM) (act X.ker.isoM (fullZeta X s A)) (coarseTag X s r) =
      ∑ ρ, (data X s A).isoM ρ r • (data X s A).zw ρ := by
    apply act_finite_congr (middleTag X s) (middleTag_inj X s)
    · intro ρ hρ
      apply middleTag_range X s hg hc hP hM
      apply near_mono (X := X) (s := s) (by norm_num : (9 : ℝ) ≤ 10)
      exact near_M_row X s hgeom hr hρ
    · intro ρ _
      exact (regional_zw X s A ρ).symm
  have h₂ : act (kerT X.ker.isoN) (act X.ker.isoN (fullZeta X s A)) (coarseTag X s r) =
      ∑ h, (data X s A).isoN h r • (data X s A).Nζ h := by
    apply act_finite_congr (defectTag X s) (defectTag_inj X s)
    · intro ρ hρ
      apply defectTag_range X s hg hc hP (by linarith)
      apply near_mono (X := X) (s := s) (by norm_num : (9 : ℝ) ≤ 10)
      exact near_N_row X s hgeom hr hρ
    · intro ρ _
      exact (regional_Nζ X s A ρ).symm
  rw [fullZeta_at, h₁, h₂]

private theorem middle_field_at (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M) {c B : ℝ}
    (hroot : CutBounds (fun e f : EdgeOf G => X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f))
      (X.O.fold X.T X.T').root X.ker.root c B B (cutRange X.M))
    (ρ : (Fin 2 × X.edges s.B) ⊕ s.B) (hρ : X.Near s.m 9 (middlePlace X (middleTag X s ρ))) :
    Sum.elim (data X s A).X (data X s A).obs ρ = fullMiddle X s A (middleTag X s ρ) := by
  cases ρ with
  | inl ρ => exact regional_fine_X X s A hg hc hP hM hroot ρ hρ
  | inr Y => rfl

private theorem regional_middle_act (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hgeom : CutGeometry X)
    {c B : ℝ}
    (hroot : CutBounds (fun e f : EdgeOf G => X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f))
      (X.O.fold X.T X.T').root X.ker.root c B B (cutRange X.M))
    (r : Fin 2 × X.T'.bondsIn s.B) (hr : X.Near s.m 5 (outputPlace X (coarseTag X s r))) :
    act (kerT X.ker.isoM) (fullMiddle X s A) (coarseTag X s r) =
      ∑ ρ, (data X s A).isoM ρ r • Sum.elim (data X s A).X (data X s A).obs ρ := by
  apply act_finite_congr (middleTag X s) (middleTag_inj X s)
  · intro ρ hρ
    apply middleTag_range X s hg hc hP hM
    apply near_mono (X := X) (s := s) (by norm_num : (9 : ℝ) ≤ 10)
    exact near_M_row X s hgeom hr hρ
  · intro ρ hρ
    exact middle_field_at X s A hg hc hP hM hroot ρ
      (near_M_row X s hgeom hr hρ)

theorem regional_U_resid (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hgeom : CutGeometry X)
    {c B c' B' : ℝ}
    (hroot : CutBounds (fun e f : EdgeOf G => X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f))
      (X.O.fold X.T X.T').root X.ker.root c B B (cutRange X.M))
    (hroot' : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' c' B' B' (cutRange X.M))
    (r : Fin 2 × X.T'.bondsIn s.B) (hr : X.Near s.m 5 (outputPlace X (coarseTag X s r))) :
    (∑ ρ, (data X s A).isoM (Sum.inl ρ) r • (data X s A).X ρ) +
      (∑ Y, (data X s A).isoM (Sum.inr Y) r • (data X s A).obs Y) -
      (data X s A).X' r =
      act (kerT X.ker.isoM) (fullMiddle X s A) (coarseTag X s r) -
        fullRows X.T' X.ker.root' X.S.c₀ s.V (coarseTag X s r) := by
  rw [regional_middle_act X s A hg hc hP hM hgeom hroot r hr, Fintype.sum_sum_type]
  rw [regional_coarse_X X s A hg hc hP (by linarith) hroot' r
    (near_mono (X := X) (s := s) (by norm_num : (5 : ℝ) ≤ 9) _ hr)]
  rfl

private theorem regional_zeta_bounded {B c : ℝ} (hB : 1 ≤ B)
    (hc : 0 ≤ c) (hc₀ : X.S.c₀ ≤ 1) (hu : 0 ≤ X.u')
    (hroot' : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' c B B (cutRange X.M))
    (r : Fin 2 × X.T'.bondsIn s.B) :
    ‖(data X s A).ζ r‖ ≤ 2 * B := by
  classical
  rcases r with ⟨i, f⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [EnergyData.ζ, ite_true, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    change √X.S.c₀ * ‖if (data X s A).Long f then
      (X.u' / ‖X.T'.diff s.V f‖) • X.T'.diff s.V f else X.T'.diff s.V f‖ ≤ _
    have hclip : ‖if (data X s A).Long f then
        (X.u' / ‖X.T'.diff s.V f‖) • X.T'.diff s.V f else X.T'.diff s.V f‖ ≤ 2 := by
      split
      · rename_i h
        have hh : X.u' < ‖X.T'.diff s.V f‖ := h.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ (ne_of_gt (hu.trans_lt hh))]
        exact hh.le.trans (chord_le_two X.T' s.V f)
      · exact chord_le_two X.T' s.V f
    exact (mul_le_mul (Real.sqrt_le_one.mpr hc₀) hclip (norm_nonneg _) (by norm_num)).trans
      (by linarith)
  · have hm : (data X s A).mask' f = 0 ∨ (data X s A).mask' f = 1 := by
      by_cases hout : hasOutput s.m
      · simpa [data, StepOn.energyIn, hout] using mask_binary X.T' s.V X.u' X.S.rStar f
      · simp [data, StepOn.energyIn, hout]
    simp only [EnergyData.ζ, one_ne_zero, ite_false]
    rcases hm with hm | hm
    · rw [hm, zero_smul, norm_zero]
      positivity
    · rw [hm, one_smul]
      change ‖∑ e : X.T'.bondsIn s.B, X.ker.root' f e • X.T'.diff s.V e‖ ≤ _
      have hr := rowAbs_of_weighted hroot'.kept hc (fun _ _ => place_nonneg X.T _ _)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ e : X.T'.bondsIn s.B, ‖X.ker.root' f e‖ * 2 := by
          exact Finset.sum_le_sum fun e _ => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (chord_le_two X.T' s.V e) (norm_nonneg _)
        _ = (∑ e : X.T'.bondsIn s.B, ‖X.ker.root' f e‖) * 2 := by rw [Finset.sum_mul]
        _ ≤ _ := by
          rw [mul_comm 2 B]
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          rw [← Finset.sum_subtype (X.T'.bondsIn s.B) (fun _ => Iff.rfl)
            (fun e => ‖X.ker.root' f e‖)]
          exact ((hr f).1.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans (hr f).2

theorem fullZeta_bound {B c : ℝ} (hB : 1 ≤ B) (hc : 0 ≤ c) (hc₀ : X.S.c₀ ≤ 1)
    (hu : 0 ≤ X.u')
    (hroot' : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' c B B (cutRange X.M))
    (r : RowOf G') : ‖fullZeta X s A r‖ ≤ 2 * B :=
  extendFinite_bound (coarseTag X s) (coarseTag_inj X s) _ (by positivity)
    (regional_zeta_bounded X s A hB hc hc₀ hu hroot') r

end SigmaModel.EnergyLowerAt
