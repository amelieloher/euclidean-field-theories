module

public import SigmaModel.Proofs.Step.Symmetry.Relabel

/-!
# Wick sums under relabeling for FormalSymmetry (L1930–L1932)
Conjugation of the heat expansion, including its projection to the outer letters.
-/

public section

namespace SigmaModel.StepSymmetry

variable {X X' : Type}

private abbrev P (X X' : Type) := MvPolynomial (Sym2 (Leg X X')) ℝ

private theorem cov_leg (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (a b : Leg X X') :
    legCov C (legEquiv e f a) (legEquiv e f b) = legCov C a b := by
  cases a <;> cases b <;> simp [legCov, legEquiv, hc]

private theorem trace_move (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (n : ℕ) (s : Sym2 (Leg X X')) :
    letterTrace n C (letterEquiv e f s) = letterTrace n C s := by
  induction s using Sym2.ind with
  | _ a b =>
    change (n : ℝ) * legCov C (legEquiv e f a) (legEquiv e f b) =
      (n : ℝ) * legCov C a b
    rw [cov_leg e f hc]

private theorem join_move (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (s t : Sym2 (Leg X X')) :
    MvPolynomial.rename (letterEquiv e f) (letterJoin C s t) =
      letterJoin C (letterEquiv e f s) (letterEquiv e f t) := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      change MvPolynomial.rename (letterEquiv e f)
        (legCov C a c • letterPoly b d + legCov C a d • letterPoly b c +
          legCov C b c • letterPoly a d + legCov C b d • letterPoly a c) = _
      simp only [map_add, map_smul, rename_letterPoly]
      change _ = legCov C (legEquiv e f a) (legEquiv e f c) •
          letterPoly (legEquiv e f b) (legEquiv e f d) +
        legCov C (legEquiv e f a) (legEquiv e f d) •
          letterPoly (legEquiv e f b) (legEquiv e f c) +
        legCov C (legEquiv e f b) (legEquiv e f c) •
          letterPoly (legEquiv e f a) (legEquiv e f d) +
        legCov C (legEquiv e f b) (legEquiv e f d) •
          letterPoly (legEquiv e f a) (legEquiv e f c)
      simp only [cov_leg e f hc]

open Classical in
private theorem vars_move (l : Sym2 (Leg X X') ≃ Sym2 (Leg X X')) (p : P X X') :
    (MvPolynomial.rename l p).vars = p.vars.image l := by
  classical
  apply Finset.Subset.antisymm (MvPolynomial.vars_rename l p)
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  have h := MvPolynomial.vars_rename l.symm (MvPolynomial.rename l p)
  rw [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply] at h
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (h hs)
  have : u = l s := by rw [← he, Equiv.apply_symm_apply]
  simpa only [this] using hu

private theorem heat_move (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (n : ℕ) (p : P X X') :
    MvPolynomial.rename (letterEquiv e f) (gramHeat n C p) =
      gramHeat n C (MvPolynomial.rename (letterEquiv e f) p) := by
  classical
  let l := letterEquiv e f
  have hl := l.injective
  unfold gramHeat
  rw [vars_move l p]
  simp only [map_add, map_sum, map_smul, map_mul]
  rw [Finset.sum_image (fun _ _ _ _ h => hl h), Finset.sum_image (fun _ _ _ _ h => hl h)]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    rw [trace_move e f hc, MvPolynomial.pderiv_rename hl]
  · congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_image (fun _ _ _ _ h => hl h)]
    apply Finset.sum_congr rfl
    intro t _
    rw [join_move e f hc, MvPolynomial.pderiv_rename hl, MvPolynomial.pderiv_rename hl]

private theorem outer_move (e : X ≃ X) (f : X' ≃ X') (s : Sym2 (Leg X X')) :
    IsOuter (letterEquiv e f s) ↔ IsOuter s := by
  induction s using Sym2.ind with
  | _ a b => cases a <;> cases b <;> simp [IsOuter, legEquiv, letterEquiv]

open Classical in
private noncomputable def outerEval : P X X' →ₐ[ℝ] P X X' :=
  MvPolynomial.aeval (fun s => if IsOuter s then MvPolynomial.X s else 0)

private theorem outerEval_move (e : X ≃ X) (f : X' ≃ X') (p : P X X') :
    MvPolynomial.rename (letterEquiv e f) (outerEval p) =
      outerEval (MvPolynomial.rename (letterEquiv e f) p) := by
  have h : (MvPolynomial.rename (letterEquiv e f)).comp outerEval =
      outerEval.comp (MvPolynomial.rename (letterEquiv e f)) := by
    classical
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, outerEval, MvPolynomial.aeval_X,
      MvPolynomial.rename_X, outer_move]
    split_ifs <;> simp
  exact AlgHom.congr_fun h p

private theorem iter_move (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (n k : ℕ) (p : P X X') :
    MvPolynomial.rename (letterEquiv e f) ((gramHeat n C)^[k] p) =
      (gramHeat n C)^[k] (MvPolynomial.rename (letterEquiv e f) p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', heat_move e f hc, ih,
      Function.iterate_succ_apply']

theorem polyMean_move (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (n : ℕ)
    (p : MvPolynomial (Sym2 (Leg X X')) ℝ) :
    MvPolynomial.rename (letterEquiv e f) (polyMean n C p) =
      polyMean n C (MvPolynomial.rename (letterEquiv e f) p) := by
  classical
  change MvPolynomial.rename (letterEquiv e f) (outerEval _) = outerEval _
  rw [outerEval_move]
  congr 1
  have hd := MvPolynomial.totalDegree_renameEquiv (letterEquiv e f) p
  change (MvPolynomial.rename (letterEquiv e f) p).totalDegree = p.totalDegree at hd
  rw [hd]
  simp only [map_sum, map_smul, iter_move e f hc]

theorem gramMean_move (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (n : ℕ) (F : Gram X X') :
    renameGram e f (gramMean n C F) = gramMean n C (renameGram e f F) := by
  unfold gramMean
  rw [renameGram_sum]
  conv_rhs => rw [← gramSum_reindex (monomialEquiv e f)]
  congr 1
  funext m
  rw [map_smul, renameGram_coeff]
  congr 1
  change MvPowerSeries.rename (letterEquiv e f)
    (polyMean n C (MvPolynomial.monomial m 1) : Gram X X') = _
  rw [MvPowerSeries.rename_coe, polyMean_move e f hc, MvPolynomial.rename_monomial,
    monomialEquiv, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem gramCov_move (e : X ≃ X) (f : X' ≃ X') {C : X → X → ℝ}
    (hc : ∀ x y, C (e x) (e y) = C x y) (n : ℕ) (F H : Gram X X') :
    renameGram e f (gramCov n C F H) =
      gramCov n C (renameGram e f F) (renameGram e f H) := by
  simp only [gramCov, map_sub, map_mul, gramMean_move e f hc]

private theorem outerEval_noise_fixed (e : X ≃ X) (p : P X X') :
    MvPolynomial.rename (letterEquiv e (Equiv.refl X')) (outerEval p) = outerEval p := by
  classical
  have h : (MvPolynomial.rename (letterEquiv e (Equiv.refl X'))).comp outerEval =
      outerEval := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, outerEval, MvPolynomial.aeval_X]
    by_cases hs : IsOuter s
    · rw [ite_eq_left hs, MvPolynomial.rename_X]
      congr 1
      induction s using Sym2.ind with
      | _ a b =>
        cases a <;> cases b <;> simp_all [IsOuter, letterEquiv, legEquiv]
    · simp [hs]
  exact AlgHom.congr_fun h p

theorem gramMean_noise_fixed (e : X ≃ X) (n : ℕ) (C : X → X → ℝ) (F : Gram X X') :
    renameGram e (Equiv.refl X') (gramMean n C F) = gramMean n C F := by
  unfold gramMean
  rw [renameGram_sum]
  congr 1
  funext m
  rw [map_smul]
  congr 1
  change MvPowerSeries.rename (letterEquiv e (Equiv.refl X'))
    (polyMean n C (MvPolynomial.monomial m 1) : Gram X X') = _
  rw [MvPowerSeries.rename_coe]
  change (MvPolynomial.rename (letterEquiv e (Equiv.refl X')) (outerEval _) :
    Gram X X') = _
  rw [outerEval_noise_fixed]
  rfl

theorem gramCov_noise_fixed (e : X ≃ X) (n : ℕ) (C : X → X → ℝ) (F H : Gram X X') :
    renameGram e (Equiv.refl X') (gramCov n C F H) = gramCov n C F H := by
  simp only [gramCov, map_sub, map_mul, gramMean_noise_fixed]

theorem renameGram_split (e : X ≃ X) (f : X' ≃ X') (F : Gram X X') :
    renameGram e f F = renameGram (Equiv.refl X) f (renameGram e (Equiv.refl X') F) := by
  change MvPowerSeries.rename (letterEquiv e f) F =
    MvPowerSeries.rename (letterEquiv (Equiv.refl X) f)
      (MvPowerSeries.rename (letterEquiv e (Equiv.refl X')) F)
  rw [MvPowerSeries.rename_rename]
  have h : (letterEquiv (Equiv.refl X) f : Sym2 (Leg X X') → _) ∘
      letterEquiv e (Equiv.refl X') = letterEquiv e f := by
    funext s
    induction s using Sym2.ind with
    | _ a b => cases a <;> cases b <;> rfl
  simp only [h]

theorem isMoved_of_rename {F H : Gram X X'} (f : X' ≃ X')
    (h : renameGram (Equiv.refl X) f F = H) :
    Gram.IsMoved f F H := by
  intro m
  rw [← h]
  have he : (legEquiv (Equiv.refl X) f : Leg X X' → _) = Leg.mapOut f := by
    funext a
    cases a <;> rfl
  rw [← he]
  have hm : m.mapDomain (Sym2.map (legEquiv (Equiv.refl X) f)) =
      monomialEquiv (Equiv.refl X) f m := by
    rw [monomialEquiv, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  rw [hm, renameGram_coeff]

end SigmaModel.StepSymmetry
