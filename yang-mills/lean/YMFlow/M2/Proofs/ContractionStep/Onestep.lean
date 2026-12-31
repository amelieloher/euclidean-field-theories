module

public import YMFlow.M2.Proofs.ContractionStep.RemWL
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor16

/-!
# p.contraction: the Gaussian expectations of `remWL`

The summands of `WeaklyLocal.gaussDeriv` of `remWL` are the expectations over a realization of `Z_m`
(`gaussExpOn_eq_integral`); reindexed by the terms of `𝓡_m` they are the summands `remGaussTerm` of
`onestepDerivZ`. The domain `GaussDerivDomain` follows from the clauses of `OnestepSummable`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

/-- A summand of `gaussDeriv` is an expectation over the realization. -/
theorem gaussDerivTerm_eq {β : ℝ} (R : WeaklyLocal N β) (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (J : Kern) {l : ℕ} (hl : l ≤ 3) (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (t : Pt ℤ × Finset (Link ℤ)) (e' : Fin l → Link ℤ) :
    gaussDerivTerm R Γ J B es Xs t e' =
      (∏ i, J (e' i) (es i)) * ∫ ω, dirDeriv (R.term t) (J.act B + Z ω) e' Xs ∂P := by
  unfold gaussDerivTerm
  rw [Lib.Haar.gaussExpOn_eq_integral hZ (shiftLinks t.1 t.2) (g := fun X => dirDeriv (R.term t) X e' Xs)
    (Lib.Taylor.measurable_dirDeriv_term R hl t e' Xs) (fun X X' h => Lib.Taylor.dirDeriv_term_congr R t h e' Xs) (J.act B)]

/-- Integrability over the realization gives integrability for the Gaussian vector of the support. -/
theorem integrable_gauss {β : ℝ} (R : WeaklyLocal N β) (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (J : Kern) {l : ℕ} (hl : l ≤ 3) (B : Field ℤ (Lie N)) (t : Pt ℤ × Finset (Link ℤ))
    (fs : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (h : Integrable (fun ω => dirDeriv (R.term t) (J.act B + Z ω) fs Xs) P) :
    Integrable (fun x => dirDeriv (R.term t) (J.act B + fieldOnCoord (shiftLinks t.1 t.2) x) fs Xs)
      (multivariateGaussian 0 (covMatOn (N := N) Γ (shiftLinks t.1 t.2))) := by
  rw [← (Lib.Haar.map_coordOn hZ _).2]
  have hg : Measurable fun x =>
      dirDeriv (R.term t) (J.act B + fieldOnCoord (shiftLinks t.1 t.2) x) fs Xs :=
    (Lib.Taylor.measurable_dirDeriv_term R hl t fs Xs).comp
      ((Lib.Haar.measurable_add_field _).comp (Lib.Haar.continuous_fieldOnCoord _).measurable)
  have hc : Measurable fun ω => Lib.Haar.coordOn (shiftLinks t.1 t.2) (Z ω) := (Lib.Haar.measurable_coordOn _).comp hZ.1
  rw [integrable_map_measure hg.aestronglyMeasurable hc.aemeasurable]
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact Lib.Taylor.dirDeriv_term_congr R t (fun f hf => by simp [Lib.Haar.fieldOnCoord_coordOn _ _ hf]) fs Xs

theorem dirDeriv_zero_fun {l : ℕ} (A : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    dirDeriv (0 : Field ℤ (Lie N) → ℝ) A es Xs = 0 := by
  simp [dirDeriv]

section RemWL

variable (hT : M2.Remainder.Terms N ε K) (hE : M2.Remainder.EveryFieldRem N ε K) (F : Flow K) (m : ℕ)
  (hm : F.Def m) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c' Cj')

theorem remWL_term_range {t : Pt ℤ × Finset (Link ℤ)} (h : t ∉ Set.range (phiR hT F m hm W)) :
    (remWL hT hE F m hm W).term t = 0 := by
  apply remWL_term_not
  rintro ⟨τ, hτ, hl⟩
  exact h ⟨⟨(τ, t.1 + offset (DR hT F m hm W) τ), hτ⟩, by simp only [phiR, phi, add_sub_cancel_right, hl]⟩

variable {J : Kern} {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)

/-- The summands of `gaussDeriv` of `remWL`. -/
abbrev fG (Γ J : Kern) (x : (Pt ℤ × Finset (Link ℤ)) × (Fin l → Link ℤ)) : ℝ :=
  gaussDerivTerm (remWL hT hE F m hm W) Γ J B es Xs x.1 x.2

/-- The summands `remGaussTerm`, indexed by the pairs. -/
abbrev gG (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) (J : Kern)
    (x : (TIdx F m q × Pt ℤ) × (Fin l → Link ℤ)) : ℝ :=
  remGaussTerm F m hm W P Z J B es Xs ((remEquiv F m q).symm x.1) x.2

abbrev iT : {p : TIdx F m q × Pt ℤ // (DR hT F m hm W p.1).Nonempty} × (Fin l → Link ℤ) →
    (Pt ℤ × Finset (Link ℤ)) × (Fin l → Link ℤ) :=
  Prod.map (phiR hT F m hm W) id

abbrev iP : {p : TIdx F m q × Pt ℤ // (DR hT F m hm W p.1).Nonempty} × (Fin l → Link ℤ) →
    (TIdx F m q × Pt ℤ) × (Fin l → Link ℤ) :=
  Prod.map Subtype.val id

theorem iT_injective : Function.Injective (iT hT F m hm W (l := l)) :=
  phi_injective.prodMap Function.injective_id

theorem iP_injective : Function.Injective (iP hT F m hm W (l := l)) :=
  Subtype.val_injective.prodMap Function.injective_id

theorem fG_range (J : Kern) {x} (hx : x ∉ Set.range (iT hT F m hm W (l := l))) :
    fG hT hE F m hm W B es Xs Γ J x = 0 := by
  have h : x.1 ∉ Set.range (phiR hT F m hm W) := by
    rintro ⟨p, hp⟩
    exact hx ⟨(p, x.2), by simp [hp]⟩
  simp only [fG, gaussDerivTerm, remWL_term_range hT hE F m hm W h, dirDeriv_zero_fun]
  simp [gaussExpOn]

theorem gG_range (hl0 : l ≠ 0) (J : Kern) {x} (hx : x ∉ Set.range (iP hT F m hm W (l := l))) :
    gG F m hm W B es Xs P Z J x = 0 := by
  have hp : ¬ (DR hT F m hm W x.1.1).Nonempty := fun hp => hx ⟨(⟨x.1, hp⟩, x.2), rfl⟩
  unfold gG remGaussTerm
  rw [remTerm_eq_rT hT]
  simp only [dirDeriv_of_dependsOn_empty (rT_dependsOn_empty (GT_dep hT F m hm W) hp) hl0,
    integral_zero, mul_zero]

theorem fG_comp (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (J : Kern) (hl : l ≤ 3) :
    fG hT hE F m hm W B es Xs Γ J ∘ iT hT F m hm W =
      gG F m hm W B es Xs P Z J ∘ iP hT F m hm W := by
  funext x
  simp only [Function.comp, fG, gG, iT, iP, Prod.map, id]
  rw [gaussDerivTerm_eq _ hZ J hl, remWL_term_phi]
  rfl

/-- **`gaussDeriv` of `remWL` is the sum of `remGaussTerm` over the terms of `𝓡_m`.** -/
theorem remWL_gaussDeriv (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (J : Kern) (hl0 : l ≠ 0)
    (hl : l ≤ 3) :
    (remWL hT hE F m hm W).gaussDeriv Γ J B es Xs =
      ∑' p : F.RemIdx m q × (Fin l → Link ℤ), remGaussTerm F m hm W P Z J B es Xs p.1 p.2 := by
  have e1 := (iT_injective hT F m hm W (l := l)).tsum_eq (f := fG hT hE F m hm W B es Xs Γ J)
    fun x hx => by
      by_contra h
      exact hx (fG_range hT hE F m hm W B es Xs J h)
  have e2 := (iP_injective hT F m hm W (l := l)).tsum_eq (f := gG F m hm W B es Xs P Z J)
    fun x hx => by
      by_contra h
      exact hx (gG_range hT F m hm W B es Xs hl0 J h)
  have e3 := ((remEquiv F m q).symm.prodCongr (Equiv.refl (Fin l → Link ℤ))).tsum_eq
    (fun p : F.RemIdx m q × (Fin l → Link ℤ) => remGaussTerm F m hm W P Z J B es Xs p.1 p.2)
  calc (remWL hT hE F m hm W).gaussDeriv Γ J B es Xs = ∑' x, fG hT hE F m hm W B es Xs Γ J x := rfl
    _ = ∑' c, fG hT hE F m hm W B es Xs Γ J (iT hT F m hm W c) := e1.symm
    _ = ∑' c, gG F m hm W B es Xs P Z J (iP hT F m hm W c) :=
      tsum_congr fun c => congrFun (fG_comp hT hE F m hm W B es Xs hZ J hl) c
    _ = ∑' x, gG F m hm W B es Xs P Z J x := e2
    _ = _ := e3

/-- The absolute summability of `remGaussTerm` gives that of `gaussDeriv` of `remWL`. -/
theorem remWL_gaussSummable (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (J : Kern) (hl : l ≤ 3)
    (hS : Summable fun p : F.RemIdx m q × (Fin l → Link ℤ) =>
      |remGaussTerm F m hm W P Z J B es Xs p.1 p.2|) :
    GaussDerivSummable (remWL hT hE F m hm W) Γ J B es Xs := by
  have h1 : Summable fun x => |gG F m hm W B es Xs P Z J x| :=
    ((remEquiv F m q).symm.prodCongr (Equiv.refl (Fin l → Link ℤ))).summable_iff
      (f := fun p : F.RemIdx m q × (Fin l → Link ℤ) => |remGaussTerm F m hm W P Z J B es Xs p.1 p.2|)
      |>.2 hS
  have h2 := h1.comp_injective (iP_injective hT F m hm W)
  have h3 : Summable ((fun x => |fG hT hE F m hm W B es Xs Γ J x|) ∘ iT hT F m hm W) := by
    have : ((fun x => |fG hT hE F m hm W B es Xs Γ J x|) ∘ iT hT F m hm W) =
        (fun x => |gG F m hm W B es Xs P Z J x|) ∘ iP hT F m hm W := by
      funext c
      exact congrArg abs (congrFun (fG_comp hT hE F m hm W B es Xs hZ J hl) c)
    rw [this]
    exact h2
  exact ((iT_injective hT F m hm W).summable_iff fun x hx => by
    simp [fG_range hT hE F m hm W B es Xs J hx]).1 h3

/-- **The domain `GaussDerivDomain` of `remWL`** from the clauses of `OnestepSummable`. -/
theorem remWL_gaussDomain (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (J : Kern) (hl : l ≤ 3)
    (hJ : ∀ e, Summable fun f => ‖J e f • B f‖)
    (hI : ∀ (i : F.RemIdx m q) (e' : Fin l → Link ℤ),
      Integrable (fun ω => dirDeriv (F.remTerm m hm q W i) (J.act B + Z ω) e' Xs) P)
    (hS : Summable fun p : F.RemIdx m q × (Fin l → Link ℤ) =>
      |remGaussTerm F m hm W P Z J B es Xs p.1 p.2|) :
    GaussDerivDomain (remWL hT hE F m hm W) Γ J B es Xs := by
  refine ⟨fun S => (Lib.Haar.map_coordOn hZ S).1, hJ, fun t fs => ?_,
    remWL_gaussSummable hT hE F m hm W B es Xs hZ J hl hS⟩
  apply integrable_gauss _ hZ J hl
  by_cases ht : t ∈ Set.range (phiR hT F m hm W)
  · obtain ⟨p, rfl⟩ := ht
    rw [remWL_term_phi]
    exact hI _ fs
  · rw [remWL_term_range hT hE F m hm W ht]
    simp only [dirDeriv_zero_fun]
    exact integrable_zero _ _ _

end RemWL

end YMFlow.M2.Proofs.ContractionStep
