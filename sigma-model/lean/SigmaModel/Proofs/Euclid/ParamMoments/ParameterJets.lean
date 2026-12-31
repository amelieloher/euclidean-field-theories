module

public import SigmaModel.Defs.Euclid.Parameters
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Measurability and smoothness of coordinate jets

For EuclidParamUniformMoments and EuclidParamMeanLimit, P2:L2635.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel.ParamMoments

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem coordDeriv_contDiffOn {U : Set (κ → ℝ)} (hU : IsOpen U)
    {f : (κ → ℝ) → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) f U) (k : κ) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (Bg.coordDeriv k f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem paramPartial_contDiffOn {U : Set (κ → ℝ)} (hU : IsOpen U)
    {f : (κ → ℝ) → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) f U) (J : List κ) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (euclidParamPartial f J) U := by
  induction J with
  | nil => exact hf
  | cons k J ih => exact coordDeriv_contDiffOn hU ih k

/-- Directional derivative along the affine coordinate line. -/
theorem hasDerivAt_coordLine {f : (κ → ℝ) → ℝ} {θ : κ → ℝ}
    (hf : DifferentiableAt ℝ f θ) (k : κ) :
    HasDerivAt (fun r : ℝ => f (θ + r • Pi.single k 1)) (Bg.coordDeriv k f θ) 0 := by
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add θ
  have hline' : HasDerivAt (fun r : ℝ => θ + r • Pi.single k 1) (Pi.single k 1) 0 := by
    simpa using hline
  have hd : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • Pi.single k 1) := by
    simpa using hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 hline'

theorem paramPartial_measurable {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (κ → ℝ)} (hU : IsOpen U) {F : (κ → ℝ) → Ω → ℝ}
    (hm : ∀ θ ∈ U, Measurable (F θ))
    (hs : ∀ ω, ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun θ => F θ ω) U)
    (J : List κ) (θ : κ → ℝ) (hθ : θ ∈ U) :
    Measurable (fun ω => euclidParamPartial (fun t => F t ω) J θ) := by
  induction J generalizing θ with
  | nil => exact hm θ hθ
  | cons k J ih =>
    let e : κ → ℝ := Pi.single k 1
    let a : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
    have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha' : Tendsto a atTop (𝓝[≠] 0) := by
      rw [nhdsWithin, tendsto_inf]
      exact ⟨ha, tendsto_principal.mpr (.of_forall fun n => by
        simp only [a, one_div, mem_compl_iff, mem_singleton_iff, inv_eq_zero]
        positivity)⟩
    have hline : Tendsto (fun n => θ + a n • e) atTop (𝓝 θ) := by
      have h : Tendsto (fun n => θ + a n • e) atTop (𝓝 (θ + (0 : ℝ) • e)) :=
        tendsto_const_nhds.add (ha.smul tendsto_const_nhds)
      simpa using h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hline.eventually (hU.mem_nhds hθ))
    let g : ℕ → Ω → ℝ := fun n ω =>
      (a (n + N))⁻¹ * (euclidParamPartial (fun t => F t ω) J (θ + a (n+N) • e) -
        euclidParamPartial (fun t => F t ω) J θ)
    have hg (n : ℕ) : Measurable (g n) :=
      measurable_const.mul ((ih _ (hN _ (by omega))).sub (ih θ hθ))
    apply measurable_of_tendsto_metrizable hg
    rw [tendsto_pi_nhds]
    intro ω
    have hd := (paramPartial_contDiffOn hU (hs ω) J).contDiffAt (hU.mem_nhds hθ)
    have hd' := hasDerivAt_coordLine (hd.differentiableAt (by simp)) k
    have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
    have h := hd'.tendsto_slope_zero.comp (ha'.comp hshift)
    simpa [g, Function.comp_def, e, euclidParamPartial, smul_eq_mul] using h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
private theorem mixed_param_eq {U : Set (κ → ℝ)} (hU : IsOpen U)
    {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (Function.uncurry F) (U ×ˢ univ))
    (θ : κ → ℝ) (hθ : θ ∈ U) (z : EuclidCoords ι d) (k : κ) :
    Bg.coordDeriv k (fun t => F t z) θ =
      fderiv ℝ (Function.uncurry F) (θ,z) (Pi.single k 1, 0) := by
  have hO : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hU.prod isOpen_univ
  have hmem : (θ,z) ∈ U ×ˢ (univ : Set (EuclidCoords ι d)) := ⟨hθ, trivial⟩
  have hd := (hf.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hl : HasFDerivAt (fun t : κ → ℝ => (t,z))
      (ContinuousLinearMap.inl ℝ _ _) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const z θ)
  have hc := hd.hasFDerivAt.comp θ hl
  exact congrArg (fun h : (κ → ℝ) →L[ℝ] ℝ => h (Pi.single k 1)) hc.fderiv

omit [DecidableEq κ] in
private theorem mixed_space_eq {U : Set (κ → ℝ)} (hU : IsOpen U)
    {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (Function.uncurry F) (U ×ˢ univ))
    (θ : κ → ℝ) (hθ : θ ∈ U) (z : EuclidCoords ι d) (c : EuclidCoord ι d) :
    Bg.coordDeriv c (F θ) z =
      fderiv ℝ (Function.uncurry F) (θ,z) (0, Pi.single c 1) := by
  have hO : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hU.prod isOpen_univ
  have hmem : (θ,z) ∈ U ×ˢ (univ : Set (EuclidCoords ι d)) := ⟨hθ, trivial⟩
  have hd := (hf.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hl : HasFDerivAt (fun t : EuclidCoords ι d => (θ,t))
      (ContinuousLinearMap.inr ℝ _ _) z :=
    (hasFDerivAt_const θ z).prodMk (hasFDerivAt_id z)
  have hc := hd.hasFDerivAt.comp z hl
  exact congrArg (fun h : EuclidCoords ι d →L[ℝ] ℝ => h (Pi.single c 1)) hc.fderiv

theorem mixed_contDiffOn {U : Set (κ → ℝ)} (hU : IsOpen U)
    {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hf : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (Function.uncurry F) (U ×ˢ univ))
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (Function.uncurry (euclidMixed F J)) (U ×ˢ univ) := by
  induction J with
  | nil => exact hf
  | cons a J ih =>
    have hd := ih.fderiv_of_isOpen (hU.prod isOpen_univ)
      (m := (↑(⊤ : ENat) : WithTop ENat)) (by simp)
    cases a with
    | inl k =>
      apply (hd.clm_apply (g := fun _ => (Pi.single k 1, 0)) contDiffOn_const).congr
      rintro ⟨θ,z⟩ h
      exact mixed_param_eq hU ih θ h.1 z k
    | inr c =>
      apply (hd.clm_apply (g := fun _ => (0, Pi.single c 1)) contDiffOn_const).congr
      rintro ⟨θ,z⟩ h
      exact mixed_space_eq hU ih θ h.1 z c

theorem mixed_continuous {U : Set (κ → ℝ)} {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hF : EuclidParamTest U F) (J : List (κ ⊕ EuclidCoord ι d)) {θ : κ → ℝ}
    (hθ : θ ∈ U) : Continuous (euclidMixed F J θ) := by
  have h := mixed_contDiffOn hF.1 hF.2.1 J
  have hc := h.comp (s := univ) (contDiff_const.prodMk contDiff_id).contDiffOn
    (by intro z _; exact ⟨hθ, trivial⟩)
  exact continuousOn_univ.mp hc.continuousOn

theorem mixed_comp_contDiffOn {U : Set (κ → ℝ)} {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hF : EuclidParamTest U F) {P : (κ → ℝ) → EuclidCoords ι d}
    (hP : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) P U)
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (fun θ => euclidMixed F J θ (P θ)) U :=
  (mixed_contDiffOn hF.1 hF.2.1 J).comp (contDiff_id.contDiffOn.prodMk hP)
    (fun _ hθ => ⟨hθ,trivial⟩)

theorem mixed_comp_coordDeriv {U : Set (κ → ℝ)}
    {F : (κ → ℝ) → EuclidCoords ι d → ℝ} (hF : EuclidParamTest U F)
    {P : (κ → ℝ) → EuclidCoords ι d}
    (hP : ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) P U)
    (J : List (κ ⊕ EuclidCoord ι d)) (k : κ) (θ : κ → ℝ) (hθ : θ ∈ U) :
    Bg.coordDeriv k (fun t => euclidMixed F J t (P t)) θ =
      euclidMixed F (Sum.inl k :: J) θ (P θ) +
        ∑ c, euclidMixed F (Sum.inr c :: J) θ (P θ) *
          Bg.coordDeriv k (fun t => P t c) θ := by
  classical
  let Q := euclidMixed F J
  have hQ := mixed_contDiffOn hF.1 hF.2.1 J
  have hO : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hF.1.prod isOpen_univ
  have hmem : (θ,P θ) ∈ U ×ˢ (univ : Set (EuclidCoords ι d)) := ⟨hθ,trivial⟩
  have hd := (hQ.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hp := (hP.contDiffAt (hF.1.mem_nhds hθ)).differentiableAt (by simp)
  have hG := hd.hasFDerivAt.comp θ ((hasFDerivAt_id θ).prodMk hp.hasFDerivAt)
  let e : κ → ℝ := Pi.single k 1
  let A := fderiv ℝ (Function.uncurry Q) (θ,P θ)
  let v := fderiv ℝ P θ e
  have hv (c : EuclidCoord ι d) : Bg.coordDeriv k (fun t => P t c) θ = v c := by
    have h := (ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp θ hp.hasFDerivAt
    exact congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ => L e) h.fderiv
  have heq : (v : EuclidCoords ι d) = ∑ c, v c • Pi.single c 1 := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  change Bg.coordDeriv k (fun t => Q t (P t)) θ = _
  have hG' : HasFDerivAt (fun t => Q t (P t))
      (A.comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ P θ))) θ := hG
  rw [Bg.coordDeriv, hG'.fderiv]
  change A (e,v) = _
  rw [show (e,v) = (e,0) + (0,v) by simp, map_add]
  rw [euclidMixed, mixed_param_eq hF.1 hQ θ hθ]
  congr 1
  calc
    A (0,v) = A (∑ c, v c • (0, Pi.single c (1 : ℝ))) := by
      congr 1
      let L := ContinuousLinearMap.inr ℝ (κ → ℝ) (EuclidCoords ι d)
      change L v = ∑ c, v c • L (Pi.single c 1)
      simp only [← map_smul, ← map_sum, ← heq]
    _ = ∑ c, v c * A (0,Pi.single c 1) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro c _
      change A (v c • (0,Pi.single c 1)) = _
      rw [map_smul, smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [euclidMixed, mixed_space_eq hF.1 hQ θ hθ, hv]
      exact mul_comm _ _

end

end SigmaModel.ParamMoments


