module

public import SigmaModel.Proofs.Lift.SourceExpansion.VelocityPolynomials
public import SigmaModel.Proofs.Lift.SourceExpansion.InverseChartJets

/-!
# Rotation in the physical fixed-pole coordinates (L4028–L4032)

The quadratic and quartic model uses the projection of each spin at the common
pole. Its differential along the common-chart velocity is the projected physical
rotation field.
-/

public section

open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.LiftSource

open Bg LiftFlatScore Tools MvPolynomial

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

/-- The coordinates of the polynomial model, keeping the supplied output array. -/
@[expose] def modelCoords (e : Sph n) (g : ℝ) (parent : X → Y) (p : Coords X Y n) :
    JointLabel X Y n → ℝ :=
  Sum.elim (fun i => (g⁻¹ • projection e ((graphRead e g parent p).1 i.1) : Amb n) i.2) p.1

/-- The rotation velocity in the coordinates of the polynomial model. -/
@[expose] def modelField (e : Sph n) (g : ℝ) (A : Amb n →L[ℝ] Amb n)
    (P : X → ℝ) (B : Y → ℝ) (q : (X → Amb n) × (Y → Amb n)) :
    JointLabel X Y n → ℝ :=
  Sum.elim (fun i => (g⁻¹ • projection e (P i.1 • A (q.1 i.1)) : Amb n) i.2)
    (fun i => (g⁻¹ • projection e (B i.1 • A (q.2 i.1)) : Amb n) i.2)

/-- The derivative of the model coordinates in the common chart. -/
theorem modelCoords_deriv_field (e : Sph n) {g : ℝ} (hg : g ≠ 0) (parent : X → Y)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (P : X → ℝ) (B : Y → ℝ)
    (p : Coords X Y n) (hu : ∀ y, |g| * ‖tangentAt e y p.1‖ < 1)
    (hv : ∀ x, |g| * ‖tangentAt e x p.2‖ < 1) :
    DifferentiableAt ℝ (modelCoords e g parent) p ∧
      fderiv ℝ (modelCoords e g parent) p (coordField e g parent A P B p) =
        modelField e g A P B (graphRead e g parent p) := by
  obtain ⟨hQ, hfield⟩ := graphRead_deriv_field e hg parent A hA P B p hu hv
  let Q := graphRead e g parent
  let v := coordField e g parent A P B p
  let f := modelCoords e g parent
  have hInput (i : X × Fin n) : HasFDerivAt (fun t => f t (Sum.inl i))
      ((g⁻¹ • ((EuclideanSpace.proj i.2).comp (projection e))).comp
        (((ContinuousLinearMap.proj i.1).comp (fst ℝ _ _)).comp (fderiv ℝ Q p))) p := by
    let T : ((X → Amb n) × (Y → Amb n)) →L[ℝ] Amb n :=
      (ContinuousLinearMap.proj i.1).comp (fst ℝ _ _)
    let L : Amb n →L[ℝ] ℝ := g⁻¹ • ((EuclideanSpace.proj i.2).comp (projection e))
    exact L.hasFDerivAt.comp p (T.hasFDerivAt.comp p hQ.hasFDerivAt)
  have hOutput (i : Y × Fin n) : HasFDerivAt (fun t => f t (Sum.inr i))
      ((ContinuousLinearMap.proj i).comp (fst ℝ _ _)) p := by
    let L : Coords X Y n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (fst ℝ _ _)
    exact L.hasFDerivAt
  have hd : DifferentiableAt ℝ f p := differentiableAt_pi.mpr fun i => by
    cases i with
    | inl i => exact (hInput i).differentiableAt
    | inr i => exact (hOutput i).differentiableAt
  refine ⟨hd, ?_⟩
  funext i
  cases i with
  | inl i =>
    have h := (ContinuousLinearMap.proj (R := ℝ) (Sum.inl i : JointLabel X Y n)).hasFDerivAt.comp
      p hd.hasFDerivAt
    have he := DFunLike.congr_fun (h.unique (hInput i)) v
    change (fderiv ℝ f p v) (Sum.inl i) = _ at he
    rw [he]
    simp only [comp_apply, smul_apply]
    change (g⁻¹ • (projection e (((fderiv ℝ Q p) v).1 i.1)) : Amb n) i.2 = _
    rw [show fderiv ℝ Q p v = physicalField A P B (Q p) from hfield]
    rfl
  | inr i =>
    have h := (ContinuousLinearMap.proj (R := ℝ) (Sum.inr i : JointLabel X Y n)).hasFDerivAt.comp
      p hd.hasFDerivAt
    have he := DFunLike.congr_fun (h.unique (hOutput i)) v
    change (fderiv ℝ f p v) (Sum.inr i) = v.1 i at he
    rw [he]
    simp [v, coordField, modelField, physicalField, SpinOutput.project_coe]

private theorem tangentRead_tangent (e : Sph n) (g : ℝ) (u z : Amb n)
    (hu : inner ℝ (e : Amb n) u = 0) (hz : inner ℝ (e : Amb n) z = 0) :
    inner ℝ (e : Amb n) (LiftFlat.tangentRead (g ^ 2) u z) = 0 := by
  simp [LiftFlat.tangentRead, inner_add_right, real_inner_smul_right, hu, hz]

private theorem projection_graphPoint (e : Sph n) (g : ℝ) (u : Amb n)
    (hu : inner ℝ (e : Amb n) u = 0) :
    projection e (graphPoint e g u) = g • u := by
  have he : projection e (e : Amb n) = 0 := by simp [projection_apply, spinProj]
  have hU : projection e u = u := by simp [projection_apply, spinProj, hu]
  simp [graphPoint, map_add, map_smul, he, hU]

/-- The common chart has the physical fixed-pole graph form on the small box. -/
theorem graphRead_flat (e : Sph n) (g : ℝ) (parent : X → Y) (p : Coords X Y n) (x : X)
    (hu : |g| * ‖projection e (siteVector (parent x) p.1)‖ ≤ 1 / 4)
    (hv : |g| * ‖projection e (siteVector x p.2)‖ ≤ 1 / 4) :
    (graphRead e g parent p).1 x =
      graphPoint e g (LiftFlat.tangentRead (g ^ 2)
        (projection e (siteVector (parent x) p.1)) (projection e (siteVector x p.2))) := by
  rw [graphRead]
  change (jointGraph e g (localCoords e parent x p)).2 = _
  have he : (jointGraph e g (localCoords e parent x p)).2 =
      LiftFlatProof.commonPoint (e, g • siteVector (parent x) p.1, g • siteVector x p.2) := by
    rw [commonPoint_eq_graphPoint]
    simp only [jointGraph, localCoords, tangentAt, prod_apply, comp_apply, SpinOutput.project_coe]
    rfl
  rw [he]
  exact commonPoint_eq_flatGraph e g _ _ hu hv

/-- The model and flattened coordinates agree as germs at every small point. -/
theorem modelCoords_eq_flatRead (e : Sph n) {g : ℝ} (hg : g ≠ 0) (parent : X → Y)
    (p : Coords X Y n)
    (hu : ∀ y, |g| * ‖projection e (siteVector y p.1)‖ < 1 / 4)
    (hv : ∀ x, |g| * ‖projection e (siteVector x p.2)‖ < 1 / 4) :
    modelCoords e g parent =ᶠ[𝓝 p] flatRead e g parent := by
  have hU (y : Y) : ∀ᶠ t : Coords X Y n in 𝓝 p,
      |g| * ‖projection e (siteVector y t.1)‖ ≤ 1 / 4 := by
    have hc : Continuous (fun t : Coords X Y n => |g| * ‖projection e (siteVector y t.1)‖) :=
      continuous_const.mul ((projection e).continuous.comp ((siteVector y).continuous.comp
        continuous_fst)).norm
    exact (hc.continuousAt.eventually_lt continuousAt_const (hu y)).mono fun _ h => h.le
  have hV (x : X) : ∀ᶠ t : Coords X Y n in 𝓝 p,
      |g| * ‖projection e (siteVector x t.2)‖ ≤ 1 / 4 := by
    have hc : Continuous (fun t : Coords X Y n => |g| * ‖projection e (siteVector x t.2)‖) :=
      continuous_const.mul ((projection e).continuous.comp ((siteVector x).continuous.comp
        continuous_snd)).norm
    exact (hc.continuousAt.eventually_lt continuousAt_const (hv x)).mono fun _ h => h.le
  filter_upwards [Filter.eventually_all.mpr hU, Filter.eventually_all.mpr hV] with t ht ht'
  funext i
  cases i with
  | inr i => rfl
  | inl i =>
    change ((g⁻¹ • projection e ((graphRead e g parent t).1 i.1) : Amb n) i.2) =
      LiftFlat.tangentRead (g ^ 2) (projection e (siteVector (parent i.1) t.1))
        (projection e (siteVector i.1 t.2)) i.2
    rw [graphRead_flat e g parent t i.1 (ht _) (ht' _),
      projection_graphPoint _ _ _ (tangentRead_tangent _ _ _ _
        (inner_projection _ _) (inner_projection _ _)), smul_smul, inv_mul_cancel₀ hg, one_smul]

private def siteCoordsLinear (s : X ⊕ Y) : (JointLabel X Y n → ℝ) →L[ℝ] Amb n :=
  ∑ j : Fin n, (ContinuousLinearMap.proj (siteLabel s j)).smulRight (EuclideanSpace.single j 1)

omit [Fintype X] [Fintype Y] in
private theorem siteCoordsLinear_apply (s : X ⊕ Y) (z : JointLabel X Y n → ℝ) :
    siteCoordsLinear s z = siteCoords z s := by
  classical
  ext j
  simp [siteCoordsLinear, siteCoords, Pi.single_apply]

private theorem siteCoordsLinear_norm (s : X ⊕ Y) : ‖siteCoordsLinear (n := n) s‖ ≤ n := by
  apply opNorm_le_bound _ (by positivity)
  intro z
  simp only [siteCoordsLinear, sum_apply, smulRight_apply, ContinuousLinearMap.proj_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin n, ‖z‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa [norm_smul] using norm_le_pi_norm z (siteLabel s j)
    _ = _ := by simp [nsmul_eq_mul]

private theorem siteCoords_flat_fine (e : Sph n) (g : ℝ) (parent : X → Y)
    (p : Coords X Y n) (x : X) :
    siteCoords (flatRead e g parent p) (Sum.inl x) =
      LiftFlat.tangentRead (g ^ 2) (projection e (siteVector (parent x) p.1))
        (projection e (siteVector x p.2)) := by
  ext j
  rfl

private theorem siteCoords_model_coarse (e : Sph n) (g : ℝ) (parent : X → Y)
    (p : Coords X Y n) (y : Y) :
    siteCoords (modelCoords e g parent p) (Sum.inr y) = siteVector y p.1 := by
  ext j
  rw [siteVector_apply]
  rfl

private theorem graphRead_model_graph (e : Sph n) {g : ℝ} (hg : g ≠ 0) (parent : X → Y)
    (p : Coords X Y n)
    (hu : ∀ y, |g| * ‖projection e (siteVector y p.1)‖ < 1 / 4)
    (hv : ∀ x, |g| * ‖projection e (siteVector x p.2)‖ < 1 / 4) (s : X ⊕ Y) :
    ∀ᶠ t in 𝓝 p, (Sum.elim (graphRead e g parent t).1 (graphRead e g parent t).2) s =
      graphPoint e g (projection e (siteCoords (modelCoords e g parent t) s)) := by
  cases s with
  | inr y =>
    exact Eventually.of_forall fun t => by
      rw [siteCoords_model_coarse]
      rfl
  | inl x =>
    have hU : ∀ᶠ t : Coords X Y n in 𝓝 p,
        |g| * ‖projection e (siteVector (parent x) t.1)‖ < 1 / 4 :=
      (continuous_const.mul ((projection e).continuous.comp ((siteVector (parent x)).continuous.comp
        continuous_fst)).norm).continuousAt.eventually_lt continuousAt_const (hu _)
    have hV : ∀ᶠ t : Coords X Y n in 𝓝 p,
        |g| * ‖projection e (siteVector x t.2)‖ < 1 / 4 :=
      (continuous_const.mul ((projection e).continuous.comp ((siteVector x).continuous.comp
        continuous_snd)).norm).continuousAt.eventually_lt continuousAt_const (hv _)
    filter_upwards [hU, hV, modelCoords_eq_flatRead e hg parent p hu hv] with t ht hu' he
    rw [he, siteCoords_flat_fine]
    change (graphRead e g parent t).1 x = _
    rw [graphRead_flat e g parent t x ht.le hu'.le]
    rw [show projection e (LiftFlat.tangentRead (g ^ 2)
        (projection e (siteVector (parent x) t.1)) (projection e (siteVector x t.2))) = _ by
      rw [projection_apply, spinProj, tangentRead_tangent _ _ _ _
        (inner_projection _ _) (inner_projection _ _), zero_smul, sub_zero]]

omit [Fintype X] [Fintype Y] in
private theorem modelField_graph_formula (e : Sph n) {g : ℝ} (hg : g ≠ 0)
    (A : Amb n →L[ℝ] Amb n) (P : X → ℝ) (B : Y → ℝ)
    (q : (X → Amb n) × (Y → Amb n)) (r : JointLabel X Y n → ℝ) (i : JointLabel X Y n)
    (hq : Sum.elim q.1 q.2 (labelSite i) =
      graphPoint e g (projection e (siteCoords r (labelSite i)))) :
    let ρ := Sum.elim P B
    let u := projection e (siteCoords r (labelSite i))
    modelField e g A P B q i -
        (g⁻¹ * (velocity₀ e A ρ i).eval r + (velocity₁ e A ρ i).eval r +
          g * (velocity₂ e A ρ i).eval r) =
      (g⁻¹ * ρ (labelSite i) * projection e (A e) (labelComponent i)) *
        (Real.sqrt (1 - g ^ 2 * ‖u‖ ^ 2) - 1 + g ^ 2 * ‖u‖ ^ 2 / 2) := by
  intro ρ u
  have hf : modelField e g A P B q i =
      (g⁻¹ • projection e (ρ (labelSite i) • A (Sum.elim q.1 q.2 (labelSite i))) :
        Amb n) (labelComponent i) := by cases i <;> rfl
  rw [hf, hq]
  simp only [velocity₀, velocity₁, velocity₂, eval_C, eval_mul, linearCoord_eval, radiusPoly_eval,
    comp_apply]
  change _ = (g⁻¹ * ρ (labelSite i) * projection e (A e) (labelComponent i)) *
    (height g u - 1 + g ^ 2 * ‖u‖ ^ 2 / 2)
  simp only [graphPoint, map_add, map_smul, smul_add, smul_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp [u]
  field_simp
  ring

/-- After the constant, linear and quadratic rotation terms, the remaining
velocity is of order g cubed through two scaled derivatives. -/
theorem modelField_expansion (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (e : Sph n)
        (g : ℝ) (parent : X → Y) (A : Amb n →L[ℝ] Amb n)
        (P : X → ℝ) (B : Y → ℝ) (p : Coords X Y n) (R M : ℝ),
        0 < g → 1 ≤ R → 0 ≤ M → ‖A‖ ≤ 1 →
        g * ((n + 1 : ℝ) * R) ≤ 1 / 2 →
        (∀ x, |P x| ≤ M) → (∀ y, |B y| ≤ M) →
        (∀ y, g * ‖projection e (siteVector y p.1)‖ < 1 / 4) →
        (∀ x, g * ‖projection e (siteVector x p.2)‖ < 1 / 4) →
        JetAt 2 (modelCoords e g parent) p R →
        ∀ i : JointLabel X Y n,
          let r := modelCoords e g parent
          let ρ := Sum.elim P B
          JetAt 2 (fun t => modelField e g A P B (graphRead e g parent t) i -
              (g⁻¹ * (velocity₀ e A ρ i).eval (r t) + (velocity₁ e A ρ i).eval (r t) +
                g * (velocity₂ e A ρ i).eval (r t))) p
            (C * M * g ^ 3 * R ^ 4) := by
  obtain ⟨C, hC, hheight⟩ := height_jets 2
  refine ⟨C ^ 2 * 4 * (n + 1 : ℝ) ^ 4, by
    have hn : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (by norm_num)) (one_le_pow₀ hn), ?_⟩
  intro X Y _ _ e g parent A P B p R M hg hR hM hA hsmall hP hB hu hv hr i r ρ
  let s := labelSite i
  let u := fun t => projection e (siteCoords (r t) s)
  let H := (n + 1 : ℝ) * R
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hR
  let L := (projection e).comp (siteCoordsLinear (n := n) s)
  have hL : ‖L‖ ≤ n + 1 := ((opNorm_comp_le _ _).trans
    (mul_le_mul (projection_norm e) (siteCoordsLinear_norm s) (norm_nonneg _) zero_le_one)).trans
    (by linarith)
  have huj : JetAt 2 u p H := by
    have hh := (hr.map L).mono (mul_le_mul_of_nonneg_right hL hr.nonneg)
    refine hh.congr (Eventually.of_forall fun t => ?_)
    change projection e (siteCoords (r t) s) = projection e (siteCoordsLinear s (r t))
    rw [siteCoordsLinear_apply]
  have hh := (hheight u p H g hH (by simpa [abs_of_pos hg] using hsmall) huj).2.2
  have hnear := graphRead_model_graph e hg.ne' parent p
    (fun y => by simpa [abs_of_pos hg] using hu y)
    (fun x => by simpa [abs_of_pos hg] using hv x) s
  let c := g⁻¹ * ρ s * projection e (A e) (labelComponent i)
  have hc : |projection e (A e) (labelComponent i)| ≤ 1 := by
    refine (PiLp.norm_apply_le (projection e (A e) : Amb n) (labelComponent i)).trans ?_
    have he := (A.le_opNorm (e : Amb n)).trans (by simpa using hA)
    exact ((projection e).le_opNorm _).trans
      ((mul_le_mul (projection_norm e) he (norm_nonneg _) zero_le_one).trans_eq (by norm_num))
  have hρ (s : X ⊕ Y) : |ρ s| ≤ M := by cases s with | inl x => exact hP x | inr y => exact hB y
  have hc' : ‖c‖ ≤ g⁻¹ * M := by
    dsimp only [c]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hg.le)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ s) (by positivity))
      (abs_nonneg _)).trans (mul_le_of_le_one_right (by positivity) hc)
  have hj := (hh.smul c).congr (hnear.mono fun t ht => by
    simpa only [smul_eq_mul] using modelField_graph_formula e hg.ne' A P B _ (r t) i ht)
  refine hj.mono ?_
  calc
    _ ≤ g⁻¹ * M * (C ^ 2 * 2 ^ (2 : ℕ) * g ^ 4 * H ^ 4) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by dsimp [H]; field_simp; ring

end
end SigmaModel.LiftSource
