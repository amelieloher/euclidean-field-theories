module

public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Defs.Euclid.Parameters
public import SigmaModel.Proofs.Stiff.ScaledRemainder.Area
public import SigmaModel.Proofs.Stiff.ScaledRemainder.Calculus

/-!
# The scaled potential for `ScaledRemainder` (P2:L2708–2716)

The part `𝓑` of the potential as a smooth function of the coarse and fine coordinates, its Taylor
terms, the exact splitting of the error into a Taylor remainder and the rest of the area term, and
the derivatives of the error at parameter zero.
-/

public section

open Finset SigmaModel.Stiff SigmaModel.Compact SigmaModel.Pred
open scoped Topology Nat ContDiff

namespace SigmaModel.ScaledRemainder

/-! ## Coordinate partials as directional derivatives -/

section Mixed

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The direction of a parameter or a coordinate in the joint space. -/
@[expose] noncomputable def dirE :
    κ ⊕ EuclidCoord ι d → (κ → ℝ) × EuclidCoords ι d :=
  Sum.elim (fun k => (Pi.single k 1, 0)) (fun c => (0, Pi.single c 1))

theorem euclidMixed_eq_dirs (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    {O : Set ((κ → ℝ) × EuclidCoords ι d)} (hO : IsOpen O)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) O) (L : List (κ ⊕ EuclidCoord ι d))
    {p : (κ → ℝ) × EuclidCoords ι d} (hp : p ∈ O) :
    euclidMixed W L p.1 p.2 = dirs (L.map dirE) (Function.uncurry W) p := by
  induction L generalizing p with
  | nil => rfl
  | cons a L ih =>
    have hd := (differentiableAt_dirs hO hW (L.map dirE) hp).hasFDerivAt
    rw [List.map_cons, dirs_cons]
    cases a with
    | inl k =>
      have he : (fun t => euclidMixed W L t p.2) =ᶠ[𝓝 p.1]
          fun t => dirs (L.map dirE) (Function.uncurry W) (t, p.2) := by
        have h : ∀ᶠ t in 𝓝 p.1, (t, p.2) ∈ O :=
          (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (hO.mem_nhds hp)
        filter_upwards [h] with t ht
        exact ih ht
      have h := hd.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
      simp only [euclidMixed, Bg.coordDeriv]
      rw [he.fderiv_eq]
      exact congrArg (fun A : (κ → ℝ) →L[ℝ] ℝ => A (Pi.single k 1)) h.fderiv
    | inr c =>
      have he : euclidMixed W L p.1 =ᶠ[𝓝 p.2]
          fun z => dirs (L.map dirE) (Function.uncurry W) (p.1, z) := by
        have h : ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ O :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (hO.mem_nhds hp)
        filter_upwards [h] with z hz
        exact ih hz
      have h := hd.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      simp only [euclidMixed, Bg.coordDeriv]
      rw [he.fderiv_eq]
      exact congrArg (fun A : EuclidCoords ι d →L[ℝ] ℝ => A (Pi.single c 1)) h.fderiv

/-- Derivatives along a direction in the coordinates only, expanded over the coordinates. -/
theorem dirs_replicate_coords {O : Set ((κ → ℝ) × EuclidCoords ι d)} (hO : IsOpen O)
    {G : (κ → ℝ) × EuclidCoords ι d → ℝ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G O)
    {w : (κ → ℝ) × EuclidCoords ι d} (hw : w ∈ O) (N : ℕ) (z : EuclidCoords ι d) :
    dirs (List.replicate N (0, z)) G w =
      ∑ cs : Fin N → EuclidCoord ι d, (∏ i, z (cs i)) *
        dirs (List.ofFn fun i => dirE (.inr (cs i))) G w := by
  have hz : ((0, z) : (κ → ℝ) × EuclidCoords ι d) = ∑ c, z c • dirE (.inr c) := by
    refine Prod.ext ?_ ?_
    · simp [dirE, Prod.fst_sum]
    · simp only [dirE, Sum.elim_inr, Prod.snd_sum, Prod.smul_snd]
      exact pi_eq_sum_univ' z
  rw [← List.ofFn_const, ← iteratedFDeriv_eq_dirs hO hG N _ hw, hz]
  rw [(iteratedFDeriv ℝ N G w).map_sum
    (fun (_ : Fin N) (c : EuclidCoord ι d) => z c • dirE (κ := κ) (.inr c))]
  refine sum_congr rfl fun cs _ => ?_
  rw [(iteratedFDeriv ℝ N G w).map_smul_univ, smul_eq_mul, iteratedFDeriv_eq_dirs hO hG N _ hw]

end Mixed

/-! ## The quadratic form in components -/

theorem sum_block_form {X : Type} [Fintype X] {d : ℕ} (M : X → X → ℝ) (y : X × Fin d → ℝ) :
    (∑ i : X × Fin d, ∑ k : X × Fin d, y i * (if i.2 = k.2 then M i.1 k.1 else 0) * y k) =
      ∑ x, ∑ x', M x x' * inner ℝ (euclidSite y x) (euclidSite y x') := by
  have hinner (x x' : X) :
      inner ℝ (euclidSite y x) (euclidSite y x') = ∑ a, y (x, a) * y (x', a) := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun a _ => mul_comm _ _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have h (a : Fin d) :
      (∑ k : X × Fin d, y (x, a) * (if a = k.2 then M x k.1 else 0) * y k) =
        ∑ x', M x x' * (y (x, a) * y (x', a)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x' _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq]
    rw [ite_eq_left (mem_univ a)]
    ring
  simp only [h, hinner, mul_sum]
  rw [sum_comm]

/-! ## The potential in the pole chart -/

variable {g : Grid} {d : ℕ}

/-- The joint space of the coarse and the fine coordinates. -/
abbrev Joint (g : Grid) (d : ℕ) := (g.Y × Fin d → ℝ) × EuclidCoords g.X d

/-- The part `𝓑` as a function of the coarse and the fine coordinates. -/
@[expose] noncomputable def core (D : ConditionalData g d) (p : Joint g d) : ℝ :=
  D.poleCore (coordField p.1) p.2

private theorem coordField_smul {X : Type} (r : ℝ) (θ : X × Fin d → ℝ) :
    coordField (r • θ) = r • coordField θ := rfl

private theorem euclidSite_smul {X : Type} (r : ℝ) (z : EuclidCoords X d) (x : X) :
    euclidSite (r • z) x = r • euclidSite z x := rfl

/-- Smoothness of `𝓑` from the smoothness of the scaled potential. -/
theorem contDiffOn_core (D : ConditionalData g d) (hb : 0 < D.b) (hτ : 0 < D.tests.τ)
    (hτ1 : D.tests.τ < 1) {U : Set (g.Y × Fin d → ℝ)}
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.scaledW) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (core D) {p | (√D.b) • p.1 ∈ U} := by
  set r := √D.b with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have he : core D = fun p : Joint g d =>
      Function.uncurry D.scaledW (r • p.1, r • p.2) / D.b + D.poleW 0 0 -
        (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite p.2 x)‖ ^ 2) / 2) / D.b := by
    funext p
    have h : D.scaledW (r • p.1) (r • p.2) =
        D.b * (D.poleW (coordField p.1) p.2 - D.poleW 0 0) := by
      unfold ConditionalData.scaledW
      dsimp only
      rw [← hr, coordField_smul, inv_smul_smul₀ hr0, inv_smul_smul₀ hr0]
    change D.poleCore (coordField p.1) p.2 = D.scaledW (r • p.1) (r • p.2) / D.b + _ - _
    rw [h, mul_div_cancel_left₀ _ hb.ne', sub_add_cancel, ConditionalData.poleCore, ← sum_div,
      div_div]
  rw [he]
  refine ((ContDiffOn.div_const ?_ _).add contDiffOn_const).sub (ContDiff.contDiffOn ?_)
  · refine hW.comp (ContDiff.contDiffOn ?_) fun p hp => ⟨hp, Set.mem_univ _⟩
    exact (contDiff_fst.const_smul r).prodMk (contDiff_snd.const_smul r)
  · refine (ContDiff.sum fun x _ => ?_).div_const _
    exact (contDiff_areaLog D.trunc hτ hτ1).comp
      ((contDiff_euclidSite x).comp contDiff_snd)

/-- The homogeneous terms are the terms of Taylor's formula. -/
theorem coreTerm_eq (D : ConditionalData g d) {O : Set (Joint g d)} (hO : IsOpen O)
    (h0 : (0 : Joint g d) ∈ O) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (core D) O) (j : ℕ)
    (θ : g.Y × Fin d → ℝ) (y : EuclidCoords g.X d) :
    D.coreTerm j (coordField θ) y = dirs (List.replicate j (θ, y)) (core D) 0 / (j ! : ℝ) := by
  have h : (fun r : ℝ => D.poleCore (r • coordField θ) (r • y)) =
      fun r : ℝ => core D (r • (θ, y)) := rfl
  have h0' : (0 : ℝ) • ((θ, y) : Joint g d) ∈ O := by rwa [zero_smul]
  rw [ConditionalData.coreTerm, h, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_line hO hΦ _ _ h0', zero_smul]

/-- The error of the statement, for a representation by the two terms. -/
@[expose] noncomputable def errFun (D : ConditionalData g d) (θ : g.Y × Fin d → ℝ)
    (y : EuclidCoords g.X d) : ℝ :=
  D.scaledW θ y - ((∑ i, ∑ k, y i * D.stiffness i k * y k) / 2 +
    (∑ i, ∑ k, θ i * D.schurMatrix i k * θ k) / 2 +
    D.b⁻¹ * (D.actionTerms (coordField θ) y).1 + D.b⁻¹ ^ 2 * (D.actionTerms (coordField θ) y).2)

/-- The facts on the Taylor terms which the reflection and the chart identity give. -/
structure PoleTerms (D : ConditionalData g d) : Prop where
  two : ∀ v z, D.coreTerm 2 v z =
    (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (euclidSite z x) (euclidSite z y)) / 2 +
      (∑ Y, ∑ Z, GridSchur g D.φ D.incoming.K Y Z * inner ℝ (v Y) (v Z)) / 2
  odd : ∀ v z, D.coreTerm 1 v z = 0 ∧ D.coreTerm 3 v z = 0 ∧ D.coreTerm 5 v z = 0
  seven : ∀ v z, D.coreTerm 7 v z = 0

/-- The exact splitting of the error. -/
theorem errFun_eq (D : ConditionalData g d) (hb : 0 < D.b) {O : Set (Joint g d)} (hO : IsOpen O)
    (h0 : (0 : Joint g d) ∈ O) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (core D) O) (hT : PoleTerms D)
    (p : Joint g d) :
    errFun D p.1 p.2 =
      D.b * (core D ((√D.b)⁻¹ • p) - taylorPoly 8 (core D) ((√D.b)⁻¹ • p)) +
        ∑ x, areaRest D.trunc D.tests.τ (√D.b)⁻¹ (euclidSite p.2 x) := by
  obtain ⟨θ, y⟩ := p
  set s := (√D.b)⁻¹ with hs
  have hs2 : s ^ 2 = D.b⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hb.le]
  have hzero : D.poleW 0 0 = core D 0 := by
    have h : core D 0 = D.poleCore 0 0 := rfl
    have hc (x : g.X) : cutCoord D.trunc D.tests.τ (euclidSite (0 : EuclidCoords g.X d) x) = 0 := by
      rw [show euclidSite (0 : EuclidCoords g.X d) x = 0 from rfl, cutCoord, smul_zero]
    rw [h, ConditionalData.poleCore]
    simp [hc]
  have hsc : D.scaledW θ y = D.b * (core D (s • (θ, y)) +
      (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (s • euclidSite y x)‖ ^ 2)) / (2 * D.b) -
        core D 0) := by
    have h : D.poleW (s • coordField θ) (s • y) = core D (s • (θ, y)) +
        (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (s • euclidSite y x)‖ ^ 2)) /
          (2 * D.b) := by
      change _ = D.poleCore (s • coordField θ) (s • y) + _
      rw [ConditionalData.poleCore]
      simp only [euclidSite_smul, sub_add_cancel]
    unfold ConditionalData.scaledW
    dsimp only
    rw [← hs, h, hzero]
  have hF (j : ℕ) : dirs (List.replicate j (θ, y)) (core D) 0 / (j ! : ℝ) =
      D.coreTerm j (coordField θ) y := (coreTerm_eq D hO h0 hΦ j θ y).symm
  have hF0 : D.coreTerm 0 (coordField θ) y = core D 0 := by
    rw [← hF]
    simp
  have htay : taylorPoly 8 (core D) (s • (θ, y)) =
      core D 0 + D.b⁻¹ * D.coreTerm 2 (coordField θ) y +
        D.b⁻¹ ^ 2 * D.coreTerm 4 (coordField θ) y +
        D.b⁻¹ ^ 3 * D.coreTerm 6 (coordField θ) y := by
    obtain ⟨h1, h3, h5⟩ := hT.odd (coordField θ) y
    rw [taylorPoly_smul hO hΦ h0]
    simp only [hF, sum_range_succ, sum_range_zero, h1, h3, h5, hT.seven, hF0]
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
    ring
  have hq : (∑ i, ∑ k, y i * D.stiffness i k * y k) / 2 +
      (∑ i, ∑ k, θ i * D.schurMatrix i k * θ k) / 2 = D.coreTerm 2 (coordField θ) y := by
    rw [hT.two]
    congr 2
    · exact sum_block_form _ y
    · exact sum_block_form _ θ
  have harea : (∑ x, areaRest D.trunc D.tests.τ s (euclidSite y x)) =
      (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (s • euclidSite y x)‖ ^ 2)) / 2 +
        D.b⁻¹ * ((∑ x, ‖euclidSite y x‖ ^ 2) / 2) +
        D.b⁻¹ ^ 2 * ((∑ x, ‖euclidSite y x‖ ^ 4) / 4) := by
    simp only [areaRest, sum_add_distrib, ← sum_div, ← mul_sum]
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    ring
  change D.scaledW θ y - _ = D.b * (_ - taylorPoly 8 (core D) (s • (θ, y))) +
    ∑ x, areaRest D.trunc D.tests.τ s (euclidSite y x)
  rw [hq, hsc, htay, harea]
  unfold ConditionalData.actionTerms
  have hb0 := hb.ne'
  field_simp
  ring

/-! ## The derivatives of the error -/

/-- The directions of a mixed list. -/
@[expose] noncomputable def directions (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d)) :
    List (Joint g d) :=
  (J.map Sum.inl ++ C.map Sum.inr).map dirE

theorem length_directions (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d)) :
    (directions J C).length = J.length + C.length := by
  simp [directions]

/-- The rest of the area term, as a function on the joint space. -/
private noncomputable def areaSum (D : ConditionalData g d) (s : ℝ) (p : Joint g d) : ℝ :=
  ∑ x, areaRest D.trunc D.tests.τ s (euclidSite p.2 x)

private theorem contDiff_areaSum (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hτ1 : D.tests.τ < 1) (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (areaSum D s) :=
  ContDiff.sum fun x _ => (contDiff_areaRest D.trunc hτ hτ1 s).comp
    ((contDiff_euclidSite x).comp contDiff_snd)

private theorem dirs_zero (l : List (Joint g d)) : dirs l (0 : Joint g d → ℝ) = 0 := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    funext x
    rw [dirs_cons, ih]
    simp

/-- The area term does not see the coarse field. -/
private theorem dirs_areaSum_param (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hτ1 : D.tests.τ < 1) (s : ℝ) (J : List (g.Y × Fin d)) (hJ : J ≠ []) :
    dirs (directions J []) (areaSum D s) = 0 := by
  obtain ⟨J', k, rfl⟩ := (List.eq_nil_or_concat J).resolve_left hJ
  have h : dirs [dirE (ι := g.X) (d := d) (.inl k)] (areaSum D s) = 0 := by
    funext p
    have hd : Differentiable ℝ fun z : EuclidCoords g.X d =>
        ∑ x, areaRest D.trunc D.tests.τ s (euclidSite z x) :=
      (ContDiff.sum fun x _ => (contDiff_areaRest D.trunc hτ hτ1 s).comp
        (contDiff_euclidSite x)).differentiable (by simp)
    have h := (hd.differentiableAt (x := p.2)).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    change fderiv ℝ (areaSum D s) p (Pi.single k 1, 0) = 0
    refine (congrArg (fun A : Joint g d →L[ℝ] ℝ => A (Pi.single k 1, 0)) h.fderiv).trans ?_
    simp
  have he : directions J' [] ++ [dirE (ι := g.X) (d := d) (.inl k)] =
      directions (J'.concat k) [] := by
    simp [directions]
  rw [← he, dirs_append, h, dirs_zero]

private theorem dirs_areaSum_coord (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hτ1 : D.tests.τ < 1) (s : ℝ) (c : EuclidCoord g.X d) (p : Joint g d) :
    dirs (directions [] [c]) (areaSum D s) p =
      fderiv ℝ (areaRest D.trunc D.tests.τ s) (euclidSite p.2 c.1)
        (EuclideanSpace.single c.2 1) := by
  have hd : Differentiable ℝ fun z : EuclidCoords g.X d =>
      ∑ x, areaRest D.trunc D.tests.τ s (euclidSite z x) :=
    (ContDiff.sum fun x _ => (contDiff_areaRest D.trunc hτ hτ1 s).comp
      (contDiff_euclidSite x)).differentiable (by simp)
  have h := (hd.differentiableAt (x := p.2)).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  change fderiv ℝ (areaSum D s) p (0, Pi.single c 1) = _
  refine (congrArg (fun A : Joint g d →L[ℝ] ℝ => A (0, Pi.single c 1)) h.fderiv).trans ?_
  change fderiv ℝ (fun z => ∑ x, areaRest D.trunc D.tests.τ s (euclidSite z x)) p.2
    (Pi.single c 1) = _
  exact fderiv_sum_site ((contDiff_areaRest D.trunc hτ hτ1 s)) p.2 c

/-- The derivatives of the error at parameter zero are continuous in the coordinates. -/
theorem continuous_euclidJet_errFun (D : ConditionalData g d) (hb : 0 < D.b)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1) {U : Set (g.Y × Fin d → ℝ)} (hU : IsOpen U)
    (hU0 : 0 ∈ U) (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.scaledW) (U ×ˢ Set.univ))
    (hT : PoleTerms D) (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d)) :
    Continuous (euclidJet (errFun D) J C 0) := by
  have hr0 : √D.b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  set s := (√D.b)⁻¹ with hs
  set O : Set (Joint g d) := {p | (√D.b) • p.1 ∈ U} with hOdef
  set O' : Set (Joint g d) := {p | p.1 ∈ U} with hO'def
  have hO : IsOpen O := hU.preimage (continuous_fst.const_smul (√D.b))
  have hO' : IsOpen O' := hU.preimage continuous_fst
  have h0 : (0 : Joint g d) ∈ O := by simpa [hOdef] using hU0
  have hΦ := contDiffOn_core D hb hτ hτ1 hW
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => core D q - taylorPoly 8 (core D) q) O :=
    hΦ.sub (contDiff_taylorPoly hO hΦ h0 8).contDiffOn
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (errFun D)) O' := by
    have he : Function.uncurry (errFun D) = fun p =>
        D.b * (core D (s • p) - taylorPoly 8 (core D) (s • p)) + areaSum D s p :=
      funext fun p => errFun_eq D hb hO h0 hΦ hT p
    rw [he]
    refine (contDiffOn_const.mul (hR.comp (contDiff_const_smul s).contDiffOn
      fun p hp => ?_)).add (contDiff_areaSum D hτ hτ1 s).contDiffOn
    change (√D.b) • (s • p.1) ∈ U
    rwa [hs, smul_inv_smul₀ hr0]
  have hp (y : EuclidCoords g.X d) : ((0, y) : Joint g d) ∈ O' := hU0
  have h1 : euclidJet (errFun D) J C 0 =
      fun y => dirs (directions J C) (Function.uncurry (errFun D)) (0, y) :=
    funext fun y => euclidMixed_eq_dirs (errFun D) hO' hsm _ (hp y)
  rw [h1]
  exact (contDiffOn_dirs hO' hsm _).continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) hp

/-- The derivatives of the error at parameter zero: a Taylor remainder of the corresponding
derivative of `𝓑`, and, for one coordinate, the derivative of the rest of the area term. -/
theorem euclidJet_errFun (D : ConditionalData g d) (hb : 0 < D.b) (hτ : 0 < D.tests.τ)
    (hτ1 : D.tests.τ < 1) {U : Set (g.Y × Fin d → ℝ)} (hU : IsOpen U) (hU0 : 0 ∈ U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.scaledW) (U ×ˢ Set.univ)) (hT : PoleTerms D)
    (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d)) (y : EuclidCoords g.X d) :
    euclidJet (errFun D) J C 0 y =
      D.b * (√D.b)⁻¹ ^ (J.length + C.length) *
        (dirs (directions J C) (core D) (0, (√D.b)⁻¹ • y) -
          taylorPoly (8 - (J.length + C.length)) (dirs (directions J C) (core D))
            (0, (√D.b)⁻¹ • y)) +
      dirs (directions J C)
        (fun p : Joint g d => ∑ x, areaRest D.trunc D.tests.τ (√D.b)⁻¹ (euclidSite p.2 x))
        (0, y) := by
  set s := (√D.b)⁻¹ with hs
  have hr0 : √D.b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  set O : Set (Joint g d) := {p | (√D.b) • p.1 ∈ U} with hOdef
  set O' : Set (Joint g d) := {p | p.1 ∈ U} with hO'def
  have hO : IsOpen O := hU.preimage (continuous_fst.const_smul (√D.b))
  have hO' : IsOpen O' := hU.preimage continuous_fst
  have h0 : (0 : Joint g d) ∈ O := by simpa [hOdef] using hU0
  have hΦ := contDiffOn_core D hb hτ hτ1 hW
  have hscale (p : Joint g d) (hp : p ∈ O') : s • p ∈ O := by
    change (√D.b) • (s • p.1) ∈ U
    rwa [hs, smul_inv_smul₀ hr0]
  set R : Joint g d → ℝ := fun q => core D q - taylorPoly 8 (core D) q with hRdef
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) R O := hΦ.sub (contDiff_taylorPoly hO hΦ h0 8).contDiffOn
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (areaSum D s) O' := (contDiff_areaSum D hτ hτ1 s).contDiffOn
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => D.b * R (s • p)) O' :=
    contDiffOn_const.mul (hR.comp (contDiff_const_smul s).contDiffOn hscale)
  have he : Function.uncurry (errFun D) = fun p => D.b * R (s • p) + areaSum D s p :=
    funext fun p => errFun_eq D hb hO h0 hΦ hT p
  have hp : ((0, y) : Joint g d) ∈ O' := hU0
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (errFun D)) O' := by
    rw [he]
    exact hB.add hA
  have hsp : s • ((0, y) : Joint g d) = (0, s • y) := by rw [Prod.smul_mk, smul_zero]
  have hq : ((0, s • y) : Joint g d) ∈ O := hsp ▸ hscale _ hp
  have h1 : euclidJet (errFun D) J C 0 y =
      dirs (directions J C) (Function.uncurry (errFun D)) (0, y) :=
    euclidMixed_eq_dirs (errFun D) hO' hsm _ hp
  rw [h1, he, dirs_add hO' hB hA _ hp]
  change dirs (directions J C) (fun p => D.b * R (s • p)) (0, y) +
    dirs (directions J C) (areaSum D s) (0, y) = _ + dirs (directions J C) (areaSum D s) (0, y)
  congr 1
  rw [dirs_scale hO hR D.b s _ (hscale _ hp), length_directions, hsp]
  congr 1
  have h2 := dirs_sub hO hΦ (contDiff_taylorPoly hO hΦ h0 8).contDiffOn (directions J C) hq
  rw [hRdef, h2]
  simp only [dirs_taylorPoly hO hΦ h0, length_directions]

/-- The derivatives of the rest of the area term. -/
theorem abs_dirs_area_le (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hτ1 : D.tests.τ < 1) {s K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ u e : Amb d, |fderiv ℝ (areaRest D.trunc D.tests.τ s) u e| ≤
      K * s ^ 6 * (1 + ‖u‖ ^ 2) ^ 4 * ‖e‖)
    (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d))
    (hJC : (J = [] ∧ C.length = 1) ∨ (C = [] ∧ 1 ≤ J.length ∧ J.length ≤ 6))
    (y : EuclidCoords g.X d) :
    |dirs (directions J C)
        (fun p : Joint g d => ∑ x, areaRest D.trunc D.tests.τ s (euclidSite p.2 x)) (0, y)| ≤
      K * s ^ 6 * (C.map fun c => (1 + ‖euclidSite y c.1‖ ^ 2) ^ 4).prod := by
  change |dirs (directions J C) (areaSum D s) (0, y)| ≤ _
  rcases hJC with ⟨rfl, hC⟩ | ⟨rfl, hJ, -⟩
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hC
    rw [dirs_areaSum_coord D hτ hτ1]
    refine (hbound _ _).trans_eq ?_
    simp
  · have hJ' : J ≠ [] := List.ne_nil_of_length_pos hJ
    rw [dirs_areaSum_param D hτ hτ1 s J hJ']
    simp only [Pi.zero_apply, abs_zero, List.map_nil, List.prod_nil, mul_one]
    positivity

end SigmaModel.ScaledRemainder
