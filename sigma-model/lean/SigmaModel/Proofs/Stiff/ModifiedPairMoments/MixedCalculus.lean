module

public import SigmaModel.Proofs.Euclid.Recursion.JetWords
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Mixed coordinate calculus for ModifiedPairMoments, P2:L2679–2693. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.ModifiedPairMoments

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {d : ℕ}

local notation "P" => (κ → ℝ)
local notation "Z" => EuclidCoords ι d
local notation "A" => (κ ⊕ EuclidCoord ι d)

open EuclidRecursion

/-- Mixed partials at a smooth point are the joint derivative on the listed coordinate vectors. -/
theorem mixed_eq_iterated {F : P → Z → ℝ} {p : P × Z}
    (J : List A) (hF : ContDiffAt ℝ (J.length : ℕ) (Function.uncurry F) p) :
    euclidMixed F J p.1 p.2 =
      iteratedFDeriv ℝ J.length (Function.uncurry F) p (fun i => jetDirection (J.get i)) := by
  induction J generalizing p with
  | nil => simp [euclidMixed, Function.uncurry]
  | cons a J ih =>
    let G (q : P × Z) :=
      iteratedFDeriv ℝ J.length (Function.uncurry F) q (fun i => jetDirection (J.get i))
    have hG : Function.uncurry (euclidMixed F J) =ᶠ[𝓝 p] G := by
      filter_upwards [hF.eventually (by simp)] with q hq
      exact ih (hq.of_le (by simp))
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ J.length (Function.uncurry F)) p :=
      hF.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self J.length)
    have hDG : DifferentiableAt ℝ G p :=
      ((ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => jetDirection (J.get i))).differentiableAt
        (x := iteratedFDeriv ℝ J.length (Function.uncurry F) p)).comp p hD
    have hs : fderiv ℝ G p (jetDirection a) =
        iteratedFDeriv ℝ (a :: J).length (Function.uncurry F) p
          (fun i => jetDirection ((a :: J).get i)) := by
      simpa [G, List.get_eq_getElem, Fin.tail_def]
        using (hD.iteratedFDeriv_succ_apply_left' (m :=
          fun i : Fin (J.length+1) => jetDirection ((a :: J).get i))).symm
    rw [← hs]
    cases a with
    | inl k =>
      have he : (fun u => euclidMixed F J u p.2) =ᶠ[𝓝 p.1] fun u => G (u,p.2) :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hG
      rw [euclidMixed, Bg.coordDeriv, he.fderiv_eq]
      have hh := hDG.hasFDerivAt.comp p.1
        ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
      change fderiv ℝ (G ∘ fun u => (id u, p.2)) p.1 _ = _
      rw [hh.fderiv]
      simp [jetDirection]
    | inr c =>
      have he : euclidMixed F J p.1 =ᶠ[𝓝 p.2] fun z => G (p.1,z) :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hG
      rw [euclidMixed, Bg.coordDeriv, he.fderiv_eq]
      have hh := hDG.hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      change fderiv ℝ (G ∘ fun z => (p.1, id z)) p.2 _ = _
      rw [hh.fderiv]
      simp [jetDirection]

/-- The jet of an affine pullback uses the linear part on every direction. -/
theorem iterated_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (b : F) {f : F → ℝ} {x : E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (L x + b)) {m : ℕ} (v : Fin m → E) :
    iteratedFDeriv ℝ m (fun y => f (L y + b)) x v =
      iteratedFDeriv ℝ m f (L x + b) (fun i => L (v i)) := by
  let F := fun y => f (y + b)
  have h : ContDiffAt ℝ (⊤ : ℕ∞) F (L x) :=
    hf.comp (L x) (contDiff_id.add contDiff_const).contDiffAt
  obtain ⟨s, hs, hx, hF⟩ := h.contDiffOn' (m := m) (by simp) (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hF
  have ho : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hF hs.uniqueDiffOn ho.uniqueDiffOn hx
    (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m ho hx, iteratedFDerivWithin_of_isOpen m hs hx] at he
  have he' := congrArg (fun M => M v) he
  change iteratedFDeriv ℝ m (F ∘ L) x v =
    iteratedFDeriv ℝ m f (L x + b) (fun i => L (v i))
  rw [he', iteratedFDeriv_comp_add_right]
  rfl

/-- Mixed coordinate differentiation is additive at a jointly smooth point. -/
theorem mixed_add {F G : P → Z → ℝ} {θ : P} {z : Z} (J : List A)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (θ,z))
    (hG : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry G) (θ,z)) :
    euclidMixed (fun u x => F u x + G u x) J θ z =
      euclidMixed F J θ z + euclidMixed G J θ z := by
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun u x => F u x + G u x)) (θ,z) :=
    hF.add hG
  rw [mixed_eq_iterated J (p := (θ,z)) (hs.of_le (by simp)),
    mixed_eq_iterated J (p := (θ,z)) (hF.of_le (by simp)),
    mixed_eq_iterated J (p := (θ,z)) (hG.of_le (by simp))]
  have h := fun_iteratedFDeriv_add_apply (i := J.length)
    (hF.of_le (by simp)) (hG.of_le (by simp))
  exact congrArg (fun M => M (fun i => jetDirection (J.get i))) h

section Interpolation

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Drop the interpolation coordinate, keeping every common increment. -/
@[expose] def increments : (Option K → ℝ) →L[ℝ] (K → ℝ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (some k)

omit [Fintype K] [DecidableEq K] in
@[simp] theorem increments_apply (s : Option K → ℝ) (k : K) :
    increments s k = s (some k) := rfl

/-- Affine interpolation in a separate coordinate. -/
@[expose] def blend (F₀ F₁ : (K → ℝ) → Z → ℝ) (θ : Option K → ℝ) (z : Z) : ℝ :=
  (1 - θ none) * F₀ (increments θ) z + θ none * F₁ (increments θ) z

private def slice : ((K → ℝ) × Z) →L[ℝ] ((Option K → ℝ) × Z) :=
  (ContinuousLinearMap.pi fun k => k.elim 0 fun i => ContinuousLinearMap.proj i).prodMap
    (ContinuousLinearMap.id ℝ Z)

private def sliceOffset (t : ℝ) : (Option K → ℝ) × Z := (Pi.single none t, 0)

omit [Fintype ι] [DecidableEq ι] [Fintype K] in
private theorem slice_base (θ : Option K → ℝ) (z : Z) :
    slice (increments θ,z) + sliceOffset (θ none) = (θ,z) := by
  apply Prod.ext
  · funext k
    cases k <;> simp [slice, sliceOffset]
  · change z + 0 = z
    exact add_zero z

omit [Fintype ι] [Fintype K] in
private theorem slice_coord (a : K ⊕ EuclidCoord ι d) :
    slice (K := K) (ι := ι) (d := d) (jetDirection a) =
      jetDirection (Sum.map some id a) := by
  cases a with
  | inl k =>
    apply Prod.ext
    · funext j
      cases j <;> simp [slice, jetDirection, Pi.single_apply]
    · rfl
  | inr c =>
    apply Prod.ext
    · funext j
      cases j <;> simp [slice, jetDirection]
    · rfl

/-- Unmarked derivatives can be computed on any fixed interpolation slice. -/
theorem mixed_on_slice {F : (Option K → ℝ) → Z → ℝ} {θ : Option K → ℝ} {z : Z}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (θ,z))
    (J : List (K ⊕ EuclidCoord ι d)) :
    euclidMixed F (J.map (Sum.map some id)) θ z =
      euclidMixed (fun u x => F (Option.elim' (θ none) u) x) J (increments θ) z := by
  let t := θ none
  let G := fun (u : K → ℝ) (x : Z) => F (Option.elim' t u) x
  let B := slice (K := K) (ι := ι) (d := d)
  have hb : B (increments θ,z) + sliceOffset t = (θ,z) := slice_base θ z
  have hc : Function.uncurry G = fun q => Function.uncurry F (B q + sliceOffset t) := by
    funext q
    change F (Option.elim' t q.1) q.2 = F (B q + sliceOffset t).1 (q.2 + 0)
    rw [add_zero]
    apply congrArg (fun u => F u q.2)
    funext k
    cases k <;> simp [B, slice, sliceOffset]
  have hG : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry G) (increments θ,z) := by
    rw [hc]
    have ho : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F)
        (B (increments θ,z) + sliceOffset t) := hb ▸ hF
    have hi : ContDiff ℝ (⊤ : ℕ∞) (fun q => B q + sliceOffset t) :=
      B.contDiff.add contDiff_const
    exact ho.comp (increments θ,z) hi.contDiffAt
  change _ = euclidMixed G J _ _
  rw [mixed_eq_iterated _ (p := (θ,z)) (hF.of_le (by simp)),
    mixed_eq_iterated _ (p := (increments θ,z)) (hG.of_le (by simp)), hc,
    iterated_affine B (sliceOffset t) (hb ▸ hF), hb]
  simp only [B, slice_coord]
  have word_eval (L : List (Option K ⊕ EuclidCoord ι d)) :
      Bg.RotationWords.directionWord (L.map jetDirection) (Function.uncurry F) (θ,z) =
        iteratedFDeriv ℝ L.length (Function.uncurry F) (θ,z)
          (fun i => jetDirection (L.get i)) := by
    have h := directionWord_ofFn_at L.length (fun i => jetDirection (L.get i))
      (Function.uncurry F) (θ,z) (hF.of_le (by simp))
    have he : List.ofFn (fun i => jetDirection (L.get i)) = L.map jetDirection := by
      change List.ofFn (jetDirection ∘ L.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    rwa [he] at h
  rw [← word_eval, List.map_map]
  have h := directionWord_ofFn_at J.length
    (fun i => jetDirection (Sum.map some id (J.get i))) (Function.uncurry F) (θ,z)
    (hF.of_le (by simp))
  have he : List.ofFn (fun i => jetDirection (Sum.map some id (J.get i))) =
      J.map (jetDirection ∘ Sum.map some id) := by
    change List.ofFn ((jetDirection ∘ Sum.map some id) ∘ J.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rwa [he] at h

/-- Scaling a family by a constant scales every mixed derivative. -/
theorem mixed_scale {F : P → Z → ℝ} {θ : P} {z : Z}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (θ,z)) (s : ℝ) (J : List A) :
    euclidMixed (fun u x => s * F u x) J θ z = s * euclidMixed F J θ z := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun u x => s * F u x)) (θ,z) :=
    hF.const_smul s
  rw [mixed_eq_iterated _ (p := (θ,z)) (h.of_le (by simp)),
    mixed_eq_iterated _ (p := (θ,z)) (hF.of_le (by simp))]
  have hs := iteratedFDeriv_const_smul_apply' (a := s) (i := J.length)
    (hF.of_le (by simp))
  exact congrArg (fun M => M (fun i => jetDirection (J.get i))) hs

end Interpolation

section Blend

variable {K : Type} [Fintype K] [DecidableEq K]

omit [DecidableEq K] [DecidableEq ι] in
theorem blend_smooth {F₀ F₁ : (K → ℝ) → Z → ℝ}
    {θ : Option K → ℝ} {z : Z}
    (h₀ : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F₀) (increments θ,z))
    (h₁ : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F₁) (increments θ,z)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (blend F₀ F₁)) (θ,z) := by
  let B := (increments (K := K)).prodMap (ContinuousLinearMap.id ℝ Z)
  have h (F : (K → ℝ) → Z → ℝ)
      (hf : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (increments θ,z)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (Option K → ℝ) × Z => F (increments p.1) p.2)
        (θ,z) :=
    hf.comp (θ,z) B.contDiff.contDiffAt
  have ht : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (Option K → ℝ) × Z => p.1 none) (θ,z) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option K => ℝ) none).contDiff.contDiffAt.comp
      _ contDiff_fst.contDiffAt
  exact ((contDiffAt_const.sub ht).mul (h F₀ h₀)).add (ht.mul (h F₁ h₁))

/-- Unmarked derivatives of an affine interpolation are the corresponding interpolated jets. -/
theorem mixed_blend {F₀ F₁ : (K → ℝ) → Z → ℝ} {θ : Option K → ℝ} {z : Z}
    (J : List (K ⊕ EuclidCoord ι d))
    (h₀ : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F₀) (increments θ,z))
    (h₁ : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F₁) (increments θ,z)) :
    euclidMixed (blend F₀ F₁) (J.map (Sum.map some id)) θ z =
      (1 - θ none) * euclidMixed F₀ J (increments θ) z +
      θ none * euclidMixed F₁ J (increments θ) z := by
  rw [mixed_on_slice (blend_smooth h₀ h₁)]
  have he : (fun u x => blend F₀ F₁ (Option.elim' (θ none) u) x) =
      fun u x => (1 - θ none) * F₀ u x + θ none * F₁ u x := rfl
  have ha : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun u x => (1 - θ none) * F₀ u x)) (increments θ,z) :=
    h₀.const_smul (1 - θ none)
  have hb : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun u x => θ none * F₁ u x)) (increments θ,z) :=
    h₁.const_smul (θ none)
  rw [he, mixed_add J ha hb, mixed_scale h₀, mixed_scale h₁]

private theorem affine_mark {θ : Option K → ℝ} {F G : (K → ℝ) → ℝ}
    (hA : DifferentiableAt ℝ F (increments θ)) (hB : DifferentiableAt ℝ G (increments θ)) :
    Bg.coordDeriv none (fun u => (1 - u none) * F (increments u) + u none * G (increments u)) θ =
      G (increments θ) - F (increments θ) := by
  have hts := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option K => ℝ) none).hasFDerivAt
    (x := θ)
  have ha := hA.hasFDerivAt.comp θ (increments (K := K)).hasFDerivAt
  have hb := hB.hasFDerivAt.comp θ (increments (K := K)).hasFDerivAt
  have he : increments (Pi.single none (1 : ℝ)) = (0 : K → ℝ) := by ext k; simp
  have h := (((hasFDerivAt_const (1 : ℝ) θ).sub hts).mul ha).add (hts.mul hb)
  unfold Bg.coordDeriv
  have hf : HasFDerivAt
      (fun u => (1 - u none) * F (increments u) + u none * G (increments u)) _ θ := h
  rw [hf.fderiv]
  simp [he]
  ring

/-- One marked derivative of an affine interpolation is the difference of the endpoint jets. -/
theorem mixed_blend_mark {F₀ F₁ : (K → ℝ) → Z → ℝ} {θ : Option K → ℝ} {z : Z}
    {U : Set (K → ℝ)} (hU : IsOpen U) (hθ : increments θ ∈ U)
    (J : List (K ⊕ EuclidCoord ι d))
    (h₀ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F₀) (U ×ˢ Set.univ))
    (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F₁) (U ×ˢ Set.univ)) :
    euclidMixed (blend F₀ F₁) (Sum.inl none :: J.map (Sum.map some id)) θ z =
      euclidMixed F₁ J (increments θ) z - euclidMixed F₀ J (increments θ) z := by
  have hs (u : K → ℝ) (hu : u ∈ U) :=
    (hU.prod isOpen_univ).mem_nhds (show (u,z) ∈ U ×ˢ Set.univ from ⟨hu, trivial⟩)
  have he : (fun u => euclidMixed (blend F₀ F₁) (J.map (Sum.map some id)) u z)
      =ᶠ[𝓝 θ] fun u => (1-u none) * euclidMixed F₀ J (increments u) z +
        u none * euclidMixed F₁ J (increments u) z := by
    filter_upwards [((hU.preimage increments.continuous).mem_nhds hθ)] with u hu
    exact mixed_blend J (h₀.contDiffAt (hs _ hu)) (h₁.contDiffAt (hs _ hu))
  have hd (F : (K → ℝ) → Z → ℝ)
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ Set.univ)) :
      DifferentiableAt ℝ (fun u => euclidMixed F J u z) (increments θ) := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun u : K → ℝ => (u,z)) :=
      contDiff_id.prodMk contDiff_const
    exact (((EuclidRecursion.mixed_smooth hU hf J).contDiffAt (hs _ hθ)).comp
      (increments θ) hc.contDiffAt).differentiableAt (by simp)
  rw [euclidMixed, Bg.coordDeriv, he.fderiv_eq]
  exact affine_mark (hd _ h₀) (hd _ h₁)

end Blend

/-- Evaluation of a directional word with directions enumerated by a list. -/
theorem directionWord_get {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Type*} (J : List T) (v : T → E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ (J.length : ℕ) f x) :
    Bg.RotationWords.directionWord (J.map v) f x =
      iteratedFDeriv ℝ J.length f x (fun i => v (J.get i)) := by
  have h := directionWord_ofFn_at J.length (fun i => v (J.get i)) f x hf
  have he : List.ofFn (fun i => v (J.get i)) = J.map v := by
    change List.ofFn (v ∘ J.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rwa [he] at h

end SigmaModel.ModifiedPairMoments
