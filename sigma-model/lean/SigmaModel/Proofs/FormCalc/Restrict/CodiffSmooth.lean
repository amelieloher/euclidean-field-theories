module

public import SigmaModel.Proofs.FormCalc.Restrict.Potential
public import SigmaModel.Proofs.FormCalc.Restrict.Exterior

/-! The smooth codifferential after freezing exterior spins (L4836–L4840). -/

public section

open MeasureTheory ContinuousAlternatingMap
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Restrict

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ} (R : Region n t w)

namespace Region

/-- Keep only the derivatives at the child sites. -/
@[expose] def insideSpeed (sp : R.Q → ℝ) (x : R.Q) : ℝ :=
  if x.val ∈ R.Y then sp x else 0

private theorem L_ambFrame (q : Config R.Q n) (u : R.Y → Amb n) (b : R.Y × Fin n) :
    R.L (ambFrame u b) = ambFrame (R.E q u) (R.s b.1,b.2) := by
  classical
  let : DecidableEq R.Y := Classical.decEq _
  let : DecidableEq R.Q := Classical.decEq _
  funext x
  by_cases hx : x.val ∈ R.Y
  · let y : R.Y := ⟨x.val,hx⟩
    have he : R.s y = x := Subtype.ext rfl
    rw [← he]
    have hL (v : R.Y → Amb n) : R.L v (R.s y) = v y := by simp [L,s,y.property]
    rw [hL]
    by_cases hy : y = b.1
    · rw [hy]
      simp [ambFrame,R.E_at]
    · unfold ambFrame
      rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne (R.s_injective.ne hy)]
  · have hne : x ≠ R.s b.1 := fun h => hx (h ▸ b.1.property)
    simp only [L, ContinuousLinearMap.pi_apply, dite_eq_right hx, zero_apply, ambFrame]
    exact (Pi.single_eq_of_ne (M := fun _ : R.Q => Amb n) hne _).symm

/-- Pull a smooth ambient form back along the affine child inclusion. -/
noncomputable def pull (q : Config R.Q n) (a : Smooth 𝕜 R.Q n p) : Smooth 𝕜 R.Y n p where
  toFun u := (a.toFun (R.E q u)).compContinuousLinearMap R.L
  smooth :=
    (compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p) R.L).contDiff.comp
      (a.smooth.comp (R.L.contDiff.add contDiff_const))

theorem pull_coeff (q : Config R.Q n) (a : Smooth 𝕜 R.Q n p) (I : Idx R.Y n p) :
    (R.pull q a).coeff I = a.coeff (idx R.s I) ∘ R.E q := by
  funext u
  change a.toFun (R.E q u) (fun k => R.L (ambFrame u (I k))) =
    a.toFun (R.E q u) (fun k => ambFrame (R.E q u) (idx R.s I k))
  apply congrArg (a.toFun (R.E q u))
  funext k
  exact R.L_ambFrame q u (I k)

theorem pull_val (q : Config R.Q n) (a : Smooth 𝕜 R.Q n p) :
    (R.pull q a).val = R.restrictField a.val q := by
  funext r I
  change (R.pull q a).coeff I (ambient r) = a.coeff (idx R.s I) (ambient (R.e q r))
  rw [R.pull_coeff, Function.comp_apply, R.E_ambient]

private theorem pull_coeff_deriv (q : Config R.Q n) (a : Smooth 𝕜 R.Q n p)
    (I : Idx R.Y n p) (r : Config R.Y n) (b : R.Y × Fin n) :
    fderiv ℝ ((R.pull q a).coeff I) (ambient r) (frame r b) =
      fderiv ℝ (a.coeff (idx R.s I)) (ambient (R.e q r))
        (frame (R.e q r) (R.s b.1,b.2)) := by
  rw [R.pull_coeff]
  have h := ((Bg.Codifferential.smooth_coeff a (idx R.s I)).differentiable
    (by simp) (R.E q (ambient r))).hasFDerivAt.comp (ambient r) (R.E_hasFDerivAt q (ambient r))
  rw [h.fderiv, ContinuousLinearMap.comp_apply, R.E_ambient, R.L_frame]

private theorem potential_deriv (q : Config R.Q n) (r : Config R.Y n)
    (b : R.Y × Fin n) :
    fderiv ℝ (bondPotential R.β R.Y (R.g q)) (ambient r) (frame r b) =
      fderiv ℝ (bondPotential R.β R.Q R.η) (ambient (R.e q r))
        (frame (R.e q r) (R.s b.1,b.2)) := by
  obtain ⟨c, hc⟩ := R.potential_split q
  have he : bondPotential R.β R.Q R.η ∘ R.E q =
      fun u => bondPotential R.β R.Y (R.g q) u + c := funext hc
  have hd := ((bondPotential_smooth R.β R.Q R.η).differentiable (by simp)
    (R.E q (ambient r))).hasFDerivAt.comp (ambient r) (R.E_hasFDerivAt q (ambient r))
  rw [he] at hd
  have h := hd.fderiv
  rw [fderiv_add_const] at h
  rw [h, ContinuousLinearMap.comp_apply, R.E_ambient, R.L_frame]

theorem pull_codiff (q : Config R.Q n) (a : Smooth 𝕜 R.Q n (p + 1))
    (sp : R.Q → ℝ) :
    (R.pull q a).codiff (bondPotential R.β R.Y (R.g q)) (sp ∘ R.s) =
      R.restrictField (a.codiff (bondPotential R.β R.Q R.η) (R.insideSpeed sp)) q := by
  classical
  funext r I
  change (R.pull q a).codiff _ _ r I = a.codiff _ _ (R.e q r) (idx R.s I)
  unfold Smooth.codiff
  simp only [R.potential_deriv, R.pull_coeff_deriv, R.pull_val, Function.comp_apply]
  have he (b : R.Y × Fin n) :
      idx R.s (Fin.cons b I) = Fin.cons (R.s b.1,b.2) (idx R.s I) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [idx]
  simp only [restrictField, Function.comp_apply, he]
  let f (b : R.Y × Fin n) := (R.s b.1,b.2)
  have hf : Function.Injective f := fun b c h =>
    Prod.ext (R.s_injective (congrArg Prod.fst h)) (congrArg (fun z : R.Q × Fin n => z.2) h)
  let F := fun b : R.Q × Fin n =>
      (R.insideSpeed sp b.1 : 𝕜) *
      ((↑(fderiv ℝ (bondPotential R.β R.Q R.η) (ambient (R.e q r))
        (frame (R.e q r) b)) : 𝕜) * a.val (R.e q r) (Fin.cons b (idx R.s I)) -
        fderiv ℝ (a.coeff (Fin.cons b (idx R.s I))) (ambient (R.e q r))
          (frame (R.e q r) b))
  have hsum := Finset.sum_image (s := (Finset.univ : Finset (R.Y × Fin n)))
    (g := f) (f := F) hf.injOn
  change _ = ∑ b, F b
  rw [← Finset.sum_subset (f := F) (Finset.subset_univ (Finset.univ.image f)), hsum]
  · apply Finset.sum_congr rfl
    intro b _
    simp [F, insideSpeed, f, s, b.1.property]
  · intro b _ hb
    have hnot : b.1.val ∉ R.Y := by
      intro h
      exact hb (Finset.mem_image.mpr ⟨(⟨b.1.val,h⟩,b.2), Finset.mem_univ _, by
        apply Prod.ext
        · exact Subtype.ext rfl
        · rfl⟩)
    simp [F,insideSpeed,hnot]

end Region
end SigmaModel.FormCalc.Restrict
