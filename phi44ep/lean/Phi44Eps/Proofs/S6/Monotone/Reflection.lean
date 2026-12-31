module

public import Phi44Eps.Statements.S6.Reflection
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S6.KernelReflection.Proof
import Phi44Eps.Proofs.S6.Monotone.Finite

/-!
# The two-point function under reflections (paper, e.bubble.Greflect, line 1531)

A finite set `Λ` with `ϑΛ = Λ` is folded by `ϑ`; the half is the set of the sites on the side of `x`. The sets `Λ ∪ ϑΛ` contain every finite set, so the inequality passes to the
free state.

* `isInteractionKernel_of_isCutoff`, `interactionKernel_reflect`: the kernel of `J_R` and its invariance under `ϑ`.
* `twoPoint_sub`, `twoPoint_reflect_zero`: invariance of `G_R` under translations, and under the reflections that fix the origin.
* `twoPointReflection`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace TwoPointFold

variable {ε : ℝ} {D : Site → ℝ}

/-! ### The kernel -/

theorem isInteractionKernel_of_isCutoff (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hD : IsCutoff ε D) : IsInteractionKernel (interactionKernel ε lam D) := by
  obtain ⟨R, hR, rfl⟩ := isCutoff_iff.1 hD
  exact ((interactionIncreases ε hε lam).1 R hR).1

/-- A difference of two reflected sites is a lattice symmetry of the difference. -/
private theorem reflect_sub_reflect (P : LatticePlane) : ∃ σ s, ∀ x y : Site, P.reflect x - P.reflect y = signedPermutation σ s (x - y) := by
  cases P with
  | coord i m =>
    refine ⟨1, fun k => if k = i then -1 else 1, fun x y => ?_⟩
    funext k
    by_cases h : k = i
    · subst h; simp [LatticePlane.reflect, signedPermutation]
    · simp [LatticePlane.reflect, signedPermutation, h]
  | diag i j hij m =>
    refine ⟨Equiv.swap i j, fun _ => 1, fun x y => ?_⟩
    funext k
    by_cases h : k = i
    · subst h; simp [LatticePlane.reflect, signedPermutation]
    · by_cases h' : k = j
      · subst h'; simp [LatticePlane.reflect, signedPermutation, h]
      · simp [LatticePlane.reflect, signedPermutation, h, h', Equiv.swap_apply_of_ne_of_ne h h']

/-- `J_R(ϑx, ϑy) = J_R(x, y)`. -/
theorem interactionKernel_reflect (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hD : IsCutoff ε D) (P : LatticePlane) (x y : Site) :
    interactionKernel ε lam D (P.reflect x - P.reflect y) = interactionKernel ε lam D (x - y) := by
  obtain ⟨R, hR, rfl⟩ := isCutoff_iff.1 hD
  obtain ⟨σ, s, h⟩ := reflect_sub_reflect P
  rw [h]
  exact ((interactionIncreases ε hε lam).1 R hR).2.2 σ s (x - y)

/-- The sites on the plane are fixed. -/
private theorem reflect_eq_self {P : LatticePlane} {x : Site} (h : P.height x = 0) : P.reflect x = x := by
  cases P with
  | coord i m =>
    funext k
    simp only [LatticePlane.height] at h
    by_cases hk : k = i
    · subst hk; simp only [LatticePlane.reflect, ite_true]; omega
    · simp [LatticePlane.reflect, hk]
  | diag i j hij m =>
    funext k
    simp only [LatticePlane.height] at h
    by_cases hk : k = i
    · subst hk; simp only [LatticePlane.reflect, ite_true]; omega
    · by_cases hk' : k = j
      · subst hk'; simp only [LatticePlane.reflect, ite_eq_right hk, ite_true]; omega
      · simp [LatticePlane.reflect, hk, hk']

private theorem sameSide_trans {P : LatticePlane} {x y z : Site} (hy : P.SameSide x y) (hz : P.SameSide x z) : P.SameSide y z := by
  unfold LatticePlane.SameSide at *
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hy with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact mul_pos h' (pos_of_mul_pos_right hz h.le)
  · exact mul_pos_of_neg_of_neg h' (neg_of_mul_pos_right hz h.le)

/-! ### Symmetries of the free state -/

section FreeState

variable {g : ℝ≥0∞} {lam : ℝ}

private theorem pairMoment_equiv {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (e : Site ≃ Site) (he : ∀ x y, J (e x - e y) = J (x - y))
    (x y : Site) : pairMoment (freeState g b J 0) (e x) (e y) = pairMoment (freeState g b J 0) x y := by
  have h := FreeInequalities.freeState_map_equiv hgb hJ (c := 0) le_rfl e he
  have hT : Measurable fun (φ : Field) x => φ (e x) := by fun_prop
  calc pairMoment (freeState g b J 0) (e x) (e y) = pairMoment ((freeState g b J 0).map fun φ x => φ (e x)) x y :=
        (integral_map hT.aemeasurable (by fun_prop : Measurable fun φ : Field => φ x * φ y).aestronglyMeasurable).symm
    _ = pairMoment (freeState g b J 0) x y := congrArg (pairMoment · x y) h

/-- `G_R(x - y) = E_R[φ(x)φ(y)]`. -/
theorem twoPoint_sub (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hD : IsCutoff ε D) (x y : Site) :
    twoPoint (latticeLaw ε g lam D 0) (x - y) = pairMoment (latticeLaw ε g lam D 0) x y := by
  have h := pairMoment_equiv hgb (isInteractionKernel_of_isCutoff hε lam hD) (Equiv.addRight y) (fun u v => by simp) 0 (x - y)
  simp only [Equiv.coe_addRight, zero_add, sub_add_cancel] at h
  rw [pairMoment_comm]
  exact h.symm

/-- `G_R` is invariant under the reflections that fix the origin. -/
theorem twoPoint_reflect_zero (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hD : IsCutoff ε D) {P : LatticePlane} (hP : P.reflect 0 = 0) (x : Site) :
    twoPoint (latticeLaw ε g lam D 0) (P.reflect x) = twoPoint (latticeLaw ε g lam D 0) x := by
  have h : pairMoment (latticeLaw ε g lam D 0) (P.reflect 0) (P.reflect x) = pairMoment (latticeLaw ε g lam D 0) 0 x :=
    pairMoment_equiv hgb (isInteractionKernel_of_isCutoff hε lam hD) (Function.Involutive.toPerm P.reflect P.reflect_reflect)
      (interactionKernel_reflect hε lam hD P) 0 x
  rwa [hP] at h

/-! ### Reflections -/

/-- The free law in a finite set `Λ = ϑΛ`. -/
private theorem pairMoment_boxLaw_reflect_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hD : IsCutoff ε D) {P : LatticePlane} {Λ : Finset Site}
    (hΛ : ∀ z ∈ Λ, P.reflect z ∈ Λ) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) (h : P.SameSide x y) :
    pairMoment (boxLaw g (-lam) (interactionKernel ε lam D) Λ 0) x (P.reflect y) ≤ pairMoment (boxLaw g (-lam) (interactionKernel ε lam D) Λ 0) x y := by
  classical
  have hJ := isInteractionKernel_of_isCutoff hε lam hD
  obtain ⟨r, hr⟩ := FreeInequalities.exists_retract hx
  have hrx : r x = ⟨x, hx⟩ := Subtype.ext (hr x hx)
  have hry : r y = ⟨y, hy⟩ := Subtype.ext (hr y hy)
  let τ : Λ → Λ := fun z => ⟨P.reflect z, hΛ z z.2⟩
  have hrt : r (P.reflect y) = τ ⟨y, hy⟩ := Subtype.ext (hr _ (hΛ y hy))
  have hx0 : P.height x ≠ 0 := left_ne_zero_of_mul (ne_of_gt h)
  have hfold : IsFolding (kernelMatrix (interactionKernel ε lam D) Λ) τ (univ.filter fun z : Λ => P.SameSide x z) := by
    refine ⟨fun z => Subtype.ext (P.reflect_reflect z), fun u v => interactionKernel_reflect hε lam hD P u v, fun u hu hu' => ?_, fun u hu hu' => ?_,
      fun u hu v hv huv => ?_⟩
    · have h1 : 0 < P.height x * P.height u := (mem_filter.1 hu).2
      have h2 : 0 < P.height x * P.height (P.reflect u) := (mem_filter.1 hu').2
      rw [P.height_reflect] at h2
      linarith
    · have h1 : ¬ 0 < P.height x * P.height u := fun h => hu (mem_filter.2 ⟨mem_univ _, h⟩)
      have h2 : ¬ 0 < P.height x * P.height (P.reflect u) := fun h => hu' (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [P.height_reflect] at h2
      have h3 : P.height x * P.height u = 0 := by linarith
      exact Subtype.ext (reflect_eq_self ((mul_eq_zero.1 h3).resolve_left hx0))
    · exact sub_nonneg.2 (kernelReflection ε hε.1 hε.2 lam D hD P u v (fun e => huv (Subtype.ext e))
        (sameSide_trans (mem_filter.1 hu).2 (mem_filter.1 hv).2))
  rw [FreeInequalities.pairMoment_boxLaw g (-lam) _ hr hx (hΛ y hy), FreeInequalities.pairMoment_boxLaw g (-lam) _ hr hx hy, hrx, hry, hrt]
  exact pairMoment_reflect_le hgb (isFerromagnetic_kernelMatrix hJ Λ) hfold (mem_filter.2 ⟨mem_univ _, mul_self_pos.2 hx0⟩) (mem_filter.2 ⟨mem_univ _, h⟩)

/-- The sets `Λ ∪ ϑΛ` contain every finite set. -/
private theorem tendsto_symmetrize (P : LatticePlane) : Tendsto (fun Λ : Finset Site => Λ ∪ Λ.image P.reflect) atTop atTop :=
  tendsto_atTop_mono (fun _ => subset_union_left) tendsto_id

private theorem symmetrize_reflect (P : LatticePlane) (Λ : Finset Site) : ∀ z ∈ Λ ∪ Λ.image P.reflect, P.reflect z ∈ Λ ∪ Λ.image P.reflect := by
  intro z hz
  rcases mem_union.1 hz with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 h
    rw [P.reflect_reflect]
    exact mem_union_left _ hw

end FreeState

end TwoPointFold

open TwoPointFold

/-- **Reflection of the two-point function** (e.bubble.Greflect, line 1531): `G_R(x - ϑy) ≤ G_R(x - y)` if `x` and `y` are strictly on the same side of the plane. -/
theorem twoPointReflection : Phi44Eps.TwoPointReflection.Stmt := by
  intro ε hε hε5 g hg lam hlam D hD
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε, hε5⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  have hJ := isInteractionKernel_of_isCutoff hε' lam hD
  refine ⟨(freeStateLimit g (-lam) _ hgb hJ).1, fun P x y h => ?_⟩
  rw [twoPoint_sub hε' hgb hD, twoPoint_sub hε' hgb hD]
  refine le_of_tendsto_of_tendsto ((FreeInequalities.tendsto_pairMoment hgb hJ x (P.reflect y)).comp (tendsto_symmetrize P))
    ((FreeInequalities.tendsto_pairMoment hgb hJ x y).comp (tendsto_symmetrize P)) ?_
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  exact pairMoment_boxLaw_reflect_le hε' hgb hD (symmetrize_reflect P Λ) (mem_union_left _ (hΛ (by simp))) (mem_union_left _ (hΛ (by simp))) h

end Phi44Eps.Proofs
