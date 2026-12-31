module

public import Phi44Eps.Statements.Foundations.FndA.Reflection
import Phi44Eps.Proofs.Foundations.ReflectionPositivity.LatticeKernel

/-!
# The resolvent on `ℤ³` is reflection positive

`resolventReflectionPositiveLattice` proves `ResolventReflectionPositive.partLattice.Stmt` (paper lines 1065–1068) in all planes `x_i = m/2` and `x_i ± x_j = m`: each reflection permutes the steps `± e_k` up to
signs, and a step across the plane, which occurs only for `x_i = m/2` with `m` odd, joins mirror images.
-/

public section

open Finset

namespace Phi44Eps.Proofs

namespace ResolventReflection

private theorem coord_steps (i : Fin 3) (m : ℤ) (k : Fin 3) (x : Site) :
    let ϑ := (LatticePlane.coord i m).reflect
    (ϑ (x + Pi.single k 1) = ϑ x + Pi.single k 1 ∧ ϑ (x - Pi.single k 1) = ϑ x - Pi.single k 1) ∨
      (ϑ (x + Pi.single k 1) = ϑ x - Pi.single k 1 ∧ ϑ (x - Pi.single k 1) = ϑ x + Pi.single k 1) := by
  intro ϑ
  by_cases h : k = i
  · right
    subst h
    constructor <;> funext l <;> by_cases hl : l = k <;> simp [ϑ, LatticePlane.reflect, hl] <;> ring
  · left
    constructor <;> funext l <;> by_cases hl : l = i <;> simp [ϑ, LatticePlane.reflect, hl, Ne.symm h]

private theorem diag_steps (i j : Fin 3) (hij : i ≠ j) (m : ℤ) (k : Fin 3) (x : Site) :
    let ϑ := (LatticePlane.diag i j hij m).reflect
    ϑ (x + Pi.single k 1) = ϑ x + Pi.single (Equiv.swap i j k) 1 ∧ ϑ (x - Pi.single k 1) = ϑ x - Pi.single (Equiv.swap i j k) 1 := by
  intro ϑ
  constructor <;> funext l <;> simp only [ϑ, LatticePlane.reflect, Pi.single_apply, Equiv.swap_apply_def, Pi.add_apply, Pi.sub_apply] <;>
    split_ifs <;> omega

private theorem antidiag_steps (i j : Fin 3) (hij : i ≠ j) (m : ℤ) (k : Fin 3) (x : Site) :
    let ϑ := (MirrorPlane.antidiag i j hij m).reflect
    (ϑ (x + Pi.single k 1) = ϑ x + Pi.single (Equiv.swap i j k) 1 ∧ ϑ (x - Pi.single k 1) = ϑ x - Pi.single (Equiv.swap i j k) 1) ∨
      (ϑ (x + Pi.single k 1) = ϑ x - Pi.single (Equiv.swap i j k) 1 ∧ ϑ (x - Pi.single k 1) = ϑ x + Pi.single (Equiv.swap i j k) 1) := by
  intro ϑ
  by_cases h : k = i ∨ k = j
  · right
    constructor <;> funext l <;> simp only [ϑ, MirrorPlane.reflect, Pi.single_apply, Equiv.swap_apply_def, Pi.add_apply, Pi.sub_apply] <;>
      split_ifs <;> omega
  · left
    constructor <;> funext l <;> simp only [ϑ, MirrorPlane.reflect, Pi.single_apply, Equiv.swap_apply_def, Pi.add_apply, Pi.sub_apply] <;>
      split_ifs <;> omega

private theorem mirror_steps (P : MirrorPlane) (u : Site → ℝ) (x : Site) :
    ∑ k : Fin 3, (u (P.reflect (x + Pi.single k 1)) + u (P.reflect (x - Pi.single k 1))) =
      ∑ k : Fin 3, (u (P.reflect x + Pi.single k 1) + u (P.reflect x - Pi.single k 1)) := by
  rcases P with (⟨i, m⟩ | ⟨i, j, hij, m⟩) | ⟨i, j, hij, m⟩
  · exact sum_steps_of_perm (e := fun k : Fin 3 => (Pi.single k 1 : Site)) (Equiv.refl _) (coord_steps i m) u x
  · exact sum_steps_of_perm (e := fun k : Fin 3 => (Pi.single k 1 : Site)) (Equiv.swap i j) (fun k x => Or.inl (diag_steps i j hij m k x)) u x
  · exact sum_steps_of_perm (e := fun k : Fin 3 => (Pi.single k 1 : Site)) (Equiv.swap i j) (antidiag_steps i j hij m) u x

private theorem mirror_fixed (P : MirrorPlane) (x : Site) (h : P.height x = 0) : P.reflect x = x := by
  rcases P with (⟨i, m⟩ | ⟨i, j, hij, m⟩) | ⟨i, j, hij, m⟩ <;> funext l <;>
    simp only [MirrorPlane.height, LatticePlane.height] at h <;> simp only [MirrorPlane.reflect, LatticePlane.reflect] <;>
    split_ifs <;> subst_vars <;> omega

/-- A step `± e_k` across the plane joins mirror images. -/
private theorem mirror_cross (P : MirrorPlane) (x : Site) (k : Fin 3) {t : ℤ} (ht : t = 1 ∨ t = -1) (h : 0 < P.height x)
    (h' : P.height (x + Pi.single k t) < 0) : x + Pi.single k t = P.reflect x := by
  rcases P with (⟨i, m⟩ | ⟨i, j, hij, m⟩) | ⟨i, j, hij, m⟩
  · simp only [MirrorPlane.height, LatticePlane.height, Pi.add_apply, Pi.single_apply] at h h'
    split_ifs at h' with hk
    · subst hk
      funext l
      by_cases hl : l = i
      · subst hl
        simp only [MirrorPlane.reflect, LatticePlane.reflect, Pi.add_apply, Pi.single_eq_same, ite_true]
        omega
      · simp [MirrorPlane.reflect, LatticePlane.reflect, hl]
    · omega
  · exfalso
    simp only [MirrorPlane.height, LatticePlane.height, Pi.add_apply, Pi.single_apply] at h h'
    split_ifs at h' <;> omega
  · exfalso
    simp only [MirrorPlane.height, Pi.add_apply, Pi.single_apply] at h h'
    split_ifs at h' <;> omega

end ResolventReflection

open ResolventReflection in
/-- **The resolvent of the Laplacian is reflection positive on `ℤ³`.** -/
theorem resolventReflectionPositiveLattice : Phi44Eps.ResolventReflectionPositive.partLattice.Stmt := by
  intro s hs P S a hS
  refine kernel_reflection_nonneg (fun k : Fin 3 => (Pi.single k 1 : Site)) hs.le (ϑ := P.reflect) P.reflect_reflect (mirror_steps P)
    (P := fun x => 0 < P.height x) (fun x hx => ?_) (fun x h1 h2 => ?_) (fun x k h1 h2 => ?_) (fun x k h1 h2 => ?_)
    (G := latticeResolvent s) (summable_latticeResolvent hs) (stepOp_latticeResolvent hs) S a fun x hx _ => hS x hx
  · rw [P.height_reflect]; omega
  · rw [P.height_reflect] at h2; exact mirror_fixed P x (by omega)
  · rw [P.height_reflect] at h2; exact mirror_cross P x k (Or.inl rfl) h1 (by omega)
  · rw [P.height_reflect] at h2
    have e : x - Pi.single k 1 = x + Pi.single k (-1) := by rw [Pi.single_neg, sub_eq_add_neg]
    rw [e] at h2 ⊢
    exact mirror_cross P x k (Or.inr rfl) h1 (by omega)

end Phi44Eps.Proofs
