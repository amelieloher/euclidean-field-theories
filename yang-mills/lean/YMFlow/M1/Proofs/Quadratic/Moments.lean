module

public import YMFlow.M1.Proofs.Quadratic.Sym
public import YMFlow.M1.Proofs.Quadratic.Algebra

/-!
# Quadratic: the symmetries of `ℤ⁴` and the second moment tensor

`Aten F i i' b c = ∑_z F((0,i),(z,i')) d_b d_c`, `d` the vector between the midpoints. The inversion
kills the odd moments, the reflections force the indices to pair up, and the permutations of the
coordinates permute the indices (the hypotheses of `Q_formula`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

variable {F : Kern}

/-- The second moment tensor of the row of `(0,i)`. -/
def Aten (F : Kern) (i i' b c : Dir) : ℝ :=
  mom F (0, i) fun j d => if j = i' then d b * d c else 0

/-- The inversion `x ↦ -x`. -/
def inv4 : PointSym := (1, fun _ => true)

/-- The reflection of the coordinate `a`. -/
def refl4 (a : Dir) : PointSym := (1, fun k => decide (k = a))

/-- A permutation of the coordinates. -/
def perm4 (τ : Equiv.Perm Dir) : PointSym := (τ, fun _ => false)

theorem mom_odd (hS : F.SymInv) (hT : F.TransInv) (i : Dir) (g : Dir → (Dir → ℝ) → ℝ)
    (hg : ∀ j d, g j (-d) = - g j d) : mom F (0, i) g = 0 := by
  have h := mom_transfer hS hT inv4 i g
  have e : (fun j d => sgnR inv4 j * g (inv4.1.symm j) (unrot inv4 d)) = g := by
    funext j d
    have h1 : unrot inv4 d = -d := by
      funext a; simp [unrot, sgnR, inv4]
    rw [h1, hg]
    simp only [sgnR, inv4, if_true]
    show -1 * -g j d = g j d
    ring
  rw [e] at h
  simp only [sgnR, inv4] at h
  simp at h
  linarith

/-- The sign of the reflection of `a`. -/
def eps (a x : Dir) : ℝ := if x = a then -1 else 1

theorem Aten_refl (hS : F.SymInv) (hT : F.TransInv) (a i i' b c : Dir) :
    Aten F i i' b c = (eps a i * eps a i' * eps a b * eps a c) * Aten F i i' b c := by
  have h := mom_transfer hS hT (refl4 a) i (fun j d => if j = i' then d b * d c else 0)
  have hs : ∀ k, sgnR (refl4 a) k = eps a k := fun k => by simp [sgnR, refl4, eps]
  have hu : ∀ d x, unrot (refl4 a) d x = eps a x * d x := fun d x => by simp [unrot, refl4, eps, sgnR]
  have e : (fun j d => sgnR (refl4 a) j * ((fun j d => if j = i' then d b * d c else 0)
      ((refl4 a).1.symm j) (unrot (refl4 a) d))) =
      fun j d => (eps a i' * eps a b * eps a c) * (if j = i' then d b * d c else 0) := by
    funext j d
    show sgnR (refl4 a) j * (if j = i' then unrot (refl4 a) d b * unrot (refl4 a) d c else 0) = _
    by_cases hj : j = i'
    · subst hj
      simp only [hs, hu, if_true]
      ring
    · simp [hj]
  unfold Aten
  rw [e, mom_smul] at h
  rw [hs] at h
  simp only [refl4, Equiv.Perm.coe_one, id] at h
  refine h.trans ?_
  ring

theorem Aten_zero (hS : F.SymInv) (hT : F.TransInv) (i i' b c : Dir) (h : ¬ Pat i i' b c) :
    Aten F i i' b c = 0 := by
  obtain ⟨a, ha⟩ := exists_odd i i' b c h
  have := Aten_refl hS hT a i i' b c
  simp only [eps] at this
  rw [ha] at this
  linarith

theorem Aten_perm (hS : F.SymInv) (hT : F.TransInv) (τ : Equiv.Perm Dir) (i i' b c : Dir) :
    Aten F (τ i) (τ i') (τ b) (τ c) = Aten F i i' b c := by
  have h := mom_transfer hS hT (perm4 τ) i (fun j d => if j = i' then d b * d c else 0)
  have e : (fun j d => sgnR (perm4 τ) j * ((fun j d => if j = i' then d b * d c else 0)
      ((perm4 τ).1.symm j) (unrot (perm4 τ) d))) =
      fun j d => if j = τ i' then d (τ b) * d (τ c) else 0 := by
    funext j d
    have hc : (perm4 τ).1.symm j = i' ↔ j = τ i' := Equiv.symm_apply_eq τ
    simp only [sgnR, unrot, perm4]
    by_cases hj : j = τ i'
    · simp [hj]
    · have : ¬ τ.symm j = i' := fun h' => hj (hc.1 h')
      simp [hj, this]
  rw [e] at h
  have hs : sgnR (perm4 τ) ((perm4 τ).1 i) = 1 := by simp [sgnR, perm4]
  rw [hs, one_mul] at h
  exact h.symm

theorem Aten_comm (i i' b c : Dir) : Aten F i i' b c = Aten F i i' c b := by
  unfold Aten
  refine mom_congr _ fun j d => ?_
  split_ifs <;> ring

end YMFlow.M1.Quadratic
