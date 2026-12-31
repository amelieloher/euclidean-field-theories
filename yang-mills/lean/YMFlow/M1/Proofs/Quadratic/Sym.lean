module

public import YMFlow.M1.Proofs.Quadratic.Basic
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# Quadratic: the point symmetries act on the moments of a kernel row

For `σ` a point symmetry the map `ρ` on links `e ↦ (σ.applyLink e).1` is a bijection and
`mid (ρ e) = σ̄ (mid e)` with `σ̄` the signed permutation. A kernel invariant under `σ` and under
translations has the moments `mom F (0,i) g` of `(0, σ i)` transformed accordingly.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

/-- The sign `±1` (real) of the image coordinate `k`. -/
def sgnR (σ : PointSym) (k : Dir) : ℝ := if σ.2 k then -1 else 1

/-- The sign `±1` (integer) of the image coordinate `k`. -/
def sgnZ (σ : PointSym) (k : Dir) : ℤ := if σ.2 k then -1 else 1

theorem sgnZ_mul_self (σ : PointSym) (k : Dir) : sgnZ σ k * sgnZ σ k = 1 := by
  unfold sgnZ; split_ifs <;> norm_num

theorem sgnR_mul_self (σ : PointSym) (k : Dir) : sgnR σ k * sgnR σ k = 1 := by
  unfold sgnR; split_ifs <;> norm_num

theorem linkMap_fst (σ : PointSym) (e : Link ℤ) (k : Dir) :
    (Lib.LatticeSym.linkMap σ e).1 k = sgnZ σ k * e.1 (σ.1.symm k) - (if σ.2 (σ.1 e.2) ∧ k = σ.1 e.2 then 1 else 0) := by
  unfold Lib.LatticeSym.linkMap Sym.applyLink Sym.apply Sym.sgn sgnZ PointSym.toSym
  by_cases h : σ.2 (σ.1 e.2)
  · by_cases hk : k = σ.1 e.2 <;> simp [h, hk, unit]
  · simp [h]

theorem linkSign_eq (σ : PointSym) (e : Link ℤ) :
    (σ.toSym : Sym ℤ).linkSign e = sgnR σ (σ.1 e.2) := by
  unfold Sym.linkSign Sym.applyLink sgnR PointSym.toSym
  by_cases h : σ.2 (σ.1 e.2) <;> simp [h]

/-- The inverse of `linkMap`. -/
def linkInv (σ : PointSym) (e : Link ℤ) : Link ℤ :=
  (fun a => sgnZ σ (σ.1 a) * (e.1 (σ.1 a) + if σ.2 e.2 ∧ σ.1 a = e.2 then 1 else 0), σ.1.symm e.2)

/-- The bijection of the links induced by a point symmetry. -/
def linkEquiv (σ : PointSym) : Link ℤ ≃ Link ℤ where
  toFun := Lib.LatticeSym.linkMap σ
  invFun := linkInv σ
  left_inv e := by
    obtain ⟨x, i⟩ := e
    have h2 : (Lib.LatticeSym.linkMap σ (x, i)).2 = σ.1 i := Lib.LatticeSym.linkMap_snd σ _
    refine Prod.ext ?_ (by simp [linkInv, h2])
    funext a
    simp only [linkInv, h2]
    rw [linkMap_fst]
    simp only [Equiv.symm_apply_apply]
    have := sgnZ_mul_self σ (σ.1 a)
    split_ifs <;> linear_combination (x a) * this
  right_inv e := by
    obtain ⟨y, j⟩ := e
    refine Prod.ext ?_ (by simp [Lib.LatticeSym.linkMap_snd, linkInv])
    funext k
    rw [linkMap_fst]
    simp only [linkInv, Equiv.apply_symm_apply]
    have := sgnZ_mul_self σ k
    split_ifs <;> first | linear_combination (y k + 1) * this | linear_combination (y k) * this

theorem linkEquiv_apply (σ : PointSym) (e : Link ℤ) : linkEquiv σ e = Lib.LatticeSym.linkMap σ e := rfl

theorem mid_linkMap (σ : PointSym) (e : Link ℤ) (k : Dir) :
    mid (Lib.LatticeSym.linkMap σ e) k = sgnR σ k * mid e (σ.1.symm k) := by
  unfold mid
  rw [linkMap_fst, Lib.LatticeSym.linkMap_snd]
  have hs : ((sgnZ σ k : ℤ) : ℝ) = sgnR σ k := by unfold sgnZ sgnR; split_ifs <;> simp
  have hk' : σ.1.symm k = e.2 ↔ k = σ.1 e.2 := Equiv.symm_apply_eq σ.1
  by_cases hk : k = σ.1 e.2
  · subst hk
    by_cases hf : σ.2 (σ.1 e.2)
    · simp [sgnR, sgnZ, hf]
      ring
    · simp [sgnR, sgnZ, hf]
  · have : ¬ σ.1.symm k = e.2 := fun h => hk (hk'.1 h)
    simp [hk, this, hs]

/-- The linear part of a point symmetry, inverted: `(σ̄⁻¹ d)_a = ±d_{σ a}`. -/
def unrot (σ : PointSym) (d : Dir → ℝ) : Dir → ℝ := fun a => sgnR σ (σ.1 a) * d (σ.1 a)

theorem unrot_dv (σ : PointSym) (e e' : Link ℤ) :
    unrot σ (dv (Lib.LatticeSym.linkMap σ e) (Lib.LatticeSym.linkMap σ e')) = dv e e' := by
  funext a
  simp only [unrot, dv, mid_linkMap, Equiv.symm_apply_apply]
  have := sgnR_mul_self σ (σ.1 a)
  linear_combination (mid e' a - mid e a) * this

variable {F : Kern}

theorem mom_shift (hT : F.TransInv) (x : Pt ℤ) (j : Dir) (g : Dir → (Dir → ℝ) → ℝ) :
    mom F (x, j) g = mom F (0, j) g := by
  unfold mom
  let τ : Link ℤ ≃ Link ℤ :=
    { toFun := fun e => (e.1 + x, e.2), invFun := fun e => (e.1 - x, e.2)
      left_inv := fun e => by simp, right_inv := fun e => by simp }
  rw [← τ.tsum_eq]
  refine tsum_congr fun e' => ?_
  have h1 := hT x (0, j) e'
  simp only [zero_add] at h1
  have h2 : dv (x, j) (e'.1 + x, e'.2) = dv (0, j) e' := by
    funext a
    simp only [dv, mid, Pi.add_apply, Int.cast_add, Pi.zero_apply, Int.cast_zero]
    ring
  show F (x, j) (e'.1 + x, e'.2) * g (e'.1 + x, e'.2).2 (dv (x, j) (e'.1 + x, e'.2)) = _
  rw [h1, h2]

/-- A point symmetry acts on the moments of the row of `(0,i)`. -/
theorem mom_transfer (hS : F.SymInv) (hT : F.TransInv) (σ : PointSym) (i : Dir)
    (g : Dir → (Dir → ℝ) → ℝ) :
    mom F (0, i) g = sgnR σ (σ.1 i) *
      mom F (0, σ.1 i) (fun j d => sgnR σ j * g (σ.1.symm j) (unrot σ d)) := by
  have hr : Lib.LatticeSym.linkMap σ ((0 : Pt ℤ), i) = ((Lib.LatticeSym.linkMap σ ((0 : Pt ℤ), i)).1, σ.1 i) :=
    Prod.ext rfl (Lib.LatticeSym.linkMap_snd σ _)
  rw [← mom_shift hT (Lib.LatticeSym.linkMap σ ((0 : Pt ℤ), i)).1 (σ.1 i), ← hr]
  unfold mom
  conv_rhs => rw [← tsum_mul_left, ← (linkEquiv σ).tsum_eq]
  refine tsum_congr fun e' => ?_
  have h1 : F (0, i) e' = sgnR σ (σ.1 i) * sgnR σ (σ.1 e'.2) * F (Lib.LatticeSym.linkMap σ (0, i)) (Lib.LatticeSym.linkMap σ e') := by
    have := congrFun (congrFun (hS σ) (0, i)) e'
    unfold Kern.pull at this
    rw [linkSign_eq, linkSign_eq] at this
    exact this.symm
  simp only [linkEquiv_apply, Lib.LatticeSym.linkMap_snd, unrot_dv, Equiv.symm_apply_apply]
  rw [h1]
  ring

end YMFlow.M1.Quadratic
