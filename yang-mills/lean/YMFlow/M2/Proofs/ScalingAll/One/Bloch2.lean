module

public import YMFlow.M2.Proofs.ScalingAll.One.Bloch1
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep05

/-!
# Part (i) of l.scaling: the Bloch argument

`J(e + ℓz, f + z) = J(e,f)` gives `U(p + ℓz) = e^{ik·z} U(p)` and `u₀(p + ℓz) = Σ_d curl(J1_{(-z,d)})(p) v₀(d)`.
Writing `p₀ = c + ℓz` with `c` in one fine cell and translating `ps` by `-ℓz` (`𝓕` is translation invariant),
`Σ_ps Hs = Σ_c (Σ_z u₀(c+ℓz) e^{iK·z}) Σ_{qs : q₀ = c} 𝓕(qs)[X] ∏ U(q_s)`, and the first factor is a sum of
the series `Σ_y curl(J1_{(y,d)})(c) e^{-iK·y}`, bounded by the key bound.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

theorem ewave_add_mom (k k' : Dir → ℝ) (x : Pt ℤ) : ewave (k + k') x = ewave k x * ewave k' x := by
  unfold ewave kdot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem ewave_sum_mom {ι : Type} (S : Finset ι) (ks : ι → Dir → ℝ) (x : Pt ℤ) :
    ewave (∑ s ∈ S, ks s) x = ∏ s ∈ S, ewave (ks s) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ewave, kdot]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ewave_add_mom, ih]

theorem ewave_neg_pt (k : Dir → ℝ) (y : Pt ℤ) : ewave k (-y) = ewave (-k) y := by
  unfold ewave kdot
  congr 2
  simp [Finset.sum_neg_distrib]

theorem cj_cov {L : ℕ} {J : Kern} (hJ : CovBy L J) (pl : Plaq ℤ) (e : Link ℤ) (z : Pt ℤ) :
    Cj J (pl.shift (coarseZ L z)) (e.1 + z, e.2) = Cj J pl e := by
  have h : ∀ (x : Pt ℤ) (a : Dir), J (x + coarseZ L z, a) (e.1 + z, e.2) = J (x, a) e :=
    fun x a => hJ z (x, a) e
  simp only [Cj, curl, col, Plaq.shift]
  rw [add_right_comm pl.1 (coarseZ L z) (unit pl.2.1.1),
    add_right_comm pl.1 (coarseZ L z) (unit pl.2.1.2), h, h, h, h]

theorem Uw_cov {L : ℕ} {J : Kern} (hJ : CovBy L J) (k : Dir → ℝ) (w : Dir → ℂ) (pl : Plaq ℤ)
    (z : Pt ℤ) : Uw J k w (pl.shift (coarseZ L z)) = ewave k z * Uw J k w pl := by
  unfold Uw
  rw [← (Equiv.prodCongr (Equiv.addRight z) (Equiv.refl Dir)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun e => ?_
  show (Cj J (pl.shift (coarseZ L z)) (e.1 + z, e.2) : ℂ) * w e.2 * ewave k (e.1 + z) = _
  rw [cj_cov hJ pl e z, ewave_add]
  ring

theorem u0_cov {L : ℕ} {J : Kern} (hJ : CovBy L J) (v0 : Dir → ℂ) (pl : Plaq ℤ) (z : Pt ℤ) :
    u0 J v0 (pl.shift (coarseZ L z)) = ∑ d, (Cj J pl (-z, d) : ℂ) * v0 d := by
  unfold u0
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := cj_cov hJ pl (-z, d) z
  simp only [neg_add_cancel] at h
  rw [h]

/-- The fibres `{ps : p₀ = p}` and `{ps : p₀ = p + X}` correspond by translation. -/
@[expose] def fibShift {n : ℕ} (p : Plaq ℤ) (X : Pt ℤ) :
    {ps : Fin (n + 1) → Plaq ℤ // ps 0 = p} ≃ {ps : Fin (n + 1) → Plaq ℤ // ps 0 = p.shift X} where
  toFun x := ⟨Lib.OneStep.shiftT X x.1, by simp [Lib.OneStep.shiftT, x.2]⟩
  invFun y := ⟨Lib.OneStep.shiftT (-X) y.1, by simp [Lib.OneStep.shiftT, y.2, Plaq.shift]⟩
  left_inv x := Subtype.ext (funext fun s => by simp [Lib.OneStep.shiftT, Plaq.shift])
  right_inv y := Subtype.ext (funext fun s => by simp [Lib.OneStep.shiftT, Plaq.shift])

theorem tsum_fib_shift {n : ℕ} (g : (Fin (n + 1) → Plaq ℤ) → ℂ) (p : Plaq ℤ) (X : Pt ℤ) :
    ∑' y : {ps : Fin (n + 1) → Plaq ℤ // ps 0 = p.shift X}, g y.1 =
      ∑' x : {ps : Fin (n + 1) → Plaq ℤ // ps 0 = p}, g (Lib.OneStep.shiftT X x.1) :=
  ((fibShift p X).tsum_eq (fun y => g y.1)).symm

theorem Hs_shift {m L : ℕ} {J : Kern} (hJ : CovBy L J) {𝓕 : PForm N (m + 1)} (h𝓕 : 𝓕.TransInv)
    (ks : Fin m → Dir → ℝ) (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) (z : Pt ℤ)
    {c : Plaq ℤ} (qs : Fin (m + 1) → Plaq ℤ) (hq : qs 0 = c) :
    Hs J 𝓕 ks v Xs (Lib.OneStep.shiftT (coarseZ L z) qs) =
      (u0 J (v 0) (c.shift (coarseZ L z)) * ∏ s, ewave (ks s) z) *
        (((𝓕 qs Xs : ℝ) : ℂ) * ∏ s, Uw J (ks s) (v s.succ) (qs s.succ)) := by
  unfold Hs
  have h1 : 𝓕 (Lib.OneStep.shiftT (coarseZ L z) qs) = 𝓕 qs := h𝓕 (coarseZ L z) qs
  rw [h1]
  simp only [Lib.OneStep.shiftT, hq, Uw_cov hJ, Finset.prod_mul_distrib]
  ring

/-- The fine cell and the coarse translate of a point. -/
@[expose] def ptEquiv (L : ℕ) [NeZero L] : Pt ℤ ≃ Pt ℤ × (Dir → Fin L) :=
  (Equiv.piCongrRight fun _ : Dir => Int.divModEquiv L).trans (Equiv.arrowProdEquivProdArrow _ _ _)

theorem ptEquiv_symm (L : ℕ) [NeZero L] (z : Pt ℤ) (r : Dir → Fin L) :
    (ptEquiv L).symm (z, r) = (fun α => ((r α : ℕ) : ℤ)) + coarseZ L z := by
  funext α
  simp [ptEquiv, coarseZ, Equiv.arrowProdEquivProdArrow]
  ring

/-- Plaquettes as (cell, orientation) and a coarse translate. -/
@[expose] def plaqEquiv (L : ℕ) [NeZero L] : ((Dir → Fin L) × Lib.OneStep.PI) × Pt ℤ ≃ Plaq ℤ where
  toFun y := ((ptEquiv L).symm (y.2, y.1.1), y.1.2)
  invFun p := (((ptEquiv L p.1).2, p.2), (ptEquiv L p.1).1)
  left_inv y := by simp
  right_inv p := by simp

/-- The base plaquette of a cell point. -/
@[expose] def cellP {L : ℕ} (ro : (Dir → Fin L) × Lib.OneStep.PI) : Plaq ℤ := (fun α => ((ro.1 α : ℕ) : ℤ), ro.2)

theorem plaqEquiv_apply (L : ℕ) [NeZero L] (ro : (Dir → Fin L) × Lib.OneStep.PI) (z : Pt ℤ) :
    plaqEquiv L (ro, z) = (cellP ro).shift (coarseZ L z) := by
  simp only [plaqEquiv, Equiv.coe_fn_mk, ptEquiv_symm, cellP, Plaq.shift]

end YMFlow.M2.Proofs.ScalingAll
