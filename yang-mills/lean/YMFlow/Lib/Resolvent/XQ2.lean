module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.Defs.LocalTerms
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Resolvent.Resolvent07
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor34
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Paper.Defs.Perturbative

/-! # `𝒦` in transport frames: covariance, inversion, exponential decay

Copied unchanged except for the namespace and `private`. -/

@[expose] public section
noncomputable section

namespace YMFlow.Lib.Resolvent

section
-- from YMFlow.M3.Proofs.Generator.Psi (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
/-- The value of `𝒦` in transport frames. -/
def Psi (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) : LieEnd N := HH W X e e' t * Ex X (aE e e' * t)

end

section
-- from YMFlow.M3.Proofs.Generator.psi_ups (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem psi_ups (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Upsilon X t (midpt e) (midpt e') * Psi W X t e e' = Kt W X t e e' := by
  unfold Psi Kt
  rw [Upsilon_eq_Ex, Th_eq, Th_eq, Ex_transpose, ← Matrix.mul_assoc, HH_commute W hX, HH_commute W hX, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Ex_add, ← Ex_add]
  congr 2
  unfold aE YMFlow.Lib.Taylor.rho
  ring

end

section
-- from YMFlow.M3.Proofs.Generator.psi_smooth (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem psi_smooth (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    SmoothM fun t => Psi W X t e e' := (HH_smooth W hX e e').mul (smoothM_Ex X _)

end

section
-- from YMFlow.M3.Proofs.Generator.K_ofFrame (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem K_ofFrame (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    Kker W X = TKer.ofFrame X linkSites linkSites (Psi W X) := by
  funext n e e'
  rw [Kker_eq W hX]
  exact congrArg (tcM n) (funext fun t => (psi_ups W hX t e e').symm)

end

section
-- from YMFlow.M3.Proofs.Generator.psi_comm (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem psi_comm (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Commute (Psi W X t e e') (adMat X) := by
  have hE : SmoothM fun r => Ex X (1 * r) := smoothM_Ex X 1
  have e1 : tcM_Scaling 1 (fun r => Ex X (1 * r)) = adMat X := by
    refine (tcM_Ex X 1 1).trans ?_
    simp
  have h1 : (fun r : ℝ => Ex X (1 * r) * Psi W X t e e') = fun r => Psi W X t e e' * Ex X (1 * r) := by
    funext r
    unfold Psi
    rw [← Matrix.mul_assoc, HH_commute W hX, Matrix.mul_assoc, Matrix.mul_assoc, ← Ex_add, ← Ex_add, add_comm]
  have h2 := congrArg (tcM_Scaling 1) h1
  rw [tcM_mul_const hE _ (by norm_num), tcM_const_mul _ hE (by norm_num), e1] at h2
  exact h2.symm

end

section
-- from YMFlow.M3.Proofs.Generator.psi_shift (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem psi_shift (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (u : Pt ℤ) (e e' : Link ℤ) :
    Psi W X t (tl u e) (tl u e') = Psi W X t e e' := by
  unfold Psi
  rw [HH_shift W hX, Ex_transpose, HH_commute W hX, Matrix.mul_assoc, Matrix.mul_assoc, ← Ex_add, ← Ex_add]
  congr 2
  unfold aE YMFlow.Lib.Taylor.rho
  have h1 : ∀ f : Link ℤ, (tl u f).2 = f.2 ∧ ((tl u f).1 1 : ℝ) = f.1 1 + u 1 := fun f => ⟨rfl, Int.cast_add _ _⟩
  simp only [midpt_shL, theta_shL, midpt_one, (h1 _).1, (h1 _).2]
  split_ifs <;> ring

end

section
-- from YMFlow.M3.Proofs.Generator.psi_inv (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem psi_inv (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Psi W.toLocalTerms X t (flipLink e) (flipLink e') = Psi W.toLocalTerms X t e e' := by
  unfold Psi
  rw [HH_inv W hX t e e', Ex_transpose, HH_commute W.toLocalTerms hX, Matrix.mul_assoc, Matrix.mul_assoc, ← Ex_add, ← Ex_add]
  congr 2
  unfold aE YMFlow.Lib.Taylor.rho YMFlow.Lib.Taylor.theta
  simp only [midpt_linkInv, YMFlow.Lib.Resolvent.psi_linkInv]
  ring

end

section
-- from YMFlow.M3.Proofs.Generator.K_mag (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem K_mag (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : (Kker W X).CommMagnetic X linkSites linkSites := by
  rw [K_ofFrame W hX]
  exact commMagnetic_ofFrame shiftPos_link shiftPos_link (psi_smooth W hX) (psi_comm W hX) (psi_shift W hX)

end

section
-- from YMFlow.M3.Proofs.Generator.K_inv (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem K_inv (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    (Kker W.toLocalTerms X).CommInversion linkSites linkSites := fun n e e' => by
  have h1 : Upsilon X = fun t x y => Ex X ((1 / 2 : ℝ) * (x 0 + y 0) * (y 1 - x 1) * t) := by
    funext t x y; exact Upsilon_eq_Ex X t x y
  rw [K_ofFrame W.toLocalTerms hX]
  show ((-1 : ℝ) * -1) • TKer.ofFrame X linkSites linkSites (Psi W.toLocalTerms X) n (flipLink e) (flipLink e') = _
  rw [neg_one_mul, neg_neg, one_smul]
  refine congrArg (tcM n) (funext fun t => ?_)
  show Upsilon X t (midpt (flipLink e)) (midpt (flipLink e')) * _ = Upsilon X t (midpt e) (midpt e') * _
  rw [psi_inv W hX, h1]
  simp only [midpt_linkInv]
  congr 2
  ring

end

section
-- from YMFlow.M3.Proofs.Generator.hb_exp (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem hb_exp (W : LocalTerms N c Cj) (i : Dir) : ∃ S : ℝ, 0 ≤ S ∧ ∀ e' : Link ℤ,
    hb W (eO i) e' ≤ S * Real.exp (-(c / 4 * pdist e'.1 0)) := by
  have hc := W.c_pos
  have h00 : pdist (eO i).1 (0 : Pt ℤ) = 0 := by simp [pdist, eO, CoordAbs.cabs]
  obtain ⟨M, hM, hp⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp (c := c / 2) (by positivity) 2
  let cn : Finset (Link ℤ) → ℝ := fun T => (cNorm (W.a T) T 4).toReal
  have cn0 : ∀ T, 0 ≤ cn T := fun T => ENNReal.toReal_nonneg
  let g : Finset (Link ℤ) → ℝ := fun T =>
    Real.exp (c / 2 * dOrigin T) * (24 * cn T * (gamC N * (2 + 2 * (dOrigin T : ℝ))) ^ 4)
  have g0 : ∀ T, 0 ≤ g T := fun T => by
    have := cn0 T; have := one_le_gamC (N := N)
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (by positivity))
  have hg : Summable fun T : Finset (Link ℤ) => (T.card : ℝ) * g T := by
    refine Summable.of_nonneg_of_le (fun T => mul_nonneg (Nat.cast_nonneg _) (g0 T)) (fun T => ?_)
      ((YMFlow.Lib.OneStep.summable_cNorm_weight W 4).mul_left (24 * gamC N ^ 4 * 4 * M))
    have k1 : (T.card : ℝ) ≤ ((4 * (2 * dOrigin T + 1) ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast YMFlow.Lib.Graphs.card_le_dOrigin T
    have k2 := hp (dOrigin T)
    set d : ℝ := (dOrigin T : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have k3 : (2 + 2 * d) ^ 4 ≤ 4 * ((4 * (2 * dOrigin T + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      calc (2 + 2 * d) ^ 4 ≤ (2 * (2 * d + 1)) ^ 4 := by gcongr; linarith
        _ = _ := by ring
    set P : ℝ := ((4 * (2 * dOrigin T + 1) ^ 4 : ℕ) : ℝ)
    have hP : 0 ≤ P := Nat.cast_nonneg _
    have k4 : (T.card : ℝ) * (2 + 2 * d) ^ 4 ≤ 4 * (M * Real.exp (c / 2 * d)) := by
      calc (T.card : ℝ) * (2 + 2 * d) ^ 4 ≤ P * (4 * P) := mul_le_mul k1 k3 (by positivity) hP
        _ = 4 * P ^ 2 := by ring
        _ ≤ _ := by gcongr
    have k5 : Real.exp (c * d) = Real.exp (c / 2 * d) * Real.exp (c / 2 * d) := by rw [← Real.exp_add]; congr 1; ring
    have k6 : 0 ≤ Real.exp (c / 2 * d) * (24 * cn T * gamC N ^ 4) := by have := cn0 T; positivity
    calc (T.card : ℝ) * g T = Real.exp (c / 2 * d) * (24 * cn T * gamC N ^ 4) * ((T.card : ℝ) * (2 + 2 * d) ^ 4) := by
          simp only [g]; ring
      _ ≤ Real.exp (c / 2 * d) * (24 * cn T * gamC N ^ 4) * (4 * (M * Real.exp (c / 2 * d))) :=
          mul_le_mul_of_nonneg_left k4 k6
      _ = 24 * gamC N ^ 4 * 4 * M * (Real.exp (c * d) * cn T) := by rw [k5]; ring
  have hs := YMFlow.Lib.Taylor.summable_mem_weight_Ward (eO i) g g0 hg
  refine ⟨∑' p : Pt ℤ × Finset (Link ℤ), if eO i ∈ shiftLinks p.1 p.2 then g p.2 else 0, tsum_nonneg fun p => ?_,
    fun e' => ?_⟩
  · split_ifs
    exacts [g0 _, le_rfl]
  · unfold hb
    rw [← tsum_mul_right]
    refine ((summable_bnd W (eO i)).of_nonneg_of_le (hbf_nonneg W _ _) (hbf_le W _ _)).tsum_le_tsum (fun p => ?_)
      (hs.mul_right _)
    unfold hbf YMFlow.Lib.Taylor.bnd
    by_cases h1 : e' ∈ supp p
    · by_cases h2 : eO i ∈ supp p
      · have h3 := pdist_le_of_mem h2 h1
        rw [h00, zero_add] at h3
        have h4 : (pdist e'.1 0 : ℝ) ≤ 2 * dOrigin p.2 := by exact_mod_cast h3
        rw [if_pos h1, if_pos h2, if_pos (by exact h2)]
        have e1 : YMFlow.Lib.Taylor.rad (eO i) p = 2 + 2 * (dOrigin p.2 : ℝ) := by unfold YMFlow.Lib.Taylor.rad; rw [h00]; simp
        rw [e1]
        have h5 : 0 ≤ 24 * cn p.2 * (gamC N * (2 + 2 * (dOrigin p.2 : ℝ))) ^ 4 := by
          have := cn0 p.2; positivity
        have h6 : 1 ≤ Real.exp (c / 2 * dOrigin p.2) * Real.exp (-(c / 4 * pdist e'.1 0)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc _ ≤ (Real.exp (c / 2 * dOrigin p.2) * Real.exp (-(c / 4 * pdist e'.1 0))) *
              (24 * cn p.2 * (gamC N * (2 + 2 * (dOrigin p.2 : ℝ))) ^ 4) := le_mul_of_one_le_left h5 h6
          _ = _ := by simp only [g]; ring
      · rw [if_pos h1, if_neg h2]
        split_ifs
        exacts [mul_nonneg (g0 _) (Real.exp_pos _).le, (zero_mul _).ge]
    · rw [if_neg h1]
      split_ifs
      exacts [mul_nonneg (g0 _) (Real.exp_pos _).le, (zero_mul _).ge]

end

section
-- from YMFlow.M3.Proofs.Generator.psi_entry (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem psi_entry (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) (j : Fin 3) (α β : LieIdx N) :
    |tcM j (fun t => Psi W X t e e') α β| ≤
      3 * (nC N * (nC N * hb W e e')) * (mx (1 : LieEnd N) * (1 + |aE e e'| * KA N) ^ 2) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have hK := KA_nonneg (N := N)
  refine (abs_le_mx _ α β).trans ?_
  unfold Psi
  rw [tcM_mul (HH_smooth W hX e e') (smoothM_Ex X _) hj]
  refine (mx_sum_le _ _).trans ?_
  have hA : 0 ≤ nC N * (nC N * hb W e e') := mul_nonneg nC_nonneg (mul_nonneg nC_nonneg (hb_nonneg W e e'))
  have hB : 0 ≤ mx (1 : LieEnd N) * (1 + |aE e e'| * KA N) ^ 2 := mul_nonneg (mx_nonneg _) (by positivity)
  refine (Finset.sum_le_sum (g := fun _ => nC N * (nC N * hb W e e') *
    (mx (1 : LieEnd N) * (1 + |aE e e'| * KA N) ^ 2)) fun l hl => ?_).trans ?_
  · have hl' := Finset.mem_range.1 hl
    refine (mx_mul_le _ _).trans (mul_le_mul (mx_tcM_HH_le W hX e e' (by omega)) ?_ (mx_nonneg _) hA)
    exact (mx_tcM_Ex_le hX _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_one_add_sq (by positivity) (by omega)) (mx_nonneg _))
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc 3]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA hB)
    have : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ) := by exact_mod_cast (by omega : (j : ℕ) + 1 ≤ 3)
    simpa using this

end

section
-- from YMFlow.M3.Proofs.Generator.aE_exp (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem aE_exp {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Dir) (e' : Link ℤ),
    (1 + |aE (eO i) e'| * KA N) ^ 2 ≤ M * Real.exp (δ * pdist e'.1 0) := by
  obtain ⟨M, hM, hp⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp hδ 1
  have hK := KA_nonneg (N := N)
  refine ⟨(1 + 32 * KA N) ^ 2 * M, by positivity, fun i e' => ?_⟩
  have h1 := abs_aE_le (eO i) e'
  have h00 : pdist (eO i).1 (0 : Pt ℤ) = 0 := by simp [pdist, eO, CoordAbs.cabs]
  have h2 := hp (pdist e'.1 0)
  rw [pow_one] at h2
  push_cast at h2
  unfold Rr at h1
  rw [h00] at h1
  set d : ℝ := (pdist e'.1 0 : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h3 : |aE (eO i) e'| ≤ 32 * (2 * d + 1) ^ 2 := h1.trans (by push_cast; nlinarith)
  have h4 : 1 + |aE (eO i) e'| * KA N ≤ (1 + 32 * KA N) * (2 * d + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h3 hK
    nlinarith
  calc (1 + |aE (eO i) e'| * KA N) ^ 2 ≤ ((1 + 32 * KA N) * (2 * d + 1) ^ 2) ^ 2 := by gcongr
    _ = (1 + 32 * KA N) ^ 2 * (2 * d + 1) ^ 4 := by ring
    _ ≤ (1 + 32 * KA N) ^ 2 * (M * Real.exp (δ * d)) := by gcongr; nlinarith [pow_nonneg hd 4, show 0 ≤ (2 * d + 1) ^ 4 by positivity]
    _ = _ := by ring

end

section
-- from YMFlow.M3.Proofs.Generator.K_exp (YMFlow.M3.Proofs.Generator.KExp)
open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Laplace
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
/-- **`𝒦` decays exponentially in transport frames.** -/
theorem K_exp (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : (Kker W X).ExpDecay X linkSites linkSites := by
  have hc := W.c_pos
  choose S hS0 hS using hb_exp W
  obtain ⟨M, hM, hp⟩ := aE_exp (N := N) (δ := c / 8) (by positivity)
  set A : ℝ := 3 * (nC N * nC N) * mx (1 : LieEnd N) * (∑ i, S i) * M
  have hA : 0 ≤ A := by
    have := nC_nonneg (N := N); have := mx_nonneg (1 : LieEnd N); have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS0 i
    positivity
  refine ⟨A * Real.exp (c / 2), c / 16, by positivity, fun j e e' α β => ?_⟩
  have e0 : taylorCoeff j (fun t => (Kker W X).frame X linkSites linkSites t e e' α β) = tcM j (fun t => Psi W X t e e') α β := by
    rw [K_ofFrame W hX]
    exact congrFun (congrFun (tcM_frame_ofFrame X linkSites linkSites (Psi W X) e e' (psi_smooth W hX e e') j) α) β
  rw [e0]
  obtain ⟨i, f, u, rfl, rfl⟩ : ∃ (i : Dir) (f : Link ℤ) (u : Pt ℤ), tl u (eO i) = e ∧ tl u f = e' :=
    ⟨e.2, tl (-e.1) e', e.1, shL_eO e, by simp [tl]⟩
  simp only [psi_shift W hX]
  refine (psi_entry W hX _ _ j α β).trans ?_
  have e2 : linkSites.pos (tl u (eO i)) - linkSites.pos (tl u f) = midpt (eO i) - midpt f := by
    funext a
    show midpt (tl u (eO i)) a - midpt (tl u f) a = midpt (eO i) a - midpt f a
    rw [midpt_shL, midpt_shL]; ring
  rw [e2]
  have h1 : enorm4 (midpt (eO i) - midpt f) ≤ 2 * (4 + pdist f.1 0) := by
    refine (YMFlow.Lib.Poly.enorm4_le _).trans ?_
    have := norm_d_le (eO i) f
    unfold Rr at this
    rw [show pdist (eO i).1 (0 : Pt ℤ) = 0 by simp [pdist, eO, CoordAbs.cabs]] at this
    push_cast at this
    linarith
  have hSi : S i ≤ ∑ i, S i := Finset.single_le_sum (fun i _ => hS0 i) (Finset.mem_univ i)
  have h2 := (hS i f).trans (mul_le_mul_of_nonneg_right hSi (Real.exp_pos _).le)
  have h3 := hp i f
  have hm := mx_nonneg (1 : LieEnd N)
  have hn := nC_nonneg (N := N)
  have hT := (hS0 i).trans hSi
  set d : ℝ := (pdist f.1 0 : ℝ)
  set T := ∑ i, S i
  calc _ ≤ 3 * (nC N * (nC N * (T * Real.exp (-(c / 4 * d))))) * (mx (1 : LieEnd N) * (M * Real.exp (c / 8 * d))) := by
        gcongr
    _ = A * (Real.exp (-(c / 4 * d)) * Real.exp (c / 8 * d)) := by simp only [A]; ring
    _ ≤ A * (Real.exp (c / 2) * Real.exp (-(c / 16 * enorm4 (midpt (eO i) - midpt f)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by ring

end

end YMFlow.Lib.Resolvent
