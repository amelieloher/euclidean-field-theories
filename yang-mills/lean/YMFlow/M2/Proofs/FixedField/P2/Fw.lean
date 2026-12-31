module

public import YMFlow.M2.Proofs.FixedField.P2.Jac
public import YMFlow.M2.Proofs.FixedField.P2.Cell
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09

/-!
# l.fixedfield (i), helper: the form `𝔣^W` of the term `Σ_x W°(θ_x U_*)` of `𝔡`

`𝔣^W(e₁,e₂)[Y₁,Y₂] = Σ_{z ∈ [0,b)⁴} Σ_{g,g'} D(g,g')[J(g+z,e₁)Y₁, J(g'+z,e₂)Y₂]` (`FwF`, `FwF_apply`), for a form `D`
of degree two with `‖D(g,g')‖ ≤ Me^{-c(|g|+|g'|)}` (`Dec2`) and `J` with `‖J(g,e)‖ ≤ C_J e^{-c₁|cell g - e|}`: a norm
convergent sum of multilinear maps, and `‖𝔣^W(e₁,e₂)‖ ≤ C e^{-m(|e₁|+|e₂|)}` (`norm_FwF_le`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ}

/-- The point `z ∈ [0,b)⁴`. -/
def cpt {b : ℕ} (z : Dir → Fin b) : Pt ℤ := fun i => ((z i : ℕ) : ℤ)

theorem pdist_cpt_le {b : ℕ} (z : Dir → Fin b) : (pdist (cpt z) 0 : ℝ) ≤ b := by
  have h : pdist (cpt z) 0 ≤ b := by
    unfold pdist
    refine Finset.sup_le fun i _ => ?_
    simp only [cpt, Pi.zero_apply, sub_zero, CoordAbs.cabs, Int.natAbs_natCast]
    exact (z i).isLt.le
  exact_mod_cast h

variable {D : Form N 2} {c M : ℝ} {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {b : ℕ} {CJ c₁ : ℝ}

/-- The hypotheses on `J`. -/
def JBound (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (b : ℕ) (CJ c₁ : ℝ) : Prop :=
  0 ≤ CJ ∧ 0 < c₁ ∧ ∀ g e : Link ℤ, ‖Jm Ustar g e‖ ≤ CJ * Real.exp (-(c₁ * pdist (cellZ b g.1) e.1))

theorem JBound.le (hJ : JBound Ustar b CJ c₁) (g e : Link ℤ) : ‖Jm Ustar g e‖ ≤ CJ := by
  refine (hJ.2.2 g e).trans ?_
  have : Real.exp (-(c₁ * pdist (cellZ b g.1) e.1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := hJ.2.1; have := (Nat.cast_nonneg (pdist (cellZ b g.1) e.1) : (0 : ℝ) ≤ _); nlinarith)
  nlinarith [hJ.1]

/-- The field `g ↦ J(g + z, e)Y`. -/
def jf (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) {b : ℕ} (z : Dir → Fin b) (e : Link ℤ) (Y : Lie N) :
    Field ℤ (Lie N) := fun g => Jm Ustar (Lib.Misc.tl (cpt z) g) e Y

theorem jf_add (z : Dir → Fin b) (e : Link ℤ) (Y Y' : Lie N) :
    jf Ustar z e (Y + Y') = jf Ustar z e Y + jf Ustar z e Y' := by
  funext g; simp [jf]

theorem jf_smul (z : Dir → Fin b) (e : Link ℤ) (s : ℝ) (Y : Lie N) :
    jf Ustar z e (s • Y) = s • jf Ustar z e Y := by
  funext g; simp [jf]

theorem growsPoly_jf (hJ : JBound Ustar b CJ c₁) (z : Dir → Fin b) (e : Link ℤ) (Y : Lie N) :
    GrowsPoly (jf Ustar z e Y) :=
  ⟨CJ * ‖Y‖, 0, fun g => by
    simp only [pow_zero, mul_one, jf]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hJ.le _ _) (norm_nonneg _))⟩

/-- The value `Σ_z Q_D(J(·+z, e₁)Y₁, J(·+z, e₂)Y₂)`. -/
def Bw (D : Form N 2) (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (b : ℕ) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) : ℝ :=
  ∑ z : Dir → Fin b, Qp D (jf Ustar z e₁ Y₁) (jf Ustar z e₂ Y₂)

/-- `Bw` as a bilinear map. -/
def BwL (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) (e₁ e₂ : Link ℤ) :
    Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (Bw D Ustar b e₁ e₂)
    (fun Y Y' Z => by
      simp only [Bw, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [jf_add, Q_add_left hD hc (growsPoly_jf hJ _ _ _) (growsPoly_jf hJ _ _ _) (growsPoly_jf hJ _ _ _)])
    (fun s Y Z => by
      simp only [Bw, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [jf_smul, Q_smul_left])
    (fun Y Z Z' => by
      simp only [Bw, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [jf_add, Q_add_right hD hc (growsPoly_jf hJ _ _ _) (growsPoly_jf hJ _ _ _) (growsPoly_jf hJ _ _ _)])
    (fun s Y Z => by
      simp only [Bw, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [jf_smul, Q_smul_right])

/-- The form of degree two with the matrix `m` in the basis `u_α`. -/
def bil (m : LieIdx N → LieIdx N → ℝ) : Form N 2 := fun _ =>
  ∑ α, ∑ β, m α β • (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
    ![innerSL ℝ (lieBasis N α), innerSL ℝ (lieBasis N β)]

theorem bil_apply (m : LieIdx N → LieIdx N → ℝ) (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    bil m es Ys = ∑ α, ∑ β, m α β * (inner ℝ (lieBasis N α) (Ys 0) * inner ℝ (lieBasis N β) (Ys 1)) := by
  unfold bil
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_univ_two, smul_eq_mul, mul_one]
  rfl

theorem bilin_expand (B : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ) (Y Z : Lie N) :
    B Y Z = ∑ α, ∑ β, B (lieBasis N α) (lieBasis N β) *
      (inner ℝ (lieBasis N α) Y * inner ℝ (lieBasis N β) Z) := by
  conv_lhs => rw [← (lieBasis N).sum_repr' Y, ← (lieBasis N).sum_repr' Z]
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  ring

/-- **`𝔣^W`**. -/
def FwF (D : Form N 2) (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (b : ℕ) : Form N 2 := fun es =>
  bil (fun α β => Bw D Ustar b (es 0) (es 1) (lieBasis N α) (lieBasis N β)) es

theorem FwF_apply (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) (es : Fin 2 → Link ℤ)
    (Ys : Fin 2 → Lie N) : FwF D Ustar b es Ys = Bw D Ustar b (es 0) (es 1) (Ys 0) (Ys 1) := by
  unfold FwF
  rw [bil_apply]
  have h := bilin_expand (BwL hD hc hJ (es 0) (es 1)) (Ys 0) (Ys 1)
  simp only [BwL, LinearMap.mk₂_apply] at h
  exact h.symm

/-- `e^{-c|g|} e^{-c₁|cell(g+z) - e|} ≤ e^{mb} e^{-m|e|} e^{-m|g|}` for `m ≤ c/2, c₁/2`. -/
theorem exp_decay_le {m : ℝ} (hm : 0 ≤ m) (hmc : 2 * m ≤ c) (hmc₁ : 2 * m ≤ c₁) (z : Dir → Fin b)
    (g e : Link ℤ) :
    Real.exp (-(c * pdist g.1 0)) * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) g).1) e.1)) ≤
      Real.exp (m * b) * Real.exp (-(m * pdist e.1 0)) * Real.exp (-(m * pdist g.1 0)) := by
  set d : ℝ := (pdist (cellZ b (Lib.Misc.tl (cpt z) g).1) e.1 : ℝ)
  set G : ℝ := (pdist g.1 0 : ℝ)
  set E : ℝ := (pdist e.1 0 : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have t1 := YMFlow.Lib.Series.pdist_le_add e.1 (cellZ b (Lib.Misc.tl (cpt z) g).1)
  have t2 : (pdist (cellZ b (Lib.Misc.tl (cpt z) g).1) 0 : ℝ) ≤ pdist (Lib.Misc.tl (cpt z) g).1 0 := by
    exact_mod_cast YMFlow.Lib.Taylor.pdist_cellZ_le b _
  have t3 : (pdist (Lib.Misc.tl (cpt z) g).1 0 : ℝ) ≤ pdist (cpt z) 0 + pdist g.1 0 := by
    have := YMFlow.Lib.Series.pdist_le_add (g.1 + cpt z) g.1
    have h2 : pdist (g.1 + cpt z) g.1 = pdist (cpt z) 0 := by
      rw [YMFlow.Lib.Series.pdist_eq_sub, show g.1 - (g.1 + cpt z) = -cpt z by abel, YMFlow.Lib.Series.pdist_neg]
    rw [h2] at this
    show (pdist (g.1 + cpt z) 0 : ℝ) ≤ _
    linarith
  have t4 := pdist_cpt_le z
  have hd' : d = (pdist (cellZ b (Lib.Misc.tl (cpt z) g).1) e.1 : ℝ) := rfl
  have t1' : E ≤ (pdist (cellZ b (Lib.Misc.tl (cpt z) g).1) 0 : ℝ) + d := by
    rw [hd', Lib.LatticeSym.pdist_comm' (cellZ b (Lib.Misc.tl (cpt z) g).1) e.1]; exact t1
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

end YMFlow.M2.Proofs.FixedField.P2
