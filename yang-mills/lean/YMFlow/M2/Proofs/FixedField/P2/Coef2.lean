module

public import YMFlow.M2.Proofs.FixedField.P2.Coef
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.LatticeSym.LatticeSym04
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Taylor.Taylor24

/-!
# l.fixedfield (i), helper: `[t²]𝔣^W(U^{(t)}) = 0`

`Σ_e J(g,e)A^{(1)}_e = Ã^{(1)}_g` (l.criticalfield (iii), `sum_J_magA1`), `Ã^{(1)}(·+v) = b⁻²(A^{(1)} + ∇Ψ_v)`
(`magTildeA1_shift`), so by the Ward identity of `D` every pairing is `b⁻⁴Q_D(A^{(1)}, A^{(1)})`
(`P1.Q_gauge`), and `Σ_{e₁,e₂}𝔣^W(e₁,e₂)[A^{(1)}_{e₁}, A^{(1)}_{e₂}] = 0` when `Q_D(A^{(1)}, A^{(1)}) = 0`
(`tsum_FwF_magA1`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ} {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {b : ℕ} {CJ c₁ : ℝ} {D : Form N 2} {c M : ℝ}

theorem norm_magA1_le (X : Lie N) (e : Link ℤ) : ‖magA1 X e‖ ≤ ‖X‖ * (1 + pdist e.1 0) := by
  unfold magA1
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have := YMFlow.Lib.LatticeSym.abs_le_pdist e.1 0
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  · simp only [norm_zero]; positivity

theorem growsPoly_magA1 (X : Lie N) : GrowsPoly (magA1 X) :=
  ⟨‖X‖, 1, fun e => by simpa using norm_magA1_le X e⟩

/-- The terms `J(g,e)A_e` are summable over `e`. -/
theorem summable_J_magA1 (hJ : JBound Ustar b CJ c₁) (X : Lie N) (g : Link ℤ) :
    Summable fun e => ‖Jm Ustar g e (magA1 X e)‖ := by
  obtain ⟨hCJ, hc₁, hJb⟩ := hJ
  set p := cellZ b g.1
  have hs := (summable_link_pow_exp hc₁ 1).mul_left (CJ * ‖X‖ * Real.exp (c₁ * pdist p 0))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) hs
  have h1 := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hJb g e) (norm_magA1_le X e) (norm_nonneg _) (by positivity))
  have h2 : Real.exp (-(c₁ * pdist p e.1)) ≤ Real.exp (c₁ * pdist p 0) * Real.exp (-(c₁ * pdist e.1 0)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := YMFlow.Lib.Series.pdist_le_add e.1 p
    rw [Lib.LatticeSym.pdist_comm' e.1 p] at this
    nlinarith
  calc ‖Jm Ustar g e (magA1 X e)‖ ≤ CJ * Real.exp (-(c₁ * pdist p e.1)) * (‖X‖ * (1 + pdist e.1 0)) := h1
    _ ≤ CJ * (Real.exp (c₁ * pdist p 0) * Real.exp (-(c₁ * pdist e.1 0))) * (‖X‖ * (1 + pdist e.1 0)) := by
        gcongr
    _ = CJ * ‖X‖ * Real.exp (c₁ * pdist p 0) * ((1 + (pdist e.1 0 : ℝ)) ^ 1 * Real.exp (-(c₁ * pdist e.1 0))) := by
        ring

/-- `taylorInsert` of order one as a sum over the links. -/
theorem taylorInsert_one (G : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) :
    taylorInsert G A 1 = ∑' e, dirDeriv G 0 ![e] ![A e] := by
  unfold taylorInsert
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  rw [← (Equiv.funUnique (Fin 1) (Link ℤ)).symm.tsum_eq]
  refine tsum_congr fun e => ?_
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- **`Σ_e J(g,e)A^{(1)}_e = Ã^{(1)}_g`.** -/
theorem sum_J_magA1 (hJ : JBound Ustar b CJ c₁) (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0) (X : Lie N)
    (hT : ∀ g α, taylorInsert (Lib.Taylor.Gα Ustar g α) (magA1 X) 1 = inner ℝ (lieBasis N α) (magTildeA1 b X g))
    (g : Link ℤ) : ∑' e, Jm Ustar g e (magA1 X e) = magTildeA1 b X g := by
  refine InnerProductSpace.ext_inner_left_basis (lieBasis N).toBasis fun α => ?_
  rw [OrthonormalBasis.coe_toBasis, ← hT g α, taylorInsert_one]
  have h := (innerSL ℝ (lieBasis N α)).map_tsum (summable_J_magA1 hJ X g).of_norm
  simp only [innerSL_apply_apply] at h
  rw [h]
  exact tsum_congr fun e => inner_Jm (hsm g) e _ α

/-- `Ψ_v(y) = (v_1 y_2 - φ_b(y + v))X`. -/
def psiV (b : ℕ) (X : Lie N) (v : Pt ℤ) (y : Pt ℤ) : Lie N :=
  ((v 0 : ℝ) * (y 1 : ℝ) - YMFlow.Lib.Taylor.phB b (y + v)) • X

theorem magA1_eq_th1 (X : Lie N) (e : Link ℤ) : magA1 X e = YMFlow.Lib.Laplace.th1 e • X := by
  unfold magA1 YMFlow.Lib.Laplace.th1
  split_ifs <;> simp

/-- **`Ã^{(1)}(· + v) = b⁻²(A^{(1)} + ∇Ψ_v)`.** -/
theorem magTildeA1_shift (b : ℕ) (X : Lie N) (v : Pt ℤ) (g : Link ℤ) :
    magTildeA1 b X (Lib.Misc.tl v g) = ((b : ℝ) ^ 2)⁻¹ • (magA1 X g + grad (psiV b X v) g) := by
  rw [YMFlow.Lib.Taylor.magTildeA1_eq, magA1_eq_th1]
  simp only [YMFlow.Lib.Taylor.aT, YMFlow.Lib.Taylor.thB, grad, psiV, Lib.Misc.tl, Link.tgt, ← add_smul, ← sub_smul,
    smul_smul]
  congr 1
  rw [div_eq_inv_mul]
  congr 1
  have e1 : g.1 + v + unit g.2 = g.1 + unit g.2 + v := add_right_comm _ _ _
  rw [e1]
  obtain ⟨x, i⟩ := g
  simp only [YMFlow.Lib.Laplace.th1, Pi.add_apply, unit, Pi.single_apply]
  by_cases hi : i = 1
  · subst hi; simp; ring
  · have h1 : (1 : Dir) ≠ i := Ne.symm hi
    simp [hi, h1]

theorem growsPolyPt_psiV (hb : 0 < b) (X : Lie N) (v : Pt ℤ) : GrowsPolyPt (psiV b X v) := by
  refine ⟨(|(v 0 : ℝ)| + b + b * |(v 0 : ℝ)|) * ‖X‖, 1, fun y => ?_⟩
  have hy0 := YMFlow.Lib.LatticeSym.abs_le_pdist y 0
  have hy1 := YMFlow.Lib.LatticeSym.abs_le_pdist y 1
  have hph : |YMFlow.Lib.Taylor.phB b (y + v)| ≤ b * (|(y 0 : ℝ)| + |(v 0 : ℝ)|) := by
    unfold YMFlow.Lib.Taylor.phB
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have hm0 := Int.emod_nonneg ((y + v) 1) hb'.ne'
    have hm1 := Int.emod_lt_of_pos ((y + v) 1) hb'
    have hm : |((((y + v) 1 % (b : ℤ)) : ℤ) : ℝ)| ≤ b := by
      rw [abs_le]; constructor
      · have : (0 : ℝ) ≤ (((y + v) 1 % (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast hm0
        have : (0 : ℝ) ≤ b := by positivity
        linarith
      · exact_mod_cast hm1.le
    rw [abs_mul, Pi.add_apply, Int.cast_add]
    calc |((y 0 : ℤ) : ℝ) + ((v 0 : ℤ) : ℝ)| * |((((y + v) 1 % (b : ℤ)) : ℤ) : ℝ)|
        ≤ (|((y 0 : ℤ) : ℝ)| + |((v 0 : ℤ) : ℝ)|) * b :=
          mul_le_mul (abs_add_le _ _) hm (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold psiV
  rw [norm_smul, Real.norm_eq_abs, pow_one]
  have h1 : |(v 0 : ℝ) * (y 1 : ℝ) - YMFlow.Lib.Taylor.phB b (y + v)| ≤
      (|(v 0 : ℝ)| + b + b * |(v 0 : ℝ)|) * (1 + pdist y 0) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hv : 0 ≤ |(v 0 : ℝ)| := abs_nonneg _
    have hbr : (0 : ℝ) ≤ b := by positivity
    have hp : (0 : ℝ) ≤ pdist y 0 := by positivity
    have k1 := mul_le_mul_of_nonneg_left hy1 hv
    have k2 := mul_le_mul_of_nonneg_left hy0 hbr
    have k3 : 0 ≤ |(v 0 : ℝ)| * pdist y 0 := mul_nonneg hv hp
    have k4 : 0 ≤ (b : ℝ) * |(v 0 : ℝ)| * pdist y 0 := by positivity
    nlinarith
  calc |(v 0 : ℝ) * (y 1 : ℝ) - YMFlow.Lib.Taylor.phB b (y + v)| * ‖X‖
      ≤ (|(v 0 : ℝ)| + b + b * |(v 0 : ℝ)|) * (1 + pdist y 0) * ‖X‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

/-- **`Σ_{e₁,e₂} 𝔣^W(e₁,e₂)[A^{(1)}_{e₁}, A^{(1)}_{e₂}] = b⁴ b^{-4} … = 0`** when `Q_D(A^{(1)}, A^{(1)}) = 0`. -/
theorem tsum_FwF_magA1 (hb : 0 < b) (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁)
    (hS : D.IsSymm) (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0)
    (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0) (X : Lie N)
    (hT : ∀ g α, taylorInsert (Lib.Taylor.Gα Ustar g α) (magA1 X) 1 = inner ℝ (lieBasis N α) (magTildeA1 b X g))
    (hQ : Qp D (magA1 X) (magA1 X) = 0) :
    ∑' es : Fin 2 → Link ℤ, FwF D Ustar b es (fun i => magA1 X (es i)) = 0 := by
  rw [tsum_FwF hD hc hJ (CA := ‖X‖) (norm_magA1_le X)]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hf : (fun g => ∑' e, jf Ustar z e (magA1 X e) g) =
      ((b : ℝ) ^ 2)⁻¹ • (magA1 X + grad (psiV b X (cpt z))) := by
    funext g
    simp only [jf]
    rw [sum_J_magA1 hJ hsm X hT, magTildeA1_shift]
    rfl
  rw [hf, Q_gauge hD hc hS hW (growsPolyPt_psiV hb X _) (growsPoly_magA1 X), hQ, mul_zero]

end YMFlow.M2.Proofs.FixedField.P2
