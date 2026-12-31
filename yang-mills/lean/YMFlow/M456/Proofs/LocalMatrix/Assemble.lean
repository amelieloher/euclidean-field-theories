module

public import YMFlow.M456.Proofs.LocalMatrix.Sums
public import YMFlow.M456.Proofs.LocalMatrix.ESum
public import YMFlow.M456.Proofs.LocalMatrix.Block

/-!
# l.localmatrix: the block at `(e, f)`

`block(Hess S(U) - α K[U])(e, f)` against `block(Hess H(1) - α K^Λ I)(e, f)` (13:28): with `P = U[x,y]` and
`Y'' = Ad_P Y'`, the bilinear form of the first block at `(Y, Y')` is
`α (Hess W(U)[Y_e, Y'_f] - Hess W(1)[Y_e, Y''_f]) + Hess E(U)[Y_e, Y'_f] - Hess E(1)[Y_e, Y''_f]` plus the
bilinear form of the second block at `(Y, Y'')`, because `Hess H(1) = Hess S(1)` (`vHess_H_one`, part (iv)
of d.admissible). Hence `block_le`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow YMFlow.M2 Filter Topology

variable {N : ℕ} {L : ℕ+} {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- `Hess H(1) = Hess S(1)`: `H - S` is constant near the flat field. -/
theorem vHess_H_one (hN : 2 ≤ N) (hc : 0 < c) (d : AdmissibleData N c C Cj L α H)
    (B : Field (Torus L) (Lie N)) : vHess H 1 B = vHess (Sd d) 1 B := by
  obtain ⟨k, hk⟩ := YMFlow.Lib.Taylor.eventually_H_eq hN hc d
  rw [YMFlow.Lib.Taylor.vHess_one_eq, YMFlow.Lib.Taylor.vHess_one_eq]
  have ht : Tendsto (fun t : ℝ => t • B) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ => t • B := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  have hev : (fun t : ℝ => H (expField (t • B))) =ᶠ[𝓝 0]
      fun t => (k + α * d.W.onTorus (1 : Field (Torus L) (SU N))) + Sd d (expField (t • B)) := by
    filter_upwards [ht.eventually hk] with t ht
    rw [ht]
    unfold YMFlow.Lib.Taylor.psiS Sd
    ring
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_add (by norm_num)]

/-- `Ad_P` as a linear map. -/
@[expose] def adL (P : SU N) : Lie N →ₗ[ℝ] Lie N where
  toFun := adSU P
  map_add' := YMFlow.Lib.SUChart.adSU_add P
  map_smul' := YMFlow.Lib.SUChart.adSU_smul P

/-- The bilinear form `(Y, Y') ↦ Q[Y at e, Y' at f] - a ⟪Y, Ad_P Y'⟫` of a block. -/
@[expose] def blockBil (Q : Field (Torus L) (Lie N) →ₗ[ℝ] Field (Torus L) (Lie N) →ₗ[ℝ] ℝ)
    (e f : Link (Torus L)) (a : ℝ) (P : SU N) : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ :=
  Q.compl₁₂ (LinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e)
      (LinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) f) -
    a • (innerₗ (Lie N)).compl₂ (adL P)

theorem blockBil_apply (Q : Field (Torus L) (Lie N) →ₗ[ℝ] Field (Torus L) (Lie N) →ₗ[ℝ] ℝ)
    (e f : Link (Torus L)) (a : ℝ) (P : SU N) (Y Y' : Lie N) :
    blockBil Q e f a P Y Y' = Q (atLink e Y) (atLink f Y') - a * inner ℝ Y (adSU P Y') := rfl

theorem basisAt_eq (e : Link (Torus L)) (a : LieIdx N) : basisAt (e, a) = atLink e (lieBasis N a) := rfl

theorem block_entries_U (d : AdmissibleData N c C Cj L α H) (Kk : Link ℤ → Link ℤ → ℝ)
    (U : Field (Torus L) (SU N)) (e f : Link (Torus L)) (a b : LieIdx N) :
    blockOf (formMat (vHess (Sd d) U) - α • transportedKern Kk U) e f a b =
      blockBil (phiSL d U) e f (α * perKern L L Kk e f) (transportProd U e.1 f.1)
        (lieBasis N a) (lieBasis N b) := by
  rw [blockBil_apply, phiSL_apply]
  simp only [blockOf, Matrix.sub_apply, Matrix.smul_apply, formMat, bilinOf_vHess_Sd, transportedKern,
    smul_eq_mul, basisAt_eq]
  ring

theorem block_entries_one (hN : 2 ≤ N) (hc : 0 < c) (d : AdmissibleData N c C Cj L α H) (k : ℝ)
    (e f : Link (Torus L)) (a b : LieIdx N) :
    (blockOf (formMat (vHess H 1)) e f - k • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) a b =
      blockBil (phiSL d 1) e f k 1 (lieBasis N a) (lieBasis N b) := by
  rw [blockBil_apply, phiSL_apply]
  have hH : vHess H 1 = vHess (Sd d) 1 := funext (vHess_H_one hN hc d)
  simp only [Matrix.sub_apply, Matrix.smul_apply, blockOf, formMat, hH, bilinOf_vHess_Sd, smul_eq_mul,
    basisAt_eq, Matrix.one_apply, YMFlow.Lib.SUChart.adSU_one, orthonormal_iff_ite.1 (lieBasis N).orthonormal]

/-- The norm of the block at `(e, f)` of `Hess S(U) - α K[U]`. -/
theorem block_le (hT : TreeGauge.TStmt N) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Cs * absSU V) (hN : 2 ≤ N) (hc : 0 < c)
    (d : AdmissibleData N c C Cj L α H) (hα : 0 ≤ α) (Kk : Link ℤ → Link ℤ → ℝ)
    (U : Field (Torus L) (SU N)) (e f : Link (Torus L)) :
    matOpNorm (blockOf (formMat (vHess (Sd d) U) - α • transportedKern Kk U) e f) ≤
      α * ∑ z, ∑' X, tB d.W Cs U e f X z +
        (∑ X, (grpCoef (d.E X) X U ![e, f]).toReal + ∑ X, (grpCoef (d.E X) X 1 ![e, f]).toReal) +
        matOpNorm (blockOf (formMat (vHess H 1)) e f -
          (α * perKern L L Kk e f) • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := by
  have hB1 : 0 ≤ ∑ z, ∑' X, tB d.W Cs U e f X z :=
    Finset.sum_nonneg fun z _ => tsum_nonneg fun X => tB_nonneg d.W hCs U e f X z
  have hE1 : 0 ≤ ∑ X, (grpCoef (d.E X) X U ![e, f]).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hE2 : 0 ≤ ∑ X, (grpCoef (d.E X) X 1 ![e, f]).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hM : 0 ≤ matOpNorm (blockOf (formMat (vHess H 1)) e f -
      (α * perKern L L Kk e f) • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := norm_nonneg _
  refine matOpNorm_le_of_bilin _ (block_entries_U d Kk U e f) (by positivity) fun Y Y' hY hY' => ?_
  set P := transportProd U e.1 f.1
  have hY'' : ‖adSU P Y'‖ ≤ 1 := by rw [YMFlow.Lib.SUChart.norm_adSU]; exact hY'
  have key : blockBil (phiSL d U) e f (α * perKern L L Kk e f) P Y Y' =
      α * (phiW d.W U (atLink e Y) (atLink f Y') - phiW d.W 1 (atLink e Y) (atLink f (adSU P Y'))) +
        phiE d U (atLink e Y) (atLink f Y') - phiE d 1 (atLink e Y) (atLink f (adSU P Y')) +
        blockBil (phiSL d 1) e f (α * perKern L L Kk e f) 1 Y (adSU P Y') := by
    rw [blockBil_apply, blockBil_apply, phiSL_apply, phiSL_apply, YMFlow.Lib.SUChart.adSU_one]
    unfold phiS
    ring
  rw [key]
  have h1 := abs_phiW_diff_le hT hCs hlog d.W U e f hY hY'
  have h2 := abs_phiE_le d U e f hY hY'
  have h3 := abs_phiE_le d 1 e f hY hY''
  have h4 := abs_bilin_le (blockBil (phiSL d 1) e f (α * perKern L L Kk e f) 1)
    (block_entries_one hN hc d (α * perKern L L Kk e f) e f) Y (adSU P Y')
  have h4' : matOpNorm (blockOf (formMat (vHess H 1)) e f -
      (α * perKern L L Kk e f) • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) * ‖Y‖ * ‖adSU P Y'‖ ≤
      matOpNorm (blockOf (formMat (vHess H 1)) e f -
        (α * perKern L L Kk e f) • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := by
    have := mul_le_mul hY hY'' (norm_nonneg _) zero_le_one
    rw [mul_assoc]
    nlinarith
  have hx : |α * (phiW d.W U (atLink e Y) (atLink f Y') - phiW d.W 1 (atLink e Y) (atLink f (adSU P Y')))| ≤
      α * ∑ z, ∑' X, tB d.W Cs U e f X z := by
    rw [abs_mul, abs_of_nonneg hα]; exact mul_le_mul_of_nonneg_left h1 hα
  have a1 := abs_le.1 hx
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 (h4.trans h4')
  rw [abs_le]
  constructor <;> linarith

end YMFlow.M456.Proofs.LocalMatrix
