module

public import SigmaModel.Proofs.Step.Exact.KernelVector
public import SigmaModel.Proofs.Step.PolynomialSums.Spins

/-! Exact vector identities for the formal step (L1899–L1903, L1218–L1220). -/

public section

namespace SigmaModel.ExactKernel

open ObsFold PolynomialSums

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The two-sided absolute kernel bounds and the exact identities on the given periods. -/
structure ExactData (I : FormalInput G G') : Prop where
  exact : I.ops.IsExact I.fine.step I.coarse.step I.c₀
  rows : AbsBound I.rows
  rows' : AbsBound I.rows'
  pred : AbsBound I.ops.pred
  avg : AbsBound I.ops.avg
  M : AbsBound I.ops.isoM
  N : AbsBound I.ops.isoN
  spin : UniformVec I.fineSpin

private theorem abs_restrict_left {A B D : Type} {K : B → D → ℝ}
    (hK : AbsBound K) (f : A → B) (hf : Function.Injective f) :
    AbsBound (fun x y => K (f x) y) := by
  obtain ⟨r, c, hr, hc, h⟩ := hK
  refine ⟨r, c, hr, hc, fun x => h.1 (f x), ?_⟩
  intro y
  exact ⟨(h.2 y).1.comp_injective hf,
    (tsum_comp_le_tsum_of_inj (h.2 y).1 (fun _ => by positivity) hf).trans (h.2 y).2⟩

variable {I : FormalInput G G'} (h : ExactData I)

include h

private theorem coarse_adjoint :
    (fun Y r => I.ops.isoM (Sum.inr Y) r) = kerT I.rows' :=
  funext fun Y => funext fun r => h.exact.isoM_coarse Y r

private theorem fine_adjoint_mul :
    kerMul (fun r ρ => I.ops.isoM (Sum.inl ρ) r) I.rows =
      kerMul I.rows' I.ops.avg := by
  have hc : (fun r Y => I.ops.isoM (Sum.inr Y) r) = I.rows' :=
    funext fun r => funext fun Y => h.exact.isoM_coarse Y r
  rw [← hc]
  exact funext fun r => funext fun x => h.exact.isoM_fine r x

private theorem fine_carry (r : RowOf G) :
    I.carry (Sum.inl r) = kerVec I.rows (kerVec I.ops.pred outSpin) r := by
  let M₁ := fun (ρ : RowOf G) t => I.ops.isoM (Sum.inl ρ) t
  have hM₁ : AbsBound M₁ := abs_restrict_left h.M Sum.inl Sum.inl_injective
  have he : kerMul M₁ I.rows' = kerMul I.rows I.ops.pred :=
    funext fun ρ => funext fun Y => h.exact.isoM_pred ρ Y
  change kerVec M₁ (kerVec I.rows' outSpin) r = _
  rw [kerVec_mul hM₁ h.rows' uniform_outSpin, he,
    ← kerVec_mul h.rows h.pred uniform_outSpin]

private theorem coarse_carry (Y : G') :
    I.carry (Sum.inr Y) = outSpin Y - kerVec I.ops.avg (kerVec I.ops.pred outSpin) Y := by
  let M₂ := fun (Z : G') t => I.ops.isoM (Sum.inr Z) t
  have hM₂ : M₂ = kerT I.rows' := coarse_adjoint h
  have he : kerMul (kerT I.rows') I.rows' =
      fun Y Z => kerOne Y Z - kerMul I.ops.avg I.ops.pred Y Z :=
    funext fun Y => funext fun Z => h.exact.next_eq Y Z
  change kerVec M₂ (kerVec I.rows' outSpin) Y = _
  rw [hM₂, kerVec_mul h.rows'.transpose h.rows' uniform_outSpin, he,
    kerVec_sub_kernel absBound_one (h.avg.mul h.pred).2 uniform_outSpin, kerVec_one,
    ← kerVec_mul h.avg h.pred uniform_outSpin]

theorem physical_eq {q : G → FormalVec G G'} (hq : UniformVec q)
    (d : G' → FormalVec G G') (r : RowOf G) (Y : G') :
    I.physicalAt q d (Sum.inl r) = kerVec I.rows (fun x =>
      q x - kerVec I.ops.pred outSpin x) r ∧
    I.physicalAt q d (Sum.inr Y) = kerVec I.ops.avg (kerVec I.ops.pred outSpin) Y - d Y := by
  constructor
  · change kerVec I.rows q r - I.carry (Sum.inl r) = _
    rw [fine_carry h, kerVec_sub h.rows hq (uniform_kernel h.pred uniform_outSpin)]
  · change outSpin Y - d Y - I.carry (Sum.inr Y) = _
    rw [coarse_carry h]
    abel

omit h in
private theorem uniform_inverseSqrt {X X' A : Type} {F : A → Formal X X'}
    (hF : Uniform F) : Uniform (fun i => formalInvSqrt (F i)) := by
  have h₂ : Uniform (fun i => F i ^ 2) := by
    simpa only [pow_two] using uniform_mul hF hF
  have h₃ : Uniform (fun i => F i ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul] using uniform_mul (uniform_mul hF hF) hF
  unfold formalInvSqrt
  exact uniform_add (uniform_add (uniform_add (uniform_const _)
    (uniform_smul hF (bounded_const _)))
    (uniform_smul h₂ (bounded_const _))) (uniform_smul h₃ (bounded_const _))

private theorem uniform_blockDir : UniformVec I.blockDir :=
  let hm : UniformVec I.blockMean := uniform_kernel h.avg h.spin
  uniform_vec_smul (uniform_inverseSqrt (uniform_sub (uniform_const _) (uniform_dot hm hm))) hm

theorem cross_eq (r : RowOf G') :
    I.crossTerm r = formalDot (kerVec I.rows' outSpin r)
      (kerVec I.rows' (fun Y => I.blockMean Y - I.blockDir Y) r) := by
  let M₁ := fun (t : RowOf G') (ρ : RowOf G) => I.ops.isoM (Sum.inl ρ) t
  have hM₁ : AbsBound M₁ := (abs_restrict_left h.M Sum.inl Sum.inl_injective).transpose
  have hM₂ : (fun t Y => I.ops.isoM (Sum.inr Y) t) = I.rows' :=
    funext fun t => funext fun Y => h.exact.isoM_coarse Y t
  have hdir := uniform_blockDir h
  have hmean : UniformVec I.blockMean := uniform_kernel h.avg h.spin
  have he : kerVec (kerT I.ops.isoM)
      (Sum.elim (kerVec I.rows I.fineSpin) fun Y => outSpin Y - I.blockDir Y) =
      fun t => kerVec M₁ (kerVec I.rows I.fineSpin) t +
        kerVec I.rows' (fun Y => outSpin Y - I.blockDir Y) t := by
    have he' : kerT I.ops.isoM = fun t => Sum.elim (M₁ t) (I.rows' t) := by
      funext t x
      cases x with
      | inl ρ => rfl
      | inr Y => exact h.exact.isoM_coarse Y t
    rw [he', kerVec_sum_elim hM₁ h.rows' (uniform_kernel h.rows h.spin)
      (uniform_vec_sub uniform_outSpin hdir)]
  have hf : kerVec M₁ (kerVec I.rows I.fineSpin) =
      kerVec I.rows' I.blockMean := by
    rw [kerVec_mul hM₁ h.rows h.spin, fine_adjoint_mul h,
      ← kerVec_mul h.rows' h.avg h.spin]
    rfl
  unfold FormalInput.crossTerm FormalInput.dual
  rw [he, hf, kerVec_sub h.rows' uniform_outSpin hdir,
    kerVec_sub h.rows' hmean hdir]
  congr 1
  rw [add_sub_assoc, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg]

omit h [AddCommGroup G] [AddCommGroup G'] in
private theorem dot_zero_right (U : FormalVec G G') : formalDot U 0 = 0 := by
  ext j m
  simp only [formalDot, formalSum, Pi.zero_apply, mul_zero, zero_mul,
    PowerSeries.coeff_mk, map_zero]
  change (∑' _ : Leg G G' × Leg G G', (0 : ℝ)) = 0
  exact tsum_zero

theorem normal_eq (t : RowOf G' ⊕ G') : I.normalTerm t = 0 := by
  have he : kerMul I.ops.isoN I.rows' = 0 :=
    funext fun h' => funext fun Y => h.exact.isoN_zero h' Y
  have hz : kerVec I.ops.isoN I.dual = 0 := by
    unfold FormalInput.dual
    rw [kerVec_mul h.N h.rows' uniform_outSpin, he]
    exact kerVec_zero _
  simp [FormalInput.normalTerm, hz, dot_zero_right]

theorem defect_eq (r : RowOf G') : I.defectTerm r = 0 := by
  have hd : UniformVec I.dual := uniform_kernel h.rows' uniform_outSpin
  have he : (fun r t => kerMul (kerT I.ops.isoM) I.ops.isoM r t +
      kerMul (kerT I.ops.isoN) I.ops.isoN r t) = kerOne :=
    funext fun r => funext fun t => h.exact.isometry r t
  have hi := congrFun (congrArg (fun K => kerVec K I.dual) he) r
  rw [kerVec_add_kernel (h.M.transpose.mul h.M).2 (h.N.transpose.mul h.N).2 hd,
    kerVec_one, ← kerVec_mul h.M.transpose h.M hd,
    ← kerVec_mul h.N.transpose h.N hd] at hi
  unfold FormalInput.defectTerm FormalInput.carry
  have hz : I.dual r - kerVec (kerT I.ops.isoM) (kerVec I.ops.isoM I.dual) r -
      kerVec (kerT I.ops.isoN) (kerVec I.ops.isoN I.dual) r = 0 := by
    rw [← hi]
    change (_ + _) - _ - _ = (0 : FormalVec G G')
    rw [add_comm, add_sub_cancel_right, sub_self]
  rw [hz, dot_zero_right, smul_zero]

end SigmaModel.ExactKernel
