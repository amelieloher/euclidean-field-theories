module

public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-!
# The folded step identities for TorusStep (L780, L932-L945, L1009-L1011)

Apply periodisation to the plane identities, including the adjoints and the two sum-indexed
kernels in the isometry equation.
-/

@[expose] public section

namespace SigmaModel.ObsTorus

open ObsFold PeriodQuotient

variable {Γ G G' : Type} [AddGroup Γ] [AddCommGroup G] [AddCommGroup G']

/-- The two period quotients induce the fold on every index space of the step. -/
noncomputable def foldedOps (P : PeriodQuotient Γ Lattice G) (Q : PeriodQuotient Γ Lattice G')
    (O : StepOps Lattice Lattice) : StepOps G G' where
  cov := P.fold P O.cov
  pred := P.fold Q O.pred
  avg := Q.fold P O.avg
  root := P.edges.fold P.edges O.root
  root' := Q.edges.fold Q.edges O.root'
  isoM := (P.rows.sum Q).fold Q.rows O.isoM
  isoN := (Q.rows.sum Q).fold Q.rows O.isoN

private theorem fold_inl {X Y Z U V W : Type}
    (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V) (R : PeriodQuotient Γ Z W)
    (K : X ⊕ Y → Z → ℝ) :
    P.fold R (fun x z => K (Sum.inl x) z) = fun u w => (P.sum Q).fold R K (Sum.inl u) w := rfl

private theorem fold_inr {X Y Z U V W : Type}
    (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V) (R : PeriodQuotient Γ Z W)
    (K : X ⊕ Y → Z → ℝ) :
    Q.fold R (fun y z => K (Sum.inr y) z) = fun v w => (P.sum Q).fold R K (Sum.inr v) w := rfl

private theorem fold_symm {X U : Type} (P : PeriodQuotient Γ X U)
    {A : X → X → ℝ} (hinv : P.Invariant P A) (hs : ∀ x y, A x y = A y x) :
    ∀ x y, P.fold P A x y = P.fold P A y x := by
  have he : kerT A = A := funext fun x => funext fun y => hs y x
  have h := P.fold_transpose P hinv
  rw [he] at h
  exact fun x y => congrFun (congrFun h x) y

private theorem fold_gramTerm {X Y U V : Type} (P : PeriodQuotient Γ X U)
    (Q : PeriodQuotient Γ Y V) {A : Y → X → ℝ}
    (hA : AbsBound A) (hi : Q.Invariant P A) :
    P.fold P (kerMul (kerT A) A) = kerMul (kerT (Q.fold P A)) (Q.fold P A) := by
  rw [P.fold_mul Q P hA.transpose hA hi, Q.fold_transpose P hi]

/-- Absolute sums and translation invariance for the primitive kernels used by the identities. -/
structure StepCompatibility (P : PeriodQuotient Γ Lattice G) (Q : PeriodQuotient Γ Lattice G')
    (O : StepOps Lattice Lattice) : Prop where
  cov_abs : AbsBound O.cov
  avg_abs : AbsBound O.avg
  root_abs : AbsBound O.root
  root'_abs : AbsBound O.root'
  fine_abs : AbsBound (fun ρ r => O.isoM (Sum.inl ρ) r)
  coarse_abs : AbsBound (fun Y r => O.isoM (Sum.inr Y) r)
  isoN_abs : AbsBound O.isoN
  cov_inv : P.Invariant P O.cov
  avg_inv : Q.Invariant P O.avg
  root_inv : P.edges.Invariant P.edges O.root
  root'_inv : Q.edges.Invariant Q.edges O.root'
  grad_inv : P.edges.Invariant P (gradKer unitStep)
  grad'_inv : Q.edges.Invariant Q (gradKer unitStep)
  fine_inv : P.rows.Invariant Q.rows (fun ρ r => O.isoM (Sum.inl ρ) r)
  isoN_inv : (Q.rows.sum Q).Invariant Q.rows O.isoN

theorem exact_fold (P : PeriodQuotient Γ Lattice G) (Q : PeriodQuotient Γ Lattice G')
    (T : Periods G) (T' : Periods G') (hp : P.proj = T.proj) (hq : Q.proj = T'.proj)
    {O : StepOps Lattice Lattice} {c₀ : ℝ} (h : O.IsExact unitStep unitStep c₀)
    (hk : StepCompatibility P Q O) : (foldedOps P Q O).IsExact T.step T'.step c₀ := by
  let U := foldedOps P Q O
  let D := rowKer unitStep c₀ O.root
  let D' := rowKer unitStep c₀ O.root'
  let M₁ (ρ : RowOf Lattice) r := O.isoM (Sum.inl ρ) r
  let M₂ (Y : Lattice) r := O.isoM (Sum.inr Y) r
  have hd : AbsBound D := row_abs c₀ hk.root_abs
  have hd' : AbsBound D' := row_abs c₀ hk.root'_abs
  have hdi : P.rows.Invariant P D := row_invariant P hk.root_inv hk.grad_inv
  have hdi' : Q.rows.Invariant Q D' := row_invariant Q hk.root'_inv hk.grad'_inv
  have hm₂ : M₂ = kerT D' := funext fun Y => funext fun r => h.isoM_coarse Y r
  have hm₂i : Q.Invariant Q.rows M₂ := hm₂ ▸ hdi'.transpose
  have hm : AbsBound O.isoM := abs_sum_rows hk.fine_abs hk.coarse_abs
  have hmi : (P.rows.sum Q).Invariant Q.rows O.isoM := by
    intro a x r
    cases x with
    | inl ρ => exact hk.fine_inv a ρ r
    | inr Y => exact hm₂i a Y r
  have hpf : P.fold Q O.pred = kerMul U.cov (kerT U.avg) := by
    rw [h.pred_eq, P.fold_mul P Q hk.cov_abs hk.avg_abs.transpose hk.avg_inv.transpose,
      Q.fold_transpose P hk.avg_inv]
    rfl
  have hpabs : AbsBound O.pred := h.pred_eq ▸ (hk.cov_abs.mul hk.avg_abs.transpose).2
  have hpi : P.Invariant Q O.pred := h.pred_eq ▸ hk.cov_inv.mul hk.avg_inv.transpose
  have hdf : P.rows.fold P D = rowKer T.step c₀ U.root :=
    fold_row P T hp c₀ hk.root_abs hk.grad_inv
  have hdf' : Q.rows.fold Q D' = rowKer T'.step c₀ U.root' :=
    fold_row Q T' hq c₀ hk.root'_abs hk.grad'_inv
  have hM₁ : P.rows.fold Q.rows M₁ = fun ρ r => U.isoM (Sum.inl ρ) r :=
    fold_inl P.rows Q Q.rows O.isoM
  have hM₂ : Q.fold Q.rows M₂ = fun Y r => U.isoM (Sum.inr Y) r :=
    fold_inr P.rows Q Q.rows O.isoM
  have hgram : P.fold P (O.gram unitStep c₀) = U.gram T.step c₀ := by
    change P.fold P (fun x z => kerMul (kerT D) D x z + kerMul (kerT O.avg) O.avg x z) =
      U.gram T.step c₀
    rw [P.fold_add P (hd.transpose.mul hd).2 (hk.avg_abs.transpose.mul hk.avg_abs).2,
      fold_gramTerm P P.rows hd hdi, fold_gramTerm P Q hk.avg_abs hk.avg_inv, hdf]
    rfl
  have hgramI : P.Invariant P (O.gram unitStep c₀) := by
    intro a x y
    exact congrArg₂ (· + ·) (hdi.transpose.mul hdi a x y)
      (hk.avg_inv.transpose.mul hk.avg_inv a x y)
  have hgramA : AbsBound (O.gram unitStep c₀) :=
    (hd.transpose.mul hd).2.add (hk.avg_abs.transpose.mul hk.avg_abs).2
  refine ⟨?_, fold_symm P ?_ h.cov_symm, hpf, ?_,
    fold_symm P.edges hk.root_inv h.root_symm, fold_symm Q.edges hk.root'_inv h.root'_symm,
    ?_, ?_, ?_, ?_, ?_⟩
  · have he := congrArg (P.fold P) h.cov_left
    rw [P.fold_mul P P hk.cov_abs hgramA hgramI, hgram, P.fold_one] at he
    exact he
  · exact hk.cov_inv
  · have he := congrArg (Q.fold Q)
      (funext fun Y => funext fun Z => h.next_eq Y Z)
    change Q.fold Q (kerMul (kerT D') D') =
      Q.fold Q (fun Y Z => kerOne Y Z - kerMul O.avg O.pred Y Z) at he
    rw [fold_gramTerm Q Q.rows hd' hdi', hdf',
      Q.fold_sub Q absBound_one (hk.avg_abs.mul hpabs).2,
      Q.fold_one, Q.fold_mul P Q hk.avg_abs hpabs hpi] at he
    exact fun Y Z => congrFun (congrFun he Y) Z
  · have he := congrArg (Q.rows.fold Q.rows) (funext fun r => funext fun t => h.isometry r t)
    rw [Q.rows.fold_add Q.rows (hm.transpose.mul hm).2 (hk.isoN_abs.transpose.mul hk.isoN_abs).2,
      fold_gramTerm Q.rows (P.rows.sum Q) hm hmi,
      fold_gramTerm Q.rows (Q.rows.sum Q) hk.isoN_abs hk.isoN_inv, Q.rows.fold_one] at he
    exact fun r t => congrFun (congrFun he r) t
  · have he := congrArg (Q.fold Q.rows) hm₂
    rw [hM₂, Q.rows.fold_transpose Q hdi', hdf'] at he
    exact fun Y r => congrFun (congrFun he Y) r
  · have he := congrArg (Q.rows.fold P) (funext fun r => funext fun x => h.isoM_fine r x)
    change Q.rows.fold P (kerMul (kerT M₁) D) =
      Q.rows.fold P (kerMul (kerT M₂) O.avg) at he
    rw [Q.rows.fold_mul P.rows P hk.fine_abs.transpose hd hdi,
      Q.rows.fold_mul Q P hk.coarse_abs.transpose hk.avg_abs hk.avg_inv,
      P.rows.fold_transpose Q.rows hk.fine_inv, Q.fold_transpose Q.rows hm₂i, hM₁, hM₂, hdf] at he
    exact fun r x => congrFun (congrFun he r) x
  · have he := congrArg (P.rows.fold Q) (funext fun ρ => funext fun Y => h.isoM_pred ρ Y)
    change P.rows.fold Q (kerMul M₁ D') = P.rows.fold Q (kerMul D O.pred) at he
    rw [P.rows.fold_mul Q.rows Q hk.fine_abs hd' hdi',
      P.rows.fold_mul P Q hd hpabs hpi, hM₁, hdf, hdf'] at he
    exact fun ρ Y => congrFun (congrFun he ρ) Y
  · have he := congrArg ((Q.rows.sum Q).fold Q) (funext fun z => funext fun Y => h.isoN_zero z Y)
    change (Q.rows.sum Q).fold Q (kerMul O.isoN D') = (Q.rows.sum Q).fold Q 0 at he
    rw [(Q.rows.sum Q).fold_mul Q.rows Q hk.isoN_abs hd' hdi',
      (Q.rows.sum Q).fold_zero Q, hdf'] at he
    exact fun z Y => congrFun (congrFun he z) Y

end SigmaModel.ObsTorus
