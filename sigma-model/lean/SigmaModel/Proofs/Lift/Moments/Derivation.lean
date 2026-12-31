module

public import SigmaModel.Proofs.Lift.Twisted.HistoryMoment
public import SigmaModel.Proofs.Bg.Lp.Moments.TwistedMomentExpansion

/-! Smooth derivation for the twisted expansion in LiftMoments (L4117, L4129–L4133). -/

public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel.LiftMomentProof

open Bg Tools LiftTwisted
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

private theorem basis_add (α : LiftLabel G n) (f g : (G → Amb n) → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (q : Config G n) :
    liftBasisDeriv α (fun p => f (ambientConfig p) + g (ambientConfig p)) q =
    liftBasisDeriv α (fun p => f (ambientConfig p)) q +
      liftBasisDeriv α (fun p => g (ambientConfig p)) q := by
  rw [show (fun p : Config G n => f (ambientConfig p) + g (ambientConfig p)) =
    fun p => (f + g) (ambientConfig p) from rfl,
    liftBasisDeriv_eq_rotDeriv α (hf.add hg),
    liftBasisDeriv_eq_rotDeriv α hf, liftBasisDeriv_eq_rotDeriv α hg]
  simp [rotDeriv, fderiv_add (hf _) (hg _)]

private theorem basis_smul (α : LiftLabel G n) (f : (G → Amb n) → ℝ)
    (hf : Differentiable ℝ f) (c : ℝ) (q : Config G n) :
    liftBasisDeriv α (fun p => c * f (ambientConfig p)) q =
    c * liftBasisDeriv α (fun p => f (ambientConfig p)) q := by
  rw [show (fun p : Config G n => c * f (ambientConfig p)) =
    fun p => (fun u => c * f u) (ambientConfig p) from rfl,
    liftBasisDeriv_eq_rotDeriv α (hf.const_mul c), liftBasisDeriv_eq_rotDeriv α hf]
  simp [rotDeriv, fderiv_const_mul (hf _), smul_eq_mul]

private theorem basis_mul (α : LiftLabel G n) (f g : (G → Amb n) → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (q : Config G n) :
    liftBasisDeriv α (fun p => f (ambientConfig p) * g (ambientConfig p)) q =
    f (ambientConfig q) * liftBasisDeriv α (fun p => g (ambientConfig p)) q +
      g (ambientConfig q) * liftBasisDeriv α (fun p => f (ambientConfig p)) q := by
  rw [show (fun p : Config G n => f (ambientConfig p) * g (ambientConfig p)) =
    fun p => (f * g) (ambientConfig p) from rfl,
    liftBasisDeriv_eq_rotDeriv α (hf.mul hg),
    liftBasisDeriv_eq_rotDeriv α hf, liftBasisDeriv_eq_rotDeriv α hg]
  simp [rotDeriv, fderiv_mul (hf _) (hg _), smul_eq_mul]

/-- The algebra of smooth scalar traces on the pair of finite spin products. -/
def traceAlgebra : Subalgebra ℝ (Config G n → Config H n → ℝ) where
  carrier := {F | Smooth F}
  add_mem' := Smooth.add
  mul_mem' := Smooth.mul
  zero_mem' := Smooth.const 0
  one_mem' := Smooth.const 1
  algebraMap_mem' := Smooth.const

private theorem along_add (U : LiftKernel G H n) (a : LiftLabel H n → ℝ)
    {F K : Config G n → Config H n → ℝ} (hF : Smooth F) (hK : Smooth K) :
    liftAlong U a (F + K) = liftAlong U a F + liftAlong U a K := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  have eF : F = fun q V => f (ambientConfig q, ambientConfig V) := funext₂ fun q V => (ef q V).symm
  have eK : K = fun q V => k (ambientConfig q, ambientConfig V) := funext₂ fun q V => (ek q V).symm
  rw [eF, eK]
  funext q V
  have hright (α : LiftLabel H n) :
      liftBasisDeriv α ((fun v => f (ambientConfig q, ambientConfig v)) +
        (fun v => k (ambientConfig q, ambientConfig v))) V =
      liftBasisDeriv α (fun v => f (ambientConfig q, ambientConfig v)) V +
      liftBasisDeriv α (fun v => k (ambientConfig q, ambientConfig v)) V :=
    basis_add α (fun v => f (ambientConfig q, v)) (fun v => k (ambientConfig q, v))
      ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      ((hk.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) V
  unfold liftAlong
  simp only [Pi.add_apply, basis_add _
    (fun p => f (p, ambientConfig V)) (fun p => k (p, ambientConfig V))
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
    ((hk.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)),
    hright,
    mul_add, Finset.sum_add_distrib]
  ring

private theorem along_smul (U : LiftKernel G H n) (a : LiftLabel H n → ℝ)
    {F : Config G n → Config H n → ℝ} (hF : Smooth F) (c : ℝ) :
    liftAlong U a (c • F) = c • liftAlong U a F := by
  obtain ⟨f, hf, ef⟩ := hF
  have eF : F = fun q V => f (ambientConfig q, ambientConfig V) := funext₂ fun q V => (ef q V).symm
  rw [eF]
  funext q V
  have hright (α : LiftLabel H n) :
      liftBasisDeriv α (c • (fun v => f (ambientConfig q, ambientConfig v))) V =
        c * liftBasisDeriv α (fun v => f (ambientConfig q, ambientConfig v)) V :=
    basis_smul α (fun v => f (ambientConfig q, v))
      ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) c V
  unfold liftAlong
  simp only [Pi.smul_apply, smul_eq_mul, basis_smul _
    (fun p => f (p, ambientConfig V))
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)),
    hright]
  rw [mul_add]
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem along_mul (U : LiftKernel G H n) (a : LiftLabel H n → ℝ)
    {F K : Config G n → Config H n → ℝ} (hF : Smooth F) (hK : Smooth K) :
    liftAlong U a (F * K) = F * liftAlong U a K + K * liftAlong U a F := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  have eF : F = fun q V => f (ambientConfig q, ambientConfig V) := funext₂ fun q V => (ef q V).symm
  have eK : K = fun q V => k (ambientConfig q, ambientConfig V) := funext₂ fun q V => (ek q V).symm
  rw [eF, eK]
  funext q V
  have hright (α : LiftLabel H n) :
      liftBasisDeriv α ((fun v => f (ambientConfig q, ambientConfig v)) *
        (fun v => k (ambientConfig q, ambientConfig v))) V = f (ambientConfig q, ambientConfig V) *
      liftBasisDeriv α (fun v => k (ambientConfig q, ambientConfig v)) V +
      k (ambientConfig q, ambientConfig V) *
      liftBasisDeriv α (fun v => f (ambientConfig q, ambientConfig v)) V :=
    basis_mul α (fun v => f (ambientConfig q, v)) (fun v => k (ambientConfig q, v))
      ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      ((hk.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) V
  unfold liftAlong
  simp only [Pi.add_apply, Pi.mul_apply, basis_mul _
    (fun p => f (p, ambientConfig V)) (fun p => k (p, ambientConfig V))
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
    ((hk.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)),
    hright,
    mul_add, Finset.sum_add_distrib]
  have h (c : ℝ) {ι : Type} [Fintype ι] (r s : ι → ℝ) :
      (∑ j, r j * (c * s j)) = c * ∑ j, r j * s j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, h, h, h]
  ring

/-- The fixed-array lift differentiates the smooth trace algebra. -/
def traceDerivation {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) :
    Derivation ℝ (traceAlgebra (G := G) (H := H) (n := n))
      (traceAlgebra (G := G) (H := H) (n := n)) :=
  Derivation.mk' {
    toFun := fun F => ⟨liftAlong U a F.val, liftAlong_smooth hU a F.property⟩
    map_add' := fun F K => Subtype.ext (along_add U a F.property K.property)
    map_smul' := fun c F => Subtype.ext (along_smul U a F.property c) }
    (fun F K => Subtype.ext (along_mul U a F.property K.property))

private theorem deriv_iterate {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) (Z : traceAlgebra (G := G) (H := H) (n := n)) (h : ℕ) :
    ((fun F => traceDerivation hU a F)^[h] Z).val = (liftAlong U a)^[h] Z.val := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change liftAlong U a (((fun F => traceDerivation hU a F)^[h] Z).val) = _
    rw [ih]

private theorem twist_iterate {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) (Z : traceAlgebra (G := G) (H := H) (n := n)) (h : ℕ) :
    ((fun F => traceDerivation hU a F - Z * F)^[h] 1).val =
      (fun F q V => liftAlong U a F q V - Z.val q V * F q V)^[h] (fun _ _ => 1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change liftAlong U a (((fun F => traceDerivation hU a F - Z * F)^[h] 1).val) -
      Z.val * (((fun F => traceDerivation hU a F - Z * F)^[h] 1).val) = _
    rw [ih]
    rfl

private theorem eval_expansion {A : Type} [CommRing A] [Algebra ℝ A]
    (ev : A →+* ℝ) (D : Derivation ℝ A A) (s : A) (p : ℕ)
    (terms : List (ℤ × List ℕ))
    (hex : (fun f => D f - s * f)^[p] 1 = (-s) ^ p +
        (terms.map fun t => (t.1 : A) * (t.2.map fun h => ((fun f => D f)^[h]) s).prod).sum) :
    ev ((fun f => D f - s * f)^[p] 1) = (-ev s) ^ p +
      (terms.map fun t => (t.1 : ℝ) *
        (t.2.map fun h => ev (((fun f => D f)^[h]) s)).prod).sum := by
  have h := congrArg ev hex
  simpa only [map_add, map_pow, map_neg, map_list_sum, List.map_map, Function.comp_def,
    map_mul, map_intCast, map_list_prod] using h

/-- Evaluate the background expansion on the smooth traces of the lift. -/
theorem trace_expansion {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) {Z : Config G n → Config H n → ℝ} (hZ : Smooth Z)
    (p : ℕ) (terms : List (ℤ × List ℕ))
    (hex : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A) (s : A),
      (fun f => D f - s * f)^[p] 1 = (-s) ^ p +
        (terms.map fun t => (t.1 : A) * (t.2.map fun h => ((fun f => D f)^[h]) s).prod).sum)
    (q : Config G n) (V : Config H n) :
    ((fun F q V => liftAlong U a F q V - Z q V * F q V)^[p] (fun _ _ => 1)) q V =
      (-Z q V) ^ p +
        (terms.map fun t => (t.1 : ℝ) * (t.2.map fun h =>
          ((liftAlong U a)^[h] Z) q V).prod).sum := by
  let S : traceAlgebra (G := G) (H := H) (n := n) := ⟨Z, hZ⟩
  let ev : traceAlgebra (G := G) (H := H) (n := n) →+* ℝ :=
    ((Pi.evalRingHom (fun _ : Config H n => ℝ) V).comp
      (Pi.evalRingHom (fun _ : Config G n => Config H n → ℝ) q)).comp
      traceAlgebra.val.toRingHom
  have h := eval_expansion ev (traceDerivation hU a) S p terms
    (hex _ (traceDerivation hU a) S)
  have he (F : traceAlgebra (G := G) (H := H) (n := n)) : ev F = F.val q V := rfl
  simp only [he, deriv_iterate hU a, twist_iterate hU a] at h
  exact h

end
end SigmaModel.LiftMomentProof

