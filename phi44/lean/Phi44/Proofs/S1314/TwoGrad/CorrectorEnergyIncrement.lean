module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.ResolventEnergy
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# Energy increment for the one-form resolvent

This specializes the variational inequality of Step 5 (5214)
to the form and resolvent predicates.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private abbrev Vec (L : ℕ) := TorusField L → TorusSite L → ℂ
private abbrev Jac (L : ℕ) := TorusSite L → TorusField L → TorusSite L → ℂ

private def domain (μ : Measure (TorusField L)) : Submodule ℝ (Vec L × Jac L) where
  carrier := {u | HVecDomain μ u.1 u.2}
  zero_mem' := by
    intro x
    have hz : MemLp (fun _ : TorusField L => (0 : ℂ)) 2 μ := MemLp.zero
    refine ⟨⟨hz, fun _ => hz, ?_⟩, ?_⟩
    · intro ψ _ _ i
      simp [zero_mul, Integrable, aestronglyMeasurable_const]
    · simpa only [Prod.fst_zero, Pi.zero_apply, mul_zero] using hz
  add_mem' {u v} hu hv := by
    change HVecDomain μ (fun φ x => u.1 φ x + v.1 φ x)
      (fun x φ y => u.2 x φ y + v.2 x φ y)
    simpa only [one_mul] using hVecDomain_lincomb hu hv 1 1
  smul_mem' a u hu := by
    change HVecDomain μ (fun φ x => a • u.1 φ x) (fun x φ y => a • u.2 x φ y)
    simpa only [← Complex.real_smul, zero_mul, add_zero] using
      hVecDomain_lincomb hu hu (a : ℂ) 0

private abbrev value {μ : Measure (TorusField L)} (u : domain μ) : Vec L := u.val.1
private abbrev deriv {μ : Measure (TorusField L)} (u : domain μ) : Jac L := u.val.2

private theorem dom {μ : Measure (TorusField L)} (u : domain μ) : HVecDomain μ (value u) (deriv u) :=
  u.property

private theorem value_add {μ : Measure (TorusField L)} (u v : domain μ) :
    value (u + v) = fun φ x => value u φ x + value v φ x := by
  funext φ x
  rfl

private theorem deriv_add {μ : Measure (TorusField L)} (u v : domain μ) :
    deriv (u + v) = fun x φ y => deriv u x φ y + deriv v x φ y := by
  funext x φ y
  rfl

private theorem value_smul {μ : Measure (TorusField L)} (c : ℝ) (u : domain μ) :
    value (c • u) = fun φ x => (c : ℂ) * value u φ x := by
  funext φ x
  change c • value u φ x = _
  rw [Complex.real_smul]

private theorem deriv_smul {μ : Measure (TorusField L)} (c : ℝ) (u : domain μ) :
    deriv (c • u) = fun x φ y => (c : ℂ) * deriv u x φ y := by
  funext x φ y
  change c • deriv u x φ y = _
  rw [Complex.real_smul]

private theorem real_pair_symm (μ : Measure (TorusField L)) (u v : Vec L) :
    (l2InnerField μ u v).re = (l2InnerField μ v u).re := by
  unfold l2InnerField
  have hh : (∫ φ, ∑ x, conj (u φ x) * v φ x ∂μ) =
      conj (∫ φ, ∑ x, conj (v φ x) * u φ x ∂μ) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by simp [mul_comm]
  rw [hh, Complex.conj_re]

private noncomputable def symmBilin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E → ℝ) (hs : ∀ a b, F a b = F b a)
    (ha : ∀ u v w, F u (v + w) = F u v + F u w)
    (hc : ∀ (c : ℝ) u v, F u (c • v) = c * F u v) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ F
    (fun u v w => by rw [hs (u + v), ha, hs w u, hs w v])
    (fun c u v => by rw [hs (c • u), hc, hs v u]; rfl)
    ha hc

private noncomputable def l2Form (μ : Measure (TorusField L)) : LinearMap.BilinForm ℝ (domain μ) :=
  symmBilin (fun u v => (l2InnerField μ (value u) (value v)).re)
    (fun u v => real_pair_symm μ (value u) (value v))
    (fun u v w => by
      have hh := congrArg Complex.re (l2InnerField_lincomb
        (fun i => (dom u i).1.1) (fun i => (dom v i).1.1) (fun i => (dom w i).1.1) 1 1)
      simpa only [value_add, one_mul, Complex.add_re] using hh)
    (fun c u v => by
      have hh := congrArg Complex.re (l2InnerField_lincomb
        (fun i => (dom u i).1.1) (fun i => (dom v i).1.1) (fun i => (dom v i).1.1) (c : ℂ) 0)
      simpa only [value_smul, zero_mul, add_zero, Complex.re_ofReal_mul] using hh)

private noncomputable def energyForm (μ : Measure (TorusField L)) (mass g : ℝ) :
    LinearMap.BilinForm ℝ (domain μ) :=
  symmBilin (fun u v => (hForm μ mass g (value u) (deriv u) (value v) (deriv v)).re)
    (fun _ _ => (congrArg Complex.re (hForm_swap mass g)).trans (Complex.conj_re _))
    (fun u v w => by
      have hh := congrArg Complex.re (hForm_lincomb mass g (dom u) (dom v) (dom w) 1 1)
      simpa only [value_add, deriv_add, one_mul, Complex.add_re] using hh)
    (fun c u v => by
      have hh := congrArg Complex.re (hForm_lincomb mass g (dom u) (dom v) (dom v) (c : ℂ) 0)
      simpa only [value_smul, deriv_smul, zero_mul, add_zero, Complex.re_ofReal_mul] using hh)

private noncomputable def datum (μ : Measure (TorusField L)) (f : Vec L)
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) : domain μ →ₗ[ℝ] ℝ where
  toFun u := (l2InnerField μ (value u) f).re
  map_add' u v := by
    simp_rw [real_pair_symm μ (value _) f]
    have hh := congrArg Complex.re (l2InnerField_lincomb hf
      (fun i => (dom u i).1.1) (fun i => (dom v i).1.1) 1 1)
    simpa only [value_add, one_mul, Complex.add_re] using hh
  map_smul' c u := by
    simp_rw [real_pair_symm μ (value _) f]
    have hh := congrArg Complex.re (l2InnerField_lincomb hf
      (fun i => (dom u i).1.1) (fun i => (dom u i).1.1) (c : ℂ) 0)
    simpa only [value_smul, zero_mul, add_zero, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] using hh

private theorem resolvent_test {μ : Measure (TorusField L)} {mass g r : ℝ}
    {f u : Vec L} {U : Jac L} (h : IsHResolvent μ mass g r f u U)
    (a : domain μ) :
    (l2InnerField μ (value a) u).re + r ^ 2 * (hForm μ mass g (value a) (deriv a) u U).re =
      (l2InnerField μ (value a) f).re := by
  have hh := congrArg Complex.re (h.2.2.2 (value a) (deriv a) (dom a))
  simp only [Complex.add_re, Complex.re_ofReal_mul] at hh
  have hn : r ≠ 0 := h.1.ne'
  field_simp [hn] at hh
  linarith

/-- Step 5 before replacing the local resolvents by corrector columns. -/
public theorem corrector_resolvent_energy_increment (hOne : OneFormIdentity.Stmt)
    (mass g : ℝ) (hg : 0 < g) {s r t : ℝ} (hsr : s ^ 2 ≤ r ^ 2) (hrt : 2 * r ^ 2 ≤ t ^ 2)
    {f a b c : TorusField L → TorusSite L → ℂ}
    {A B C : TorusSite L → TorusField L → TorusSite L → ℂ}
    (ha : IsHResolvent (torusGibbs L mass g) mass g s f a A)
    (hb : IsHResolvent (torusGibbs L mass g) mass g r f b B)
    (hc : IsHResolvent (torusGibbs L mass g) mass g t f c C) :
    r ^ 2 * (hForm (torusGibbs L mass g) mass g b B b B).re +
      (l2InnerField (torusGibbs L mass g) (a - b) (a - b)).re ≤
        2 * (l2InnerField (torusGibbs L mass g) f (a - c)).re := by
  let μ := torusGibbs L mass g
  let a' : domain μ := ⟨(a,A), ha.2.2.1⟩
  let b' : domain μ := ⟨(b,B), hb.2.2.1⟩
  let c' : domain μ := ⟨(c,C), hc.2.2.1⟩
  let l := datum μ f ha.2.1
  have hL₀ (u : domain μ) : 0 ≤ l2Form μ u u := by
    change 0 ≤ (l2InnerField μ (value u) (value u)).re
    rw [l2InnerField_self_re μ (value u) (fun i => (dom u i).1.1)]
    positivity
  have hh := resolvent_energy_increment (l2Form μ) (energyForm μ mass g)
    (fun u v => real_pair_symm μ (value u) (value v))
    (fun _ _ => (congrArg Complex.re (hForm_swap mass g)).trans (Complex.conj_re _))
    hL₀ (fun u => corrector_form_nonneg hOne mass g hg (value u) (deriv u) (dom u))
    (sq_nonneg s) hsr hrt l a' b' c'
    (resolvent_test ha) (resolvent_test hb) (resolvent_test hc)
  rw [real_pair_symm μ f (a - c)]
  exact hh

/-- The shifted form resolvent is self-adjoint in the complex
spin pairing, including for data outside the form domain. -/
public theorem corrector_resolvent_pairing_swap {mass g r : ℝ} {μ : Measure (TorusField L)}
    {f z a b : TorusField L → TorusSite L → ℂ}
    {A B : TorusSite L → TorusField L → TorusSite L → ℂ}
    (ha : IsHResolvent μ mass g r f a A) (hb : IsHResolvent μ mass g r z b B) :
    l2InnerField μ f b = l2InnerField μ a z := by
  let c := (((r ^ 2)⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    change (((r ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0
    exact_mod_cast (inv_ne_zero (pow_ne_zero 2 ha.1.ne'))
  have h₁ := congrArg (conj : ℂ → ℂ) (ha.2.2.2 b B hb.2.2.1)
  have h₂ := hb.2.2.2 a A ha.2.2.1
  simp only [map_add, map_mul, Complex.conj_ofReal, ← hForm_swap mass g,
    ← spin_pair_swap] at h₁
  apply mul_left_cancel₀ hc
  exact h₁.symm.trans h₂

/-- The first resolvent defect is controlled by its input energy,
as used in the cutoff bound at line 5290. -/
public theorem corrector_resolvent_defect (hOne : OneFormIdentity.Stmt)
    (mass g : ℝ) (hg : 0 < g) {r : ℝ} {w u : TorusField L → TorusSite L → ℂ}
    {W U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hw : HVecDomain (torusGibbs L mass g) w W)
    (hu : IsHResolvent (torusGibbs L mass g) mass g r w u U) :
    (l2InnerField (torusGibbs L mass g) (w - u) (w - u)).re ≤
      r ^ 2 * (hForm (torusGibbs L mass g) mass g w W w W).re := by
  let μ := torusGibbs L mass g
  let w' : domain μ := ⟨(w,W), hw⟩
  let u' : domain μ := ⟨(u,U), hu.2.2.1⟩
  let L' := l2Form μ
  let Q := energyForm μ mass g
  let d := w' - u'
  have hQ (v : domain μ) : 0 ≤ Q v v := corrector_form_nonneg hOne mass g hg (value v) (deriv v) (dom v)
  have hsym (v z : domain μ) : Q v z = Q z v :=
    (congrArg Complex.re (hForm_swap mass g)).trans (Complex.conj_re _)
  have ht : L' d u' + r ^ 2 * Q d u' = L' d w' := resolvent_test hu d
  have hd : L' d d = r ^ 2 * Q d u' := by
    change L' d (w' - u') = _
    simp only [map_sub]
    linarith only [ht]
  have hsum : Q w' w' = Q u' u' + 2 * Q d u' + Q d d := by
    rw [show w' = u' + d by dsimp only [d]; abel]
    simp only [map_add, LinearMap.add_apply, hsym u' d]
    ring
  change L' d d ≤ r ^ 2 * Q w' w'
  have hpos : 0 ≤ L' d d := by
    change 0 ≤ (l2InnerField μ (value d) (value d)).re
    rw [l2InnerField_self_re μ (value d) (fun i => (dom d i).1.1)]
    positivity
  linarith only [hd, hpos, congrArg (r ^ 2 * ·) hsum,
    mul_nonneg (sq_nonneg r) (hQ u'), mul_nonneg (sq_nonneg r) (hQ d)]

/-- The nonnegative one-form energy obeys the squared triangle
estimate for the sum of two fields in its domain. -/
public theorem corrector_form_add_le (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {u v : TorusField L → TorusSite L → ℂ}
    {U V : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : HVecDomain (torusGibbs L mass g) u U)
    (hv : HVecDomain (torusGibbs L mass g) v V) :
    let μ := torusGibbs L mass g
    (hForm μ mass g (u + v) (U + V) (u + v) (U + V)).re ≤
      2 * (hForm μ mass g u U u U).re + 2 * (hForm μ mass g v V v V).re := by
  intro μ
  let a : domain μ := ⟨(u,U), hu⟩
  let b : domain μ := ⟨(v,V), hv⟩
  let Q := energyForm μ mass g
  have hh : 0 ≤ Q (a - b) (a - b) := corrector_form_nonneg hOne mass g hg _ _ (dom (a - b))
  change Q (a + b) (a + b) ≤ 2 * Q a a + 2 * Q b b
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hh ⊢
  linarith only [hh]

end Phi44.Proofs.TwoGrad
