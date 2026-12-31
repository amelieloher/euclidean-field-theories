module

public import Phi44.Proofs.S7b.SmoothContCont.FieldFamilies
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Polynomial Taylor estimates for the parameter differentiation
in paper lines 1597–1599. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

universe v

variable {X : Type*} {I : Type v} [Fintype X] [DecidableEq X] [Fintype I] {S : Set (I → ℝ)}

/-- Parameter distance, used as an amplitude in the field estimates. -/
@[expose] public noncomputable def parameterDistance (p : S × S) : ℝ :=
  ‖p.2.val - p.1.val‖

/-- The order-one Taylor residual in the parameters with field held fixed. -/
@[expose] public def parameterResidual (u : S → (X → ℝ) → ℝ)
    (v : I → S → (X → ℝ) → ℝ) (p : S × S) (z : X → ℝ) : ℝ :=
  u p.2 z - u p.1 z - ∑ i, (p.2.val i - p.1.val i) * v i p.1 z

/-- Field jets with Lipschitz parameter dependence at order zero, and Taylor
remainders of order two for each successive parameter derivative. -/
@[expose] public def ParameterJet (u : S → (X → ℝ) → ℝ) : ℕ → Prop
  | 0 => FieldFamily (fun _ => 1) u ∧
      FieldFamily parameterDistance (fun p z => u p.2 z - u p.1 z)
  | n + 1 => FieldFamily (fun _ => 1) u ∧
      FieldFamily parameterDistance (fun p z => u p.2 z - u p.1 z) ∧
      ∃ v : I → S → (X → ℝ) → ℝ, (∀ i, ParameterJet (v i) n) ∧
        FieldFamily (fun p => parameterDistance p ^ 2) (parameterResidual u v)

namespace ParameterJet

public theorem field {u : S → (X → ℝ) → ℝ} {n : ℕ} (h : ParameterJet u n) :
    FieldFamily (fun _ => 1) u := by cases n <;> exact h.1

public theorem lipschitz {u : S → (X → ℝ) → ℝ} {n : ℕ} (h : ParameterJet u n) :
    FieldFamily parameterDistance (fun p z => u p.2 z - u p.1 z) := by
  cases n
  · exact h.2
  · exact h.2.1

public theorem lower {u : S → (X → ℝ) → ℝ} {n : ℕ} (h : ParameterJet u (n + 1)) :
    ParameterJet u n := by
  induction n generalizing u with
  | zero => exact ⟨h.field, h.lipschitz⟩
  | succ n ih =>
    obtain ⟨v, hv, hR⟩ := h.2.2
    exact ⟨h.field, h.lipschitz, v, fun i => ih (hv i), hR⟩

public theorem const (b : ℝ) (n : ℕ) : ParameterJet (fun _ : S => fun _ : X → ℝ => b) n := by
  have hf (b : ℝ) : FieldFamily (fun _ : S => 1) (fun _ (_ : X → ℝ) => b) :=
    FieldFamily.const ⟨‖b‖, norm_nonneg _, fun _ => by simp⟩
  have hl (b : ℝ) :
      FieldFamily parameterDistance (fun _ : S × S => fun _ : X → ℝ => b - b) := by
    simpa only [sub_self] using (FieldFamily.zero (X := X) (parameterDistance (S := S)))
  induction n generalizing b with
  | zero => exact ⟨hf b, hl b⟩
  | succ n ih =>
    refine ⟨hf b, hl b, fun _ _ _ => 0, fun _ => ih 0, ?_⟩
    change FieldFamily (fun p : S × S => parameterDistance p ^ 2)
      (parameterResidual (fun _ _ => b) (fun _ _ _ => 0))
    have he : parameterResidual (fun _ : S => fun _ : X → ℝ => b) (fun _ _ _ => 0) =
        fun _ _ => 0 := by
      funext p z
      simp only [parameterResidual, sub_self, mul_zero, Finset.sum_const_zero]
    rw [he]
    exact FieldFamily.zero _

public theorem add {u v : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n)
    (hv : ParameterJet v n) : ParameterJet (fun p z => u p z + v p z) n := by
  have hf {u v : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) (hv : ParameterJet v n) :=
    hu.field.add (fun _ => zero_le_one) hv.field
  have hl {u v : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) (hv : ParameterJet v n) :
      FieldFamily parameterDistance (fun p z => (u p.2 z + v p.2 z) - (u p.1 z + v p.1 z)) := by
    simpa only [add_sub_add_comm] using hu.lipschitz.add (a := parameterDistance) (fun _ => norm_nonneg _) hv.lipschitz
  induction n generalizing u v with
  | zero => exact ⟨hf hu hv, hl hu hv⟩
  | succ n ih =>
    obtain ⟨A, hA, hAu⟩ := hu.2.2
    obtain ⟨B, hB, hBv⟩ := hv.2.2
    refine ⟨hf hu hv, hl hu hv, fun i p z => A i p z + B i p z, fun i => ih (hA i) (hB i), ?_⟩
    have he : parameterResidual (fun p z => u p z + v p z) (fun i p z => A i p z + B i p z) =
        fun p z => parameterResidual u A p z + parameterResidual v B p z := by
      funext p z
      simp only [parameterResidual, mul_add, Finset.sum_add_distrib]
      ring
    rw [he]
    exact hAu.add (fun _ => sq_nonneg _) hBv

private theorem neg {u : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) :
    ParameterJet (fun p z => -u p z) n := by
  have hl {u : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) :
      FieldFamily parameterDistance (fun p z => -u p.2 z - -u p.1 z) := by
    simpa only [neg_sub, neg_sub_neg] using hu.lipschitz.neg
  induction n generalizing u with
  | zero => exact ⟨hu.field.neg, hl hu⟩
  | succ n ih =>
    obtain ⟨A, hA, hAu⟩ := hu.2.2
    refine ⟨hu.field.neg, hl hu, fun i p z => -A i p z, fun i => ih (hA i), ?_⟩
    have he : parameterResidual (fun p z => -u p z) (fun i p z => -A i p z) =
        fun p z => -parameterResidual u A p z := by
      funext p z
      simp only [parameterResidual, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [he]
    exact hAu.neg

public theorem sub {u v : S → (X → ℝ) → ℝ} {n : ℕ}
    (hu : ParameterJet u n) (hv : ParameterJet v n) :
    ParameterJet (fun p z => u p z - v p z) n := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

public theorem sum {J : Type*} (T : Finset J) {u : J → S → (X → ℝ) → ℝ} {n : ℕ}
    (hu : ∀ j ∈ T, ParameterJet (u j) n) : ParameterJet (fun p z => ∑ j ∈ T, u j p z) n := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (S := S) (X := X) 0 n)
  | insert j T hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hu j (Finset.mem_insert_self _ _)).add
      (ih (fun l hl => hu l (Finset.mem_insert_of_mem hl)))

public theorem mulField {f : (X → ℝ) → ℝ} (hf : FieldFamily (fun _ : Unit => 1) (fun _ => f))
    {u : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) :
    ParameterJet (fun p z => f z * u p z) n := by
  have hf' {P : Type v} {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
      {v : P → (X → ℝ) → ℝ} (hv : FieldFamily a v) :
      FieldFamily a (fun p z => f z * v p z) := by
    simpa only [Function.comp_apply, one_mul] using
      (hf.pullback (fun _ : P => ())).mul (fun _ => zero_le_one) ha hv
  have hl {u : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) :
      FieldFamily parameterDistance (fun p z => f z * u p.2 z - f z * u p.1 z) := by
    simpa only [mul_sub] using hf' (a := parameterDistance) (fun _ => norm_nonneg _) hu.lipschitz
  induction n generalizing u with
  | zero => exact ⟨hf' (fun _ => zero_le_one) hu.field, hl hu⟩
  | succ n ih =>
    obtain ⟨A, hA, hAu⟩ := hu.2.2
    refine ⟨hf' (fun _ => zero_le_one) hu.field, hl hu,
      fun i p z => f z * A i p z, fun i => ih (hA i), ?_⟩
    have he : parameterResidual (fun p z => f z * u p z) (fun i p z => f z * A i p z) =
        fun p z => f z * parameterResidual u A p z := by
      funext p z
      simp only [parameterResidual, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact hf' (fun _ => sq_nonneg _) hAu

private theorem partial_sub (x : X) {f g : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sitePartial x (fun z => f z - g z) = fun z => sitePartial x f z - sitePartial x g z := by
  funext z
  unfold sitePartial
  rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

public theorem fieldPartial {u : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) (x : X) :
    ParameterJet (fun p => sitePartial x (u p)) n := by
  have hl {u : S → (X → ℝ) → ℝ} {n : ℕ} (hu : ParameterJet u n) :
      FieldFamily parameterDistance (fun p z => sitePartial x (u p.2) z - sitePartial x (u p.1) z) := by
    have h := hu.lipschitz.fieldPartial x
    simp_rw [partial_sub x (hu.field.smooth _) (hu.field.smooth _)] at h
    exact h
  induction n generalizing u with
  | zero => exact ⟨hu.field.fieldPartial x, hl hu⟩
  | succ n ih =>
    obtain ⟨A, hA, hAu⟩ := hu.2.2
    refine ⟨hu.field.fieldPartial x, hl hu, fun i p => sitePartial x (A i p), fun i => ih (hA i), ?_⟩
    have he (p : S × S) :
        sitePartial x (parameterResidual u A p) =
          parameterResidual (fun p => sitePartial x (u p)) (fun i p => sitePartial x (A i p)) p := by
      have hs (i : I) := (contDiff_const (c := p.2.val i - p.1.val i)).mul ((hA i).field.smooth p.1)
      have hd (i : I) (z : X → ℝ) :
          sitePartial x (fun z => (p.2.val i - p.1.val i) * A i p.1 z) z =
            (p.2.val i - p.1.val i) * sitePartial x (A i p.1) z := by
        rw [hs_sitePartial_mul contDiff_const ((hA i).field.smooth p.1)]
        simp [sitePartial]
      funext z
      unfold parameterResidual
      rw [partial_sub x ((hu.field.smooth p.2).sub (hu.field.smooth p.1))
        (ContDiff.sum fun i _ => hs i), partial_sub x (hu.field.smooth _) (hu.field.smooth _)]
      have hs' :
          sitePartial x (fun z => ∑ i, (p.2.val i - p.1.val i) * A i p.1 z) z =
            ∑ i, (p.2.val i - p.1.val i) * sitePartial x (A i p.1) z := by
        unfold sitePartial
        rw [fderiv_fun_sum (fun i _ => (hs i).differentiable (by simp) z)]
        simp only [sum_apply]
        exact Finset.sum_congr rfl fun i _ => hd i z
      dsimp only
      rw [hs']
    have h := hAu.fieldPartial x
    simp_rw [he] at h
    exact h

end ParameterJet

end Phi44.Proofs.SmoothContCont
