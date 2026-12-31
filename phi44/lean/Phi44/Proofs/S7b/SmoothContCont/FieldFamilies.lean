module

public import Phi44.Proofs.S7b.SmoothContCont.Envelopes
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Algebra of polynomially bounded field jets used to compare parameter
values at paper lines 1597–1599. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {P Q X : Type*} [Fintype X] [DecidableEq X]

/-- Smoothness in the field and polynomial envelopes at every derivative order. -/
public structure FieldFamily (a : P → ℝ) (u : P → (X → ℝ) → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (u p)
  jets : ∀ n, FieldJet a u n

namespace FieldFamily

public theorem value {a : P → ℝ} {u : P → (X → ℝ) → ℝ} (h : FieldFamily a u) :
    FieldEnvelope a u := (h.jets 0).value

public theorem const {a : P → ℝ} {u : P → ℝ}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ p, ‖u p‖ ≤ K * a p) :
    FieldFamily a (fun p (_ : X → ℝ) => u p) :=
  ⟨fun _ => contDiff_const, FieldJet.const h⟩

public theorem zero (a : P → ℝ) : FieldFamily a (fun _ (_ : X → ℝ) => 0) :=
  const ⟨0, le_rfl, fun _ => by simp⟩

public theorem add {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u v : P → (X → ℝ) → ℝ} (hu : FieldFamily a u) (hv : FieldFamily a v) :
    FieldFamily a (fun p z => u p z + v p z) :=
  ⟨fun p => (hu.smooth p).add (hv.smooth p),
    fun n => FieldJet.add ha hu.smooth hv.smooth (hu.jets n) (hv.jets n)⟩

public theorem neg {a : P → ℝ} {u : P → (X → ℝ) → ℝ} (hu : FieldFamily a u) :
    FieldFamily a (fun p z => -u p z) :=
  ⟨fun p => (hu.smooth p).neg, fun n => (hu.jets n).neg⟩

public theorem sub {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u v : P → (X → ℝ) → ℝ} (hu : FieldFamily a u) (hv : FieldFamily a v) :
    FieldFamily a (fun p z => u p z - v p z) := by
  simpa only [sub_eq_add_neg] using hu.add ha hv.neg

public theorem mul {a b : P → ℝ} (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p)
    {u v : P → (X → ℝ) → ℝ} (hu : FieldFamily a u) (hv : FieldFamily b v) :
    FieldFamily (fun p => a p * b p) (fun p z => u p z * v p z) :=
  ⟨fun p => (hu.smooth p).mul (hv.smooth p),
    fun n => FieldJet.mul ha hb hu.smooth hv.smooth (hu.jets n) (hv.jets n)⟩

public theorem sum {I : Type*} (S : Finset I) {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u : I → P → (X → ℝ) → ℝ} (hu : ∀ i ∈ S, FieldFamily a (u i)) :
    FieldFamily a (fun p z => ∑ i ∈ S, u i p z) :=
  ⟨fun p => ContDiff.sum fun i hi => (hu i hi).smooth p, fun n =>
    FieldJet.sum S ha (fun i hi => (hu i hi).smooth) (fun i hi => (hu i hi).jets n)⟩

public theorem fieldPartial {a : P → ℝ} {u : P → (X → ℝ) → ℝ} (hu : FieldFamily a u) (x : X) :
    FieldFamily a (fun p => sitePartial x (u p)) :=
  ⟨fun p => contDiff_sitePartial x (hu.smooth p), fun n => (hu.jets (n + 1)).2 x⟩

public theorem pullback {a : P → ℝ} {u : P → (X → ℝ) → ℝ}
    (hu : FieldFamily a u) (f : Q → P) :
    FieldFamily (a ∘ f) (u ∘ f) := by
  refine ⟨fun p => hu.smooth (f p), fun n => ?_⟩
  have preserve {a : P → ℝ} {u : P → (X → ℝ) → ℝ} {n : ℕ} (h : FieldJet a u n) :
      FieldJet (a ∘ f) (u ∘ f) n := by
    have hv {u : P → (X → ℝ) → ℝ} (h : FieldEnvelope a u) : FieldEnvelope (a ∘ f) (u ∘ f) := by
      obtain ⟨C, N, hC, h⟩ := h
      exact ⟨C, N, hC, fun p => h (f p)⟩
    induction n generalizing u with
    | zero => exact hv h
    | succ n ih => exact ⟨hv h.1, fun x => ih (h.2 x)⟩
  exact preserve (hu.jets n)

end FieldFamily

end Phi44.Proofs.SmoothContCont
