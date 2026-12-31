module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Locally uniform polynomial envelopes for field derivatives in the
parameter variation of the transfer equation at paper lines 1597–1599. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {P X : Type*} [Fintype X]

/-- A polynomial field envelope with a separate amplitude depending on the parameter. -/
@[expose] public def FieldEnvelope (a : P → ℝ) (u : P → (X → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ p z, ‖u p z‖ ≤ C * a p * (1 + ‖z‖) ^ N

namespace FieldEnvelope

private theorem zero (a : P → ℝ) :
    FieldEnvelope a (fun _ _ : _ => (0 : ℝ)) (X := X) :=
  ⟨0, 0, le_rfl, fun _ _ => by simp⟩

private theorem add {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u v : P → (X → ℝ) → ℝ} (hu : FieldEnvelope a u) (hv : FieldEnvelope a v) :
    FieldEnvelope a (fun p z => u p z + v p z) := by
  obtain ⟨B, m, hB, hb⟩ := hu
  obtain ⟨C, n, hC, hc⟩ := hv
  refine ⟨B + C, max m n, by positivity, fun p z => (norm_add_le _ _).trans ?_⟩
  have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hl := (hb p z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (le_max_left m n)) (mul_nonneg hB (ha p)))
  have hr := (hc p z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (le_max_right m n)) (mul_nonneg hC (ha p)))
  rw [add_mul, add_mul]
  exact add_le_add hl hr

private theorem neg {a : P → ℝ} {u : P → (X → ℝ) → ℝ} (hu : FieldEnvelope a u) :
    FieldEnvelope a (fun p z => -u p z) := by
  obtain ⟨C, N, hC, h⟩ := hu
  exact ⟨C, N, hC, fun p z => by simpa only [norm_neg] using h p z⟩

private theorem mul {a b : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u v : P → (X → ℝ) → ℝ} (hu : FieldEnvelope a u) (hv : FieldEnvelope b v) :
    FieldEnvelope (fun p => a p * b p) (fun p z => u p z * v p z) := by
  obtain ⟨B, m, hB, hb⟩ := hu
  obtain ⟨C, n, hC, hc⟩ := hv
  refine ⟨B * C, m + n, by positivity, fun p z => ?_⟩
  rw [norm_mul, pow_add]
  exact (mul_le_mul (hb p z) (hc p z) (norm_nonneg _)
    (mul_nonneg (mul_nonneg hB (ha p)) (by positivity))).trans_eq (by ring)

/-- Finitely many envelopes may share a coefficient and an exponent. -/
public theorem uniform {I : Type*} [Fintype I] {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u : I → P → (X → ℝ) → ℝ} (hu : ∀ i, FieldEnvelope a (u i)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ p z i, ‖u i p z‖ ≤ C * a p * (1 + ‖z‖) ^ N := by
  classical
  choose C N hC h using hu
  refine ⟨∑ i, C i, Finset.univ.sup N, Finset.sum_nonneg fun i _ => hC i, fun p z i => ?_⟩
  have hC' : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _)
  exact (h i p z).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hC' (ha p))
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
        (Finset.le_sup (Finset.mem_univ i))) (by positivity)
      (mul_nonneg (Finset.sum_nonneg fun j _ => hC j) (ha p)))

end FieldEnvelope

variable [DecidableEq X]

/-- Polynomial envelopes through a prescribed number of field derivatives. -/
@[expose] public def FieldJet (a : P → ℝ) (u : P → (X → ℝ) → ℝ) : ℕ → Prop
  | 0 => FieldEnvelope a u
  | n + 1 => FieldEnvelope a u ∧ ∀ x, FieldJet a (fun p => sitePartial x (u p)) n

namespace FieldJet

public theorem value {a : P → ℝ} {u : P → (X → ℝ) → ℝ} {n : ℕ}
    (hu : FieldJet a u n) : FieldEnvelope a u := by
  cases n with
  | zero => exact hu
  | succ n => exact hu.1

public theorem lower {a : P → ℝ} {u : P → (X → ℝ) → ℝ} {n : ℕ}
    (hu : FieldJet a u (n + 1)) : FieldJet a u n := by
  induction n generalizing u with
  | zero => exact hu.1
  | succ n ih => exact ⟨hu.1, fun x => ih (hu.2 x)⟩

public theorem const {a : P → ℝ} {u : P → ℝ} (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ p, ‖u p‖ ≤ K * a p)
    (n : ℕ) : FieldJet a (fun p _ => u p) n (X := X) := by
  have hb : FieldEnvelope a (fun p (_ : X → ℝ) => u p) := by
    obtain ⟨K, hK, h⟩ := h
    exact ⟨K, 0, hK, fun p _ => by simpa only [pow_zero, mul_one] using h p⟩
  induction n generalizing u with
  | zero => exact hb
  | succ n ih =>
    refine ⟨hb, fun x => ?_⟩
    have he : (fun p => sitePartial x (fun _ : X → ℝ => u p)) = fun _ _ => 0 := by
      funext p z
      simp [sitePartial]
    rw [he]
    exact ih ⟨0, le_rfl, fun _ => by simp⟩ (FieldEnvelope.zero _)

private theorem partial_add (x : X) {f g : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sitePartial x (fun z => f z + g z) = fun z => sitePartial x f z + sitePartial x g z := by
  funext z
  unfold sitePartial
  rw [fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

public theorem add {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u v : P → (X → ℝ) → ℝ} (hsu : ∀ p, ContDiff ℝ ∞ (u p))
    (hsv : ∀ p, ContDiff ℝ ∞ (v p)) {n : ℕ} (hu : FieldJet a u n) (hv : FieldJet a v n) :
    FieldJet a (fun p z => u p z + v p z) n := by
  induction n generalizing u v with
  | zero => exact FieldEnvelope.add ha hu hv
  | succ n ih =>
    refine ⟨FieldEnvelope.add ha hu.1 hv.1, fun x => ?_⟩
    simp_rw [partial_add x (hsu _) (hsv _)]
    exact ih (fun p => contDiff_sitePartial x (hsu p)) (fun p => contDiff_sitePartial x (hsv p))
      (hu.2 x) (hv.2 x)

public theorem neg {a : P → ℝ} {u : P → (X → ℝ) → ℝ} {n : ℕ}
    (hu : FieldJet a u n) : FieldJet a (fun p z => -u p z) n := by
  induction n generalizing u with
  | zero => exact FieldEnvelope.neg hu
  | succ n ih =>
    refine ⟨FieldEnvelope.neg hu.1, fun x => ?_⟩
    have he : (fun p => sitePartial x (fun z => -u p z)) = fun p z => -sitePartial x (u p) z := by
      funext p z
      simp only [sitePartial, fderiv_fun_neg, neg_apply]
    rw [he]
    exact ih (hu.2 x)

public theorem mul {a b : P → ℝ} (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p)
    {u v : P → (X → ℝ) → ℝ} (hsu : ∀ p, ContDiff ℝ ∞ (u p))
    (hsv : ∀ p, ContDiff ℝ ∞ (v p)) {n : ℕ}
    (hu : FieldJet a u n) (hv : FieldJet b v n) :
    FieldJet (fun p => a p * b p) (fun p z => u p z * v p z) n := by
  induction n generalizing u v with
  | zero => exact FieldEnvelope.mul ha hu hv
  | succ n ih =>
    refine ⟨FieldEnvelope.mul ha hu.1 hv.1, fun x => ?_⟩
    simp_rw [hs_sitePartial_mul (hsu _) (hsv _)]
    exact add (fun p => mul_nonneg (ha p) (hb p))
      (fun p => (contDiff_sitePartial x (hsu p)).mul (hsv p))
      (fun p => (hsu p).mul (contDiff_sitePartial x (hsv p)))
      (ih (fun p => contDiff_sitePartial x (hsu p)) hsv (hu.2 x) hv.lower)
      (ih hsu (fun p => contDiff_sitePartial x (hsv p)) hu.lower (hv.2 x))

public theorem sum {I : Type*} (S : Finset I) {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u : I → P → (X → ℝ) → ℝ} {n : ℕ}
    (hs : ∀ i ∈ S, ∀ p, ContDiff ℝ ∞ (u i p))
    (hu : ∀ i ∈ S, FieldJet a (u i) n) :
    FieldJet a (fun p z => ∑ i ∈ S, u i p z) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (a := a) (u := fun _ => 0)
      ⟨0, le_rfl, fun _ => by simp⟩ n (X := X))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    apply add ha (hs i (Finset.mem_insert_self _ _))
      (fun p => ContDiff.sum fun j hj => hs j (Finset.mem_insert_of_mem hj) p)
      (hu i (Finset.mem_insert_self _ _))
    exact ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      (fun j hj => hu j (Finset.mem_insert_of_mem hj))

end FieldJet

end Phi44.Proofs.SmoothContCont
