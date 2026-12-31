module

public import SigmaModel.Proofs.Drift.MapRegularity.DiagramConnectivity

/-!
# Wick weights as connected graph products for `DriftMapRegularity`

At L2343–2348 the tensor coefficient pays for a star through all of its
arguments. The endpoints of each pairing and prediction factor are the
remaining graph edges. The same graph bound applies to both corrections.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

noncomputable section

abbrev WickEdges (U I P : Type*) := Unit ⊕ (U ⊕ I ⊕ P)

def WickEdges.src {U I P G : Type*} (anchor : U) (root : G → U)
    (group : U → G) (ext : I → U) (s : P → U) : WickEdges U I P → U ⊕ I :=
  Sum.elim (fun _ => .inl anchor) (wickGraphSrc root group ext s)

def WickEdges.dst {U I P : Type*} (anchor : U) (t : P → U) :
    WickEdges U I P → U ⊕ I :=
  Sum.elim (fun _ => .inl anchor) (wickGraphDst t)

theorem wick_edges_connected {U I P G : Type*} (anchor : U) (root : G → U)
    (group : U → G) (ext : I → U) (s t : P → U)
    (hc : DiagramConnected (wickGraphSrc root group ext s) (wickGraphDst t)) :
    DiagramConnected (WickEdges.src anchor root group ext s) (WickEdges.dst anchor t) := by
  intro u v
  induction hc u v with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, he⟩ := h
    exact ih.tail ⟨.inr e, he⟩

def wickStarLength {U G X : Type*} [Fintype U] (root : G → U) (group : U → G)
    (d : X → X → ℝ) (x : U → X) : ℝ :=
  ∑ v, d (x (root (group v))) (x v)

def WickEdges.weight {U I P G X : Type*} [Fintype U] (root : G → U) (group : U → G)
    (ext : I → U) (s t : P → U) (d : X → X → ℝ) (a : ℝ)
    (coeff : ℝ → (U → X) → ℝ) (pred : I → ℝ → X → X → ℝ)
    (cov : P → ℝ → X → X → ℝ) (u : ℝ) (x : U ⊕ I → X) : WickEdges U I P → ℝ
  | .inl _ => Real.exp (a * wickStarLength root group d (x ∘ Sum.inl)) * coeff u (x ∘ Sum.inl)
  | .inr (.inl v) => Real.exp (-a * d (x (.inl (root (group v)))) (x (.inl v)))
  | .inr (.inr (.inl i)) => pred i u (x (.inl (ext i))) (x (.inr i))
  | .inr (.inr (.inr p)) => cov p u (x (.inl (s p))) (x (.inl (t p)))

theorem wick_edge_product {U I P G X : Type*} [Fintype U] [Fintype I] [Fintype P]
    (root : G → U) (group : U → G) (ext : I → U) (s t : P → U) (d : X → X → ℝ) (a : ℝ)
    (coeff : ℝ → (U → X) → ℝ) (pred : I → ℝ → X → X → ℝ)
    (cov : P → ℝ → X → X → ℝ) (u : ℝ) (x : U ⊕ I → X) :
    ∏ e, WickEdges.weight root group ext s t d a coeff pred cov u x e =
      coeff u (x ∘ Sum.inl) * (∏ i, pred i u (x (.inl (ext i))) (x (.inr i))) *
        ∏ p, cov p u (x (.inl (s p))) (x (.inl (t p))) := by
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, WickEdges.weight]
  rw [← Real.exp_sum, ← mul_sum]
  change
    (Real.exp (a * wickStarLength root group d (x ∘ Sum.inl)) * coeff u (x ∘ Sum.inl)) *
      (Real.exp (-a * wickStarLength root group d (x ∘ Sum.inl)) *
        ((∏ i, pred i u (x (.inl (ext i))) (x (.inr i))) *
          ∏ p, cov p u (x (.inl (s p))) (x (.inl (t p))))) = _
  rw [mul_right_comm, ← mul_assoc, ← Real.exp_add]
  ring_nf
  simp


def WickEdges.budget {U I P : Type*} (B : ℝ) (Bpred : I → ℝ) (Bcov : P → ℝ) :
    WickEdges U I P → ℝ
  | .inl _ => B
  | .inr (.inl _) => 1
  | .inr (.inr (.inl i)) => Bpred i
  | .inr (.inr (.inr p)) => Bcov p

theorem wick_edge_line_smooth {U I P G X : Type*} [Fintype U]
    (root : G → U) (group : U → G) (ext : I → U) (s t : P → U) (d : X → X → ℝ)
    (coeff : ℝ → (U → X) → ℝ) (pred : I → ℝ → X → X → ℝ) (cov : P → ℝ → X → X → ℝ)
    (u a : ℝ) (x : U ⊕ I → X) (n : ℕ)
    (hc : ContDiffAt ℝ n (fun v => coeff v (x ∘ Sum.inl)) u)
    (hp : ∀ i, ContDiffAt ℝ n (fun v => pred i v (x (.inl (ext i))) (x (.inr i))) u)
    (hC : ∀ p, ContDiffAt ℝ n (fun v => cov p v (x (.inl (s p))) (x (.inl (t p)))) u)
    (e : WickEdges U I P) :
    ContDiffAt ℝ n (fun v => WickEdges.weight root group ext s t d a coeff pred cov v x e) u := by
  rcases e with _ | v | i | p
  · exact contDiffAt_const.mul hc
  · exact contDiffAt_const
  · exact hp i
  · exact hC p

theorem wick_edge_line_bound {U I P G X : Type*} [Fintype U]
    (anchor : U) (root : G → U) (group : U → G) (ext : I → U) (s t : P → U) (d : X → X → ℝ)
    (h0 : ∀ x, d x x = 0) (coeff : ℝ → (U → X) → ℝ)
    (pred : I → ℝ → X → X → ℝ) (cov : P → ℝ → X → X → ℝ)
    (u a δ : ℝ) (hδ : 0 ≤ δ) (x : U ⊕ I → X) (j : ℕ)
    (B : ℝ) (Bpred : I → ℝ) (Bcov : P → ℝ)
    (hc : |iteratedDeriv j (fun v => coeff v (x ∘ Sum.inl)) u| ≤
      B * Real.exp (-a * wickStarLength root group d (x ∘ Sum.inl)) * δ ^ j)
    (hp : ∀ i, |iteratedDeriv j (fun v => pred i v (x (.inl (ext i))) (x (.inr i))) u| ≤
      Bpred i * Real.exp (-a * d (x (.inl (ext i))) (x (.inr i))) * δ ^ j)
    (hC : ∀ p, |iteratedDeriv j (fun v => cov p v (x (.inl (s p))) (x (.inl (t p)))) u| ≤
      Bcov p * Real.exp (-a * d (x (.inl (s p))) (x (.inl (t p)))) * δ ^ j)
    (e : WickEdges U I P) :
    |iteratedDeriv j (fun v => WickEdges.weight root group ext s t d a coeff pred cov v x e) u| ≤
      WickEdges.budget B Bpred Bcov e *
        Real.exp (-a * d (x (WickEdges.src anchor root group ext s e))
          (x (WickEdges.dst anchor t e))) * δ ^ j := by
  rcases e with _ | v | i | p
  · let r := a * wickStarLength root group d (x ∘ Sum.inl)
    let f := fun v => coeff v (x ∘ Sum.inl)
    change |iteratedDeriv j (fun v => Real.exp r • f v) u| ≤
      B * Real.exp (-a * d (x (.inl anchor)) (x (.inl anchor))) * δ ^ j
    rw [iteratedDeriv_fun_const_smul_field, smul_eq_mul, abs_mul, abs_of_nonneg
      (Real.exp_nonneg _), h0, mul_zero, Real.exp_zero, mul_one]
    have hcancel : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg r)
    rw [neg_mul] at h
    change Real.exp r * |iteratedDeriv j f u| ≤
      Real.exp r * (B * Real.exp (-r) * δ ^ j) at h
    refine h.trans_eq ?_
    calc
      _ = (Real.exp r * Real.exp (-r)) * B * δ ^ j := by ring
      _ = _ := by rw [hcancel, one_mul]
  · cases j with
    | zero => simp [WickEdges.weight, WickEdges.budget, WickEdges.src, WickEdges.dst,
        wickGraphSrc, wickGraphDst, abs_of_nonneg (Real.exp_nonneg _)]
    | succ j =>
      simp only [WickEdges.weight, iteratedDeriv_const, Nat.succ_ne_zero, ite_false, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _)) (pow_nonneg hδ _)
  · exact hp i
  · exact hC p

end

end SigmaModel.DriftMapRegularity
