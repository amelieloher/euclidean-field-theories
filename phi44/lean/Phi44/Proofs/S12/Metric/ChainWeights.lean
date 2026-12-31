module

public import Phi44.Statements.S7b.AdmissibilityPreserved
public import Phi44.Defs.S7b.TransportedForm

/-!
# Weights along the reversed chain

For the common size in paper line 4017, choose weights at the initial
level and propagate them by the weight update of Proposition 7.13.
Coarse modes are used only where their existence and uniqueness are
available.
-/

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private noncomputable def metric_weight_iter (K : AdmConstants) (H : ChainEnergy b N)
    (initial : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N d))
    (mode : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N (d + 1))) :
    (k d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N d)
  | 0, d => initial d
  | k + 1, d => fun φ =>
    modeWeight b K.ϱ K.δ (H (d + 1)) (mode d φ)
      (metric_weight_iter K H initial mode k (d + 1) (mode d φ))

/-- The weight recurrence has a solution satisfying the side conditions
in the transported-form variation estimate. -/
public theorem metric_chain_weights (K : AdmConstants) (ε : ℝ) (H : ChainEnergy b N) (n : ℕ)
    (hbase : ∀ φ, ∃ w, IsWeight w ∧ AdmAtField K ε (H n) φ w)
    (hstep : ∀ d < n, ∀ φ' : TorusField (chainSide b N d),
      (∃! φs, IsMode b (H (d + 1)) φ' φs) ∧
      ∀ φs w : TorusField (chainSide b N (d + 1)),
        IsMode b (H (d + 1)) φ' φs → IsWeight w → AdmAtField K ε (H (d + 1)) φs w →
          IsWeight (modeWeight b K.ϱ K.δ (H (d + 1)) φs w) ∧
          AdmAtField K ε (H d) φ' (modeWeight b K.ϱ K.δ (H (d + 1)) φs w)) :
    ∃ W : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N d),
      (∀ d ≤ n, ∀ φ, IsWeight (W d φ) ∧ AdmAtField K ε (H d) φ (W d φ)) ∧
      ∀ d < n, ∀ (φ' : TorusField (chainSide b N d))
        (φs : TorusField (chainSide b N (d + 1))), IsMode b (H (d + 1)) φ' φs →
        W d φ' = capacityWeight b K.ϱ K.δ (hessian (H (d + 1)) φs - hessian (H (d + 1)) 0)
          (W (d + 1) φs) := by
  classical
  let I : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N d) :=
    fun d φ => if h : d = n then h ▸ (Classical.choose (hbase (h ▸ φ))) else 0
  let M : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N (d + 1)) :=
    fun d φ => if hd : d < n then Classical.choose (hstep d hd φ).1 else 0
  have hM (d : ℕ) (hd : d < n) (φ : TorusField (chainSide b N d)) :
      IsMode b (H (d + 1)) φ (M d φ) := by
    simpa only [M, dite_eq_left hd] using (Classical.choose_spec (hstep d hd φ).1).1
  let W := fun d => metric_weight_iter K H I M (n - d) d
  refine ⟨W, ?_, ?_⟩
  · have hh : ∀ k d : ℕ, d + k = n → ∀ φ,
      IsWeight (metric_weight_iter K H I M k d φ) ∧
        AdmAtField K ε (H d) φ (metric_weight_iter K H I M k d φ) := by
      intro k
      induction k with
      | zero =>
        intro d hd φ
        have hdn : d = n := by omega
        subst d
        simpa only [metric_weight_iter, I, dite_eq_left rfl] using Classical.choose_spec (hbase φ)
      | succ k ih =>
        intro d hd φ
        have hdn : d < n := by omega
        have hi := ih (d + 1) (by omega) (M d φ)
        exact (hstep d hdn φ).2 (M d φ) _ (hM d hdn φ) hi.1 hi.2
    exact fun d hd => hh (n - d) d (by omega)
  · intro d hd φ' φs hφs
    have hm : M d φ' = φs := by
      change (if h : d < n then Classical.choose (hstep d h φ').1 else 0) = φs
      rw [dite_eq_left hd]
      exact ((Classical.choose_spec (hstep d hd φ').1).2 φs hφs).symm
    have he : n - d = (n - (d + 1)) + 1 := by omega
    change metric_weight_iter K H I M (n - d) d φ' = _
    rw [he, metric_weight_iter]
    change modeWeight b K.ϱ K.δ (H (d + 1)) (M d φ') (W (d + 1) (M d φ')) = _
    rw [hm]
    rfl

end Phi44.Proofs
