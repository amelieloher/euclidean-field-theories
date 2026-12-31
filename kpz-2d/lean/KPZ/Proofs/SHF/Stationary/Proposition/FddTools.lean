module

public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Tools for convergence in finite-dimensional law

Generic facts about `KPZ.SHF.FddTendsto` used in the proof of Proposition 4.1 of the SHF paper
(`paper-shf/sections/04-stationary.tex:134-192`):
* `fddTendsto_const`: a constant family converges to itself;
* `fddTendsto_of_sub`: if `X_k → Z` and `X_k - Y_k → 0` in probability coordinatewise, then
  `Y_k → Z` (Billingsley, Theorem 3.2, through `KPZ.SHF.fddTendsto_of_approx`);
* `fddTendsto_congr_law`: the convergence depends only on the finite-dimensional laws;
* `fddTendsto_comp_index`, `fddTendsto_subseq`: reindexing and subsequences;
* `fddTendsto_aemeasurable_limit`, `fddTendsto_aemeasurable`: measurability of the coordinates.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

variable {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {X : ∀ k, J → Ω k → ℝ} {Z : J → Ω' → ℝ}

/-- The coordinates of the limit are almost everywhere measurable. -/
public theorem fddTendsto_aemeasurable_limit (h : FddTendsto P X P' Z) (j : J) :
    AEMeasurable (Z j) P' := by
  have h1 := (h 1 fun _ => j).aemeasurable_limit
  exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable h1

/-- The coordinates of the sequence are almost everywhere measurable. -/
public theorem fddTendsto_aemeasurable (h : FddTendsto P X P' Z) (k : ℕ) (j : J) :
    AEMeasurable (X k j) (P k) := by
  have h1 := (h 1 fun _ => j).forall_aemeasurable k
  exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable h1

/-- A constant sequence converges to itself. -/
public theorem fddTendsto_const (h : FddTendsto P X P' Z) :
    FddTendsto (fun _ : ℕ => P') (fun _ => Z) P' Z := by
  intro n j
  have hZ : AEMeasurable (fun ω (i : Fin n) => Z (j i) ω) P' :=
    AEMeasurable.of_eval fun i => fddTendsto_aemeasurable_limit h (j i)
  exact ⟨fun _ => hZ, hZ, tendsto_const_nhds⟩

/-- **Approximation in probability.** If `X_k → Z` in finite-dimensional law and
`X_k(j) - Y_k(j) → 0` in probability for every `j`, then `Y_k → Z`. -/
public theorem fddTendsto_of_sub (h : FddTendsto P X P' Z) {Y : ∀ k, J → Ω k → ℝ}
    (hY : ∀ k j, AEMeasurable (Y k j) (P k))
    (hsub : ∀ j (δ : ℝ), 0 < δ → Tendsto (fun k => P k {ω | δ ≤ |X k j ω - Y k j ω|}) atTop
      (𝓝 0)) :
    FddTendsto P Y P' Z := by
  refine fddTendsto_of_approx (fun _ => X) (fun _ => Z) Y Z (fun _ => h) (fddTendsto_const h) ?_ hY
  intro j δ hδ ε hε
  exact Eventually.of_forall fun _ =>
    (ENNReal.tendsto_nhds_zero.1 (hsub j δ hδ)) _ (ENNReal.ofReal_pos.2 hε)

/-- **The convergence depends only on the finite-dimensional laws**: if `X_k` and `X'_k` have
the same finite-dimensional laws for every `k` and `X'_k → Z`, then `X_k → Z`. -/
public theorem fddTendsto_congr_law {Ω₂ : ℕ → Type*} [∀ k, MeasurableSpace (Ω₂ k)]
    {Q : ∀ k, Measure (Ω₂ k)} [∀ k, IsProbabilityMeasure (Q k)] {X' : ∀ k, J → Ω₂ k → ℝ}
    (h : FddTendsto Q X' P' Z) (hX : ∀ k j, AEMeasurable (X k j) (P k))
    (hlaw : ∀ k, SameFddLaw (P k) (X k) (Q k) (X' k)) : FddTendsto P X P' Z := by
  intro n j
  have h' := h n j
  refine ⟨fun k => AEMeasurable.of_eval fun i => hX k (j i), h'.aemeasurable_limit, ?_⟩
  have heq : ∀ k, (P k).map (fun ω (i : Fin n) => X k (j i) ω) =
      (Q k).map (fun ω (i : Fin n) => X' k (j i) ω) := fun k => hlaw k n j
  simp_rw [heq]
  exact h'.tendsto

/-- Reindexing the family along a map of the indices. -/
public theorem fddTendsto_comp_index {J' : Type*} (h : FddTendsto P X P' Z) (g : J' → J) :
    FddTendsto P (fun k j ω => X k (g j) ω) P' (fun j ω => Z (g j) ω) :=
  fun n j => h n (g ∘ j)

/-- Convergence along a subsequence. -/
public theorem fddTendsto_subseq (h : FddTendsto P X P' Z) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) :
    FddTendsto (fun k => P (ψ k)) (fun k => X (ψ k)) P' Z := by
  intro n j
  have h' := h n j
  exact ⟨fun k => h'.forall_aemeasurable (ψ k), h'.aemeasurable_limit,
    h'.tendsto.comp hψ⟩

end KPZ.SHF.StationaryProof
