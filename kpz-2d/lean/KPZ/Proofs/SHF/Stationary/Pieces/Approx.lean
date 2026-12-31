module

public import KPZ.Proofs.SHF.Stationary.Pieces.FddCont
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Lemma 4.5(iii): a new variable approximated by functions of the old ones

`paper-shf/sections/04-stationary.tex:126-128`. The new variable `A_k` (the expression `Γ_k`
truncated to a compact set) is approximated by continuous functions `Φ_m` of finitely many old
variables (the pairings with a partition of unity), with error at most `δ_m E_k`, where
`δ_m → 0` and `E_k` is a fixed continuous function of old variables; the same holds in the limit.
Then `A_k` converges jointly with the family (`fddTendsto_new_of_bound`): `E_k` is tight since it
converges in law, and `fddTendsto_new_of_approx` applies.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- One variable of a family converging in finite-dimensional law converges in law. -/
theorem tendstoInDistribution_of_fdd {I : Type*} {X : ∀ k, I → Ωk k → ℝ} {Y : I → Ω → ℝ}
    (h : FddTendsto Pk X P Y) (i : I) :
    TendstoInDistribution (fun k => X k i) atTop (Y i) Pk P := by
  have h1 := (h 1 ![i]).continuous_comp (g := fun v : Fin 1 → ℝ => v 0) (continuous_apply 0)
  exact h1

/-- **A new variable approximated by continuous functions of old variables.** -/
theorem fddTendsto_new_of_bound {J B : Type*} (Xa : ∀ k, J → Ωk k → ℝ)
    (Xb : ∀ k, B → Ωk k → ℝ) (Ya : J → Ω → ℝ) (Yb : B → Ω → ℝ)
    (h : FddTendsto Pk (fun k => Sum.elim (Xa k) (Xb k)) P (Sum.elim Ya Yb)) (d₀ : J ⊕ B)
    (Ak : ∀ k, Ωk k → ℝ) (A : Ω → ℝ) (hAk : ∀ k, AEMeasurable (Ak k) (Pk k))
    {ιE : Type*} [Fintype ιE] (idxE : ιE → J ⊕ B) (ΦE : (ιE → ℝ) → ℝ) (hΦE : Continuous ΦE)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ m, 0 ≤ δ m)
    (ι : ℕ → Type*) [∀ m, Fintype (ι m)] (idx : ∀ m, ι m → J ⊕ B) (Φ : ∀ m, (ι m → ℝ) → ℝ)
    (hΦ : ∀ m, Continuous (Φ m))
    (hbk : ∀ m k, ∀ᵐ ω ∂Pk k, |Φ m (fun c => Sum.elim (Xa k) (Xb k) (idx m c) ω) - Ak k ω| ≤
      δ m * ΦE (fun c => Sum.elim (Xa k) (Xb k) (idxE c) ω))
    (hb : ∀ m, ∀ᵐ ω ∂P, |Φ m (fun c => Sum.elim Ya Yb (idx m c) ω) - A ω| ≤
      δ m * ΦE (fun c => Sum.elim Ya Yb (idxE c) ω)) :
    FddTendsto Pk (fun k => extend (Ak k) (Xa k) (Xb k)) P (extend A Ya Yb) := by
  set Ek : ∀ k, Ωk k → ℝ := fun k ω => ΦE (fun c => Sum.elim (Xa k) (Xb k) (idxE c) ω)
    with hEk
  set E : Ω → ℝ := fun ω => ΦE (fun c => Sum.elim Ya Yb (idxE c) ω) with hE
  have hEd : TendstoInDistribution Ek atTop E Pk P := by
    have h1 := fddTendsto_new_of_cont Xa Xb Ya Yb h d₀ idxE ΦE hΦE
    exact tendstoInDistribution_of_fdd h1 (Sum.inl (Sum.inl ()))
  refine fddTendsto_new_of_approx Ak A Xa Xb Ya Yb
    (fun m k ω => Φ m (fun c => Sum.elim (Xa k) (Xb k) (idx m c) ω))
    (fun m ω => Φ m (fun c => Sum.elim Ya Yb (idx m c) ω))
    (fun m => fddTendsto_new_of_cont Xa Xb Ya Yb h d₀ (idx m) (Φ m) (hΦ m)) ?_ ?_ hAk
  · filter_upwards [ae_all_iff.2 hb] with ω hω
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun m => δ m * E ω) atTop (𝓝 0) := by
      simpa using hδ.mul_const (E ω)
    refine squeeze_zero (fun m => dist_nonneg) (fun m => ?_) h0
    rw [Real.dist_eq]
    exact hω m
  · intro δ' hδ' ε hε
    obtain ⟨R, hR⟩ := exists_eventually_meas_ge_le hEd (ENNReal.ofReal_pos.2 hε)
    have hsmall : ∀ᶠ m in atTop, δ m * (|R| + 1) < δ' := by
      have h0 : Tendsto (fun m => δ m * (|R| + 1)) atTop (𝓝 0) := by
        simpa using hδ.mul_const (|R| + 1)
      exact h0.eventually (gt_mem_nhds hδ')
    filter_upwards [hsmall] with m hm
    filter_upwards [hR] with k hk
    refine le_trans (measure_mono_ae ?_) hk
    filter_upwards [hbk m k] with ω hω hmem
    change δ' ≤ |_ - _| at hmem
    by_contra hlt
    push Not at hlt
    have h1 : δ m * Ek k ω ≤ δ m * (|R| + 1) :=
      mul_le_mul_of_nonneg_left (hlt.le.trans ((le_abs_self R).trans (by linarith))) (hδ0 m)
    linarith

end KPZ.SHF.PiecesProof
