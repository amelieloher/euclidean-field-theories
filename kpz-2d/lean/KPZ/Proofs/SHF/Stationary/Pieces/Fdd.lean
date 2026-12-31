module

public import KPZ.Defs.SHF.Flows
public import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Function.AEMeasurableSequence

/-!
# Finite-dimensional convergence: reindexing and new variables

Tools for Lemma 4.5 of the SHF paper (`paper-shf/sections/04-stationary.tex:104-132`), whose
conclusions (iii), (iv) add one variable to a family that converges in finite-dimensional law
(`KPZ.SHF.FddTendsto`):

* `fddTendsto_comp`: a reindexed family converges;
* `fddTendsto_of_ae_tendsto`: coordinatewise almost sure convergence on one space;
* `fddTendsto_new_of_approx`: if `W_m` is a new variable that converges jointly with the family
  for every `m`, `W_m → A` almost surely and `W_{m,k} - A_k → 0` in probability uniformly in `k`
  as `m → ∞`, then `A` converges jointly with the family (Billingsley, Theorem 3.2, through
  `KPZ.SHF.fddTendsto_of_approx`);
* `fddTendsto_new_of_old`: the new variable is one of the old ones.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- A reindexed family converges in finite-dimensional law. -/
public theorem fddTendsto_comp {I J : Type*} {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto Pk X P Y) (σ : I → J) :
    FddTendsto Pk (fun k i => X k (σ i)) P (fun i => Y (σ i)) :=
  fun n j => h n (σ ∘ j)

/-- Coordinatewise almost sure convergence on one space gives convergence in
finite-dimensional law. -/
public theorem fddTendsto_of_ae_tendsto {J : Type*} {X : ℕ → J → Ω → ℝ} {Y : J → Ω → ℝ}
    (hX : ∀ m j, AEMeasurable (X m j) P) (hY : ∀ j, AEMeasurable (Y j) P)
    (h : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun m => X m j ω) atTop (𝓝 (Y j ω))) :
    FddTendsto (fun _ => P) X P Y := by
  intro n j
  refine tendstoInDistribution_of_ae_tendsto (fun m => AEMeasurable.of_eval fun i => hX m (j i))
    (AEMeasurable.of_eval fun i => hY (j i)) ?_
  filter_upwards [ae_all_iff.2 fun i => h (j i)] with ω hω
  exact tendsto_pi_nhds.2 hω

/-- The family extended by a new variable. -/
@[expose] public def extend {J B Ω₀ : Type*} (A : Ω₀ → ℝ) (Xa : J → Ω₀ → ℝ) (Xb : B → Ω₀ → ℝ) :
    (Unit ⊕ J) ⊕ B → Ω₀ → ℝ :=
  Sum.elim (Sum.elim (fun _ => A) Xa) Xb

/-- **A new variable by approximation.** If `W_m` converges jointly with the family for every
`m`, `W_m → A` almost surely, and `P[|W_{m,k} - A_k| ≥ δ] ≤ ε` eventually in `m`, eventually in
`k`, then `A` converges jointly with the family. -/
public theorem fddTendsto_new_of_approx {J B : Type*} (Ak : ∀ k, Ωk k → ℝ) (A : Ω → ℝ)
    (Xa : ∀ k, J → Ωk k → ℝ) (Xb : ∀ k, B → Ωk k → ℝ) (Ya : J → Ω → ℝ) (Yb : B → Ω → ℝ)
    (Wk : ℕ → ∀ k, Ωk k → ℝ) (W : ℕ → Ω → ℝ)
    (hW : ∀ m, FddTendsto Pk (fun k => extend (Wk m k) (Xa k) (Xb k)) P
      (extend (W m) Ya Yb))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun m => W m ω) atTop (𝓝 (A ω)))
    (happrox : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ k in atTop,
      Pk k {ω | δ ≤ |Wk m k ω - Ak k ω|} ≤ ENNReal.ofReal ε)
    (hAk : ∀ k, AEMeasurable (Ak k) (Pk k)) :
    FddTendsto Pk (fun k => extend (Ak k) (Xa k) (Xb k)) P (extend A Ya Yb) := by
  -- measurability of the old variables and of the approximations, from the hypotheses
  have hmeas : ∀ m (i : (Unit ⊕ J) ⊕ B), AEMeasurable (extend (W m) Ya Yb i) P := fun m i =>
    ((hW m 1 ![i]).aemeasurable_limit.eval 0)
  have hmeasA : AEMeasurable A P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun m => hmeas m (Sum.inl (Sum.inl ()))) hlim
  refine fddTendsto_of_approx (Ω' := fun _ => Ω) (P' := fun _ => P)
    (fun m k => extend (Wk m k) (Xa k) (Xb k)) (fun m => extend (W m) Ya Yb)
    (fun k => extend (Ak k) (Xa k) (Xb k)) (extend A Ya Yb) hW ?_ ?_ ?_
  · refine fddTendsto_of_ae_tendsto hmeas ?_ ?_
    · rintro ((_ | j) | b)
      · exact hmeasA
      · exact hmeas 0 (Sum.inl (Sum.inr j))
      · exact hmeas 0 (Sum.inr b)
    · rintro ((_ | j) | b)
      · exact hlim
      · exact ae_of_all _ fun ω => tendsto_const_nhds
      · exact ae_of_all _ fun ω => tendsto_const_nhds
  · rintro ((_ | j) | b) δ hδ ε hε
    · exact happrox δ hδ ε hε
    · refine Eventually.of_forall fun m => Eventually.of_forall fun k => ?_
      simp [extend, not_le.2 hδ]
    · refine Eventually.of_forall fun m => Eventually.of_forall fun k => ?_
      simp [extend, not_le.2 hδ]
  · intro k
    rintro ((_ | j) | b)
    · exact hAk k
    · exact (hW 0 1 ![Sum.inl (Sum.inr j)]).forall_aemeasurable k |>.eval 0
    · exact (hW 0 1 ![Sum.inr b]).forall_aemeasurable k |>.eval 0

/-- The family extended by one of its own variables converges. -/
public theorem fddTendsto_new_of_old {J B : Type*} (Xa : ∀ k, J → Ωk k → ℝ)
    (Xb : ∀ k, B → Ωk k → ℝ) (Ya : J → Ω → ℝ) (Yb : B → Ω → ℝ)
    (h : FddTendsto Pk (fun k => Sum.elim (Xa k) (Xb k)) P (Sum.elim Ya Yb)) (i₀ : J ⊕ B) :
    FddTendsto Pk (fun k => extend (Sum.elim (Xa k) (Xb k) i₀) (Xa k) (Xb k)) P
      (extend (Sum.elim Ya Yb i₀) Ya Yb) := by
  have := fddTendsto_comp h
    (Sum.elim (Sum.elim (fun _ : Unit => i₀) Sum.inl) Sum.inr : (Unit ⊕ J) ⊕ B → J ⊕ B)
  convert this using 1
  · funext k i
    rcases i with (_ | _) | _ <;> rfl
  · funext i
    rcases i with (_ | _) | _ <;> rfl

end KPZ.SHF.PiecesProof
