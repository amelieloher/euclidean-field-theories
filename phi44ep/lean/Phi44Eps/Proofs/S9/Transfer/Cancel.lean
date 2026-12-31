module

public import Phi44Eps.Proofs.S9.Transfer.DriftSeries
public import Phi44Eps.Proofs.S9.Transfer.Dominated
public import Phi44Eps.Proofs.S9.Transfer.LogZControl
public import Phi44Eps.Proofs.S9.Transfer.Symmetry

/-!
# The cancellations, and rules for controlled families

`sum_subsets`: a sum over the subsets `I` is the term of `I = ∅`, the terms of the sets with one element, and the sum over `|I| ≥ 2`. With it the terms of the drift and of the responses cancel against the derivative of the drift (`cancel_forcing`; e.src.transfer, line 3192).
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed MeanIto

theorem sum_subsets {l : ℕ} (f : Finset (Fin l) → ℝ) : ∑ I, f I = f ∅ + ∑ j, f {j} + ∑ I : Finset (Fin l) with 2 ≤ I.card, f I := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun I : Finset (Fin l) => 2 ≤ I.card), add_comm]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun I : Finset (Fin l) => ¬2 ≤ I.card) (fun I => I = ∅)]
  congr 1
  · have h : ((univ.filter fun I : Finset (Fin l) => ¬2 ≤ I.card).filter fun I => I = ∅) = {∅} := by
      ext I
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; simp, h⟩⟩
    rw [h, sum_singleton]
  · symm
    refine Finset.sum_bij (fun j _ => {j}) (fun j _ => ?_) (fun j _ j' _ h => Finset.singleton_injective h) (fun I hI => ?_) fun j _ => rfl
    · simp
    · simp only [mem_filter, mem_univ, true_and] at hI
      have h1 : I.card = 1 := by
        have h2 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI.2)
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
      exact ⟨j, mem_univ _, hj.symm⟩

variable {l : ℕ}

/-- **The cancellation of the drift and the responses.** -/
theorem cancel_forcing {T W : SourceJet} {Q : Site → ℝ} {k : Field} {v ρ : Fin l → Field} {β : Field} (h1 : IsSymmAt T (l + 1) k) (h2 : IsSymmAt T l k) (hβ : β = jetPush Q W k v ∅) (hρ : ∀ j, ρ j = jetPush Q W k v {j}) :
    ∑ I : Finset (Fin l), jetSeries T k (subfamilySnoc v Iᶜ (jetPush Q W k v I)) = jetSeries T k (snoc v β) + ∑ j, jetSeries T k (Function.update v j (ρ j)) + jetForcing Q W T k v := by
  rw [sum_subsets, jetForcing, jetSeries_empty h1, ← hβ]
  congr 2
  exact sum_congr rfl fun j _ => by rw [jetSeries_singleton h2, ← hρ]

theorem jetSeries_smul (c : ℝ) (T : SourceJet) {n : ℕ} (k : Field) (v : Fin n → Field) : jetSeries (fun l h q => c * T l h q) k v = c * jetSeries T k v := by
  rw [jetSeries, jetSeries, ← tsum_mul_left]
  exact tsum_congr fun x => by simp only [jetTerm]; ring

theorem jetTerm_smul (c : ℝ) (T : SourceJet) {n : ℕ} (k : Field) (v : Fin n → Field) : jetTerm (fun l h q => c * T l h q) k v = fun x => c * jetTerm T k v x := by
  funext x
  simp only [jetTerm]
  ring

theorem jetSeries_add {T T' : SourceJet} {n : ℕ} {k : Field} {v : Fin n → Field} (h : Summable (jetTerm T k v)) (h' : Summable (jetTerm T' k v)) :
    Summable (jetTerm (fun l h q => T l h q + T' l h q) k v) ∧ jetSeries (fun l h q => T l h q + T' l h q) k v = jetSeries T k v + jetSeries T' k v := by
  have e : jetTerm (fun l h q => T l h q + T' l h q) k v = fun x => jetTerm T k v x + jetTerm T' k v x := by
    funext x
    simp only [jetTerm]
    ring
  rw [jetSeries, e]
  exact ⟨h.add h', h.tsum_add h'⟩

/-! ### Rules -/

/-- A factor that depends on the length. -/
theorem TameFamily.smul {T : ℝ → SourceJet} {a b : ℝ} {n₀ N : ℕ} (hT : TameFamily T a b n₀ N) {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Icc a b)) : TameFamily (fun r l h q => c r * T r l h q) a b n₀ N := by
  refine ⟨fun r hr => ⟨fun n hn h hh q hq σ => ?_, fun n hn h hh q hq i u v s t hu hv => ?_, fun n hn h hh q hq q' hq' => ?_⟩, fun n hn hn' => ?_, fun n hn h hh q hq => hc.mul (hT.cont n hn h hh q hq)⟩
  · simp only [(hT.jet r hr).symm n hn h hh q hq σ]
  · simp only [(hT.jet r hr).linear n hn h hh q hq i u v s t hu hv]
    ring
  · exact ((hT.jet r hr).deriv n hn h hh q hq q' hq').const_mul _
  · obtain ⟨p, C, hC⟩ := hT.bound n hn hn'
    obtain ⟨c₀, hc₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨p, |c₀| * C, fun r hr => ⟨mul_nonneg (abs_nonneg _) (hC r hr).nonneg, fun A hA h hh x i => ?_⟩⟩
    rw [abs_mul, mul_assoc, mul_assoc]
    refine mul_le_mul ((hc₀ r hr).trans (le_abs_self c₀)) ?_ (abs_nonneg _) (abs_nonneg _)
    rw [← mul_assoc]
    exact (hC r hr).bound A hA h hh x i

/-- The sequence that starts with a given cutoff function. -/
@[expose] def consSeq (φ : Site → ℝ) (ψ : ℕ → Site → ℝ) : ℕ → Site → ℝ
  | 0 => φ
  | j + 1 => ψ j

theorem isCutSeq_cons {φ : Site → ℝ} {ψ : ℕ → Site → ℝ} (h1 : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (h2 : φ.support.Finite) (hψ : IsCutSeq ψ) : IsCutSeq (consSeq φ ψ) := by
  refine ⟨fun j x => ?_, fun j => ?_, fun x => ?_⟩
  · cases j with
    | zero => exact h1 x
    | succ j => exact hψ.mem j x
  · cases j with
    | zero => exact h2
    | succ j => exact hψ.finite j
  · obtain ⟨n, hn⟩ := eventually_atTop.1 (hψ.eventually x)
    refine eventually_atTop.2 ⟨n + 1, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact hn j (by omega)

theorem Control.cons {ψ : ℕ → Site → ℝ} {D : Set ℝ} {T : ℝ → SourceJet} {n N p : ℕ} (hT : Control ψ D T n N p) (φ : Site → ℝ) : Control (consSeq φ ψ) D T n N p :=
  ⟨hT.linear, hT.bound, hT.meas, fun r hr h hh x => (tendsto_add_atTop_iff_nat 1).1 (hT.tendsto r hr h hh x)⟩

/-- A local function of the source with bounds gives measurable values. -/
theorem measAt_of_local {S : SourceJet} (hS : IsSourceJet S) (hl : IsLocalJet S) {n N : ℕ} (hn : 1 ≤ n) (hN : 4 * (n + 1) ≤ N) (hb : ∀ m, 1 ≤ m → m ≤ n + 1 → ∃ (p : ℕ) (C : ℝ), JetBound S m N p C) {φ : Space → ℝ} (hφ : IsCutoffProfile φ) : MeasAt S n := by
  have hT : TameFamily (fun _ => S) 0 0 (n + 1) N := ⟨fun _ _ => hS, fun m h1 h2 => by
    obtain ⟨p, C, hC⟩ := hb m h1 h2
    exact ⟨p, C, fun _ _ => hC⟩, fun _ _ _ _ _ _ => continuousOn_const⟩
  obtain ⟨p, hc⟩ := hT.control (isCutSeq hφ) (fun _ _ h hh x => IsLocalJet.tendsto_cut hl hφ hn hh x) hn le_rfl hN
  exact hc.meas 0 ⟨le_rfl, le_rfl⟩

theorem Dominated.integrable_term {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℝ → Ω → ℝ} {D : Set ℝ} {F : ℕ → ℝ → Ω → ℝ} {F₀ : ℝ → Ω → ℝ} (hF : Dominated A D F F₀) (hA : ∀ r ω, 1 ≤ A r ω) (hAb : BddMoments P D A) (j : ℕ)
    {r : ℝ} (hr : r ∈ D) : Integrable (F j r) P := by
  obtain ⟨B, e, hB, h1⟩ := hF.bound
  obtain ⟨K, hK⟩ := hAb e
  have h2 := (hK r hr).1.const_mul B
  refine h2.mono' (hF.meas j r hr).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans (hA r ω))]
  exact h1 j r hr ω

end Phi44Eps.Proofs.Transfer
