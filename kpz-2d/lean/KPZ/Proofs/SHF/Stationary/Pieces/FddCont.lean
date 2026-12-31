module

public import KPZ.Proofs.SHF.Stationary.Pieces.Fdd
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Finite-dimensional convergence: continuous functions of finitely many variables

Tools for Lemma 4.5(iii) of the SHF paper (`paper-shf/sections/04-stationary.tex:124`).

* `fddTendsto_new_of_cont`: a continuous function of finitely many variables of a family that
  converges in finite-dimensional law converges jointly with the family (continuous mapping);
* `exists_eventually_meas_ge_le`: a sequence that converges in law is tight:
  `P[X_k ≥ R] ≤ ε` for large `R`, eventually in `k` (portmanteau for closed sets).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The reindexing of the proof of `fddTendsto_new_of_cont`, pointwise. -/
theorem extend_cont_eq {J B Ω₀ ι : Type*} [Fintype ι] (d₀ : J ⊕ B) (idx : ι → J ⊕ B)
    (Φ : (ι → ℝ) → ℝ) {n : ℕ} (j : Fin n → (Unit ⊕ J) ⊕ B) (Xa : J → Ω₀ → ℝ)
    (Xb : B → Ω₀ → ℝ) (ω : Ω₀) (i : Fin n) :
    extend (fun ω => Φ fun c => Sum.elim Xa Xb (idx c) ω) Xa Xb (j i) ω =
      Sum.elim (Sum.elim (fun _ => Φ fun c =>
          Sum.elim Xa Xb (Fin.append
            (Sum.elim (Sum.elim (fun _ => d₀) Sum.inl) Sum.inr ∘ j)
            (idx ∘ (Fintype.equivFin ι).symm) (Fin.natAdd n (Fintype.equivFin ι c))) ω)
        (fun _ => Sum.elim Xa Xb (Fin.append
            (Sum.elim (Sum.elim (fun _ => d₀) Sum.inl) Sum.inr ∘ j)
            (idx ∘ (Fintype.equivFin ι).symm) (Fin.castAdd (Fintype.card ι) i)) ω))
        (fun _ => Sum.elim Xa Xb (Fin.append
            (Sum.elim (Sum.elim (fun _ => d₀) Sum.inl) Sum.inr ∘ j)
            (idx ∘ (Fintype.equivFin ι).symm) (Fin.castAdd (Fintype.card ι) i)) ω) (j i) := by
  rcases hji : j i with (u | a) | b
  · simp [extend, Fin.append_right]
  · simp [extend, Fin.append_left, hji]
  · simp [extend, Fin.append_left, hji]

/-- **Continuous mapping.** A continuous function of finitely many variables of a family that
converges in finite-dimensional law converges jointly with the family. (`d₀` is any index, used
as a placeholder.) -/
public theorem fddTendsto_new_of_cont {J B : Type*} (Xa : ∀ k, J → Ωk k → ℝ)
    (Xb : ∀ k, B → Ωk k → ℝ) (Ya : J → Ω → ℝ) (Yb : B → Ω → ℝ)
    (h : FddTendsto Pk (fun k => Sum.elim (Xa k) (Xb k)) P (Sum.elim Ya Yb)) (d₀ : J ⊕ B)
    {ι : Type*} [Fintype ι] (idx : ι → J ⊕ B) (Φ : (ι → ℝ) → ℝ) (hΦ : Continuous Φ) :
    FddTendsto Pk
      (fun k => extend (fun ω => Φ fun c => Sum.elim (Xa k) (Xb k) (idx c) ω) (Xa k) (Xb k)) P
      (extend (fun ω => Φ fun c => Sum.elim Ya Yb (idx c) ω) Ya Yb) := by
  intro n j
  set m := Fintype.card ι
  set e := Fintype.equivFin ι
  set j' : Fin (n + m) → J ⊕ B :=
    Fin.append (Sum.elim (Sum.elim (fun _ => d₀) Sum.inl) Sum.inr ∘ j) (idx ∘ e.symm) with hj'
  let Ψ : (Fin (n + m) → ℝ) → (Fin n → ℝ) := fun v i =>
    Sum.elim (Sum.elim (fun _ => Φ fun c => v (Fin.natAdd n (e c)))
      (fun _ => v (Fin.castAdd m i))) (fun _ => v (Fin.castAdd m i)) (j i)
  have hΨ : Continuous Ψ := by
    refine continuous_pi fun i => ?_
    simp only [Ψ]
    rcases j i with (_ | _) | _
    · exact hΦ.comp (continuous_pi fun c => continuous_apply _)
    · exact continuous_apply _
    · exact continuous_apply _
  have hc := (h (n + m) j').continuous_comp hΨ
  convert hc using 1
  · funext k ω i
    exact extend_cont_eq d₀ idx Φ j (Xa k) (Xb k) ω i
  · funext ω i
    exact extend_cont_eq d₀ idx Φ j Ya Yb ω i

/-- **Tightness from convergence in law**: `P_k[X_k ≥ R] ≤ ε` for some `R`, eventually in `k`. -/
public theorem exists_eventually_meas_ge_le {X : ∀ k, Ωk k → ℝ} {Y : Ω → ℝ}
    (h : TendstoInDistribution X atTop Y Pk P) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ k in atTop, Pk k {ω | R ≤ X k ω} ≤ ε := by
  by_cases hεt : ε = ⊤
  · exact ⟨0, Eventually.of_forall fun k => hεt ▸ le_top⟩
  have hY := h.aemeasurable_limit
  have hlim : Tendsto (fun R : ℕ => P {ω | (R : ℝ) ≤ Y ω}) atTop (𝓝 0) := by
    have hI : (⋂ R : ℕ, {ω | (R : ℝ) ≤ Y ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨R, hR⟩ := exists_nat_gt (Y ω)
      exact ⟨R, hR⟩
    have := tendsto_measure_iInter_atTop (μ := P)
      (s := fun R : ℕ => {ω | (R : ℝ) ≤ Y ω})
      (fun R => nullMeasurableSet_le aemeasurable_const hY)
      (fun R R' hRR' ω (hω : (R' : ℝ) ≤ Y ω) =>
        show (R : ℝ) ≤ Y ω from le_trans (by exact_mod_cast hRR') hω) ⟨0, measure_ne_top _ _⟩
    rwa [hI, measure_empty] at this
  obtain ⟨R, hR'⟩ := (ENNReal.tendsto_atTop_zero.1 hlim) (ε / 2) (ENNReal.half_pos hε.ne')
  have hR := hR' R le_rfl
  refine ⟨R, ?_⟩
  have hcl : IsClosed (Set.Ici (R : ℝ)) := isClosed_Ici
  have hls := KPZ.SHF.TendstoInDistribution.limsup_measure_preimage_closed_le h hcl
  have hlt : limsup (fun k => Pk k (X k ⁻¹' Set.Ici (R : ℝ))) atTop < ε :=
    lt_of_le_of_lt (hls.trans hR) (ENNReal.half_lt_self hε.ne' hεt)
  filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
  exact hk.le

end KPZ.SHF.PiecesProof
