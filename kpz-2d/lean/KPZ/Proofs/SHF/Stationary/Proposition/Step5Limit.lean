module

public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import KPZ.Proofs.SHF.Stationary.Proposition.FddTools

/-!
# Step 5 of Proposition 4.1: dividing by a positive coordinate in the limit

`paper-shf/sections/04-stationary.tex:166` ("By (iii), with the test `p_1` at the time `s`, and
since `∫ p_1 dν_s > 0`, both sides converge in law"). If `X_k → Y` in finite-dimensional law and
`Y(m) > 0` almost surely, then the families `X_k(m)⁻¹ X_k(T j)` (for the indices `j` with
`σ j = true`) and `X_k(T j)` (the others) converge to the same expressions of `Y`.

Mathlib has no continuous mapping theorem for almost everywhere continuous maps; the proof uses
Billingsley's Theorem 3.2 (`KPZ.SHF.fddTendsto_of_approx`) with the continuous approximations
`x / max(m, c)`, `c → 0`, and the portmanteau bound `limsup_k P[X_k(m) ≤ c] ≤ P[Y(m) ≤ c]`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- `m⁻¹ x` if `b`, and `x` otherwise. -/
@[expose] public noncomputable def scaleBy (b : Bool) (m x : ℝ) : ℝ := bif b then m⁻¹ * x else x

/-- The continuous approximation `x / max(m, c)` of `scaleBy`. -/
noncomputable def scaleCut (b : Bool) (c m x : ℝ) : ℝ := bif b then x / max m c else x

public theorem measurable_scaleBy (b : Bool) : Measurable fun p : ℝ × ℝ => scaleBy b p.1 p.2 := by
  cases b
  · exact measurable_snd
  · exact measurable_fst.inv.mul measurable_snd

theorem continuous_scaleCut (b : Bool) {c : ℝ} (hc : 0 < c) :
    Continuous fun p : ℝ × ℝ => scaleCut b c p.1 p.2 := by
  cases b
  · exact continuous_snd
  · exact continuous_snd.div (continuous_fst.max continuous_const)
      fun p => (lt_max_of_lt_right hc).ne'

theorem scaleCut_eq (b : Bool) {c m : ℝ} (hcm : c < m) (x : ℝ) :
    scaleCut b c m x = scaleBy b m x := by
  cases b
  · rfl
  · change x / max m c = m⁻¹ * x
    rw [max_eq_left hcm.le, div_eq_inv_mul]

variable {J J' : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {X : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ}

/-- `P[Y(m) ≤ c_n] → 0` for `c_n = 1/(n+1)` if `Y(m) > 0` almost surely. -/
theorem tendsto_measure_le_cut {Y' : Ω' → ℝ} (hY : AEMeasurable Y' P') (hpos : ∀ᵐ ω ∂P', 0 < Y' ω) :
    Tendsto (fun n : ℕ => P' {ω | Y' ω ≤ 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ => {ω | Y' ω ≤ 1 / ((n : ℝ) + 1)} := by
    intro n n' hnn' ω hω
    change Y' ω ≤ 1 / ((n : ℝ) + 1)
    refine le_trans (show Y' ω ≤ 1 / ((n' : ℝ) + 1) from hω) ?_
    gcongr
  have hinter : P' (⋂ n : ℕ, {ω | Y' ω ≤ 1 / ((n : ℝ) + 1)}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hpos)
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq, not_lt]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hω n]
  rw [← hinter]
  exact tendsto_measure_iInter_atTop
    (fun n => hY.nullMeasurable measurableSet_Iic) hanti ⟨0, measure_ne_top _ _⟩

/-- **Division by a positive coordinate passes to the limit in finite-dimensional law.** -/
public theorem fddTendsto_scaleBy (h : FddTendsto P X P' Y) (m : J) (T : J' → J) (σ : J' → Bool)
    (hpos : ∀ᵐ ω ∂P', 0 < Y m ω) :
    FddTendsto P (fun k j ω => scaleBy (σ j) (X k m ω) (X k (T j) ω)) P'
      (fun j ω => scaleBy (σ j) (Y m ω) (Y (T j) ω)) := by
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc_def
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hYm : AEMeasurable (Y m) P' := fddTendsto_aemeasurable_limit h m
  have hsmall := tendsto_measure_le_cut hYm hpos
  -- the continuous approximations converge
  have hX : ∀ n, FddTendsto P (fun k j ω => scaleCut (σ j) (c n) (X k m ω) (X k (T j) ω)) P'
      (fun j ω => scaleCut (σ j) (c n) (Y m ω) (Y (T j) ω)) := by
    intro n N j
    have h2 := h (N + 1) (Fin.cons m (T ∘ j))
    let g : (Fin (N + 1) → ℝ) → (Fin N → ℝ) := fun y i =>
      scaleCut (σ (j i)) (c n) (y 0) (y i.succ)
    have hg : Continuous g := continuous_pi fun i => by
      show Continuous ((fun p : ℝ × ℝ => scaleCut (σ (j i)) (c n) p.1 p.2) ∘
        fun y : Fin (N + 1) → ℝ => (y 0, y i.succ))
      exact (continuous_scaleCut (σ (j i)) (hc n)).comp
        ((continuous_apply 0).prodMk (continuous_apply i.succ))
    exact h2.continuous_comp hg
  -- the approximations of the limit converge to the limit
  have hT : ∀ j, AEMeasurable (fun ω => scaleBy (σ j) (Y m ω) (Y (T j) ω)) P' := fun j =>
    (measurable_scaleBy (σ j)).comp_aemeasurable (hYm.prodMk (fddTendsto_aemeasurable_limit h (T j)))
  have hX' : FddTendsto (fun _ : ℕ => P')
      (fun n j ω => scaleCut (σ j) (c n) (Y m ω) (Y (T j) ω)) P'
      (fun j ω => scaleBy (σ j) (Y m ω) (Y (T j) ω)) := by
    have hconst : FddTendsto (fun _ : ℕ => P') (fun _ j ω => scaleBy (σ j) (Y m ω) (Y (T j) ω)) P'
        (fun j ω => scaleBy (σ j) (Y m ω) (Y (T j) ω)) := fun N j =>
      ⟨fun _ => AEMeasurable.of_eval fun i => hT (j i), AEMeasurable.of_eval fun i => hT (j i),
        tendsto_const_nhds⟩
    refine fddTendsto_of_sub hconst (fun n j => ?_) (fun j δ hδ => ?_)
    · exact (continuous_scaleCut (σ j) (hc n)).measurable.comp_aemeasurable
        (hYm.prodMk (fddTendsto_aemeasurable_limit h (T j)))
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
        (fun _ => bot_le) (fun n => measure_mono fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hlt
      rw [not_le] at hlt
      rw [scaleCut_eq _ hlt, sub_self, abs_zero] at hω
      exact absurd hω (not_le.2 hδ)
  refine fddTendsto_of_approx (fun n k j ω => scaleCut (σ j) (c n) (X k m ω) (X k (T j) ω))
    (fun _ j ω => scaleCut (σ j) (c _) (Y m ω) (Y (T j) ω)) _ _ hX hX' ?_ ?_
  · intro j δ hδ ε hε
    have hm1 := h 1 (fun _ => m)
    have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
    filter_upwards [(tendsto_order.1 hsmall).2 _ hεpos] with n hn
    have hF : IsClosed {y : Fin 1 → ℝ | y 0 ≤ c n} :=
      isClosed_le (continuous_apply 0) continuous_const
    have hlim := KPZ.SHF.TendstoInDistribution.limsup_measure_preimage_closed_le hm1 hF
    have hlt : limsup (fun k => P k ((fun ω (_ : Fin 1) => X k m ω) ⁻¹'
        {y : Fin 1 → ℝ | y 0 ≤ c n})) atTop < ENNReal.ofReal ε := hlim.trans_lt hn
    filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
    refine le_trans (measure_mono fun ω hω => ?_) hk.le
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
    by_contra hlt'
    rw [not_le] at hlt'
    rw [scaleCut_eq _ hlt', sub_self, abs_zero] at hω
    exact absurd hω (not_le.2 hδ)
  · intro k j
    exact (measurable_scaleBy (σ j)).comp_aemeasurable
      ((fddTendsto_aemeasurable h k m).prodMk (fddTendsto_aemeasurable h k (T j)))

end KPZ.SHF.StationaryProof
