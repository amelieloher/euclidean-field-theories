module

public import YMFlow.M1.Proofs.Covariance.Lim

/-!
# Covariance: the closed span of the values of the `Z_i` in `L²`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} {j : ℕ}

/-- A finite combination of the coordinates of the `Z_i`. -/
def combZ (Z : Fin j → Ω → Field ℤ (Lie N)) (c : (Fin j × (Link ℤ × LieIdx N)) →₀ ℝ) (ω : Ω) : ℝ :=
  c.sum (fun q r => r * inner ℝ (lieBasis N q.2.2) (Z q.1 ω q.2.1))

variable {Z : Fin j → Ω → Field ℤ (Lie N)}

theorem combZ_add (c c' : (Fin j × (Link ℤ × LieIdx N)) →₀ ℝ) (ω : Ω) :
    combZ Z (c + c') ω = combZ Z c ω + combZ Z c' ω := by
  unfold combZ
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem combZ_smul (r : ℝ) (c : (Fin j × (Link ℤ × LieIdx N)) →₀ ℝ) (ω : Ω) :
    combZ Z (r • c) ω = r * combZ Z c ω := by
  unfold combZ
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by simp only [smul_eq_mul]; ring

theorem combZ_single (q : Fin j × (Link ℤ × LieIdx N)) (ω : Ω) :
    combZ Z (Finsupp.single q 1) ω = inner ℝ (lieBasis N q.2.2) (Z q.1 ω q.2.1) := by
  unfold combZ
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- `X` is a mean-square limit of finite combinations of the coordinates of the `Z_i`. -/
def InSpan (P : Measure Ω) (Z : Fin j → Ω → Field ℤ (Lie N)) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ c : ℕ → (Fin j × (Link ℤ × LieIdx N)) →₀ ℝ,
    Tendsto (fun n => eLpNorm (fun ω => combZ Z (c n) ω - X ω) 2 P) atTop (𝓝 0)

theorem measurable_combZ (hZ : ∀ i, Measurable (Z i)) (c : (Fin j × (Link ℤ × LieIdx N)) →₀ ℝ) :
    Measurable (combZ Z c) := by
  unfold combZ Finsupp.sum
  exact Finset.measurable_sum _ fun q _ => (((continuous_const.inner continuous_id).measurable.comp
    ((measurable_pi_apply _).comp (hZ q.1)))).const_mul _

theorem InSpan.congr_ae {X X' : Ω → ℝ} (h : InSpan P Z X) (hm : Measurable X') (hae : X =ᵐ[P] X') :
    InSpan P Z X' := by
  obtain ⟨-, c, hc⟩ := h
  refine ⟨hm, c, hc.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [hae] with ω hω
  simp [hω]

theorem inSpan_single (hZ : ∀ i, Measurable (Z i)) (q : Fin j × (Link ℤ × LieIdx N)) :
    InSpan P Z (fun ω => inner ℝ (lieBasis N q.2.2) (Z q.1 ω q.2.1)) := by
  refine ⟨((continuous_const.inner continuous_id).measurable.comp
    ((measurable_pi_apply _).comp (hZ q.1))), fun _ => Finsupp.single q 1, ?_⟩
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
  have : (fun ω => combZ Z (Finsupp.single q 1) ω - inner ℝ (lieBasis N q.2.2) (Z q.1 ω q.2.1)) = 0 := by
    funext ω
    simp [combZ_single]
  rw [this, eLpNorm_zero]

theorem InSpan.add (hZ : ∀ i, Measurable (Z i)) {X X' : Ω → ℝ} (h : InSpan P Z X)
    (h' : InSpan P Z X') : InSpan P Z (fun ω => X ω + X' ω) := by
  obtain ⟨hm, c, hc⟩ := h
  obtain ⟨hm', c', hc'⟩ := h'
  refine ⟨hm.add hm', fun n => c n + c' n, ?_⟩
  have hs := hc.add hc'
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => bot_le) fun n => ?_
  have : (fun ω => combZ Z (c n + c' n) ω - (X ω + X' ω)) =
      (fun ω => combZ Z (c n) ω - X ω) + (fun ω => combZ Z (c' n) ω - X' ω) := by
    funext ω
    simp only [combZ_add, Pi.add_apply]
    ring
  rw [this]
  exact eLpNorm_add_le ((measurable_combZ hZ _).sub hm).aestronglyMeasurable
    ((measurable_combZ hZ _).sub hm').aestronglyMeasurable (by norm_num)

theorem InSpan.smul (r : ℝ) {X : Ω → ℝ} (h : InSpan P Z X) :
    InSpan P Z (fun ω => r * X ω) := by
  obtain ⟨hm, c, hc⟩ := h
  refine ⟨hm.const_mul r, fun n => r • c n, ?_⟩
  have hs := ENNReal.Tendsto.const_mul (a := ‖r‖ₑ) hc (Or.inr enorm_ne_top)
  rw [mul_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => bot_le) fun n => ?_
  have : (fun ω => combZ Z (r • c n) ω - r * X ω) = r • (fun ω => combZ Z (c n) ω - X ω) := by
    funext ω
    simp only [combZ_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  exact eLpNorm_const_smul_le

theorem inSpan_zero : InSpan P Z (fun _ => (0 : ℝ)) := by
  refine ⟨measurable_const, fun _ => 0, ?_⟩
  have : ∀ n : ℕ, (fun ω => combZ Z (0 : (Fin j × (Link ℤ × LieIdx N)) →₀ ℝ) ω - 0) = 0 := fun n => by
    funext ω
    simp [combZ]
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
  rw [this n, eLpNorm_zero]

theorem InSpan.sum (hZ : ∀ i, Measurable (Z i)) {ι : Type} (s : Finset ι) {X : ι → Ω → ℝ}
    (h : ∀ i ∈ s, InSpan P Z (X i)) : InSpan P Z (fun ω => ∑ i ∈ s, X i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSpan_zero
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self _ _)).add hZ (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using this

end YMFlow.M1.Covariance
