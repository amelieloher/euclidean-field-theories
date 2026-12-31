module

public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Pair
public import SigmaModel.Proofs.FieldLimit.MeshCovariance.MeshError
import all SigmaModel.Proofs.FieldLimit.MeshCovariance.MeshError

/-! # Scalar mesh limits for FieldMeshCovariance (L8205–L8234). -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

open Bg FieldReverse

variable {n R : ℕ} [NeZero R] {β : ℝ}
local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "π" => torusLaw β R R n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}
variable [IsProbabilityMeasure (torusLaw β R R n)]
variable (D : TransitionData n R β)

private theorem mesh_quad_sum (C θ T : ℝ) (m : ℕ) :
    (∑ _ : Fin (m + 1), C * (θ * meshWidth T m) ^ 2) =
      (C * θ ^ 2 * T) * meshWidth T m := by
  calc
    _ = ∑ _ : Fin (m + 1), (C * θ ^ 2 * meshWidth T m) * meshWidth T m :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← Finset.mul_sum, mesh_sum_width]; ring

private theorem small_mesh (θ T : ℝ) : ∀ᶠ m in atTop, θ * meshWidth T m ≤ 1 :=
  ((tendsto_order.mp ((mesh_width_tendsto T).const_mul θ)).2 1 (by simp)).mono
    fun _ h => h.le

include D in
/-- Fourth moments of the scalar stopped increments vanish after summation. -/
theorem scalar_fourth_limit (hq : IsLangevin β R P q) (F : ℝ × Ambient → ℝ)
    (hF : Smooth F) {θ T τ : ℝ} (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hτ : τ ∈ Set.Icc 0 T) :
    Tendsto (fun m => ∑ k : Fin (m + 1),
      ∫ o, centered q P θ τ F (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1)) o ^ 4 ∂P) atTop (𝓝 0) := by
  obtain ⟨C, hC, he⟩ := stopped_estimates D hq F hF θ T hθ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (mesh_width_tendsto T).const_mul (C * θ ^ 2 * T))
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity) ?_
  filter_upwards [small_mesh θ T] with m hm
  rw [← mesh_quad_sum C θ T m]
  refine Finset.sum_le_sum fun k _ => ?_
  have ha := mesh_node_mem hT m k.val (by omega)
  have hb := mesh_node_mem hT m (k.val + 1) (by omega)
  have hab := mesh_node_mono hT m (Nat.le_succ k.val)
  have hs : θ * (fieldMeshTime T m (k.val + 1) - fieldMeshTime T m k.val) ≤ 1 := by
    rwa [mesh_step]
  simpa only [mesh_step] using (he τ hτ _ _ ha hb hab hs).1

/-- The real bracket density at time-test and spin-time arguments. -/
@[expose] def timedEnergy (θ : ℝ) (F H : ℝ × Ambient → ℝ) (q : ℝ≥0 → Ω → State)
    (t : ℝ × ℝ) (o : Ω) : ℝ :=
  2 * θ * pairEnergy (fun v => F (t.1, v)) (fun v => H (t.1, v))
    (ambient (q (clock θ t.2) o))

private theorem timedEnergy_continuous (F H : ℝ × Ambient → ℝ)
    (hF : Smooth F) (hH : Smooth H) (θ : ℝ) :
    Continuous (fun z : ℝ × State => 2 * θ * pairEnergy
      (fun v => F (z.1, v)) (fun v => H (z.1, v)) (ambient z.2)) := by
  have ha : Continuous (ambient : State → Ambient) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  exact continuous_const.mul ((pairEnergy_family_smooth F H hF hH).continuous.comp
    (continuous_fst.prodMk (ha.comp continuous_snd)))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure π] in
private theorem timedEnergy_measurable (hq : IsLangevin β R P q)
    (F H : ℝ × Ambient → ℝ) (hF : Smooth F) (hH : Smooth H) (θ : ℝ) :
    Measurable (Function.uncurry (timedEnergy θ F H q)) := by
  have hqj : Measurable (Function.uncurry q) :=
    measurable_uncurry_of_continuous_of_measurable hq.continuous hq.measurable
  have hclock : Continuous (clock θ) :=
    continuous_real_toNNReal.comp (continuous_const.mul continuous_id)
  let J : (ℝ × ℝ) × Ω → ℝ × State :=
    fun z => (z.1.1, q (clock θ z.1.2) z.2)
  let L : (ℝ × ℝ) × Ω → ℝ≥0 × Ω := fun z => (clock θ z.1.2, z.2)
  have hL : Measurable L :=
    (hclock.measurable.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hJ2 : Measurable (fun z : (ℝ × ℝ) × Ω => q (clock θ z.1.2) z.2) := by
    change Measurable (Function.uncurry q ∘ L)
    exact hqj.comp hL
  have hJ : Measurable J :=
    (measurable_fst.comp measurable_fst).prodMk hJ2
  let E : ℝ × State → ℝ := fun z => 2 * θ * pairEnergy
      (fun v => F (z.1, v)) (fun v => H (z.1, v)) (ambient z.2)
  have hE : Continuous E := timedEnergy_continuous F H hF hH θ
  change Measurable (E ∘ J)
  exact hE.measurable.comp hJ

omit [IsProbabilityMeasure P] [IsProbabilityMeasure π] in
private theorem timedEnergy_inputs (hq : IsLangevin β R P q)
    (F H : ℝ × Ambient → ℝ) (hF : Smooth F) (hH : Smooth H) (θ T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ Measurable (Function.uncurry (timedEnergy θ F H q)) ∧
      (∀ o, Continuous (fun t => timedEnergy θ F H q t o)) ∧
      ∀ t ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T, ∀ o, |timedEnergy θ F H q t o| ≤ B := by
  let E : ℝ × State → ℝ := fun z => 2 * θ * pairEnergy
    (fun v => F (z.1, v)) (fun v => H (z.1, v)) (ambient z.2)
  have hcont : Continuous E := timedEnergy_continuous F H hF hH θ
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc 0 T ×ˢ Set.univ))
  refine ⟨max B 0, le_max_right _ _, timedEnergy_measurable hq F H hF hH θ,
    ?_, fun t ht o => ?_⟩
  · intro o
    have hclock : Continuous (clock θ) :=
      continuous_real_toNNReal.comp (continuous_const.mul continuous_id)
    let J : ℝ × ℝ → ℝ × State := fun t => (t.1, q (clock θ t.2) o)
    have hJ : Continuous J :=
      continuous_fst.prodMk ((hq.continuous o).comp (hclock.comp continuous_snd))
    change Continuous (E ∘ J)
    exact hcont.comp hJ
  · exact (hB (t.1, q (clock θ t.2) o) ⟨ht.1, trivial⟩).trans (le_max_left _ _)

omit mΩ in
private theorem bracket_freeze_past (F H : ℝ × Ambient → ℝ)
    (hF : Smooth F) (hH : Smooth H) (θ τ a b : ℝ) :
    @Measurable Ω ℝ (past q (clock θ a)) _ (bracketFreeze (timedEnergy θ F H q) τ a b) := by
  unfold bracketFreeze
  split_ifs
  · have hc : Continuous (fun x : State =>
        2 * θ * pairEnergy (fun v => F (b, v)) (fun v => H (b, v)) (ambient x)) := by
      have ha : Continuous (ambient : State → Ambient) :=
        continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
      exact continuous_const.mul ((pairEnergy_family_smooth F H hF hH).continuous.comp
        (continuous_const.prodMk ha))
    exact measurable_const.mul (hc.measurable.comp (measurable_past q le_rfl))
  · exact measurable_const

private theorem conditional_error_integral {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (Y Z W : Ω → ℝ) (hY : Integrable Y P) (hZ : Integrable Z P) (hW : Integrable W P)
    (hWm : @Measurable Ω ℝ m _ W) {B : ℝ}
    (h : ∀ᵐ o ∂P, |Y o - W o| ≤ B) :
    (∫ o, |Y o - condExp m P Z o| ∂P) ≤ B + ∫ o, |Z o - W o| ∂P := by
  have hce := condExp_sub hZ hW m
  have hw := condExp_of_stronglyMeasurable hm hWm.stronglyMeasurable hW
  have he : (∫ o, |condExp m P Z o - W o| ∂P) ≤ ∫ o, |Z o - W o| ∂P := by
    calc
      _ = ∫ o, ‖condExp m P (Z - W) o‖ ∂P := by
        apply integral_congr_ae
        filter_upwards [hce] with o ho
        rw [ho, Pi.sub_apply, hw]
        rfl
      _ ≤ _ := integral_norm_condExp_le (m := m) (Z - W)
  calc
    _ ≤ ∫ o, |Y o - W o| + |condExp m P Z o - W o| ∂P :=
      integral_mono (hY.sub integrable_condExp).abs
        ((hY.sub hW).abs.add (integrable_condExp.sub hW).abs) (fun o => by
          rw [abs_sub_comm (condExp m P Z o)]
          exact abs_sub_le _ _ _)
    _ = (∫ o, |Y o - W o| ∂P) + ∫ o, |condExp m P Z o - W o| ∂P :=
      integral_add (hY.sub hW).abs (integrable_condExp.sub hW).abs
    _ ≤ _ := add_le_add ((integral_mono_ae (hY.sub hW).abs (integrable_const B) h).trans_eq
      (by simp)) he

include D in
/-- Vanishing sum of scalar conditional covariance discrepancies. -/
theorem pair_covariance_limit (hq : IsLangevin β R P q) (F H : ℝ × Ambient → ℝ)
    (hF : Smooth F) (hH : Smooth H) {θ T τ σ : ℝ}
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hτ : τ ∈ Set.Icc 0 T) (hσ : σ ∈ Set.Icc 0 T) :
    Tendsto (fun m => ∑ k : Fin (m + 1), ∫ o,
      |condExp (past q (clock θ (fieldMeshTime T m k.val))) P
        (fun o => centered q P θ τ F (fieldMeshTime T m k.val)
          (fieldMeshTime T m (k.val + 1)) o *
          centered q P θ σ H (fieldMeshTime T m k.val)
            (fieldMeshTime T m (k.val + 1)) o) o -
        condExp (past q (clock θ (fieldMeshTime T m k.val))) P
          (bracketIntegral (timedEnergy θ F H q) (min τ σ) (fieldMeshTime T m k.val)
            (fieldMeshTime T m (k.val + 1))) o| ∂P) atTop (𝓝 0) := by
  obtain ⟨C, hC, he⟩ := pair_estimates D hq F H hF hH θ T hθ
  obtain ⟨B, hB, hAm, hAc, hAb⟩ := timedEnergy_inputs hq F H hF hH θ T
  let A := timedEnergy θ F H q
  let e (m : ℕ) := ∑ k : Fin (m + 1), ∫ o, |bracketIntegral A (min τ σ)
      (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)) o -
      bracketFreeze A (min τ σ) (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1)) o| ∂P
  have hlim : Tendsto e atTop (𝓝 0) := bracket_riemann A T (min τ σ) B hT hB hAm hAc hAb
  have hlim' : Tendsto (fun m => (C * θ ^ 2 * T + C * θ) * meshWidth T m + e m) atTop (𝓝 0) := by
    simpa using ((mesh_width_tendsto T).const_mul (C * θ ^ 2 * T + C * θ)).add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [small_mesh θ T] with m hsmall
  have hstep (k : Fin (m + 1)) : let a := fieldMeshTime T m k.val
      let b := fieldMeshTime T m (k.val + 1)
      (∫ o, |condExp (past q (clock θ a)) P (fun o => centered q P θ τ F a b o *
        centered q P θ σ H a b o) o - condExp (past q (clock θ a)) P
          (bracketIntegral A (min τ σ) a b) o| ∂P) ≤
      C * (θ * meshWidth T m) ^ 2 +
        (if a < min τ σ ∧ min τ σ < b then C * θ * meshWidth T m else 0) +
        ∫ o, |bracketIntegral A (min τ σ) a b o - bracketFreeze A (min τ σ) a b o| ∂P := by
    intro a b
    have ha := mesh_node_mem hT m k.val (by omega)
    have hb := mesh_node_mem hT m (k.val + 1) (by omega)
    have hab := mesh_node_mono hT m (Nat.le_succ k.val)
    have hd : b - a = meshWidth T m := mesh_step T m k.val
    have hs : θ * (b - a) ≤ 1 := by rwa [hd]
    have hZ : Integrable (bracketIntegral A (min τ σ) a b) P := Integrable.of_bound
      (bracketIntegral_measurable hAm _ _ _).aestronglyMeasurable _
      (.of_forall fun o => (bracket_bound hB hAb ha hb hab (min τ σ) o).1)
    have hW : Integrable (bracketFreeze A (min τ σ) a b) P := Integrable.of_bound
      (bracketFreeze_measurable hAm _ _ _).aestronglyMeasurable _
      (.of_forall fun o => (bracket_bound hB hAb ha hb hab (min τ σ) o).2)
    have hWm := bracket_freeze_past (q := q) F H hF hH θ (min τ σ) a b
    have h := he τ hτ σ hσ a b ha hb hab hs
    have h' : ∀ᵐ o ∂P, |condExp (past q (clock θ a)) P (fun o => centered q P θ τ F a b o *
        centered q P θ σ H a b o) o - bracketFreeze A (min τ σ) a b o| ≤
        C * (θ * meshWidth T m) ^ 2 +
        (if a < min τ σ ∧ min τ σ < b then C * θ * meshWidth T m else 0) := by
      filter_upwards [h] with o ho
      simpa only [bracketFreeze, A, timedEnergy, hd, mul_assoc, mul_left_comm, mul_comm] using ho
    exact conditional_error_integral (past_le hq _) _ _ _ integrable_condExp hZ hW hWm h'
  have hj := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hstep k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mesh_quad_sum C θ T m] at hj
  have hcross := mesh_cross_sum hT m (min τ σ) (C * θ * meshWidth T m) (by positivity)
  exact hj.trans (by change _ ≤ _ + e m; dsimp only [e]; linarith)

end

end SigmaModel.FieldMeshCovarianceProof
