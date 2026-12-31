module

public import SigmaModel.Defs.JoinCont.Interior
public import SigmaModel.Proofs.JoinCont.ReplaceLinear.General
import SigmaModel.Statements.JoinCont.PathAssembly
import SigmaModel.Proofs.JoinCont.CutTail.Field

/-!
Gluing for `JoinContReplaceLinear`, P2:L4137–4141 (C4): families on disjoint disks which
are north near the circle of radius `2 Q η` are put into a field which is north inside the
circle of radius `r`; the energy change is the sum of the changes of the rescaled families.
-/

public section

open MeasureTheory Set

namespace SigmaModel
namespace JoinContReplaceLinear

/-- The field `F` with the family `q i`, rescaled by `η`, on the disk of radius `3 Q η`
about `z i`. -/
noncomputable def glue {m : ℕ} (F : JoinContField) (z : Fin m → E2) (Q η : ℝ)
    (q : Fin m → ℝ → JoinContField) (t : ℝ) : JoinContField :=
  fun x => F x + ∑ i, if ‖x - z i‖ < 3 * Q * η then q i t (η⁻¹ • (x - z i)) - joinNorth else 0

variable {m : ℕ} {F : JoinContField} {z : Fin m → E2} {Q η : ℝ} {q : Fin m → ℝ → JoinContField}

private theorem norm_scaled (hη : 0 < η) (x : E2) : ‖η⁻¹ • x‖ = ‖x‖ / η := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_eq_div]

/-- On a disk the glued field is the rescaled family. -/
theorem glue_in
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (z i) (3 * Q * η))
      (Metric.closedBall (z j) (3 * Q * η)))
    {i : Fin m} {x : E2} (hx : ‖x - z i‖ < 3 * Q * η) (hF : F x = joinNorth) (t : ℝ) :
    glue F z Q η q t x = q i t (η⁻¹ • (x - z i)) := by
  have h (j : Fin m) (_ : j ∈ Finset.univ) (hj : j ≠ i) :
      (if ‖x - z j‖ < 3 * Q * η then q j t (η⁻¹ • (x - z j)) - joinNorth else 0) = 0 := by
    refine ite_eq_right fun hj' => ?_
    exact Set.disjoint_left.1 (hd j i hj) (mem_closedBall_iff_norm.2 hj'.le)
      (mem_closedBall_iff_norm.2 hx.le)
  rw [glue, Finset.sum_eq_single i h (fun h => absurd (Finset.mem_univ i) h), ite_eq_left hx, hF,
    add_sub_cancel]

/-- Away from the circles of radius `2 Q η` the glued field is the base field. -/
theorem glue_out (hη : 0 < η)
    (hq : ∀ i t ξ, 2 * Q ≤ ‖ξ‖ → ‖ξ‖ ≤ 3 * Q → t ∈ Icc (0 : ℝ) 1 → q i t ξ = joinNorth)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E2} (hx : ∀ i, 2 * Q * η ≤ ‖x - z i‖) :
    glue F z Q η q t x = F x := by
  rw [glue, Finset.sum_eq_zero, add_zero]
  intro i _
  split_ifs with h
  swap
  · rfl
  rw [hq i t _ (by rw [norm_scaled hη, le_div_iff₀ hη]; exact hx i)
    (by rw [norm_scaled hη, div_le_iff₀ hη]; exact h.le) ht, sub_self]

/-- On a closed disk which lies where the base field is north, the glued field is the rescaled
family, including on the boundary circle. -/
theorem glue_closed (hQ : 0 < Q) (hη : 0 < η)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (z i) (3 * Q * η))
      (Metric.closedBall (z j) (3 * Q * η)))
    (hq : ∀ i t ξ, 2 * Q ≤ ‖ξ‖ → ‖ξ‖ ≤ 3 * Q → t ∈ Icc (0 : ℝ) 1 → q i t ξ = joinNorth)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : Fin m} {x : E2}
    (hx : x ∈ Metric.closedBall (z i) (3 * Q * η)) (hF : F x = joinNorth) :
    glue F z Q η q t x = q i t (η⁻¹ • (x - z i)) := by
  have hxi := mem_closedBall_iff_norm.1 hx
  rcases hxi.lt_or_eq with h | h
  · exact glue_in hd h hF t
  have hQη : 0 < Q * η := mul_pos hQ hη
  have hfar (j : Fin m) : 2 * Q * η ≤ ‖x - z j‖ := by
    by_cases hj : j = i
    · subst hj
      linarith
    by_contra hlt
    exact Set.disjoint_left.1 (hd i j (Ne.symm hj)) hx
      (mem_closedBall_iff_norm.2 (by linarith [not_le.1 hlt]))
  rw [glue_out hη hq ht hfar, hF, hq i t _ (by rw [norm_scaled hη, le_div_iff₀ hη]; linarith)
    (by rw [norm_scaled hη, div_le_iff₀ hη]; exact hxi) ht]

/-- The energy of the glued field changes by at most the sum of the changes of the families. -/
theorem glue_energy {R ε : ℝ} (hQ : 0 < Q) (hη : 0 < η)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (z i) (3 * Q * η))
      (Metric.closedBall (z j) (3 * Q * η)))
    (hR : ∀ i, Metric.closedBall (z i) (3 * Q * η) ⊆ joinContDisk R)
    (hF : ∀ i, ∀ x ∈ Metric.closedBall (z i) (3 * Q * η), F x = joinNorth)
    (hq : ∀ i t ξ, 2 * Q ≤ ‖ξ‖ → ‖ξ‖ ≤ 3 * Q → t ∈ Icc (0 : ℝ) 1 → q i t ξ = joinNorth)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, JoinContRegular R (glue F z Q η q t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hE : ∀ i, |joinContEnergy (q i t) (Metric.closedBall 0 (3 * Q)) -
      joinContEnergy (q i 0) (Metric.closedBall 0 (3 * Q))| ≤ ε) :
    joinContEnergy (glue F z Q η q t) (joinContDisk R) ≤
      joinContEnergy (glue F z Q η q 0) (joinContDisk R) + m * ε := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set D : Fin m → Set E2 := fun i => Metric.closedBall (z i) (3 * Q * η) with hD
  set S : Set E2 := ⋃ i, D i with hS
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have hSf : volume (frontier S) = 0 := by
    have hsub : frontier S ⊆ ⋃ i, Metric.sphere (z i) (3 * Q * η) := by
      intro x hx
      rw [(isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall).frontier_eq] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      refine mem_iUnion.2 ⟨i, le_antisymm (Metric.mem_closedBall.1 hi) (not_lt.1 fun hlt => ?_)⟩
      exact hx.2 (interior_maximal (Metric.ball_subset_closedBall.trans (subset_iUnion D i))
        Metric.isOpen_ball hlt)
    exact measure_mono_null hsub (measure_iUnion_null fun i => Measure.addHaar_sphere volume _ _)
  have heq : EqOn (glue F z Q η q t) (glue F z Q η q 0) Sᶜ := by
    intro x hx
    have hfar (i : Fin m) : 2 * Q * η ≤ ‖x - z i‖ := by
      by_contra hlt
      refine hx (mem_iUnion.2 ⟨i, mem_closedBall_iff_norm.2 ?_⟩)
      linarith [not_le.1 hlt, mul_pos hQ hη]
    rw [glue_out hη hq ht hfar, glue_out hη hq h0 hfar]
  have hSR : S ⊆ joinContDisk R := iUnion_subset hR
  have hsplit := joinCont_energy_split (hreg 0 h0) (hreg t ht) hSm hSf heq (T := joinContDisk R)
    measurableSet_closedBall (Metric.closedBall_subset_closedBall (by linarith))
  rw [inter_eq_right.2 hSR] at hsplit
  have hsum (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      joinContEnergy (glue F z Q η q u) S =
        ∑ i, joinContEnergy (q i u) (Metric.closedBall 0 (3 * Q)) := by
    have hint : IntegrableOn (insertionEnergyDensity (glue F z Q η q u)) S :=
      joinCont_density_int (R := R) (ρ := R) (by linarith) (hreg u hu) hSR
    unfold joinContEnergy
    rw [integral_iUnion_fintype (fun i => measurableSet_closedBall) (fun i j hij => hd i j hij)
      (fun i => hint.mono_set (subset_iUnion D i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    change joinContEnergy (glue F z Q η q u) (Metric.closedBall (z i) (3 * Q * η)) =
      joinContEnergy (q i u) (Metric.closedBall 0 (3 * Q))
    rw [energy_closedBall, energy_closedBall,
      show 3 * Q * η = η * (3 * Q) by ring, ← energy_ball_rescale (q i u) (z i) hη]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    refine joinCont_density_congr Metric.isOpen_ball (fun w hw => ?_) hx
    rw [show η * (3 * Q) = 3 * Q * η by ring] at hw
    exact glue_in hd (mem_ball_iff_norm.1 hw) (hF i w (Metric.ball_subset_closedBall hw)) u
  rw [hsum t ht, hsum 0 h0, ← Finset.sum_sub_distrib] at hsplit
  have hle : ∑ i, (joinContEnergy (q i t) (Metric.closedBall 0 (3 * Q)) -
      joinContEnergy (q i 0) (Metric.closedBall 0 (3 * Q))) ≤ m * ε := by
    refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hE i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- The glued family is a homotopy supported in the disk of radius `r`, with excess energy at
most `ε`, when the base field is north on the small disks and each family is `C²`, unit valued
and north near the outer circle of its disk. -/
theorem glue_homotopy {R r ε e : ℝ} (hrR : r < R) (hQ : 0 < Q) (hη : 0 < η)
    (hr : ∀ i, Metric.closedBall (z i) (3 * Q * η) ⊆ Metric.ball 0 r)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (z i) (3 * Q * η))
      (Metric.closedBall (z j) (3 * Q * η)))
    (hFs : ∀ x ∈ joinContRegion R, ContDiffAt ℝ 2 F x)
    (hFn : ∀ x ∈ joinContRegion R, ‖F x‖ = 1)
    (hF : ∀ i, ∀ x ∈ Metric.closedBall (z i) (3 * Q * η), F x = joinNorth)
    (hqs : ∀ i, ContDiffOn ℝ 2 (fun w : ℝ × E2 => q i w.1 w.2)
      (Ioo (-1) 2 ×ˢ Metric.ball 0 (3 * Q)))
    (hqn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Metric.closedBall (0 : E2) (3 * Q), ‖q i t ξ‖ = 1)
    (hq : ∀ i t ξ, 2 * Q ≤ ‖ξ‖ → ‖ξ‖ ≤ 3 * Q → t ∈ Icc (0 : ℝ) 1 → q i t ξ = joinNorth)
    (hnear : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : E2, ‖ξ‖ = 3 * Q →
      ∀ᶠ w : ℝ × E2 in nhds (t, ξ), q i w.1 w.2 = joinNorth)
    (hE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |joinContEnergy (q i t) (Metric.closedBall 0 (3 * Q)) -
      joinContEnergy (q i 0) (Metric.closedBall 0 (3 * Q))| ≤ e)
    (he : m * e ≤ ε) :
    JoinContHomotopy R (Metric.ball 0 r)
      (joinContEnergy (glue F z Q η q 0) (joinContDisk R) + ε)
      (glue F z Q η q 0) (glue F z Q η q 1) (glue F z Q η q) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hQη : 0 < Q * η := mul_pos hQ hη
  -- the two local forms of the glued field
  have hin (i : Fin m) (x : E2) (hx : ‖x - z i‖ < 3 * Q * η) (t : ℝ) :
      glue F z Q η q t x = q i t (η⁻¹ • (x - z i)) :=
    glue_in hd hx (hF i x (mem_closedBall_iff_norm.2 hx.le)) t
  have hfar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E2) (hx : ∀ i, 3 * Q * η ≤ ‖x - z i‖) :
      glue F z Q η q t x = F x :=
    glue_out hη hq ht fun i => le_trans (by linarith) (hx i)
  have hfar_r (x : E2) (hx : r ≤ ‖x‖) (i : Fin m) : 3 * Q * η ≤ ‖x - z i‖ := by
    by_contra h
    have := hr i (mem_closedBall_iff_norm.2 (not_le.1 h).le)
    exact absurd (mem_ball_zero_iff.1 this) (not_lt.2 hx)
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R,
      ContDiffAt ℝ 2 (fun w : ℝ × E2 => glue F z Q η q w.1 w.2) (t, x) := by
    intro t ht x hx
    by_cases hdisk : ∃ i, ‖x - z i‖ < 3 * Q * η
    · obtain ⟨i, hi⟩ := hdisk
      have hξ : η⁻¹ • (x - z i) ∈ Metric.ball (0 : E2) (3 * Q) := by
        rw [mem_ball_zero_iff, norm_scaled hη, div_lt_iff₀ hη]
        exact hi
      have htI : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hG : ContDiffAt ℝ 2 (fun w : ℝ × E2 => q i w.1 w.2) (t, η⁻¹ • (x - z i)) :=
        (hqs i).contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨htI, hξ⟩)
      have hc : ContDiffAt ℝ 2 (fun w : ℝ × E2 => (w.1, η⁻¹ • (w.2 - z i))) (t, x) :=
        contDiffAt_fst.prodMk ((contDiffAt_snd.sub contDiffAt_const).const_smul η⁻¹)
      refine (hG.comp (f := fun w : ℝ × E2 => (w.1, η⁻¹ • (w.2 - z i))) (t, x)
        hc).congr_of_eventuallyEq ?_
      have ho : IsOpen {w : ℝ × E2 | ‖w.2 - z i‖ < 3 * Q * η} :=
        isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const
      filter_upwards [ho.mem_nhds hi] with w hw using hin i w.2 hw w.1
    · refine ((hFs x hx).comp (t, x) contDiffAt_snd).congr_of_eventuallyEq ?_
      have hterm (i : Fin m) : ∀ᶠ w : ℝ × E2 in nhds (t, x),
          (if ‖w.2 - z i‖ < 3 * Q * η then q i w.1 (η⁻¹ • (w.2 - z i)) - joinNorth else 0) = 0 := by
        have hc : Continuous (fun w : ℝ × E2 => (w.1, η⁻¹ • (w.2 - z i))) :=
          continuous_fst.prodMk ((continuous_snd.sub continuous_const).const_smul η⁻¹)
        rcases (not_lt.1 fun h => hdisk ⟨i, h⟩ : 3 * Q * η ≤ ‖x - z i‖).lt_or_eq with h | h
        · have ho : IsOpen {w : ℝ × E2 | 3 * Q * η < ‖w.2 - z i‖} :=
            isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm
          filter_upwards [ho.mem_nhds h] with w hw using ite_eq_right (not_lt.2 (le_of_lt hw))
        · have hξ : ‖η⁻¹ • (x - z i)‖ = 3 * Q := by
            rw [norm_scaled hη, ← h, mul_div_cancel_right₀ _ hη.ne']
          filter_upwards [(hc.tendsto (t, x)).eventually (hnear i t ht _ hξ)] with w hw
          split_ifs
          · rw [hw, sub_self]
          · rfl
      filter_upwards [Filter.eventually_all.2 hterm] with w hw
      change F w.2 + _ = F w.2
      rw [Finset.sum_eq_zero fun i _ => hw i, add_zero]
  have hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R, ‖glue F z Q η q t x‖ = 1 := by
    intro t ht x hx
    by_cases hdisk : ∃ i, ‖x - z i‖ < 3 * Q * η
    · obtain ⟨i, hi⟩ := hdisk
      rw [hin i x hi]
      refine hqn i t ht _ ?_
      rw [mem_closedBall_zero_iff, norm_scaled hη, div_le_iff₀ hη]
      exact hi.le
    · rw [hfar t ht x fun i => not_lt.1 fun h => hdisk ⟨i, h⟩]
      exact hFn x hx
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, JoinContRegular R (glue F z Q η q t) := fun t ht =>
    ⟨fun x hx => ((hat t ht x hx).comp (f := fun w : E2 => (t, w)) x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt, hunit t ht⟩
  refine JoinContCutTail.homotopy_of_contDiffAt (ρ := r) hat hunit (by linarith)
    (fun a ha b hb x hx => ?_) (fun t ht x hx => ?_) fun t ht => ?_
  · rw [hfar a ha x (hfar_r x hx.le), hfar b hb x (hfar_r x hx.le)]
  · have hxr : r ≤ ‖x‖ := by simpa using hx
    rw [hfar t ht x (hfar_r x hxr), hfar 0 h0 x (hfar_r x hxr)]
  · refine (glue_energy hQ hη hd (fun i => (hr i).trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hrR.le))) hF hq hreg ht fun i => hE i t ht).trans ?_
    exact add_le_add le_rfl he

end JoinContReplaceLinear
end SigmaModel
