module

public import KPZ.Proofs.Sec05.Designated.PairLaw
public import KPZ.Proofs.Sec05.Designated.WeightProduct
import KPZ.Proofs.Sec05.ContactSquare.TorusVolume
import KPZ.Proofs.Sec08.Resolvent.Weight

/-!
# Outgoing contacts between distinct designated pairs

Each of the cross-pair moments in Step 3 of the proof of Proposition 5.10 is bounded
using the row density of a single endpoint and the cell volume
of a short-distance event.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

public theorem measurable_torusDistance (l : ℝ≥0∞) :
    Measurable (fun p : Plane × Plane => torusNorm l (p.1 - p.2)) :=
  (Metric.continuous_infDist_pt (lattice l)).measurable.comp
    (measurable_fst.sub measurable_snd)

private theorem pair_ball {q : ℕ} (j : Fin (q * 2)) {ν : Measure (Plane × Plane)}
    {l : ℝ≥0∞} (hl : 0 < l) {u : ℝ} (hu : 0 < u) (x : Plane) {K H : ℝ≥0∞}
    {g₁ g₂ : Plane → ℝ≥0∞} (hg₁ : ∀ y, g₁ y ≤ H) (hg₂ : ∀ y, g₂ y ≤ H)
    (hν₁ : ν.map Prod.fst ≤ K • (cellMeasure l).withDensity g₁)
    (hν₂ : ν.map Prod.snd ≤ K • (cellMeasure l).withDensity g₂) :
    ν {w | torusNorm l (x - pick j w) ≤ u} ≤ K * H * ENNReal.ofReal (4 * Real.pi * u ^ 2) := by
  let S := {y | torusNorm l (y - x) ≤ u}
  have hS : MeasurableSet S := measurableSet_le
    ((Metric.continuous_infDist_pt (lattice l)).measurable.comp (measurable_id.sub_const x)) measurable_const
  have he : {w | torusNorm l (x - pick j w) ≤ u} = pick j ⁻¹' S := by
    ext w
    change torusNorm l (x - pick j w) ≤ u ↔ torusNorm l (pick j w - x) ≤ u
    rw [show x - pick j w = -(pick j w - x) by abel, resolvent_torusNorm_neg]
  rw [he, ← Measure.map_apply (measurable_pick j) hS]
  have hb (g : Plane → ℝ≥0∞) (hg : ∀ y, g y ≤ H) :
      (K • (cellMeasure l).withDensity g) S ≤ K * H * ENNReal.ofReal (4 * Real.pi * u ^ 2) := by
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS, mul_assoc]
    apply mul_le_mul_right
    calc
      _ ≤ ∫⁻ _ in S, H ∂cellMeasure l := lintegral_mono hg
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_right (ContactSquare.volume_torus_close_le hl x hu) H
  by_cases hj : (finProdFinEquiv.symm j).2 = 0
  · have hp : (pick j : Plane × Plane → Plane) = Prod.fst := by funext w; simp only [pick, ite_eq_left hj]
    rw [hp]
    exact (hν₁ S).trans (hb _ hg₁)
  · have hp : (pick j : Plane × Plane → Plane) = Prod.snd := by funext w; simp only [pick, ite_eq_right hj]
    rw [hp]
    exact (hν₂ S).trans (hb _ hg₂)

private theorem prod_event_le {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [IsFiniteMeasure ν] {S : Set (E × E)} (hS : MeasurableSet S)
    {B : ℝ≥0∞} (h : ∀ p : E, ν (Prod.mk p ⁻¹' S) ≤ B) :
    (μ.prod ν) S ≤ B * μ univ := by
  rw [Measure.prod_apply hS]
  exact (lintegral_mono h).trans_eq (lintegral_const _)

private theorem pi_event_two_le {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (ν : ι → Measure E) [∀ a, IsFiniteMeasure (ν a)]
    {K : ℝ≥0∞} (hν : ∀ a, ν a univ ≤ K) {a b : ι} (hab : a ≠ b)
    {S : Set (E × E)} (hS : MeasurableSet S) {B : ℝ≥0∞}
    (hball : ∀ x : E, ν b (Prod.mk x ⁻¹' S) ≤ B) :
    (Measure.pi ν) ((fun X => (X a, X b)) ⁻¹' S) ≤ K ^ (Fintype.card ι - 2) * (B * K) := by
  have hm : Measurable (fun X : ι → E => (X a, X b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  rw [← Measure.map_apply hm hS, map_pi_pair ν hab, Measure.smul_apply, smul_eq_mul]
  have hc : ((Finset.univ.erase a).erase b).card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.sub_sub]
  apply mul_le_mul'
  · rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ (fun k _ => hν k)
  · exact (prod_event_le hS hball).trans (mul_le_mul_right (hν a) B)

/-- Uniform integrability of the product of all cross weights under the
independent outgoing pair laws. -/
public theorem exists_cross_bound (η : Mollifier) (q : ℕ) (hq : 2 ≤ q) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {l : ℝ≥0∞} {d v T D : ℝ},
      1 ≤ l → l < ⊤ → WeakCoupling η (2 * Real.pi) d v → d ≤ D → D ≤ Real.sqrt T → T ≤ 1 →
      ∀ m : Fin q → Plane × Plane,
        (∫⁻ X, ∏ ij ∈ crossEdges q, edgeWeight η l d v (Real.sqrt T) ij (assemble X)
          ∂Measure.pi (fun a => pairLaw η l d v T D (m a))) ≤ B * pairScale η d v T D ^ q := by
  obtain ⟨B, H, hB, hH, hrows⟩ := exists_pair_row_bounds η
  let I := crossEdges q
  let k := I.card
  let S := ∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ k * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ (2 : ℝ)
  let C := ENNReal.ofReal (4 * Real.pi) * H
  have hS : S < ⊤ := dyadic_series_finite _ (by norm_num)
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH
  let F : ℝ≥0∞ := (1 + k * (1 + C * S)) * B ^ q
  have hF : F < ⊤ := by
    unfold F
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top
      (ENNReal.natCast_lt_top k) (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hC hS⟩)⟩)
      (ENNReal.pow_lt_top hB)
  refine ⟨F, hF, ?_⟩
  intro l d v T D hl hlt hw hdD hDT hT₁ m
  let r := Real.sqrt T
  let K := B * pairScale η d v T D
  let ν (a : Fin q) := pairLaw η l d v T D (m a)
  have hD := hw.d_pos.trans_le hdD
  have hT := Real.sqrt_pos.mp (hD.trans_le hDT)
  have hr := Real.sqrt_le_one.mpr hT₁
  have hl₀ := zero_lt_one.trans_le hl
  have hb (a : Fin q) := pairLaw_marginals hl₀ hT hD (m a)
    (fun x => (hrows hl hlt hw hdD hDT hT₁ (m a) x).1)
    (fun x => (hrows hl hlt hw hdD hDT hT₁ (m a) x).2.1)
  have hK : K < ⊤ := ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top
  let : ∀ a, IsFiniteMeasure (ν a) := fun a => ⟨(hb a).1.trans_lt hK⟩
  let μ := Measure.pi ν
  have hμ : μ univ ≤ K ^ q := by
    rw [Measure.pi_univ]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_pow_card Finset.univ (fun a => ν a univ) K (fun a _ => (hb a).1)
  have hmoment (ij : Fin (q * 2) × Fin (q * 2)) (hi : ij ∈ I) :
      (∫⁻ X, edgeWeight η l d v r ij (assemble X) ^ k ∂μ) ≤ K ^ q * (1 + C * S) := by
    let s (X : Fin q → Plane × Plane) := torusNorm l (assemble X ij.1 - assemble X ij.2)
    let f (X : Fin q → Plane × Plane) := (assemble X ij.1, assemble X ij.2)
    have hf : Measurable f := by
      have hm : Measurable (assemble (q := q) (E := Plane)) := measurable_assemble
      exact ((measurable_pi_apply ij.1).prodMk (measurable_pi_apply ij.2)).comp hm
    have hms : Measurable s := by
      change Measurable ((fun p : Plane × Plane => torusNorm l (p.1 - p.2)) ∘ f)
      exact (measurable_torusDistance l).comp hf
    have hj (j : ℕ) : (∫⁻ X, contact d r s j X ∂μ) ≤
        (K ^ q * C) * (ENNReal.ofReal (1 / 2 : ℝ) ^ 2) ^ j := by
      let u := dyadic r j
      have hu := dyadic_pos (Real.sqrt_pos.mpr hT) j
      let U := {X | d ≤ u ∧ s X ≤ u}
      have hU : MeasurableSet U := (measurableSet_le
        (measurable_const (a := d) : Measurable fun _ : (Fin q → Plane × Plane) => d)
        (measurable_const (a := u))).inter (measurableSet_le hms measurable_const)
      change (∫⁻ X, U.indicator 1 X ∂μ) ≤ _
      rw [lintegral_indicator_one hU]
      have hball (x : Plane) :
          ν (block ij.2) {w | torusNorm l (x - pick ij.2 w) ≤ u} ≤
            K * (H / ENNReal.ofReal T) * ENNReal.ofReal (4 * Real.pi * u ^ 2) := by
        let z := m (block ij.2)
        exact pair_ball ij.2 hl₀ hu x
          (g₁ := fun y => moments_cellHeat l (2 * T) (y - z.1))
          (g₂ := fun y => moments_cellHeat l (2 * T) (y - z.2))
          (fun y => (hrows hl hlt hw hdD hDT hT₁ z y).2.2 z.1)
          (fun y => (hrows hl hlt hw hdD hDT hT₁ z y).2.2 z.2)
          (hb _).2.1 (hb _).2.2
      have he : ENNReal.ofReal (4 * Real.pi * u ^ 2) =
          ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal T * (ENNReal.ofReal (1 / 2 : ℝ) ^ 2) ^ j := by
        dsimp only [u, dyadic, r]
        rw [mul_pow, Real.sq_sqrt hT.le, ← pow_mul, Nat.mul_comm j 2, pow_mul,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi), ENNReal.ofReal_mul hT.le,
          ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 2),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      calc
        _ ≤ μ {X | s X ≤ u} := measure_mono fun _ h => h.2
        _ ≤ K ^ (q - 2) *
            (K * (H / ENNReal.ofReal T) * ENNReal.ofReal (4 * Real.pi * u ^ 2) * K) :=
          by
            let i₁ := block ij.1
            let i₂ := block ij.2
            let f (z : (Plane × Plane) × (Plane × Plane)) : Plane × Plane :=
              (pick ij.1 z.1, pick ij.2 z.2)
            let V := {z : Plane × Plane | torusNorm l (z.1 - z.2) ≤ u}
            let S := f ⁻¹' V
            have hf : Measurable f := by
              have h₁ : Measurable (fun z : (Plane × Plane) × (Plane × Plane) => (pick ij.1 z.1 : Plane)) :=
                (measurable_pick ij.1).comp measurable_fst
              have h₂ : Measurable (fun z : (Plane × Plane) × (Plane × Plane) => (pick ij.2 z.2 : Plane)) :=
                (measurable_pick ij.2).comp measurable_snd
              exact h₁.prodMk h₂
            have hV : MeasurableSet V := measurableSet_le (measurable_torusDistance l) measurable_const
            have hS : MeasurableSet S := hf hV
            have hh (x : Plane × Plane) : ν i₂ (Prod.mk x ⁻¹' S) ≤
                K * (H / ENNReal.ofReal T) * ENNReal.ofReal (4 * Real.pi * u ^ 2) := hball (pick ij.1 x)
            change Measure.pi ν ((fun X => (X i₁, X i₂)) ⁻¹' S) ≤ _
            simpa only [Fintype.card_fin] using pi_event_two_le ν (fun a => (hb a).1)
              (a := i₁) (b := i₂) (cross_ne hi) hS hh
        _ = _ := by
          rw [he, div_eq_mul_inv]
          have hc : ENNReal.ofReal T * (ENNReal.ofReal T)⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top
          calc
            _ = (K ^ (q - 2) * (K * K)) * (C * (ENNReal.ofReal (1 / 2 : ℝ) ^ 2) ^ j) *
                (ENNReal.ofReal T * (ENNReal.ofReal T)⁻¹) := by unfold C; ac_rfl
            _ = _ := by rw [hc, mul_one, ← pow_two, ← pow_add, Nat.sub_add_cancel hq, ← mul_assoc]
    have hS' : (∑' j : ℕ, ((2 : ℝ≥0∞) + j) ^ k * (ENNReal.ofReal (1 / 2 : ℝ) ^ 2) ^ j) = S := by
      apply tsum_congr
      intro j
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_mul,
        ← pow_mul, Nat.mul_comm]
    have h := lintegral_factor_pow_le μ hw (hdD.trans hDT) hr hms k hj
    rw [hS'] at h
    exact h.trans (by rw [mul_add, mul_one, mul_assoc]; exact add_le_add hμ le_rfl)
  calc
    _ ≤ ∫⁻ X, 1 + ∑ ij ∈ I, edgeWeight η l d v r ij (assemble X) ^ k ∂μ :=
      lintegral_mono fun X => prod_le_one_add_sum_pow I _ le_rfl
    _ ≤ K ^ q + k * (K ^ q * (1 + C * S)) := by
      rw [lintegral_add_left measurable_const, lintegral_one, lintegral_finsetSum]
      · refine add_le_add hμ ?_
        convert Finset.sum_le_sum hmoment using 1
        rw [Finset.sum_const, nsmul_eq_mul]
      · intro ij _
        exact (((measurable_edgeWeight η l d v r ij).comp measurable_assemble).pow_const k)
    _ = _ := by unfold F K; rw [mul_pow]; ring

end KPZ.Designated
