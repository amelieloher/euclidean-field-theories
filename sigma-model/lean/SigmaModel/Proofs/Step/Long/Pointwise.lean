module

public import SigmaModel.Proofs.Step.Long.Field
public import SigmaModel.Proofs.Step.Long.Region
public import SigmaModel.Proofs.Step.Long.Masked
public import SigmaModel.Proofs.Step.Long.MasksPath

/-! Pointwise bound for the moved integrand, with the improved bound when all cutoffs
are one (L1820–L1823, L1871–L1878). -/

public section

namespace SigmaModel.MovedLongAux

open Filter OrbitDomination LiftFlatScore
open scoped Topology Matrix

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n r : ℕ}
  (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
  (V : D → Config G' n) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (a : D)

omit [NormedSpace ℝ D] in
private theorem zero_of_coord_large (f : Config G n → 𝕜)
    (y : angleSites X x Q) (h : 1 / 3 < ‖movedCoord X x Q (V a) Z y‖)
    (hs : ContinuousAt (fun z => movedCoord X x Q (V z) Z y) a)
    (hf : X.T.sites E ⊆ Q) (hloc : DependsOn f (X.T.sites E : Set G))
    (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8) :
    (fun z => X.movedIntegrand x Q E f (V z) Z) =ᶠ[𝓝 a] fun _ => 0 := by
  classical
  filter_upwards [continuousAt_const.eventually_lt hs.norm h] with z hz
  rw [← chartIntegrand_eq X x Q V E f hf hloc hK hcap z Z]
  unfold chartIntegrand
  split_ifs
  · have he : radialMask X x Q (movedCoord X x Q (V z) Z) = 0 := by
      unfold radialMask
      apply Finset.prod_eq_zero (Finset.mem_univ y)
      exact IntegrandBounded.cutoff_zero (by norm_num)
        (by nlinarith [norm_nonneg (movedCoord X x Q (V z) Z y)])
    rw [he, RCLike.ofReal_zero, zero_mul]
  · rfl

omit [NormedSpace ℝ D] in
private theorem chart_germ (f : Config G n → 𝕜)
    (hf : X.T.sites E ⊆ Q) (hloc : DependsOn f (X.T.sites E : Set G))
    (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hs : ∀ y : angleSites X x Q, ContinuousAt (fun z => movedCoord X x Q (V z) Z y) a)
    (hsmall : ∀ y : angleSites X x Q, ‖movedCoord X x Q (V a) Z y‖ ≤ 1 / 3) :
    let w := fun z => movedCoord X x Q (V z) Z
    let q := fun z => chartConfig X x Q (V z) (w z)
    let mask := fun z => radialMask X x Q (w z) *
      X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) *
      X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E
    (fun z => X.movedIntegrand x Q E f (V z) Z) =ᶠ[𝓝 a]
      fun z => (mask z : 𝕜) * f (q z) := by
  dsimp only
  have hcont : ContinuousAt (fun z => movedCoord X x Q (V z) Z) a :=
    continuousAt_pi.mpr hs
  have hsmall' : ‖movedCoord X x Q (V a) Z‖ ≤ 1 / 3 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)).mpr hsmall
  filter_upwards [hcont.norm.eventually_lt continuousAt_const
    (show ‖movedCoord X x Q (V a) Z‖ < 1 / 2 by linarith)] with z hz
  rw [← chartIntegrand_eq X x Q V E f hf hloc hK hcap z Z, chartIntegrand, ite_eq_left hz]
  simp only [RCLike.ofReal_mul, mul_assoc]

omit [NormedSpace ℝ D] in
/-- Each cutoff has a constant-one germ when the sample lies strictly in its plateau. -/
private theorem mask_one_germ (hu : 0 < X.u) (hK : 0 < X.Kc)
    (q : D → Config G n) (w : D → angleSites X x Q → Amb n)
    (hq : ∀ y ∈ X.T.sites E, ContinuousAt (fun z => (q z y : Amb n)) a)
    (ha : ∀ y : angleSites X x Q, ContinuousAt (fun z => (q z y : Amb n)) a ∧
      ContinuousAt (fun z => (X.parent (V z) y : Amb n)) a ∧ ContinuousAt (fun z => w z y) a)
    (hw : ∀ y : angleSites X x Q, ‖w a y‖ < 1 / 4)
    (hangle : ∀ y : angleSites X x Q,
      ‖(q a y : Amb n) - X.parent (V a) y‖ < 2 * X.Kc * X.u)
    (hgraph : ∀ e ∈ E, ‖X.T.diff (q a) e‖ < X.u / 2) :
    (fun z => radialMask X x Q (w z) *
      X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) *
      X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E) =ᶠ[𝓝 a] fun _ => 1 := by
  classical
  have hr (y : angleSites X x Q) := (ha y).2.2.norm.eventually_lt continuousAt_const (hw y)
  have ht (y : angleSites X x Q) := ((ha y).1.sub (ha y).2.1).norm.eventually_lt
    continuousAt_const (hangle y)
  have hg : ∀ᶠ z in 𝓝 a, ∀ e ∈ E, ‖X.T.diff (q z) e‖ < X.u / 2 := by
    apply (eventually_all_finset E).mpr
    intro e he
    have h₁ := hq e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
    have h₂ := hq (X.T.tip e) (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he))
    exact (h₂.sub h₁).norm.eventually_lt continuousAt_const (hgraph e he)
  filter_upwards [eventually_all.mpr hr, eventually_all.mpr ht, hg] with z hz hzt hzg
  have hrad : radialMask X x Q (w z) = 1 := by
    unfold radialMask
    apply Finset.prod_eq_one
    intro y _
    exact cutoff_one (by norm_num) (by nlinarith [hz y, norm_nonneg (w z y)])
  have hatt : X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) = 1 := by
    change (∏ y ∈ angleSites X x Q, X.cutB (X.turnSq (V z) (q z) y)) = _
    apply Finset.prod_eq_one
    intro y hy
    unfold StepOn.cutB StepOn.turnSq
    have hp : 0 < X.Kc * X.u := mul_pos hK hu
    exact cutoff_one (by nlinarith [sq_pos_of_pos hp])
      (pow_le_pow_left₀ (norm_nonneg _) (hzt ⟨y, hy⟩).le _)
  have hg' : X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E = 1 := by
    rw [graphMask_empty]
    apply Finset.prod_eq_one
    intro e he
    exact cutoff_one (by nlinarith [sq_pos_of_pos hu])
      (pow_le_pow_left₀ (norm_nonneg _) (hzg e he).le _)
  simp [hrad, hatt, hg']

/-- Bounds for the integrand derivatives with and without the cutoff plateaus. -/
theorem pointwise_budget : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n r : ℕ}
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (V : D → Config G' n) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (a : D)
      (f : Config G n → 𝕜) (N R : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' →
      0 < X.u → X.u ≤ 1 / 4 → 1 ≤ X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      r ≤ 8 → 1 ≤ R → X.T.IsTermAt r X.u x Q E f N →
      let w := fun z => movedCoord X x Q (V z) Z
      let q := fun z => chartConfig X x Q (V z) (w z)
      let W := fun y => min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8)
      (∀ y : angleSites X x Q,
        ContDiffAt ℝ 8 (fun z => w z y) a ∧
        (∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun z => w z y) a‖ ≤ R * W y) ∧
        LiftFlatScore.JetAt 8 (fun z => (X.parent (V z) y : Amb n)) a R ∧
        (‖w a y‖ ≤ 1 / 2 → ContDiffAt ℝ 8 (fun z => (q z y : Amb n)) a ∧
          ∀ j ≤ 8, 0 < j → ‖iteratedFDeriv ℝ j (fun z => (q z y : Amb n)) a‖ ≤ R * W y)) →
      let S := 1 + ((angleSites X x Q).card : ℝ) + E.card
      let t := X.u ^ 2 / 4
      LiftFlatScore.JetAt r (fun z => X.movedIntegrand x Q E f (V z) Z) a
        (C * S ^ 24 * t⁻¹ ^ 192 * R ^ 392 * N) ∧
      ((∀ y : angleSites X x Q, ‖w a y‖ < 1 / 4) →
        (∀ y : angleSites X x Q, ‖(q a y : Amb n) - X.parent (V a) y‖ < 2 * X.Kc * X.u) →
        (∀ e ∈ E, ‖X.T.diff (q a) e‖ < X.u / 2) →
        LiftFlatScore.JetAt r (fun z => X.movedIntegrand x Q E f (V z) Z) a
          (C * R ^ 8 * N)) := by
  classical
  obtain ⟨C₁, hC₁, hmask⟩ := mask_path_budget
  obtain ⟨C₂, hC₂, hterm⟩ := masked_term_budget
  refine ⟨C₂ * C₁, one_le_mul_of_one_le_of_one_le hC₂ hC₁, ?_⟩
  intro 𝕜 G G' D _ _ _ _ _ n r X x Q E V Z a f N R hg hc hu hu' hK hcap hr hR hf
    w q W hpath S t
  have hK₀ : 0 < X.Kc := zero_lt_one.trans_le hK
  have hKu : 0 < X.Kc * X.u := mul_pos hK₀ hu
  have hN : 0 ≤ N :=
    (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (fun _ => q a x) (by
      intro e _
      simp [Periods.diff, hu]))
  have hw₁ (y : G) : W y ≤ 1 := min_le_left _ _
  have hmem (y : G) (hy : y ∈ X.T.sites E) : y ∈ angleSites X x Q :=
    site_mem_angle X x Q hg hc (hf.supp.2.1 hy)
  by_cases hsmall : ∀ y : angleSites X x Q, ‖w a y‖ ≤ 1 / 3
  · have hq (y : angleSites X x Q) := (hpath y).2.2.2 ((hsmall y).trans (by norm_num))
    have hqj (y : angleSites X x Q) : LiftFlatScore.JetAt 8 (fun z => (q z y : Amb n)) a R := by
      refine ⟨(hq y).1, fun j hj => ?_⟩
      by_cases h₀ : j = 0
      · subst j
        simpa [norm_iteratedFDeriv_zero] using hR
      · exact ((hq y).2 j hj (Nat.pos_of_ne_zero h₀)).trans
          (mul_le_of_le_one_right (zero_le_one.trans hR) (hw₁ y))
    have hwj (y : angleSites X x Q) : LiftFlatScore.JetAt 8 (fun z => w z y) a R := by
      refine ⟨(hpath y).1, fun j hj => ?_⟩
      by_cases h₀ : j = 0
      · subst j
        simpa only [norm_iteratedFDeriv_zero] using (hsmall y).trans (by linarith)
      · exact ((hpath y).2.1 j hj (Nat.pos_of_ne_zero h₀)).trans
          (mul_le_of_le_one_right (zero_le_one.trans hR) (hw₁ y))
    let mask := fun z => radialMask X x Q (w z) *
      X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) *
      X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E
    have hm := hmask X x Q E V q w a R hu hu' hK hR
      (fun y hy => hqj ⟨y, hmem y hy⟩) (fun y => ⟨hqj y, (hpath y).2.2.1, hwj y⟩)
    have hmaskgerm := chart_germ X x Q E V Z a f hf.supp.2.1 hf.isLocal hKu hcap
      (fun y => (hpath y).1.continuousAt) hsmall
    have hqsm (y : G) (hy : y ∈ X.T.sites E) : ContDiffAt ℝ r (fun z => (q z y : Amb n)) a :=
      (hq ⟨y, hmem y hy⟩).1.of_le (by exact_mod_cast hr)
    have hqbd (y : G) (hy : y ∈ X.T.sites E) (j : ℕ) (hj : j ≤ r) (hj₀ : 0 < j) :
        ‖iteratedFDeriv ℝ j (fun z => (q z y : Amb n)) a‖ ≤ R * W y :=
      (hq ⟨y, hmem y hy⟩).2 j (hj.trans hr) hj₀
    let M := C₁ * S ^ 24 * t⁻¹ ^ 192 * R ^ 384
    have hm' : LiftFlatScore.JetAt r mask a M :=
      ⟨hm.1.smooth.of_le (by exact_mod_cast hr), fun j hj => hm.1.norm_le j (hj.trans hr)⟩
    have hM : 0 ≤ M := hm'.nonneg
    have h := hterm X.T X.u x Q E f N q a mask R M hu hr hR hM hf hm' hm.2 hqsm hqbd
    have hbound : C₂ * M * R ^ 8 * N ≤
        C₂ * C₁ * S ^ 24 * t⁻¹ ^ 192 * R ^ 392 * N := by
      apply le_of_eq
      calc
        _ = C₂ * C₁ * S ^ 24 * t⁻¹ ^ 192 * (R ^ 384 * R ^ 8) * N := by
          dsimp only [M]
          ac_rfl
        _ = _ := by rw [← pow_add]
    refine ⟨(h.congr hmaskgerm).mono hbound, ?_⟩
    intro hw hang hgr
    have hmaskone := mask_one_germ X x Q E V a hu hK₀ q w
      (fun y hy => (hqsm y hy).continuousAt)
      (fun y => ⟨(hqj y).smooth.continuousAt, (hpath y).2.2.1.smooth.continuousAt,
        (hpath y).1.continuousAt⟩) hw hang hgr
    have hmask1 : LiftFlatScore.JetAt r mask a 1 := by
      have h : LiftFlatScore.JetAt r (fun _ : D => (1 : ℝ)) a 1 := by
        simpa only [norm_one] using LiftFlatScore.JetAt.const r (1 : ℝ) a
      exact h.congr hmaskone
    have h := hterm X.T X.u x Q E f N q a mask R 1 hu hr hR zero_le_one hf hmask1
      hm.2 hqsm hqbd
    exact (h.congr hmaskgerm).mono (by
      have hc : C₂ ≤ C₂ * C₁ := le_mul_of_one_le_right (by linarith) hC₁
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ R ^ 8)) hN)
  · push Not at hsmall
    obtain ⟨y, hy⟩ := hsmall
    have hzero := zero_of_coord_large X x Q E V Z a f y hy (hpath y).1.continuousAt
      hf.supp.2.1 hf.isLocal hKu hcap
    have h := (LiftFlatScore.JetAt.const r (0 : 𝕜) a).congr hzero
    refine ⟨h.mono ?_, fun _ _ _ => h.mono ?_⟩
    · simp only [norm_zero]
      positivity
    · simp only [norm_zero]
      positivity

end SigmaModel.MovedLongAux
