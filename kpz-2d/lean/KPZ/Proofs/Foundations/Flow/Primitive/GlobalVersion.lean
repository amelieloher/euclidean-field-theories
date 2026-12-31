module

public import KPZ.Proofs.Foundations.Flow.Kolmogorov

/-!
# Continuous modifications on coordinate space

Apply the unit-cube criterion on increasing cubes and identify the modifications
on their overlaps by testing on countable dense subsets.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Foundations.Primitive

@[expose] public noncomputable def radius (n : ℕ) : ℝ := n + 1

@[expose] public def box {k : ℕ} (n : ℕ) : Set (Fin k → ℝ) :=
  Icc (fun _ => -radius n) (fun _ => radius n)

private noncomputable def rescale {k : ℕ} (n : ℕ) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (2 * radius n) * u i - radius n

private noncomputable def unscale {k : ℕ} (n : ℕ) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (x i + radius n) / (2 * radius n)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem rescale_unscale {k : ℕ} (n : ℕ) (x : Fin k → ℝ) :
    rescale n (unscale n x) = x := by
  ext i
  have hn := (radius_pos n).ne'
  simp [rescale, unscale, div_eq_mul_inv, mul_comm, mul_left_comm, hn]

private theorem rescale_mem {k : ℕ} (n : ℕ) {u : Fin k → ℝ} (hu : u ∈ Icc 0 1) :
    rescale n u ∈ box n := by
  have hn := radius_pos n
  exact ⟨fun i => by have := hu.1 i; simp only [Pi.zero_apply] at this
                     dsimp [rescale]; nlinarith,
         fun i => by have := hu.2 i; simp only [Pi.one_apply] at this
                     dsimp [rescale]; nlinarith⟩

private theorem unscale_mem {k : ℕ} (n : ℕ) {x : Fin k → ℝ} (hx : x ∈ box n) :
    unscale n x ∈ Icc 0 1 := by
  have hn : 0 < 2 * radius n := by have := radius_pos n; positivity
  exact ⟨fun i => div_nonneg (by have := hx.1 i; linarith) hn.le,
    fun i => (div_le_one hn).2 (by have := hx.2 i; linarith)⟩

private theorem box_mono {k : ℕ} {n m : ℕ} (h : n ≤ m) :
    (box n : Set (Fin k → ℝ)) ⊆ box m := by
  have hr : radius n ≤ radius m := by unfold radius; gcongr
  exact Icc_subset_Icc (fun _ => neg_le_neg hr) (fun _ => hr)

private theorem box_nhds {k : ℕ} (x : Fin k → ℝ) :
    ∃ n, (box n : Set (Fin k → ℝ)) ∈ 𝓝 x := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hnr : ‖x‖ < radius n := by unfold radius; linarith
  refine ⟨n, mem_of_superset (Metric.ball_mem_nhds x (sub_pos.mpr hnr)) fun y hy => ?_⟩
  have hnorm : ‖y‖ ≤ radius n := by
    have := norm_le_insert' y x
    rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith
  have hb (i : Fin k) := (norm_le_pi_norm y i).trans hnorm
  exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

private theorem rescale_dist {k : ℕ} (n : ℕ) (u w : Fin k → ℝ) :
    dist (rescale n u) (rescale n w) = (2 * radius n) * dist u w := by
  rw [dist_eq_norm, dist_eq_norm, show rescale n u - rescale n w =
      (2 * radius n) • (u - w) by ext i; simp [rescale]; ring, norm_smul,
    Real.norm_of_nonneg (by have := radius_pos n; positivity)]

/-- A local Kolmogorov moment estimate on each centered box gives a global modification. -/
public theorem global_version {k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (Fin k → ℝ) → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hM : ∀ n : ℕ, ∃ M ≥ 0, ∀ s ∈ (box n : Set (Fin k → ℝ)), ∀ t ∈ box n,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((k : ℝ) + q))) :
    ∃ Y : (Fin k → ℝ) → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ t, Y t =ᵐ[P] X t) ∧ ∀ ω, Continuous (fun t => Y t ω) := by
  classical
  have hlocal (n : ℕ) : ∃ Y : (Fin k → ℝ) → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ t ∈ box n, Y t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Y t ω) (box n) := by
    obtain ⟨M, hM₀, hMn⟩ := hM n
    have hr : 0 ≤ 2 * radius n := by have := radius_pos n; positivity
    obtain ⟨Z, hZm, hZe, hZc⟩ :=
      kolmogorovChentsov k ℝ Ω P (fun u => X (rescale n u)) (fun _ => hX _)
        p q (M * (2 * radius n) ^ ((k : ℝ) + q)) hp hq (by positivity) (by
          intro u hu w hw
          have h := hMn _ (rescale_mem n hu) _ (rescale_mem n hw)
          rwa [rescale_dist, Real.mul_rpow hr dist_nonneg, ← mul_assoc] at h)
    refine ⟨fun x => Z (unscale n x), fun _ => hZm _, ?_, ?_⟩
    · intro x hx
      simpa only [rescale_unscale] using hZe (unscale n x) (unscale_mem n hx)
    · intro ω
      have hc : Continuous (unscale (k := k) n) :=
        continuous_pi fun i => ((continuous_apply i).add_const _).div_const _
      exact (hZc ω).comp hc.continuousOn (fun _ => unscale_mem n)
  choose Y hYm hYe hYc using hlocal
  let (n : ℕ) : Nonempty (box n : Set (Fin k → ℝ)) :=
    ⟨⟨0, fun _ => neg_nonpos.mpr (radius_pos n).le, fun _ => (radius_pos n).le⟩⟩
  let D (n i : ℕ) : Fin k → ℝ := (denseSeq (box n : Set (Fin k → ℝ)) i).val
  have hD (n i : ℕ) : D n i ∈ box n := (denseSeq (box n : Set (Fin k → ℝ)) i).property
  let G := {ω | ∀ n m i : ℕ, n ≤ m → Y n (D n i) ω = Y m (D n i) ω}
  have hG : MeasurableSet G := by
    unfold G
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun (hYm _ _) (hYm _ _)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    apply ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun i => ?_
    by_cases h : n ≤ m
    · filter_upwards [hYe n _ (hD n i), hYe m _ (box_mono h (hD n i))] with ω h₁ h₂ _
      exact h₁.trans h₂.symm
    · exact Eventually.of_forall fun _ hnm => (h hnm).elim
  have hagree {ω : Ω} (hω : ω ∈ G) {n m : ℕ} (hnm : n ≤ m) {x : Fin k → ℝ}
      (hx : x ∈ box n) : Y n x ω = Y m x ω := by
    let A := (box n : Set (Fin k → ℝ))
    have h₁ : Continuous (fun x : A => Y n x ω) := (hYc n ω).domRestrict
    have h₂ : Continuous (fun x : A => Y m x ω) :=
      ((hYc m ω).mono (box_mono hnm)).domRestrict
    have he : ∀ a : A, Y n a ω = Y m a ω := fun a =>
      (denseRange_denseSeq A).induction_on a (isClosed_eq h₁ h₂) (fun i => hω n m i hnm)
    exact he ⟨x, hx⟩
  have hex (x : Fin k → ℝ) : ∃ n, x ∈ box n := by
    obtain ⟨n, hn⟩ := box_nhds x
    exact ⟨n, mem_of_mem_nhds hn⟩
  let j (x : Fin k → ℝ) := (hex x).choose
  have hj (x : Fin k → ℝ) : x ∈ box (j x) := (hex x).choose_spec
  let Z (x : Fin k → ℝ) (ω : Ω) := if ω ∈ G then Y (j x) x ω else 0
  refine ⟨Z, fun _ => (hYm _ _).ite hG measurable_const, ?_, ?_⟩
  · intro x
    filter_upwards [hGae, hYe (j x) x (hj x)] with ω hw he
    simpa only [Z, ite_eq_left hw] using he
  · intro ω
    by_cases hω : ω ∈ G
    · apply continuous_iff_continuousAt.2
      intro x
      obtain ⟨n, hn⟩ := box_nhds x
      refine ((hYc n ω x (mem_of_mem_nhds hn)).continuousAt hn).congr ?_
      filter_upwards [hn] with y hy
      rw [show Z y ω = Y (j y) y ω from ite_eq_left hω]
      rcases le_total n (j y) with h | h
      · exact hagree hω h hy
      · exact (hagree hω h (hj y)).symm
    · simpa only [Z, ite_eq_right hω] using (continuous_const : Continuous fun _ : Fin k → ℝ => (0 : ℝ))

end KPZ.Foundations.Primitive
