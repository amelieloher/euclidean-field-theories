module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Sec09a.Box.Select
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Box events under a time shift

A countable dense set in the box yields an event in the crossing noise for
Step 2 of the proof of Lemma 9.11. The finite-dimensional time-shift laws extend to this
event by continuity of measure from below.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem eq_measure_exists_by_finite_laws {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {F G : ℕ → Ω → ℝ} (hF : ∀ j, Measurable (F j))
    (hG : ∀ j, Measurable (G j))
    (hlaw : ∀ n : ℕ, P.map (fun ω (j : Fin n) => F j ω) =
      P.map (fun ω (j : Fin n) => G j ω)) (L : ℝ) :
    P {ω | ∃ j, L < F j ω} = P {ω | ∃ j, L < G j ω} := by
  let U (H : ℕ → Ω → ℝ) (n : ℕ) := {ω | ∃ j : Fin n, L < H j ω}
  have hmono (H : ℕ → Ω → ℝ) : Monotone (U H) := by
    intro n m hnm ω
    rintro ⟨j, hj⟩
    exact ⟨⟨j.val, j.isLt.trans_le hnm⟩, hj⟩
  have he (H : ℕ → Ω → ℝ) : {ω | ∃ j, L < H j ω} = ⋃ n, U H n := by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ => ⟨j + 1, ⟨j, Nat.lt_succ_self j⟩, hj⟩,
      fun ⟨_, j, hj⟩ => ⟨j.val, hj⟩⟩
  rw [he F, he G, (hmono F).measure_iUnion, (hmono G).measure_iUnion]
  congr 1
  funext n
  let S : Set (Fin n → ℝ) := ⋃ j : Fin n, {f | L < f j}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const (measurable_pi_apply j)
  have hc := congrArg (fun μ : Measure (Fin n → ℝ) => μ S) (hlaw n)
  have hfn : Measurable (fun ω (j : Fin n) => F j ω) :=
    measurable_pi_iff.mpr fun j => hF j
  have hgn : Measurable (fun ω (j : Fin n) => G j ω) :=
    measurable_pi_iff.mpr fun j => hG j
  rw [Measure.map_apply hfn hS, Measure.map_apply hgn hS] at hc
  have hpre (H : ℕ → Ω → ℝ) : (fun ω (j : Fin n) => H j ω) ⁻¹' S = U H n := by
    ext ω
    simp only [S, U, mem_preimage, mem_iUnion, mem_ofPred_eq]
  rwa [hpre F, hpre G] at hc

/-- A version of the shifted box event depends only on the active crossing noise
and has the probability of the unshifted box event. -/
public theorem forecastTwo_box_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {k t : ℝ} (ht : 2 ≤ t)
    (x₀ y₀ : Plane) {r : ℝ} (hr : 0 ≤ r) (L : ℝ) :
    ∃ B : Set Ω, MeasurableSet[noiseSigma ξ (timeSlab (k + 1) (k + t - 1))] B ∧
      {ω | ∃ x ∈ closedSquare x₀ r, ∃ y ∈ closedSquare y₀ r,
        L < twoEndedHeight η d v ξ k (k + t) x y ω} =ᵐ[P] B ∧
      P B = P {ω | ∃ x ∈ closedSquare x₀ r, ∃ y ∈ closedSquare y₀ r,
        L < twoEndedHeight η d v ξ 0 t x y ω} := by
  let U := closedSquare x₀ r ×ˢ closedSquare y₀ r
  have hcenter (c : Plane) : c ∈ closedSquare c r := fun j => by
    simp only [sub_self, abs_zero]
    positivity
  obtain ⟨e, he, hdense⟩ := Box.exists_dense_seq_exceed U
    ⟨(x₀, y₀), hcenter x₀, hcenter y₀⟩
  have hrun (a : ℝ) : a + 2 ≤ a + t := add_le_add_right ht _
  let F (a : ℝ) (j : ℕ) (ω : Ω) :=
    twoEndedHeight η d v ξ a (a + t) (e j).1 (e j).2 ω
  have hconv (a : ℝ) := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ
    hξ.toIsWhiteNoise a (a + t) (hrun a)
  have hE (a : ℝ) : {ω | ∃ x ∈ closedSquare x₀ r, ∃ y ∈ closedSquare y₀ r,
       L < twoEndedHeight η d v ξ a (a + t) x y ω} = {ω | ∃ j, L < F a j ω} := by
    ext ω
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact hdense _ ((hconv a).2.2.2 ω) L ⟨(x, y), ⟨hx, hy⟩, hxy⟩
    · rintro ⟨j, hj⟩
      exact ⟨(e j).1, (he j).1, (e j).2, (he j).2, hj⟩
  choose f hfm hfae using fun j => Box.exists_version (η := η) (d := d) (v := v)
    hd hv hξ (hrun k) (e j).1 (e j).2
  let B := {ω | ∃ j, L < f j ω}
  have hB : MeasurableSet[noiseSigma ξ (Box.region k (k + t))] B := by
    change MeasurableSet[noiseSigma ξ (Box.region k (k + t))] {ω | ∃ j, L < f j ω}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hfm j)
  have hae : {ω | ∃ j, L < F k j ω} =ᵐ[P] B := by
    filter_upwards [ae_all_iff.mpr hfae] with ω hω
    simp only [B, mem_ofPred_eq, F, hω]
  have hlaw (n : ℕ) : P.map (fun ω (j : Fin n) => F k j ω) =
      P.map (fun ω (j : Fin n) => F 0 j ω) := by
    have H := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      0 0 k n (fun _ => 0) (fun _ => t) (fun j => (e j).1) (fun j => (e j).2)
      (fun _ => by rwa [zero_add])).1
    simpa only [F, zero_add, add_zero, smul_zero, add_comm t k] using H
  have hseq := eq_measure_exists_by_finite_laws (P := P) (F := F k) (G := F 0)
    (fun j => (hconv k).2.1 (e j).1 (e j).2)
    (fun j => (hconv 0).2.1 (e j).1 (e j).2) hlaw L
  have hzero := hE 0
  rw [zero_add t] at hzero
  refine ⟨B, hB, ?_, ?_⟩
  · rw [hE k]
    exact hae
  · exact (measure_congr hae).symm.trans (hseq.trans (congrArg P hzero.symm))

end KPZ
