module

public import SigmaModel.Proofs.Step.InitialHalf.Weight
public import SigmaModel.Proofs.Step.InitialHalf.Scales
import SigmaModel.Proofs.Obs.Loads.LoadUnion

/-!
# InitialDensityHalf: uniform weight budget

The entropy and energy bound of L1098–L1103, including the endpoint.
-/

@[expose] public section

namespace SigmaModel.InitialHalf

open Bg.Polymer ObsLoads
open scoped Classical

theorem uniform_load_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] (T : Periods G)
      (M : ℕ) (J : Finset (EdgeOf G)), 1 ≤ M →
      connected (neighbourhood T (M - 1)) J →
      (T.load M (support T M J) : ℝ) ≤ C * J.card := by
  obtain ⟨C, hC, hload⟩ := LoadUnion.proof 0
  refine ⟨C, hC, fun G _ T M J hM hJ => ?_⟩
  have h := hload G (EdgeOf G) T M (neighbourhood T (M - 1)) J
    (support T M J) hM hJ (fun y hy => by
      obtain ⟨e, he, hye⟩ := Finset.mem_biUnion.mp hy
      exact ⟨e, he, y, hye, by simp [graphDist_self]⟩)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  calc
    _ ≤ ∑ e ∈ J, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
      exact_mod_cast neighbourhood_load T hM e
    _ = J.card := by simp

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem branching_le {M : ℕ} {p : ℝ} (_hp : 1 ≤ p)
    (hM : (M : ℝ) + 1 ≤ 3 * p ^ 2) :
    (branching M : ℝ) ≤ 338 * p ^ 4 := by
  push_cast [branching]
  have h : 4 * (M : ℝ) + 1 ≤ 12 * p ^ 2 := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (M : ℝ) + 1) h 2
  nlinarith only [hsq, sq_nonneg (p ^ 2)]

private theorem geometric_sum {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (N : ℕ) :
    (∑ i ∈ Finset.range N, a ^ (i + 1)) ≤ 2 * a := by
  have hb : (∑ i ∈ Finset.range N, a ^ i) ≤ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ']
        simp only [pow_succ, pow_zero, ← Finset.sum_mul]
        have h := mul_le_mul_of_nonneg_right ih ha
        linarith only [h, ha']
  calc
    _ = a * ∑ i ∈ Finset.range N, a ^ i := by
      simp only [Finset.mul_sum, pow_succ, mul_comm]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hb ha]

private theorem count_sum {M : ℕ} (hM : 1 ≤ M) {a q : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hcost : (branching M : ℝ) ^ 2 * a ≤ q) (x : G)
    (U : Finset (Finset (EdgeOf G)))
    (hU : ∀ J ∈ U, x ∈ support T M J ∧ connected (neighbourhood T (M - 1)) J) :
    (∑ J ∈ U, a ^ J.card) ≤ 2 * q := by
  let N := U.sup Finset.card
  let tag (J : Finset (EdgeOf G)) := J.card - 1
  have htag (J : Finset (EdgeOf G)) (hJ : J ∈ U) : tag J ∈ Finset.range N := by
    have h := Finset.le_sup (f := Finset.card) hJ
    have hpos : 0 < J.card := by
      obtain ⟨e, he⟩ := (hU J hJ).2.nonempty
      exact Finset.card_pos.mpr ⟨e, he⟩
    exact Finset.mem_range.mpr (by dsimp [tag, N]; omega)
  rw [← Finset.sum_fiberwise_of_maps_to htag]
  refine (Finset.sum_le_sum fun k hk => ?_).trans (geometric_sum hq hq' N)
  obtain ⟨A, hA, hcard⟩ := support_count T hM x (k + 1)
  let V := U.filter (fun J => tag J = k)
  have hcard_eq (J : Finset (EdgeOf G)) (hJ : J ∈ V) : J.card = k + 1 := by
    obtain ⟨hJ', htag'⟩ := Finset.mem_filter.mp hJ
    have hp : 0 < J.card := by
      obtain ⟨e, he⟩ := (hU J hJ').2.nonempty
      exact Finset.card_pos.mpr ⟨e, he⟩
    dsimp [tag] at htag'
    omega
  have hsub : V ⊆ A := by
    intro J hJ
    exact (hA J).mpr ⟨hcard_eq J hJ, (hU J (Finset.mem_filter.mp hJ).1).1,
      (hU J (Finset.mem_filter.mp hJ).1).2⟩
  have hcard' : (V.card : ℝ) ≤ (branching M : ℝ) ^ (2 * (k + 1)) := by
    exact_mod_cast (Finset.card_le_card hsub).trans hcard
  change (∑ J ∈ V, a ^ J.card) ≤ q ^ (k + 1)
  calc
    _ = ∑ _J ∈ V, a ^ (k + 1) :=
      Finset.sum_congr rfl fun J hJ => by rw [hcard_eq J hJ]
    _ = (V.card : ℝ) * a ^ (k + 1) := by simp
    _ ≤ (branching M : ℝ) ^ (2 * (k + 1)) * a ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hcard' (pow_nonneg ha _)
    _ = ((branching M : ℝ) ^ 2 * a) ^ (k + 1) := by rw [mul_pow, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hcost _

theorem weight_regular {n : ℕ} (S : StepGeometry) {M : ℕ} {u β p C : ℝ}
    (hM : 2 ≤ M) (hd : 0 < S.dStar) (hs : S.dStar < S.c₀ / 16) (hc : S.c₀ ≤ 1)
    (hβ : 0 ≤ β) (hu : 0 ≤ u) (hcost : p ^ 2 / 2 ≤ β * u ^ 2)
    (hp : 1 ≤ p) (hMp : (M : ℝ) + 1 ≤ 3 * p ^ 2) (hC : 0 < C)
    (hlarge : 686 + 64 * C ≤ S.c₀ / 8 * p)
    (hload : ∀ J, connected (neighbourhood T (M - 1)) J →
      (T.load M (support T M J) : ℝ) ≤ C * J.card) :
    (weight T S M u β : WeightFamily ℝ n G).IsRegular T M u 64
      (Real.exp (-p ^ (1 / 4 : ℝ))) := by
  refine ⟨by omega, weight_measurable T S M u β, weight_local T S M u β,
    weight_active T S hM u β, weight_invariant T S M u β, ?_⟩
  let c := S.c₀ / 8
  let a := Real.exp (64 * C - c * p ^ 2)
  let q := Real.exp (-p ^ (1 / 4 : ℝ)) / 2
  let N (P : Finset G) (J : Finset (EdgeOf G)) :=
    if label T M P J then Real.exp (-c * p ^ 2 * J.card) else 0
  have hc' : 0 < c := by dsimp [c]; linarith
  have hB : (0 : ℝ) < branching M := by
    exact_mod_cast (show 0 < branching M by unfold branching; positivity)
  have ha : 0 ≤ a := Real.exp_nonneg _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 / 2 := by
    dsimp [q]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Real.rpow_nonneg (zero_le_one.trans hp) _))) (by norm_num)
  have he := entropy_ratio hB hC.le hc' hp (branching_le hp hMp) hlarge
  refine ⟨N, weight_bound T S M hd hs hc hβ hu hcost, ?_⟩
  intro x A hx
  let V := A.filter (fun α => label T M α.1 α.2)
  let U := V.image Prod.snd
  have hv (α : Finset G × Finset (EdgeOf G)) (hα : α ∈ V) :
      label T M α.1 α.2 := (Finset.mem_filter.mp hα).2
  have hU (J : Finset (EdgeOf G)) (hJ : J ∈ U) :
      x ∈ support T M J ∧ connected (neighbourhood T (M - 1)) J := by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hJ
    exact ⟨(hv α hα).1 ▸ hx α (Finset.mem_filter.mp hα).1, (hv α hα).2⟩
  have hi : Set.InjOn Prod.snd (V : Set (Finset G × Finset (EdgeOf G))) := by
    intro α hα α' hα' he
    exact Prod.ext ((hv α hα).1.trans (he ▸ (hv α' hα').1.symm)) he
  calc
    _ = ∑ α ∈ V, Real.exp (64 * T.load M α.1) *
          Real.exp (-c * p ^ 2 * α.2.card) := by
      simp only [V, Finset.sum_filter, N]
      apply Finset.sum_congr rfl
      intro α _
      by_cases hl : label T M α.1 α.2 <;> simp [hl]
    _ ≤ ∑ α ∈ V, a ^ α.2.card := by
      apply Finset.sum_le_sum
      intro α hα
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h := hload α.2 (hv α hα).2
      rw [← (hv α hα).1] at h
      nlinarith only [h]
    _ = ∑ J ∈ U, a ^ J.card := by
      change (∑ α ∈ V, a ^ α.2.card) = ∑ J ∈ V.image Prod.snd, a ^ J.card
      rw [Finset.sum_image hi]
    _ ≤ 2 * q := count_sum T (by omega) ha hq hq' he x U hU
    _ = _ := by dsimp [q]; ring

end SigmaModel.InitialHalf

