module

public import SigmaModel.Proofs.Mob.WeakPeriod.Trial
public import SigmaModel.Proofs.Mob.WeakPeriod.TorusBridge

/-!
# Integrated torus test for MobCostWeakPeriod
L5390–L5405. Integrate the trial lower bound and identify the rotation costs
with the Hodge pairings.
-/

public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace SigmaModel.MobWeakPeriod

open FormCalc

private theorem hodge_ge_test {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (p : Fin n × Fin n)
    (a : Smooth ℝ (Site R R) n 1) :
    let ν := torusLaw β R R n
    let w := r / √β
    let U := rotArr (𝕜 := ℝ) (fun _ : Site R R => 1) (fun _ => planeGen p.1 p.2)
    Integrable (Subdivision.testDensity (fun _ => w) U a) ν ∧
      (∫ q, Subdivision.testDensity (fun _ => w) U a q ∂ν) ≤
        hodgePairing ν (r ^ 2 / β) (rotField (planeGen p.1 p.2)) := by
  dsimp only
  let ν := torusLaw β R R n
  let w := r / √β
  let U := rotArr (𝕜 := ℝ) (fun _ : Site R R => 1) (fun _ => planeGen p.1 p.2)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β R R
  have hc : 0 < Fintype.card (Site R R) := by simp [Site, NeZero.pos R]
  have hA : (planeGen p.1 p.2).transpose = -planeGen p.1 p.2 := by
    simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  have hUform := ((Bg.LinkCosts.proof _ n ν hc).1 _ hA).1
  have he : oneCls ℝ ν (rotField (planeGen p.1 p.2)) = cls ν U := by
    unfold oneCls
    congr 1
    funext q I
    simp [U, rotArr, rotField]
  have hclass : IsClass (cls ν U) U := by
    rw [← he]
    have h := ((Bg.LinkFields.proof _ n ν).1 _ hUform).1
    convert h using 1
    funext q I
    simp [U, rotArr, rotField]
  have hm := Subdivision.class_memLp hclass
  refine ⟨Subdivision.testDensity_integrable _ hm _, ?_⟩
  rw [← Subdivision.testValue_eq_integral _ hm a]
  have ht := (Subdivision.testValue_isLUB (cls ν U) (fun _ => w)).1
    (Set.mem_range_self a)
  have he' := FormCalc.Cost.rotation_cost_pair ν hc β r hβ hr (planeGen p.1 p.2) hA
  rw [he] at he'
  rw [torus_rotation_cost hn hβ hr _ hA]
  have hs : (Fintype.card (Site R R) : ℝ) = (R : ℝ) ^ 2 := by
    simp [Site, pow_two]
  rw [hs] at he'
  rw [he']
  exact ht

/-- The integrated test, with the three energy error integrals left explicit. -/
theorem integratedLower {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β r t : ℝ} (hβ : 0 < β) (hr : 0 < r) (ht : 0 ≤ t)
    {I κ : Type} [Fintype I] [Fintype κ] (e : I × κ ≃ Site R R)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, y (ambient (rotConfig g q)) = g (y (ambient q)))
    (hyb : ∀ q, ‖y (ambient q)‖ ≤ 1)
    (v : I → Config (Site R R) n → Amb n)
    (hunit : ∀ᵐ q ∂torusLaw β R R n, ∀ i, ‖v i q‖ = 1)
    (D G T : ℝ)
    (hd : ∀ i, Integrable (fun q => ‖cellY e y q i - v i q‖) (torusLaw β R R n) ∧
      (∫ q, ‖cellY e y q i - v i q‖ ∂torusLaw β R R n) ≤ D)
    (hg : ∀ i, Integrable (fun q => ‖mobGram t y (cellConfig e i q) -
      mobProjection (v i q)‖) (torusLaw β R R n) ∧
      (∫ q, ‖mobGram t y (cellConfig e i q) -
        mobProjection (v i q)‖ ∂torusLaw β R R n) ≤ G)
    (hT : ∀ i, Integrable (fun q => (1 + ‖mobGram t y (cellConfig e i q) -
      mobProjection (v i q)‖) ^ 2) (torusLaw β R R n) ∧
      (∫ q, (1 + ‖mobGram t y (cellConfig e i q) -
        mobProjection (v i q)‖) ^ 2 ∂torusLaw β R R n) ≤ T) :
    let c : ℝ := t * Fintype.card κ
    let w := r / √β
    c * (Fintype.card I : ℝ) * ((n : ℝ) - 1 - (planes n).card * (8 * D + 4 * G)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * (planes n).card * Fintype.card I * T ≤
      ∑ p ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β)
        (rotField (planeGen p.1 p.2)) := by
  dsimp only
  let ν := torusLaw β R R n
  let c : ℝ := t * Fintype.card κ
  let w := r / √β
  let P : ℝ := (planes n).card
  let N : ℝ := Fintype.card I
  let d i q := ‖cellY e y q i - v i q‖
  let g i q := ‖mobGram t y (cellConfig e i q) - mobProjection (v i q)‖
  let z i q := (1 + g i q) ^ 2
  let F (q : Config (Site R R) n) :=
    c * (N * ((n : ℝ) - 1) - P * (8 * ∑ i, d i q) - P * (4 * ∑ i, g i q)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * P * ∑ i, z i q
  let f p := Subdivision.testDensity (fun _ => w)
    (rotArr (fun _ => 1) (fun _ => planeGen p.1 p.2))
    (cellTrial e c (MassNondegenerate.generator p) y hy)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β R R
  have hdI : Integrable (fun q => ∑ i, d i q) ν :=
    integrable_finsetSum _ fun i _ => (hd i).1
  have hgI : Integrable (fun q => ∑ i, g i q) ν :=
    integrable_finsetSum _ fun i _ => (hg i).1
  have hzI : Integrable (fun q => ∑ i, z i q) ν :=
    integrable_finsetSum _ fun i _ => (hT i).1
  have hF : Integrable F ν :=
    (((integrable_const _).sub ((hdI.const_mul 8).const_mul P)).sub
      ((hgI.const_mul 4).const_mul P)).const_mul c |>.sub (hzI.const_mul _)
  have hf (p : Fin n × Fin n) := hodge_ge_test hn hβ hr p
    (cellTrial e c (MassNondegenerate.generator p) y hy)
  have hpt : ∀ᵐ q ∂ν, F q ≤ ∑ p ∈ planes n, f p q := by
    filter_upwards [hunit] with q hq
    exact cellTrial_total_energy e ht y hy he hyb q (fun i => v i q) hq w
  have h := integral_mono_ae hF (integrable_finsetSum _ fun p _ => (hf p).1) hpt
  rw [integral_finsetSum _ fun p _ => (hf p).1] at h
  have hsum := h.trans (Finset.sum_le_sum fun p _ => (hf p).2)
  have hD : (∫ q, ∑ i, d i q ∂ν) ≤ N * D := by
    rw [integral_finsetSum _ fun i _ => (hd i).1]
    exact (Finset.sum_le_sum (fun i _ => (hd i).2)).trans_eq (by simp [N, nsmul_eq_mul])
  have hG : (∫ q, ∑ i, g i q ∂ν) ≤ N * G := by
    rw [integral_finsetSum _ fun i _ => (hg i).1]
    exact (Finset.sum_le_sum (fun i _ => (hg i).2)).trans_eq (by simp [N, nsmul_eq_mul])
  have hZ : (∫ q, ∑ i, z i q ∂ν) ≤ N * T := by
    rw [integral_finsetSum _ fun i _ => (hT i).1]
    exact (Finset.sum_le_sum (fun i _ => (hT i).2)).trans_eq (by simp [N, nsmul_eq_mul])
  have hcn : 0 ≤ c := by positivity
  have hPn : 0 ≤ P := by positivity
  have hw : 0 ≤ 8 * w ^ 2 * (n : ℝ) ^ 2 * P := by positivity
  have hint : (∫ q, F q ∂ν) =
      c * (N * ((n : ℝ) - 1) - P * (8 * ∫ q, ∑ i, d i q ∂ν) -
        P * (4 * ∫ q, ∑ i, g i q ∂ν)) -
        8 * w ^ 2 * (n : ℝ) ^ 2 * P * ∫ q, ∑ i, z i q ∂ν := by
    unfold F
    rw [integral_sub _ (hzI.const_mul _), integral_const_mul]
    · rw [integral_const_mul,
        integral_sub (f := fun q => N * ((n : ℝ) - 1) - P * (8 * ∑ i, d i q))
          (g := fun q => P * (4 * ∑ i, g i q))
          ((integrable_const _).sub ((hdI.const_mul 8).const_mul P))
          ((hgI.const_mul 4).const_mul P),
        integral_sub (f := fun _ => N * ((n : ℝ) - 1))
          (g := fun q => P * (8 * ∑ i, d i q))
          (integrable_const _) ((hdI.const_mul 8).const_mul P)]
      simp only [integral_const_mul, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, one_mul]
    · exact (((integrable_const _).sub ((hdI.const_mul 8).const_mul P)).sub
        ((hgI.const_mul 4).const_mul P)).const_mul c
  refine le_trans ?_ hsum
  rw [hint]
  change c * N * ((n : ℝ) - 1 - P * (8 * D + 4 * G)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * P * N * T ≤ _
  have hD' := mul_le_mul_of_nonneg_left hD
    (by positivity : 0 ≤ c * P * 8)
  have hG' := mul_le_mul_of_nonneg_left hG
    (by positivity : 0 ≤ c * P * 4)
  have hZ' := mul_le_mul_of_nonneg_left hZ hw
  nlinarith only [hD', hG', hZ']

end SigmaModel.MobWeakPeriod
