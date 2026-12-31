module

public import KPZ.Statements.Foundations.GeneralAnalysis
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Segment

/-!
# Semiconvex functions on a cube

If `f + ½|·|²` is convex on `ℝⁿ`, then `h = f + ½|· - c|²` is convex as well (it differs by an
affine function). A convex function on the cube `c + [-ρ, ρ]ⁿ`, the convex hull of its `2ⁿ`
vertices, is at most its maximum over the vertices (Mathlib's `ConvexOn.exists_ge_of_mem_convexHull`,
with `mem_convexHull_pi`), which gives the upper bound for `f`. For the lower bound, `h(c)` is
at most the average of `h(w)` and `h(2c - w)`.
-/

open Finset

namespace KPZ.Foundations

private theorem convexOn_recentre {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ (fun w => f w + (∑ i, w i ^ 2) / 2)) (c : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun w => f w + (∑ i, (w i - c i) ^ 2) / 2) := by
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, (-c i) • (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  have hℓ : ∀ w, ℓ w = -∑ i, c i * w i := fun w => by simp [ℓ, Finset.sum_neg_distrib]
  have h := hf.add ((ℓ.convexOn convex_univ).add (convexOn_const ((∑ i, c i ^ 2) / 2) convex_univ))
  convert h using 1
  ext w
  simp only [Pi.add_apply, hℓ]
  have : ∑ i, (w i - c i) ^ 2 = ∑ i, w i ^ 2 - 2 * ∑ i, c i * w i + ∑ i, c i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

private theorem le_vertices {n : ℕ} {h : (Fin n → ℝ) → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (c w : Fin n → ℝ) (hw : ∀ i, |w i - c i| ≤ ρ) :
    ∃ ε : Fin n → Bool, h w ≤ h (fun i => c i + if ε i then ρ else -ρ) := by
  have hmem : w ∈ convexHull ℝ (Set.pi Set.univ fun i => ({c i - ρ, c i + ρ} : Set ℝ)) := by
    refine mem_convexHull_pi fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by linarith)]
    have := abs_le.1 (hw i)
    constructor <;> linarith
  obtain ⟨v, hv, hwv⟩ := hh.exists_ge_of_mem_convexHull (Set.subset_univ _) hmem
  refine ⟨fun i => decide (v i = c i + ρ), ?_⟩
  have hveq : (fun i => c i + if decide (v i = c i + ρ) = true then ρ else -ρ) = v := by
    funext i
    by_cases h2 : v i = c i + ρ
    · simp [h2]
    · rcases hv i (Set.mem_univ i) with h1 | h1
      · simp [h2]
        linarith
      · exact absurd h1 h2
  rw [hveq]
  exact hwv

public theorem semiconvexCube : SemiconvexCube.Stmt := by
  intro n f hf ρ hρ c w hw M
  have hh := convexOn_recentre hf c
  set h : (Fin n → ℝ) → ℝ := fun w => f w + (∑ i, (w i - c i) ^ 2) / 2 with hdef
  have hvert : ∀ ε : Fin n → Bool,
      h (fun i => c i + if ε i then ρ else -ρ) ≤ M + n * ρ ^ 2 / 2 := fun ε => by
    have hle : f (fun i => c i + if ε i then ρ else -ρ) ≤ M :=
      le_ciSup (f := fun ε : Fin n → Bool => f (fun i => c i + if ε i then ρ else -ρ))
        (Set.finite_range _).bddAbove ε
    have hsum : ∑ i, ((c i + if ε i then ρ else -ρ) - c i) ^ 2 = n * ρ ^ 2 := by
      simp
    simp only [hdef, hsum]
    linarith
  have hup : ∀ w : Fin n → ℝ, (∀ i, |w i - c i| ≤ ρ) → h w ≤ M + n * ρ ^ 2 / 2 := fun w hw => by
    obtain ⟨ε, hε⟩ := le_vertices hh hρ c w hw
    exact hε.trans (hvert ε)
  have hD : ∑ i, (w i - c i) ^ 2 ≤ n * ρ ^ 2 := by
    calc ∑ i, (w i - c i) ^ 2 ≤ ∑ _i : Fin n, ρ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have := hw i
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = n * ρ ^ 2 := by simp
  have hD0 : 0 ≤ ∑ i, (w i - c i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 := hup w hw
  have hw' : ∀ i, |(2 * c i - w i) - c i| ≤ ρ := fun i => by
    have : (2 * c i - w i) - c i = -(w i - c i) := by ring
    rw [this, abs_neg]; exact hw i
  have h2 := hup _ hw'
  have hsym : ∑ i, ((2 * c i - w i) - c i) ^ 2 = ∑ i, (w i - c i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hmid := hh.2 (Set.mem_univ w) (Set.mem_univ fun i => 2 * c i - w i)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hcenter : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • (fun i => 2 * c i - w i) = c := by
    funext i; simp; ring
  rw [hcenter] at hmid
  simp only [hdef, hsym, smul_eq_mul] at h1 h2 hmid
  have hc0 : ∑ i, (c i - c i) ^ 2 = 0 := by simp
  rw [hc0] at hmid
  constructor
  · linarith
  · linarith

end KPZ.Foundations
