module

public import Phi44.Statements.Foundations.S8a.CoefficientAnnulus
import Phi44.Proofs.S8a.Annulus.Abel

/-!
# The lattice sum over an annulus that gives the two coefficients (paper line 2176)

Proof of `Phi44.CoefficientAnnulus.Stmt`: for `k ∈ {2, 3}` and `1 ≤ R₁ ≤ R₂`,
`|∑_{R₁ ≤ |y| < R₂} y₁^{2(k-2)}/|y|^{2k} - (2π²/4^{k-2}) log(R₂/R₁)| ≤ 70π²`.

* `k = 2`: `Phi44.Proofs.Annulus.sum_annulusSites_bound` (summation by parts against the lattice-point count).
* `k = 3`: the annulus is invariant under the permutations of the coordinates, so the sum of `y₁²/|y|⁶` is the sum of
  `y_i²/|y|⁶` for each `i`, hence a quarter of the sum of `|y|²/|y|⁶ = |y|⁻⁴`. This is the exact lattice form of the paper's
  "the average of `y₁²/|y|²` over `S³` is `1/4`", and the case `k = 3` is a quarter of the case `k = 2`.
-/

namespace Phi44.Proofs

open Phi44.Proofs.Annulus

private lemma summable_of_lt {R : ℝ} {f : Site → ℝ} (hf : ∀ y, ¬siteNorm y < R → f y = 0) : Summable f :=
  summable_of_ne_finset_zero (s := box ⌈R⌉₊) fun y hy =>
    hf y fun h => hy (mem_box_of_siteNorm_lt (Nat.le_ceil R) h)

/-- The coordinate swap `0 ↔ i` acting on sites. -/
private def swapSite (i : Fin 4) : Site ≃ Site := Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl ℤ)

private lemma swapSite_apply (i : Fin 4) (y : Site) (k : Fin 4) : swapSite i y k = y (Equiv.swap 0 i k) := by
  simp [swapSite, Equiv.arrowCongr_apply]

private lemma siteNorm_swapSite (i : Fin 4) (y : Site) : siteNorm (swapSite i y) = siteNorm y := by
  simp only [siteNorm, swapSite_apply]
  rw [Equiv.sum_comp (Equiv.swap 0 i) fun k => ((y k : ℝ)) ^ 2]

private lemma sq_siteNorm (y : Site) : siteNorm y ^ 2 = ∑ k, ((y k : ℝ)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Paper line 2176.** The annulus sum `∑_{R₁ ≤ |y| < R₂} y₁^{2(k-2)}/|y|^{2k} = (2π²/4^{k-2}) log(R₂/R₁) + O(1)`. -/
public theorem coefficientAnnulus : Phi44.CoefficientAnnulus.Stmt := by
  refine ⟨70 * Real.pi ^ 2, by positivity, ?_⟩
  intro k hk R₁ R₂ h1 h12
  have R0 : 0 < R₁ := by linarith
  set n := ⌈R₂⌉₊
  -- the case `k = 2`
  set w : Site → ℝ := fun y => if siteNorm y ∈ Set.Ico R₁ R₂ then (siteNorm y ^ 4)⁻¹ else 0 with hw
  have hw0 : ∀ y, ¬siteNorm y < R₂ → w y = 0 := fun y hy => by
    simp only [hw, Set.mem_Ico]
    exact ite_eq_right fun h => hy h.2
  have hwsum : Summable w := summable_of_lt hw0
  have hw2 : |(∑' y, w y) - 2 * Real.pi ^ 2 * Real.log (R₂ / R₁)| ≤ 70 * Real.pi ^ 2 := by
    rw [tsum_eq_sum (s := box n) fun y hy => hw0 y fun h => hy (mem_box_of_siteNorm_lt (Nat.le_ceil R₂) h)]
    have : ∑ y ∈ box n, w y = ∑ y ∈ annulusSites n R₁ R₂, (siteNorm y ^ 4)⁻¹ := by
      rw [annulusSites_eq, Finset.sum_filter]
    rw [this]
    exact sum_annulusSites_bound h1 h12 (Nat.le_ceil R₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · have ha : (fun y : Site => if siteNorm y ∈ Set.Ico R₁ R₂ then (y 0 : ℝ) ^ (2 * (2 - 2)) / siteNorm y ^ (2 * 2)
        else 0) = w := by
      funext y
      simp only [hw]
      norm_num
    show Summable _ ∧ _
    rw [ha]
    refine ⟨hwsum, ?_⟩
    norm_num
    exact hw2
  -- the case `k = 3`: a quarter of the case `k = 2`, by the symmetry of the annulus
  set v : Site → ℝ := fun y => if siteNorm y ∈ Set.Ico R₁ R₂ then (siteNorm y ^ 6)⁻¹ else 0 with hv
  have hv0 : ∀ y, ¬siteNorm y < R₂ → v y = 0 := fun y hy => by
    simp only [hv, Set.mem_Ico]
    exact ite_eq_right fun h => hy h.2
  have ha : (fun y : Site => if siteNorm y ∈ Set.Ico R₁ R₂ then (y 0 : ℝ) ^ (2 * (3 - 2)) / siteNorm y ^ (2 * 3)
      else 0) = fun y => (y 0 : ℝ) ^ 2 * v y := by
    funext y
    simp only [hv]
    split_ifs <;> norm_num [div_eq_mul_inv]
  have hT : ∀ i : Fin 4, ∑' y, (y i : ℝ) ^ 2 * v y = ∑' y, (y 0 : ℝ) ^ 2 * v y := fun i => by
    rw [← Equiv.tsum_eq (swapSite i) fun y => (y 0 : ℝ) ^ 2 * v y]
    refine tsum_congr fun y => ?_
    simp only [swapSite_apply, Equiv.swap_apply_left, hv, siteNorm_swapSite]
  have hsum4 : 4 * ∑' y, (y 0 : ℝ) ^ 2 * v y = ∑' y, w y := by
    calc 4 * ∑' y, (y 0 : ℝ) ^ 2 * v y = ∑ i : Fin 4, ∑' y, (y i : ℝ) ^ 2 * v y := by
          rw [Finset.sum_congr rfl fun i _ => hT i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num
      _ = ∑' y, ∑ i : Fin 4, (y i : ℝ) ^ 2 * v y := by
          rw [Summable.tsum_finsetSum fun i _ => summable_of_lt (R := R₂) fun y hy => by rw [hv0 y hy, mul_zero]]
      _ = ∑' y, w y := by
          refine tsum_congr fun y => ?_
          rw [← Finset.sum_mul, ← sq_siteNorm]
          simp only [hv, hw]
          split_ifs with h
          · have : 0 < siteNorm y := R0.trans_le h.1
            field_simp
          · simp
  show Summable _ ∧ _
  rw [ha]
  refine ⟨summable_of_lt (R := R₂) fun y hy => by rw [hv0 y hy, mul_zero], ?_⟩
  have e : (∑' y, (y 0 : ℝ) ^ 2 * v y) - 2 * Real.pi ^ 2 / (4 : ℝ) ^ (3 - 2) * Real.log (R₂ / R₁) =
      ((∑' y, w y) - 2 * Real.pi ^ 2 * Real.log (R₂ / R₁)) / 4 := by
    rw [← hsum4]
    norm_num
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have : 0 ≤ Real.pi ^ 2 := by positivity
  linarith

end Phi44.Proofs
