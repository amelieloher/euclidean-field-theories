module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Mathlib.Analysis.Complex.Exponential

/-!
# The test holds in a cube of bounded size, with an exponential weight

Paper `paper/phi44eps.tex`, lines 1014–1018. The cubes are `box n = [-n,n]³`, `n ≥ 0`. For `u ∈ box n`, `z ∉ box n` the number of such `n` is at most `|u - z|`, so
`∑_n ρ_{box n}(1) ≤ ∑_u G(u) ∑_{z ≠ u} J(u-z)|u-z| ≤ C X`, if the susceptibility is at most `X`. The paper uses `α > 1` for the last sum; for `R ≤ R₁` it is also bounded by the exponential moment of
order two, which is used here. So `ρ_{box n}(1) ≤ 1/2` for some `n < L`, with `L` depending on `C` and `X` only. The weight is changed by `e^{st} ≤ 1 + s e^{2t}` for `0 ≤ s ≤ 1`.

* `exists_test`: a number `L` and an `s > 0`, chosen from `C` and `X`, such that `ρ_{box n}(e^{s|·|}) ≤ 3/4` for some `n < L`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FiniteSet

/-- The largest absolute value of a coordinate. -/
private def supAbs (x : Site) : ℕ := univ.sup fun k => (x k).natAbs

private theorem mem_box_iff {n : ℕ} {x : Site} : x ∈ box n ↔ supAbs x ≤ n := by
  rw [box, Fintype.mem_piFinset, supAbs, Finset.sup_le_iff]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc]
  constructor
  · intro h _
    omega
  · intro h
    have := h (mem_univ k)
    omega

private theorem supAbs_sub_le (u z : Site) : (supAbs z : ℝ) - supAbs u ≤ siteNorm (u - z) := by
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty fun k => (z k).natAbs
  have h1 : (supAbs z : ℝ) = |(z k : ℝ)| := by rw [supAbs, hk, Nat.cast_natAbs, Int.cast_abs]
  have h2 : |(u k : ℝ)| ≤ supAbs u := by
    have h3 : (u k).natAbs ≤ supAbs u := Finset.le_sup (f := fun k => (u k).natAbs) (mem_univ k)
    have h4 : ((u k).natAbs : ℝ) ≤ supAbs u := by exact_mod_cast h3
    rwa [Nat.cast_natAbs, Int.cast_abs] at h4
  have h3 := KernelBounds.abs_coord_le_siteNorm (u - z) k
  rw [Pi.sub_apply, Int.cast_sub, abs_sub_comm] at h3
  linarith [abs_sub_abs_le_abs_sub (z k : ℝ) (u k)]

/-- The number of cubes that contain `u` but not `z` is at most `|u - z| ≤ e^{2|u-z|}`. -/
private theorem card_separating_le (L : ℕ) (u z : Site) :
    (#((range L).filter fun n => u ∈ box n ∧ z ∉ box n) : ℝ) ≤ Real.exp (2 * siteNorm (u - z)) := by
  have h0 := siteNorm_nonneg (u - z)
  have h1 : ((range L).filter fun n => u ∈ box n ∧ z ∉ box n) ⊆ Ico (supAbs u) (supAbs z) := fun n hn => by
    obtain ⟨-, h2, h3⟩ := mem_filter.1 hn
    rw [mem_box_iff] at h2 h3
    exact mem_Ico.2 ⟨h2, not_le.1 h3⟩
  have h2 : (#((range L).filter fun n => u ∈ box n ∧ z ∉ box n) : ℝ) ≤ siteNorm (u - z) := by
    refine (Nat.cast_le.2 (card_le_card h1)).trans ?_
    rw [Nat.card_Ico]
    rcases le_total (supAbs u) (supAbs z) with h | h
    · rw [Nat.cast_sub h]
      exact supAbs_sub_le u z
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact h0
  linarith [Real.add_one_le_exp (2 * siteNorm (u - z))]

theorem siteNorm_le_of_mem_box {n : ℕ} {x : Site} (hx : x ∈ box n) : siteNorm x ≤ 3 * n := by
  refine (KernelBounds.siteNorm_le_sum x).trans ?_
  have h (k : Fin 3) : |(x k : ℝ)| ≤ n := by
    have h1 := abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx k))
    exact_mod_cast h1
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

private theorem exp_le_one_add {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) : Real.exp (s * t) ≤ 1 + s * Real.exp (2 * t) := by
  -- `e^{st} - 1 ≤ st e^{st}`
  have h1 : 1 - s * t ≤ Real.exp (-(s * t)) := by linarith [Real.add_one_le_exp (-(s * t))]
  have h2 : Real.exp (s * t) * Real.exp (-(s * t)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp (s * t) ≤ Real.exp t := Real.exp_le_exp.2 (mul_le_of_le_one_left ht hs1)
  have h4 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h5 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  have h6 : t * Real.exp (s * t) ≤ Real.exp t * Real.exp t := mul_le_mul h4 h3 (Real.exp_pos _).le (Real.exp_pos _).le
  have h7 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (s * t)).le
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left h6 hs]

section Test

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

/-- The exponential moment of order two of `J` off the diagonal, with the origin moved to `u`. -/
private theorem tsum_shift (J : Site → ℝ) (u : Site) :
    ∑' z : Site, (if z = u then 0 else ENNReal.ofReal (J (u - z)) * ENNReal.ofReal (Real.exp (2 * siteNorm (u - z)))) =
      ∑' z : Site, if z = 0 then 0 else ENNReal.ofReal (J z) * ENNReal.ofReal (Real.exp (2 * siteNorm z)) := by
  rw [← (Equiv.subLeft u).tsum_eq fun z : Site => if z = 0 then 0 else ENNReal.ofReal (J z) * ENNReal.ofReal (Real.exp (2 * siteNorm z))]
  refine tsum_congr fun z => ?_
  simp only [Equiv.subLeft_apply, sub_eq_zero, eq_comm (a := u)]

/-- `∑_{n < L} ρ_{box n}(1) ≤ C X`. -/
private theorem sum_exitWeight_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (L : ℕ) :
    ∑ n ∈ range L, exitWeight g b J (box n) (fun _ => 1) ≤ (∑' x, ENNReal.ofReal (twoPoint (freeState g b J 0) x)) *
      ∑' z : Site, if z = 0 then 0 else ENNReal.ofReal (J z) * ENNReal.ofReal (Real.exp (2 * siteNorm z)) := by
  classical
  let G : Site → ℝ≥0∞ := fun x => ENNReal.ofReal (twoPoint (freeState g b J 0) x)
  have h1 (n : ℕ) : exitWeight g b J (box n) (fun _ => 1) ≤ ∑' u, G u * ∑' z, if u ∈ box n ∧ z ∉ box n then ENNReal.ofReal (J (u - z)) else 0 := by
    refine le_trans (sum_le_sum fun u hu => ?_) (ENNReal.sum_le_tsum (box n))
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Sources.pairMoment_boxLaw_le hgb hJ _ 0 u)) (ENNReal.tsum_le_tsum fun z => ?_)
    by_cases hz : z ∈ box n <;> simp [hz, hu]
  refine (sum_le_sum fun n _ => h1 n).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← tsum_shift J u]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun z => ?_) _
  by_cases hzu : z = u
  · subst hzu
    refine (sum_eq_zero fun n _ => ite_eq_right fun h => h.2 h.1).trans_le zero_le
  · rw [ite_eq_right hzu, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_separating_le L u z)

/-- The change of `ρ_{box n}` by the exponential weight. -/
private theorem exitWeight_exp_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {n L : ℕ} (hn : n ≤ L) :
    exitWeight g b J (box n) (fun x => Real.exp (s * siteNorm x)) ≤ exitWeight g b J (box n) (fun _ => 1) +
      ENNReal.ofReal (s * Real.exp (6 * L)) * ((∑' x, ENNReal.ofReal (twoPoint (freeState g b J 0) x)) *
        ∑' z : Site, if z = 0 then 0 else ENNReal.ofReal (J z) * ENNReal.ofReal (Real.exp (2 * siteNorm z))) := by
  classical
  set E := ∑' z : Site, if z = 0 then 0 else ENNReal.ofReal (J z) * ENNReal.ofReal (Real.exp (2 * siteNorm z)) with hE
  have hnL : (n : ℝ) ≤ L := by exact_mod_cast hn
  have h1 (u : Site) (hu : u ∈ box n) :
      ∑' z : Site, (if z ∈ box n then 0 else ENNReal.ofReal (J (u - z)) * ENNReal.ofReal (Real.exp (s * siteNorm z))) ≤
        ∑' z : Site, (if z ∈ box n then 0 else ENNReal.ofReal (J (u - z)) * ENNReal.ofReal 1) + ENNReal.ofReal (s * Real.exp (6 * L)) * E := by
    rw [hE, ← tsum_shift J u, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ box n
    · simp [hz]
    have hzu : z ≠ u := fun h => hz (h ▸ hu)
    simp only [hz, hzu, ite_false]
    rw [mul_left_comm, ← mul_add, ← ENNReal.ofReal_mul (p := s * Real.exp (6 * L)) (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ((exp_le_one_add hs hs1 (siteNorm_nonneg z)).trans ?_)) _
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have h2 : siteNorm z ≤ siteNorm u + siteNorm (u - z) := by
      have h3 := Sources.siteNorm_add_le u (z - u)
      rwa [add_sub_cancel, Sources.siteNorm_sub_comm z u] at h3
    linarith [siteNorm_le_of_mem_box hu]
  calc exitWeight g b J (box n) (fun x => Real.exp (s * siteNorm x))
      ≤ ∑ u ∈ box n, ENNReal.ofReal (twoPoint (boxLaw g b J (box n) 0) u) *
          (∑' z : Site, (if z ∈ box n then 0 else ENNReal.ofReal (J (u - z)) * ENNReal.ofReal 1) + ENNReal.ofReal (s * Real.exp (6 * L)) * E) :=
        sum_le_sum fun u hu => mul_le_mul_right (h1 u hu) _
    _ = exitWeight g b J (box n) (fun _ => 1) +
          (∑ u ∈ box n, ENNReal.ofReal (twoPoint (boxLaw g b J (box n) 0) u)) * (ENNReal.ofReal (s * Real.exp (6 * L)) * E) := by
        simp only [mul_add, sum_add_distrib, sum_mul]
        rfl
    _ ≤ exitWeight g b J (box n) (fun _ => 1) +
          (∑' x, ENNReal.ofReal (twoPoint (freeState g b J 0) x)) * (ENNReal.ofReal (s * Real.exp (6 * L)) * E) := by
        gcongr
        exact (sum_le_sum fun u _ => ENNReal.ofReal_le_ofReal (Sources.pairMoment_boxLaw_le hgb hJ _ 0 u)).trans (ENNReal.sum_le_tsum _)
    _ = _ := by rw [mul_left_comm]

/-- **The test with an exponential weight in a cube of bounded size** (lines 1014–1018). The numbers `L` and `s` depend only on the bounds `C` of the interaction and `X` of the susceptibility. -/
theorem exists_test {C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X) : ∃ L : ℕ, ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ), IsFerroParam g b → IsInteractionKernel J →
      ∑' x, ENNReal.ofReal (twoPoint (freeState g b J 0) x) ≤ ENNReal.ofReal X →
      ∑' z : Site, (if z = 0 then 0 else ENNReal.ofReal (J z) * ENNReal.ofReal (Real.exp (2 * siteNorm z))) ≤ ENNReal.ofReal C →
        ∃ n ≤ L, exitWeight g b J (box n) (fun x => Real.exp (s * siteNorm x)) ≤ ENNReal.ofReal (3 / 4) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * (X * C))
  have hXC : 0 ≤ X * C := mul_nonneg hX hC
  set K := 4 * (Real.exp (6 * L) * (X * C) + 1) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨L, min 1 K⁻¹, lt_min one_pos (inv_pos.2 hK0), min_le_left _ _, fun g b J hgb hJ hχ hE => ?_⟩
  have hprod := mul_le_mul' hχ hE
  rw [← ENNReal.ofReal_mul hX] at hprod
  -- one of the cubes has a small number
  have h1 : ∃ n ∈ range L, exitWeight g b J (box n) (fun _ => 1) ≤ ENNReal.ofReal (1 / 2) := by
    by_contra! h
    have h2 : ∑ n ∈ range L, ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (X * C) :=
      (sum_le_sum fun n hn => (h n hn).le).trans ((sum_exitWeight_le hgb hJ L).trans hprod)
    rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff hXC] at h2
    linarith
  obtain ⟨n, hn, h1⟩ := h1
  have hnL := (mem_range.1 hn).le
  refine ⟨n, hnL, (exitWeight_exp_le hgb hJ (le_min zero_le_one (inv_nonneg.2 hK0.le)) (min_le_left _ _) hnL).trans ?_⟩
  have hs0 : 0 ≤ min 1 K⁻¹ := le_min zero_le_one (inv_nonneg.2 hK0.le)
  calc _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (min 1 K⁻¹ * Real.exp (6 * L)) * ENNReal.ofReal (X * C) := by gcongr
    _ = ENNReal.ofReal (1 / 2 + min 1 K⁻¹ * Real.exp (6 * L) * (X * C)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : min 1 K⁻¹ * (Real.exp (6 * L) * (X * C)) ≤ K⁻¹ * (K / 4) := by
          refine mul_le_mul (min_le_right _ _) ?_ (by positivity) (inv_nonneg.2 hK0.le)
          rw [hK]
          linarith
        have h3 : K⁻¹ * (K / 4) = 1 / 4 := by field_simp
        rw [mul_assoc]
        linarith

end Test

end Phi44Eps.Proofs.FiniteSet
