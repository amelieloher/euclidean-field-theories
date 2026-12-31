module

public import Phi44.Proofs.S7.Ref.PeriodicPrecision

/-!
# The complex strip for the reference precision

Paper line 669. A centered real representative selects a cleared chart
whose holomorphic quotient agrees locally with the periodic symbol.
-/

open Filter Metric Complex
open scoped Topology

namespace Phi44.Proofs

private theorem centeredReal_phase (a : ℝ) :
    ∃ n : ℤ, |a + (n : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
  let m := ⌊(a + Real.pi) / (2 * Real.pi)⌋
  have hm := Int.floor_le ((a + Real.pi) / (2 * Real.pi))
  have hm' := Int.lt_floor_add_one ((a + Real.pi) / (2 * Real.pi))
  have hlo := (le_div_iff₀ Real.two_pi_pos).mp hm
  have hhi := (div_lt_iff₀ Real.two_pi_pos).mp hm'
  refine ⟨-m, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [Int.cast_neg]
    nlinarith only [hlo]
  · rw [Int.cast_neg]
    nlinarith only [hhi]

/-- A real period shift places each real component in the centered chart. -/
public theorem centeredMomentum (q : Fin 4 → ℂ) :
    ∃ (n : Site) (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) ∧
      ∀ j, ‖q j + (n j : ℂ) * (2 * Real.pi) - (x j : ℂ)‖ = |(q j).im| := by
  choose n hn using fun j : Fin 4 => centeredReal_phase (q j).re
  let x (j : Fin 4) := (q j).re + (n j : ℝ) * (2 * Real.pi)
  refine ⟨n, x, hn, fun j => ?_⟩
  have he : q j + (n j : ℂ) * (2 * Real.pi) - (x j : ℂ) = ((q j).im : ℂ) * I := by
    simp only [x, ofReal_add, ofReal_mul, ofReal_intCast, ofReal_ofNat, add_sub_add_right_eq_sub]
    exact sub_eq_of_eq_add ((Complex.re_add_im (q j)).symm.trans (add_comm _ _))
  rw [he, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

/-- A centered alias is at least half a lattice spacing from either endpoint. -/
public theorem centeredMem_bound {s : ℕ} {k : Site} (hk : k ∈ centredBlock s) (j : Fin 4) :
    2 * (k j).natAbs + 1 ≤ s := by
  have h := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hk j)).2
  rw [Int.abs_eq_natAbs] at h
  omega

/-- On a fixed strip and parameter neighborhood the periodic precision
symbol is jointly holomorphic and uniformly bounded in the block side. -/
public theorem periodicRefPrecision_differentiable_bounded :
    ∃ r > (0 : ℝ), ∀ (s : ℕ) [NeZero s], Odd s →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      ∀ ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (w : ℂ × ℂ × (Fin 4 → ℂ)),
        ‖w.1 - (ν₀ : ℂ)‖ < r → ‖w.2.1 - (t₀ : ℂ)‖ < r →
        (∀ j, |(w.2.2 j).im| < r) →
        DifferentiableAt ℂ (fun u : ℂ × ℂ × (Fin 4 → ℂ) =>
          periodicRefPrecision s τ u.1 u.2.1 u.2.2) w ∧
        ‖periodicRefPrecision s τ w.1 w.2.1 w.2.2‖ ≤ 614400 := by
  obtain ⟨r, hr, hr₁, hlower⟩ := clearedReferenceDenom_uniform_re_ge
  refine ⟨r, hr, ?_⟩
  intro s _ hs τ hτ ν₀ hν₀ t₀ ht₀ w hν ht hq
  obtain ⟨n, x, hx, hxq⟩ := centeredMomentum w.2.2
  let shift (u : ℂ × ℂ × (Fin 4 → ℂ)) : ℂ × ℂ × (Fin 4 → ℂ) :=
    (u.1, u.2.1, fun j => u.2.2 j + (n j : ℂ) * (2 * Real.pi))
  have hshift : Differentiable ℂ shift := by unfold shift; fun_prop
  have hq' (j : Fin 4) : ‖(shift w).2.2 j - (x j : ℂ)‖ < r := by
    rw [show (shift w).2.2 j = w.2.2 j + (n j : ℂ) * (2 * Real.pi) by rfl, hxq]
    exact hq j
  have hlocal (u : ℂ × ℂ × (Fin 4 → ℂ))
      (h1 : ‖u.1 - (ν₀ : ℂ)‖ ≤ r) (h2 : ‖u.2.1 - (t₀ : ℂ)‖ ≤ r)
      (h3 : ∀ j, ‖u.2.2 j - (x j : ℂ)‖ ≤ r) :
      (∀ k ∈ (centredBlock s).erase 0, complexAliasDenominator s u.1 u.2.1 u.2.2 k ≠ 0) ∧
        (1 / 1024 : ℝ) ≤ (clearedReferenceDenom s τ u.1 u.2.1 u.2.2).re := by
    refine ⟨?_, hlower s hs τ hτ x hx u.2.2 h3 ν₀ t₀ hν₀ ht₀ u.1 u.2.1 h1 h2⟩
    intro k hk he
    have hk' := Finset.ne_of_mem_erase hk
    have h := complexAliasDenominator_re_ge hx (fun j => (h3 j).trans hr₁)
      (centeredMem_bound (Finset.mem_of_mem_erase hk)) hk' hν₀ ht₀ (h1.trans hr₁) (h2.trans hr₁)
    rw [he, zero_re] at h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hk'
    have hsum : (k j : ℝ) ^ 2 ≤ ∑ j, (k j : ℝ) ^ 2 := Finset.single_le_sum
      (f := fun i => (k i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact (sq_pos_of_ne_zero (show (k j : ℝ) ≠ 0 by exact_mod_cast hj)).not_ge (hsum.trans h)
  let D (u : ℂ × ℂ × (Fin 4 → ℂ)) := clearedReferenceDenom s τ u.1 u.2.1 u.2.2
  let Z (u : ℂ × ℂ × (Fin 4 → ℂ)) := complexAliasDenominator s u.1 u.2.1 u.2.2 0
  have hDne (u : ℂ × ℂ × (Fin 4 → ℂ)) (h : (1 / 1024 : ℝ) ≤ (D u).re) : D u ≠ 0 := by
    intro hz
    rw [hz, zero_re] at h
    norm_num at h
  have hwloc := hlocal (shift w) hν.le ht.le (fun j => (hq' j).le)
  have hlocalEq (u : ℂ × ℂ × (Fin 4 → ℂ))
      (h1 : ‖u.1 - (ν₀ : ℂ)‖ ≤ r) (h2 : ‖u.2.1 - (t₀ : ℂ)‖ ≤ r)
      (h3 : ∀ j, ‖(shift u).2.2 j - (x j : ℂ)‖ ≤ r) :
      periodicRefPrecision s τ u.1 u.2.1 u.2.2 = Z (shift u) / D (shift u) := by
    obtain ⟨hne, hlo⟩ := hlocal (shift u) h1 h2 h3
    have hneD := hDne (shift u) hlo
    calc
      _ = periodicRefPrecision s τ (shift u).1 (shift u).2.1 (shift u).2.2 :=
        (periodicRefPrecision_translate s τ u.1 u.2.1 u.2.2 n).symm
      _ = _ := periodicRefPrecision_eq_cleared hs τ (shift u).1 (shift u).2.1 (shift u).2.2 hne hneD
  constructor
  · have hnum : DifferentiableAt ℂ Z (shift w) := by
      have hΩ : DifferentiableAt ℂ (fun u : ℂ × ℂ × (Fin 4 → ℂ) =>
          complexScaledOmega s u.2.2 0) (shift w) := by
        unfold complexScaledOmega complexAliasMomentum
        exact DifferentiableAt.fun_sum fun j _ => by fun_prop
      unfold Z complexAliasDenominator
      fun_prop
    have hden : DifferentiableAt ℂ D (shift w) := clearedReferenceDenom_diffAt τ hwloc.1
    have hfun : DifferentiableAt ℂ (fun u => Z (shift u) / D (shift u)) w := by
      simp only [div_eq_mul_inv]
      exact ((hnum.mul (hden.inv (hDne _ hwloc.2))).comp w hshift.differentiableAt)
    have h1 : ∀ᶠ u in nhds w, ‖u.1 - (ν₀ : ℂ)‖ < r :=
      (continuous_fst.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const hν
    have h2 : ∀ᶠ u in nhds w, ‖u.2.1 - (t₀ : ℂ)‖ < r :=
      ((continuous_fst.comp continuous_snd).sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const ht
    have h3 : ∀ᶠ u in nhds w, ∀ j, ‖(shift u).2.2 j - (x j : ℂ)‖ < r := by
      rw [eventually_all]
      intro j
      have hh : Continuous fun u => ‖(shift u).2.2 j - (x j : ℂ)‖ :=
        (((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp hshift.continuous))).sub
          continuous_const).norm
      exact hh.continuousAt.eventually_lt continuousAt_const (hq' j)
    apply hfun.congr_of_eventuallyEq
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    exact hlocalEq u hu1.le hu2.le (fun j => (hu3 j).le)
  · rw [hlocalEq w hν.le ht.le (fun j => (hq' j).le), norm_div]
    have hden : 1 / 1024 ≤ ‖D (shift w)‖ := hwloc.2.trans (re_le_norm _)
    have hnum : ‖Z (shift w)‖ ≤ 600 :=
      complexAliasDenominator_zero_norm_le hx (fun j => (hq' j).le.trans hr₁)
        hν₀ ht₀ (hν.le.trans hr₁) (ht.le.trans hr₁)
    exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans_eq (by norm_num)

end Phi44.Proofs
