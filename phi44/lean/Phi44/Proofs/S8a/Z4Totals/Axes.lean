module

public import Phi44.Proofs.S8a.Z4Totals.StiffnessSeries
import Phi44.Proofs.S8a.Z4Totals.AliasBounds
import Phi44.Proofs.S7.Ref.ComplexFactor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Alias symbols along the first coordinate axis

The central stiffness is asymptotic to the square of the coordinate.
The total mass of the other alias weights is at most that square.
These are the small-momentum estimates of paper line 1756.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Z4Totals

@[expose] public def axis (r : ℝ) : Fin 4 → ℝ := Pi.single 0 r

public theorem axis_mem {r : ℝ} (hr : |r| ≤ Real.pi) : axis r ∈ momentumBox := by
  intro i _
  by_cases hi : i = 0
  · simpa only [axis, hi, Pi.single_eq_same, Set.mem_Icc] using abs_le.mp hr
  · simpa only [axis, Pi.single_eq_of_ne hi, Set.mem_Icc] using
      And.intro (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le

public theorem axis_dot (r : ℝ) (x : Site) :
    (∑ j, axis r j * (x j : ℝ)) = r * (x 0 : ℝ) := by
  simp [axis, Pi.single_apply, Finset.sum_ite_eq']

private theorem factor_axis (s : ℕ) [NeZero s] (r : ℝ) :
    aliasF s (axis r) 0 = aliasFactor s (r / s) := by
  unfold aliasF
  rw [Finset.prod_eq_single (0 : Fin 4)]
  · simp [axis, aliasMomentum]
  · intro j _ hj
    simp [axis, Pi.single_eq_of_ne hj, aliasMomentum, aliasFactor]
  · simp

private theorem centered_factor_ge {s : ℕ} [NeZero s] (hs : Odd s) (r : ℝ) :
    1 - r ^ 2 / 2 ≤ aliasF s (axis r) 0 := by
  let k : ℤ := ((s : ℤ) - 1) / 2
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hsI : (0 : ℤ) < s := by exact_mod_cast NeZero.pos s
  have hk : 0 ≤ k := by dsimp [k]; omega
  have hks : k ≤ s := by dsimp [k]; omega
  rw [factor_axis, ← Complex.ofReal_re (r := aliasFactor s (r / s)),
    ← complexAliasFactor_ofReal s hs, complexAliasFactor]
  have he (u : ℕ) :
      Complex.exp (((u : ℂ) - (k : ℂ)) * ((r / s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((((u : ℝ) - (k : ℝ)) * (r / s) : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  change _ ≤ ((s : ℂ)⁻¹ * ∑ u ∈ Finset.range s,
    Complex.exp (((u : ℂ) - (k : ℂ)) * ((r / s : ℝ) : ℂ) * Complex.I)).re
  simp only [he]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.exp_ofReal_mul_I_re]
  have hterm (u : ℕ) (hu : u ∈ Finset.range s) :
      1 - r ^ 2 / 2 ≤ Real.cos (((u : ℝ) - (k : ℝ)) * (r / s)) := by
    have hu' : (u : ℝ) ≤ s := by exact_mod_cast (Finset.mem_range.mp hu).le
    have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have hks' : (k : ℝ) ≤ s := by exact_mod_cast hks
    have hab : |(u : ℝ) - (k : ℝ)| ≤ s := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) u], by linarith⟩
    have hx : |((u : ℝ) - (k : ℝ)) * (r / s)| ≤ |r| := by
      rw [abs_mul, abs_div, abs_of_pos hs₀, ← mul_div_assoc, div_le_iff₀ hs₀, mul_comm |r|]
      exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    simp only [sq_abs] at hsq
    linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := ((u : ℝ) - (k : ℝ)) * (r / s))]
  have hh := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  rwa [inv_mul_eq_div, le_div_iff₀ hs₀, mul_comm]

public theorem noncentral_weight_le {s : ℕ} [NeZero s] (hs : Odd s) (r : ℝ) :
    ∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin s), aliasF s (axis r) k ^ 2 ≤ r ^ 2 := by
  have hsum := aliasF_sq_sum s hs (axis r)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 4 → Fin s))] at hsum
  nlinarith only [hsum, centered_factor_ge hs r, sq_nonneg (aliasF s (axis r) 0 - 1)]

private theorem energy_axis (s : ℕ) [NeZero s] (r : ℝ) :
    energy (axis r) (0 : Fin 4 → Fin s) =
      ((s : ℝ) ^ 2 * (4 * Real.sin (r / (2 * s)) ^ 2)) /
        (1 - (4 * Real.sin (r / (2 * s)) ^ 2) / 64) := by
  have hw : omegaSymbol (aliasMomentum s (axis r) 0) = 4 * Real.sin (r / (2 * s)) ^ 2 := by
    unfold omegaSymbol
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [aliasMomentum, axis, Pi.single_eq_same, Pi.zero_apply, Fin.val_zero,
        Nat.cast_zero, mul_zero, add_zero]
      have h := Real.cos_two_mul_eq_one_sub (r / (2 * (s : ℝ)))
      rw [show 2 * (r / (2 * (s : ℝ))) = r / s by ring] at h
      rw [h]
      ring
    · intro j _ hj
      simp [aliasMomentum, axis, Pi.single_eq_of_ne hj]
    · simp
  rw [energy, hw]

public theorem central_alias_pos_axis {s : ℕ} [NeZero s] {ν t r : ℝ} (hν : 0 < ν)
    (ht : 0 ≤ t) (hr : 0 < r) (hr' : r ≤ Real.pi) :
    0 < aliasA s ν t (axis r) 0 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs₁ : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have harg : r / (2 * (s : ℝ)) < Real.pi := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hr', mul_le_mul_of_nonneg_left hs₁ Real.pi_pos.le, Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (div_pos hr (by positivity)) harg
  have hB : 0 < 1 - (4 * Real.sin (r / (2 * (s : ℝ))) ^ 2) / 64 := by
    linarith only [Real.sin_sq_le_one (r / (2 * (s : ℝ)))]
  rw [aliasA_energy, energy_axis]
  exact add_pos_of_pos_of_nonneg (mul_pos hν (div_pos (by positivity) hB)) ht

public theorem central_energy_limit (s : ℕ) [NeZero s] :
    Tendsto (fun r : ℝ => energy (axis r) (0 : Fin 4 → Fin s) / r ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
  let a := (2 * (s : ℝ))⁻¹
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hp : HasDerivAt (fun r : ℝ => r * a) a 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const a
  have hh := (Real.hasDerivAt_sin ((fun r : ℝ => r * a) 0)).comp 0 hp
  simp only [Function.comp_def, zero_mul, Real.cos_zero, one_mul] at hh
  have hsin : Tendsto (fun r : ℝ => Real.sin (r * a) / r) (𝓝[≠] 0) (𝓝 a) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hh).congr
    intro r
    simp only [slope_def_field, zero_mul, Real.sin_zero, sub_zero]
  have hden : ContinuousAt (fun r : ℝ => 1 - 4 * Real.sin (r * a) ^ 2 / 64) 0 := by fun_prop
  have hden' : Tendsto (fun r : ℝ => 1 - 4 * Real.sin (r * a) ^ 2 / 64) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_mul, Real.sin_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, sub_zero] using
      hden.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := ((hsin.pow 2).const_mul ((s : ℝ) ^ 2 * 4)).div hden' one_ne_zero
  have hnum : (s : ℝ) ^ 2 * 4 * a ^ 2 / 1 = 1 := by dsimp [a]; field_simp; norm_num
  rw [hnum] at hlim
  apply hlim.congr
  intro r
  rw [energy_axis]
  change (s : ℝ) ^ 2 * 4 * (Real.sin (r * a) / r) ^ 2 /
      (1 - 4 * Real.sin (r * a) ^ 2 / 64) = _
  rw [show r * a = r / (2 * s) by rfl]
  ring

private theorem alias_continuous (s : ℕ) [NeZero s] (hs : Odd s) (k : Fin 4 → Fin s) :
    Continuous (fun r => aliasF s (axis r) k) := by
  have hf : Continuous (aliasFactor s) := by
    have he : aliasFactor s = fun p : ℝ => (complexAliasFactor s (p : ℂ)).re := by
      funext p
      rw [complexAliasFactor_ofReal s hs, Complex.ofReal_re]
    rw [he]
    exact Complex.continuous_re.comp ((continuous_iff_continuousAt.mpr fun p =>
      (complexAliasFactor_analytic s p).continuousAt).comp Complex.continuous_ofReal)
  unfold aliasF
  refine continuous_finsetProd _ fun j _ => hf.comp ?_
  unfold aliasMomentum
  by_cases hj : j = 0
  · simp only [axis, hj, Pi.single_eq_same]
    fun_prop
  · simp only [axis, Pi.single_eq_of_ne hj]
    exact continuous_const

public theorem central_weight_at_zero (s : ℕ) [NeZero s] :
    aliasF s (axis 0) 0 = 1 := by simp [factor_axis, aliasFactor]

public theorem central_weight_limit (s : ℕ) [NeZero s] (hs : Odd s) :
    Tendsto (fun r => aliasF s (axis r) 0) (𝓝[≠] 0) (𝓝 1) := by
  rw [← central_weight_at_zero s]
  exact ((alias_continuous s hs 0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds

public theorem central_alias_upper_axis {s : ℕ} [NeZero s] {ν t r : ℝ} (hν : 0 ≤ ν)
    (hν₂ : ν ≤ 2) :
    aliasA s ν t (axis r) 0 ≤ t + 3 * r ^ 2 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hB : 3 / 4 ≤ 1 - (4 * Real.sin (r / (2 * (s : ℝ))) ^ 2) / 64 := by
    have h := Real.sin_sq_le_one (r / (2 * (s : ℝ)))
    linarith only [h]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := r / (2 * (s : ℝ)))) 2
  simp only [sq_abs] at hh
  have hr : (s : ℝ) ^ 2 * (4 * Real.sin (r / (2 * (s : ℝ))) ^ 2) ≤ r ^ 2 := by
    have he : (s : ℝ) ^ 2 * 4 * (r / (2 * (s : ℝ))) ^ 2 = r ^ 2 := by field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (s : ℝ) ^ 2 * 4 by positivity), he]
  have hE : energy (axis r) (0 : Fin 4 → Fin s) ≤ (4 / 3) * r ^ 2 := by
    rw [energy_axis]
    apply (div_le_iff₀ (by linarith only [hB])).mpr
    nlinarith only [hr, mul_le_mul_of_nonneg_left hB (sq_nonneg r)]
  rw [aliasA_energy]
  have h := (mul_le_mul_of_nonneg_left hE hν).trans
    (mul_le_mul_of_nonneg_right hν₂ (show 0 ≤ 4 / 3 * r ^ 2 by positivity))
  linarith only [h, sq_nonneg r]

public theorem axis_d_limit {b : ℕ} [NeZero b] (m : ℕ) (ho : Odd b) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun r => refSymbolD b m ν t (axis r)) (𝓝[≠] 0) (𝓝 (1 + t * tau b m)) := by
  classical
  have ha (k : Fin 4 → Fin (b ^ m)) :
      Continuous (fun r => aliasA (b ^ m) ν t (axis r) k) := by
    have hw : Continuous (fun r => omegaSymbol (aliasMomentum (b ^ m) (axis r) k)) := by
      unfold omegaSymbol
      apply continuous_finsetSum
      intro j _
      unfold aliasMomentum
      by_cases hj : j = 0
      · simp only [axis, hj, Pi.single_eq_same]; fun_prop
      · simp only [axis, Pi.single_eq_of_ne hj]; exact continuous_const
    have hpos (r : ℝ) : 1 - omegaSymbol (aliasMomentum (b ^ m) (axis r) k) / 64 ≠ 0 := by
      have h : omegaSymbol (aliasMomentum (b ^ m) (axis r) k) ≤ 16 := by
        calc
          _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
            linarith only [Real.neg_one_le_cos (aliasMomentum (b ^ m) (axis r) k j)]
          _ = _ := by norm_num
      linarith
    unfold aliasA
    exact (((continuous_const.mul hw).div (continuous_const.sub (hw.div_const _)) hpos).add_const _)
  have hz : (axis 0 : Fin 4 → ℝ) = 0 := by simp [axis]
  have h0 : aliasA (b ^ m) ν t (axis 0) 0 = t := by simp [hz, aliasA, aliasMomentum, omegaSymbol]
  have hF (k : Fin 4 → Fin (b ^ m)) (hk : k ≠ 0) : aliasF (b ^ m) (axis 0) k = 0 := by
    have hh := noncentral_weight_le (s := b ^ m) ho.pow 0
    have hle := Finset.single_le_sum (f := fun k : Fin 4 → Fin (b ^ m) => aliasF (b ^ m) (axis 0) k ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
    have h := hle.trans hh
    simp only [zero_pow (by decide : 2 ≠ 0), sq_nonpos_iff] at h
    exact h
  have hn (k : Fin 4 → Fin (b ^ m)) (hk : k ≠ 0) : aliasA (b ^ m) ν t (axis 0) k ≠ 0 :=
    (zero_lt_one.trans_le (noncentral_alias_ge_one ho.pow (axis_mem (by simp [Real.pi_pos.le])) hν ht hk)).ne'
  have hc : ContinuousAt (fun r => refSymbolD b m ν t (axis r)) 0 := by
    unfold refSymbolD
    refine ((continuousAt_const.mul (ha 0).continuousAt).add ((alias_continuous _ ho.pow 0).continuousAt.pow 2)).add ?_
    let f (k : Fin 4 → Fin (b ^ m)) (r : ℝ) :=
      aliasF (b ^ m) (axis r) k ^ 2 * aliasA (b ^ m) ν t (axis r) 0 /
        aliasA (b ^ m) ν t (axis r) k
    have hf (k : Fin 4 → Fin (b ^ m)) (hk : k ≠ 0) : ContinuousAt (f k) 0 :=
      (((alias_continuous _ ho.pow k).continuousAt.pow 2).mul (ha 0).continuousAt).div
        (ha k).continuousAt (hn k hk)
    have hsum (S : Finset (Fin 4 → Fin (b ^ m))) (hS : ∀ k ∈ S, k ≠ 0) :
        ContinuousAt (fun r => ∑ k ∈ S, f k r) 0 := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | insert k S hk ih =>
        simp only [Finset.sum_insert hk]
        exact (hf k (hS k (Finset.mem_insert_self _ _))).add
          (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))
    exact hsum _ (fun k hk => Finset.ne_of_mem_erase hk)
  have hd : refSymbolD b m ν t (axis 0) = 1 + t * tau b m := by
    have he : (∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin (b ^ m)),
      aliasF (b ^ m) (axis 0) k ^ 2 * aliasA (b ^ m) ν t (axis 0) 0 /
        aliasA (b ^ m) ν t (axis 0) k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [hF k (Finset.ne_of_mem_erase hk)]
    rw [refSymbolD, he, h0, central_weight_at_zero]
    ring
  rw [← hd]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

end Phi44.Proofs.Z4Totals
