module

public import Phi44.Proofs.S8a.Symbols.Dispersion
public import Phi44.Proofs.S7.Ref.AliasReindex
import Phi44.Proofs.S7.Ref.RealSymbol

/-!
# Centered alias indices and their bounds

A signed representative of each alias gives the distances to the
multiples of the block side used in paper lines 1723–1725.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs.Symbols

/-- Reindex the aliases by the centered block. -/
@[expose] public def signedIndex (s : ℕ) [NeZero s] (hs : Odd s) :
    (Fin 4 → Fin s) ≃ {k : Site // k ∈ centredBlock s} :=
  (Equiv.piCongrRight fun _ : Fin 4 => (ZMod.finEquiv s).toEquiv).trans
    (centeredAliasEquiv s hs).symm

public theorem signedIndex_residue {s : ℕ} [NeZero s] (hs : Odd s)
    (k : Fin 4 → Fin s) (j : Fin 4) :
    ((signedIndex s hs k).val j : ZMod s) = (k j : ℕ) := by
  have he := congrFun ((centeredAliasEquiv s hs).apply_symm_apply
    ((Equiv.piCongrRight fun _ : Fin 4 => (ZMod.finEquiv s).toEquiv) k)) j
  rw [centeredAliasEquiv_apply] at he
  apply he.trans
  change ZMod.finEquiv s (k j) = _
  cases s with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ s =>
    change k j = _
    exact (Fin.cast_val_eq_self (k j)).symm

public theorem signedIndex_zero {s : ℕ} [NeZero s] (hs : Odd s) :
    (signedIndex s hs 0).val = 0 := by
  funext j
  change (((ZMod.finEquiv s) (0 : Fin s)).valMinAbs : ℤ) = 0
  rw [map_zero, ZMod.valMinAbs_zero]

public theorem signedIndex_bound {s : ℕ} [NeZero s] (hs : Odd s)
    (k : Fin 4 → Fin s) (j : Fin 4) :
    2 * ((signedIndex s hs k).val j).natAbs + 1 ≤ s := by
  have hj := (Fintype.mem_piFinset.mp (signedIndex s hs k).property) j
  have h := (Finset.mem_filter.mp hj).2
  rw [Int.abs_eq_natAbs] at h
  omega

public theorem signedIndex_nonzero {s : ℕ} [NeZero s] (hs : Odd s)
    {k : Fin 4 → Fin s} (hk : k ≠ 0) : (signedIndex s hs k).val ≠ 0 :=
  fun h => hk ((signedIndex s hs).injective (Subtype.ext (h.trans (signedIndex_zero hs).symm)))

public theorem smoothing_pos (p : Fin 4 → ℝ) : 0 < 1 - omegaSymbol p / 64 := by
  linarith only [omega_le_sixteen p]

public theorem signed_complexWeight {s : ℕ} [NeZero s] (hs : Odd s)
    (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    complexAliasWeight s (fun j => (q j : ℂ)) (signedIndex s hs k).val = (aliasF s q k : ℂ) := by
  let a : Site := fun i => ((k i : ℕ) : ℤ)
  have he := complexAlias_congr (fun j => (q j : ℂ)) 0 0
    (k := (signedIndex s hs k).val) (l := a) (fun j => by
      simpa only [a, Int.cast_natCast] using signedIndex_residue hs k j)
  rw [he.2.1]
  simp only [complexAliasWeight, aliasF, ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hp : complexAliasMomentum s (fun j => (q j : ℂ)) a j = (aliasMomentum s q k j : ℂ) := by
    simp only [a, complexAliasMomentum, aliasMomentum, ofReal_div, ofReal_add,
      ofReal_mul, ofReal_ofNat, ofReal_natCast, Int.cast_natCast]
    congr 1
    ring
  rw [hp, complexAliasFactor_ofReal s hs]

public theorem signed_complexDenom {s : ℕ} [NeZero s] (hs : Odd s)
    (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    complexAliasDenominator s ν t (fun j => (q j : ℂ)) (signedIndex s hs k).val =
      (((1 - omegaSymbol (aliasMomentum s q k) / 64) * aliasA s ν t q k : ℝ) : ℂ) := by
  let a : Site := fun j => ((k j : ℕ) : ℤ)
  have he := complexAlias_congr (fun j => (q j : ℂ)) ν t
    (k := (signedIndex s hs k).val) (l := a) (fun j => by
      simpa only [a, Int.cast_natCast] using signedIndex_residue hs k j)
  rw [he.2.2, complexAliasDenominator, complexScaledOmega_ofReal]
  have hm : (fun j => (q j + (a j : ℝ) * (2 * Real.pi)) / s) = aliasMomentum s q k := by
    funext j
    rw [aliasMomentum]
    simp only [a, Int.cast_natCast, mul_comm (((k j : ℕ) : ℝ))]
  rw [hm]
  simp only [← ofReal_natCast, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div,
    ← ofReal_sub, ← ofReal_add]
  apply congrArg Complex.ofReal
  let w := omegaSymbol (aliasMomentum s q k)
  change (ν - t / (64 * (s : ℝ) ^ 2)) * ((s : ℝ) ^ 2 * w) + t =
    (1 - w / 64) * (ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t)
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ (smoothing_pos _).ne']
  have hs₀ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  field_simp [hs₀]
  ring

public theorem noncentral_alias_lower {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {k : Fin 4 → Fin s} (hk : k ≠ 0) :
    ∑ j, ((signedIndex s hs k).val j : ℝ) ^ 2 ≤ aliasA s ν t q k := by
  let x := signedIndex s hs k
  have h := complexAliasDenominator_re_ge (q := fun j => (q j : ℂ))
    (ν := (ν : ℂ)) (t := (t : ℂ)) (fun j => abs_le.mpr (hq j (Set.mem_univ _)))
    (fun j => by norm_num) (signedIndex_bound hs k) (signedIndex_nonzero hs hk)
    hν ht (by norm_num) (by norm_num)
  rw [signed_complexDenom hs ν t q k, ofReal_re] at h
  have ha : 0 ≤ aliasA s ν t q k := by
    rw [aliasA_affine]
    exact add_nonneg (mul_nonneg (by linarith only [hν.1]) (stiffness_nonneg _ _ _)) ht.1
  exact h.trans (mul_le_of_le_one_left ha (by linarith only [omega_nonneg (aliasMomentum s q k)]))

public theorem signed_sq_ge_one {k : Site} (hk : k ≠ 0) :
    1 ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 : ℝ) ≤ |(k j : ℝ)| by exact_mod_cast Int.one_le_abs hj) 2
  rw [one_pow, sq_abs] at h
  exact h.trans (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ _))

private theorem dispersion_sine (x : ℝ) : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith only [h, Real.sin_sq_add_cos_sq (x / 2)]

public theorem central_alias_upper {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aliasA s ν t q 0 ≤ 200 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hw : (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q 0) ≤ 64 := by
    rw [omegaSymbol, Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Fin 4, (16 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [dispersion_sine]
        simp only [aliasMomentum, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
        have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := q j / s / 2)) hs.le
        have h2 : (s : ℝ) * |q j / s / 2| = |q j| / 2 := by
          rw [div_right_comm, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne', abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h2] at h1
        have h3 : (s : ℝ) * |Real.sin (q j / s / 2)| ≤ 2 := by
          have hab := abs_le.mpr (hq j (Set.mem_univ _))
          linarith only [h1, hab, Real.pi_le_four]
        have h4 := pow_le_pow_left₀ (mul_nonneg hs.le (abs_nonneg _)) h3 2
        rw [mul_pow, sq_abs] at h4
        nlinarith only [h4]
      _ = _ := by norm_num
  have hB : 3 / 4 ≤ 1 - omegaSymbol (aliasMomentum s q 0) / 64 := by
    linarith only [omega_le_sixteen (aliasMomentum s q 0)]
  have hw₀ : 0 ≤ (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q 0) :=
    mul_nonneg (sq_nonneg _) (omega_nonneg _)
  have hνw : ν * ((s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q 0)) ≤ 128 := by
    linarith only [mul_le_mul_of_nonneg_right hν.2 hw₀, hw]
  unfold aliasA
  rw [mul_assoc]
  have hdiv : ν * ((s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q 0)) /
      (1 - omegaSymbol (aliasMomentum s q 0) / 64) ≤ 199 := by
    apply (div_le_iff₀ (smoothing_pos _)).mpr
    linarith only [hνw, hB]
  linarith only [hdiv, ht.2]

public theorem central_filter_sq_lower {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) : (1 / 256 : ℝ) ≤ aliasF s q 0 ^ 2 := by
  have h : (1 / 16 : ℝ) ≤ |aliasF s q 0| := by
    unfold aliasF
    rw [Finset.abs_prod]
    calc
      _ = ∏ _ : Fin 4, (1 / 2 : ℝ) := by norm_num
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
        intro j _
        simp only [aliasMomentum, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
        exact aliasFactor_central_abs_ge (abs_le.mpr (hq j (Set.mem_univ _)))
  have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 16 by norm_num) h 2
  norm_num [sq_abs] at hh ⊢
  exact hh

end Phi44.Proofs.Symbols
