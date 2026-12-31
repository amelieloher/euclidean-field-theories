module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.Fnd.Defs
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S8a.Z4Totals.AliasBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Clearing the finite alias denominators

The complex momentum form of the precision and its mass derivative has
a denominator that stays nonzero around the real momentum box, including
at zero mass. This extends the stiffness derivative at the two endpoints
in paper line 1758.
-/

open Complex
open scoped ContDiff

namespace Phi44.Proofs.Z4Totals

private abbrev CM := Fin 4 → ℂ
private abbrev RM := Fin 4 → ℝ
private def embed (q : RM) : CM := fun j => q j
private noncomputable def shifted (q : CM) (v : Site) : CM := fun j => q j + (v j : ℂ) * (2 * Real.pi)

private def periodic (F : CM → ℂ) : Prop := ∀ q v, F (shifted q v) = F q

private noncomputable def aliasC (s : ℕ) (q : CM) (k : Fin 4 → Fin s) : CM :=
  fun i => (q i + 2 * Real.pi * (k i : ℕ)) / s

private theorem aliasC_real (s : ℕ) (q : RM) (k : Fin 4 → Fin s) :
    aliasC s (embed q) k = embed (aliasMomentum s q k) := by
  funext j
  simp [aliasC, embed, aliasMomentum]

private def shiftAlias (s : ℕ) [NeZero s] (v : Site) :
    (Fin 4 → Fin s) ≃ (Fin 4 → Fin s) :=
  Equiv.addRight (fun j => Fin.ofNat s (v j % (s : ℤ)).toNat)

private theorem alias_shift_simple (s : ℕ) [NeZero s] (q : CM) (v : Site)
    (k : Fin 4 → Fin s) :
    ∃ z : Site, aliasC s (shifted q v) k = shifted (aliasC s q (shiftAlias s v k)) z := by
  let z (j : Fin 4) : ℤ := ((k j : ℕ) + v j) / s
  refine ⟨z, funext fun j => ?_⟩
  have hv : ((shiftAlias s v k j : ℕ) : ℤ) = ((k j : ℕ) + v j) % s := by
    simp only [shiftAlias, Equiv.coe_addRight, Pi.add_apply, Fin.val_add, Fin.val_ofNat]
    have hpos : (0 : ℤ) < s := by exact_mod_cast NeZero.pos s
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]
    simp only [Int.emod_emod, Int.add_emod_emod]
  have hh : ((shiftAlias s v k j : ℕ) : ℤ) + (s : ℤ) * z j = (k j : ℕ) + v j := by
    rw [hv]
    exact Int.emod_add_mul_ediv _ _
  have hh' : ((shiftAlias s v k j : ℕ) : ℂ) + (s : ℂ) * (z j : ℂ) =
      (k j : ℕ) + (v j : ℂ) := by exact_mod_cast hh
  unfold aliasC shifted
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s)]
  linear_combination -(2 * Real.pi : ℂ) * hh'

private noncomputable def except {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (k : ι) : ℂ :=
  ∏ l ∈ Finset.univ.erase k, f l

private theorem except_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) (f : ι → ℂ) (k : ι) :
    except (f ∘ e) k = except f (e k) := by
  simp only [except, ← Finset.filter_ne', Finset.prod_filter, ite_not]
  exact Fintype.prod_equiv e _ _ fun l => by simp

private noncomputable def omegaC (p : CM) : ℂ := ∑ j, 2 * (1 - cos (p j))

private theorem omegaC_periodic : periodic omegaC := by
  intro q v
  unfold omegaC
  exact Finset.sum_congr rfl fun j _ => cos_add_int_mul_two_pi (q j) (v j) ▸ rfl

private theorem omegaC_real (q : RM) : omegaC (embed q) = (omegaSymbol q : ℂ) := by
  simp only [omegaC, omegaSymbol, ofReal_sum, ofReal_mul, ofReal_sub, ofReal_ofNat, ofReal_one,
    ofReal_cos, embed]


private noncomputable def baseB (p : CM) : ℂ := 1 - omegaC p / 64

private noncomputable def baseE (s : ℕ) (u t : ℝ) (p : CM) : ℂ :=
  (u : ℂ) * (s : ℂ) ^ 2 * omegaC p + (t : ℂ) * baseB p

private noncomputable def baseF (s : ℕ) (p : CM) : ℂ :=
  ∏ j, referenceChainCenteredFactor s (p j)

private theorem baseB_periodic : periodic baseB := by
  intro q v
  simp only [baseB, omegaC_periodic q v]

private theorem baseE_periodic (s : ℕ) (u t : ℝ) : periodic (baseE s u t) := by
  intro q v
  simp only [baseE, omegaC_periodic q v, baseB_periodic q v]

private theorem baseF_periodic (s : ℕ) : periodic (baseF s) := by
  intro q v
  exact Finset.prod_congr rfl fun j _ => referenceChainCenteredFactor_add_period s _ (v j)

private noncomputable def eigenE (s : ℕ) (u t : ℝ) (q : CM) (k : Fin 4 → Fin s) : ℂ :=
  baseE s u t (aliasC s q k)

private noncomputable def clearedTerm (s : ℕ) (u t : ℝ) (q : CM) (k : Fin 4 → Fin s) : ℂ :=
  baseF s (aliasC s q k) * baseB (aliasC s q k) * except (eigenE s u t q) k

public noncomputable def clearedNumerator (b : ℕ) (m : ℕ) (u t : ℝ) (q : Fin 4 → ℂ) : ℂ :=
  ∏ k, eigenE (b ^ m) u t q k

public noncomputable def clearedDenominator (b : ℕ) (m : ℕ) (u t : ℝ) (q : Fin 4 → ℂ) : ℂ :=
  (tau b m : ℂ) * clearedNumerator b m u t q +
    ∑ k, baseF (b ^ m) (aliasC (b ^ m) q k) * clearedTerm (b ^ m) u t q k

public noncomputable def clearedMassSymbol (b : ℕ) (m : ℕ) (u t : ℝ) (q : Fin 4 → ℂ) : ℂ :=
  (∑ k, clearedTerm (b ^ m) u t q k ^ 2) / clearedDenominator b m u t q ^ 2

private theorem update_eq_shifted (q : CM) (j : Fin 4) :
    Function.update q j (q j + 2 * Real.pi) = shifted q (Pi.single j 1) := by
  funext k
  by_cases h : k = j <;> simp [h, shifted]

private theorem eigenE_translate (s : ℕ) [NeZero s] (u t : ℝ) (q : CM) (v : Site) :
    eigenE s u t (shifted q v) = eigenE s u t q ∘ shiftAlias s v := by
  funext k
  obtain ⟨z, hz⟩ := alias_shift_simple s q v k
  simpa only [eigenE, Function.comp_apply, hz] using baseE_periodic s u t (aliasC s q (shiftAlias s v k)) z

private theorem clearedTerm_translate (s : ℕ) [NeZero s] (u t : ℝ) (q : CM) (v : Site) (k : Fin 4 → Fin s) :
    clearedTerm s u t (shifted q v) k = clearedTerm s u t q (shiftAlias s v k) := by
  obtain ⟨z, hz⟩ := alias_shift_simple s q v k
  simp only [clearedTerm, eigenE_translate s u t q v, except_equiv, hz]
  rw [baseF_periodic s _ z, baseB_periodic _ z]

private theorem clearedDenominator_translate (b : ℕ) [NeZero b] (m : ℕ) (u t : ℝ) (q : CM) (v : Site) :
    clearedDenominator b m u t (shifted q v) = clearedDenominator b m u t q := by
  unfold clearedDenominator clearedNumerator
  congr 1
  · congr 1
    rw [eigenE_translate]
    exact (shiftAlias (b ^ m) v).prod_comp (eigenE (b ^ m) u t q)
  · refine Fintype.sum_equiv (shiftAlias (b ^ m) v) _ _ fun k => ?_
    obtain ⟨z, hz⟩ := alias_shift_simple (b ^ m) q v k
    simp only [clearedTerm_translate, hz]
    rw [baseF_periodic _ _ z]

public theorem clearedDenominator_int_periodic (b : ℕ) [NeZero b] (m : ℕ)
    (u t : ℝ) (q : Fin 4 → ℂ) (v : Site) :
    clearedDenominator b m u t (fun j => q j + (v j : ℂ) * (2 * Real.pi)) =
      clearedDenominator b m u t q :=
  clearedDenominator_translate b m u t q v

public theorem clearedMassSymbol_periodic (b : ℕ) [NeZero b] (m : ℕ) (u t : ℝ) (q : Fin 4 → ℂ) (j : Fin 4) :
    clearedMassSymbol b m u t (Function.update q j (q j + 2 * Real.pi)) =
      clearedMassSymbol b m u t q := by
  rw [update_eq_shifted, clearedMassSymbol, clearedMassSymbol, clearedDenominator_translate]
  congr 1
  refine Fintype.sum_equiv (shiftAlias (b ^ m) (Pi.single j 1)) _ _ fun k => ?_
  simp only [clearedTerm_translate]

private theorem baseB_real (q : RM) :
    baseB (embed q) = ((1 - omegaSymbol q / 64 : ℝ) : ℂ) := by
  simp only [baseB, omegaC_real, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]

private theorem baseF_real (s : ℕ) [NeZero s] (hs : Odd s) (q : RM) :
    baseF s (embed q) = ∏ j, (aliasFactor s (q j) : ℂ) := by
  simp only [baseF, embed, referenceChainCenteredFactor_ofReal s hs]

private theorem smooth_pos (q : RM) : 0 < 1 - omegaSymbol q / 64 := by
  have hh : omegaSymbol q ≤ 16 := calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by linarith [Real.neg_one_le_cos (q j)]
    _ = _ := by norm_num
  linarith only [hh]

private theorem eigenE_real (s : ℕ) (u t : ℝ) (q : RM) (k : Fin 4 → Fin s) :
    eigenE s u t (embed q) k =
      (((1 - omegaSymbol (aliasMomentum s q k) / 64) * aliasA s u t q k : ℝ) : ℂ) := by
  rw [eigenE, aliasC_real, baseE, omegaC_real, baseB_real]
  simp only [← ofReal_mul, ← ofReal_add, ← ofReal_pow, ← ofReal_natCast]
  congr 1
  unfold aliasA
  rw [mul_add, mul_div_cancel₀ _ (smooth_pos (aliasMomentum s q k)).ne', mul_comm t]

private theorem formB_real (s : ℕ) (q : RM) (k : Fin 4 → Fin s) :
    baseB (aliasC s (embed q) k) = ((1 - omegaSymbol (aliasMomentum s q k) / 64 : ℝ) : ℂ) := by
  rw [aliasC_real, baseB_real]

private theorem formF_real (s : ℕ) [NeZero s] (hs : Odd s) (q : RM) (k : Fin 4 → Fin s) :
    baseF s (aliasC s (embed q) k) = (aliasF s q k : ℂ) := by
  rw [aliasC_real, baseF_real s hs, aliasF, ofReal_prod]

private theorem e_real_nonneg (s : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (q : RM)
    (k : Fin 4 → Fin s) :
    0 ≤ (1 - omegaSymbol (aliasMomentum s q k) / 64) * aliasA s u t q k := by
  have hw : 0 ≤ omegaSymbol (aliasMomentum s q k) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hB := smooth_pos (aliasMomentum s q k)
  exact mul_nonneg hB.le (add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg hu (sq_nonneg _)) hw) hB.le) ht)

public theorem clearedDenominator_ne (b : ℕ) [NeZero b] (ho : Odd b) (m : ℕ) {u t : ℝ}
    (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    clearedDenominator b m u t (fun j => (q j : ℂ)) ≠ 0 := by
  classical
  let s := b ^ m
  let E (k : Fin 4 → Fin s) := (1 - omegaSymbol (aliasMomentum s q k) / 64) * aliasA s u t q k
  let W (k : Fin 4 → Fin s) := aliasF s q k ^ 2 * (1 - omegaSymbol (aliasMomentum s q k) / 64) *
    ∏ j ∈ Finset.univ.erase k, E j
  have hE (k : Fin 4 → Fin s) : 0 ≤ E k := e_real_nonneg s (by linarith only [hu.1]) ht.1 q k
  have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have hW (k : Fin 4 → Fin s) : 0 ≤ W k :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (smooth_pos _).le) (Finset.prod_nonneg fun j _ => hE j)
  have hc : 0 < W 0 := by
    have hF : 0 < aliasF s q 0 ^ 2 := by
      unfold aliasF
      apply sq_pos_of_ne_zero
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      simp only [aliasMomentum, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
      exact abs_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (aliasFactor_central_abs_ge (abs_le.mpr (hq j (Set.mem_univ _)))))
    exact mul_pos (mul_pos hF (smooth_pos _))
      (Finset.prod_pos fun k hk => mul_pos (smooth_pos _)
        (zero_lt_one.trans_le (noncentral_alias_ge_one ho.pow hq hu ht (Finset.ne_of_mem_erase hk))))
  have hw : 0 < ∑ k, W k := hc.trans_le (Finset.single_le_sum (fun j _ => hW j) (Finset.mem_univ _))
  have H : clearedDenominator b m u t (embed q) = ((tau b m * ∏ k, E k) + ∑ k, W k : ℝ) := by
    unfold clearedDenominator clearedNumerator clearedTerm except
    push_cast
    simp only [formF_real _ ho.pow, formB_real, eigenE_real, E, W, ofReal_mul, ofReal_pow,
      ofReal_sub, ofReal_div, ofReal_ofNat, ofReal_one]
    rw [add_right_inj]
    exact Finset.sum_congr rfl fun _ _ => by
      dsimp only [s]
      push_cast
      ring
  change clearedDenominator b m u t (embed q) ≠ 0
  rw [H]
  exact ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (mul_nonneg hτ (Finset.prod_nonneg fun k _ => hE k)) hw).ne'


private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p j)))

private theorem omega_le (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num

private theorem omega_pos_on_box {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (h0 : q ≠ 0) :
    0 < omegaSymbol q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
  have hc : Real.cos (q j) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun he => hj ?_
    have h := hq j (Set.mem_univ _)
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1, Real.pi_pos])
      (by linarith [h.2, Real.pi_pos])).mp he
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le
    (Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
      (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q i))))
      (Finset.mem_univ j))

private theorem omega_pos_alias {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hω : 0 < omegaSymbol q) (k : Fin 4 → Fin s) :
    0 < omegaSymbol (aliasMomentum s q k) := by
  by_contra! h
  have he : omegaSymbol (aliasMomentum s q k) = 0 := le_antisymm h (omega_nonneg _)
  have hc (j : Fin 4) : Real.cos (aliasMomentum s q k j) = 1 := by
    have hh := Finset.single_le_sum
      (f := fun i => 2 * (1 - Real.cos (aliasMomentum s q k i)))
      (fun i _ => mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.cos_le_one (aliasMomentum s q k i))))
      (Finset.mem_univ j)
    change _ ≤ omegaSymbol (aliasMomentum s q k) at hh
    linarith only [he, hh, Real.cos_le_one (aliasMomentum s q k j)]
  have hcq (j : Fin 4) : Real.cos (q j) = 1 := by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (hc j)
    have ha : (s : ℝ) * aliasMomentum s q k j = q j + (k j : ℕ) * (2 * Real.pi) := by
      unfold aliasMomentum
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s)]
    rw [← hn] at ha
    rw [← Real.cos_add_nat_mul_two_pi (q j) (k j : ℕ), ← ha]
    rw [show (s : ℝ) * (n * (2 * Real.pi)) = ((s : ℤ) * n : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_int_mul_two_pi _
  simp [omegaSymbol, hcq] at hω

private theorem aliasA_pos {s : ℕ} [NeZero s] {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q)
    (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k := by
  have hB : 0 < 1 - omegaSymbol (aliasMomentum s q k) / 64 := by linarith [omega_le (aliasMomentum s q k)]
  unfold aliasA
  exact add_pos_of_pos_of_nonneg
    (div_pos (mul_pos (mul_pos hν (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos s))))
      (omega_pos_alias hω k)) hB) ht

private theorem alias_eigen_pos (s : ℕ) [NeZero s] {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t)
    {q : RM} (hq : q ∈ momentumBox) (hq0 : q ≠ 0) (k : Fin 4 → Fin s) :
    0 < aliasA s u t q k := aliasA_pos hu ht (omega_pos_on_box hq hq0) k

private theorem refSymbol_pos_of_all {b : ℕ} [NeZero b] (m : ℕ) {u t : ℝ} {q : RM}
    (hq : q ∈ momentumBox) (hA : ∀ k, 0 < aliasA (b ^ m) u t q k) :
    0 < refSymbol b m u t q := by
  have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have h0 : 0 < aliasF (b ^ m) q 0 ^ 2 := by
    unfold aliasF
    apply sq_pos_of_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [aliasMomentum, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
    exact abs_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (aliasFactor_central_abs_ge (abs_le.mpr (hq j (Set.mem_univ _)))))
  exact add_pos_of_nonneg_of_pos hτ ((div_pos h0 (hA 0)).trans_le
    (Finset.single_le_sum (f := fun k => aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) u t q k)
      (fun k _ => div_nonneg (sq_nonneg _) (hA k).le) (Finset.mem_univ _)))

private theorem scaled_terms {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ) (u t : ℝ) (q : RM)
    (hA : ∀ k, aliasA (b ^ m) u t q k ≠ 0) :
    (∀ k, clearedTerm (b ^ m) u t (embed q) k =
      (aliasF (b ^ m) q k / aliasA (b ^ m) u t q k : ℝ) * clearedNumerator b m u t (embed q)) ∧
    clearedDenominator b m u t (embed q) = (refSymbol b m u t q : ℂ) * clearedNumerator b m u t (embed q) ∧
    clearedNumerator b m u t (embed q) ≠ 0 := by
  classical
  have hterm (k : Fin 4 → Fin (b ^ m)) :
      clearedTerm (b ^ m) u t (embed q) k =
        (aliasF (b ^ m) q k / aliasA (b ^ m) u t q k : ℝ) * clearedNumerator b m u t (embed q) := by
    unfold clearedNumerator clearedTerm
    rw [← Finset.mul_prod_erase _ (eigenE (b ^ m) u t (embed q)) (Finset.mem_univ k)]
    rw [formF_real _ ho.pow, formB_real, eigenE_real, ofReal_div, ofReal_mul]
    change _ = _ * (_ * except _ k)
    field_simp [ofReal_ne_zero.mpr (hA k)]
  refine ⟨hterm, ?_, ?_⟩
  · rw [clearedDenominator, refSymbol, ofReal_add, add_mul, ofReal_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hterm, formF_real _ ho.pow]
    push_cast
    ring
  · unfold clearedNumerator
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    rw [eigenE_real, ofReal_ne_zero]
    exact mul_ne_zero (smooth_pos _).ne' (hA k)

public theorem cleared_precision_real {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ) {u t : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq0 : q ≠ 0) :
    (clearedNumerator b m u t (fun j => (q j : ℂ)) /
      clearedDenominator b m u t (fun j => (q j : ℂ))).re = (refSymbol b m u t q)⁻¹ := by
  obtain ⟨_, hD, hN⟩ := scaled_terms ho m u t q fun k => (alias_eigen_pos _ hu ht hq hq0 k).ne'
  change (clearedNumerator b m u t (embed q) / clearedDenominator b m u t (embed q)).re = _
  rw [hD, div_mul_cancel_right₀ hN, ← ofReal_inv, ofReal_re]

public theorem cleared_precision_mass_deriv {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ) {u t : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq0 : q ≠ 0) :
    HasDerivAt (fun v => (refSymbol b m u v q)⁻¹)
      (clearedMassSymbol b m u t (fun j => (q j : ℂ))).re t := by
  have hA (k : Fin 4 → Fin (b ^ m)) := alias_eigen_pos _ hu ht hq hq0 k
  have hP := refSymbol_pos_of_all m hq hA
  obtain ⟨hterm, hD, hN⟩ := scaled_terms ho m u t q fun k => (hA k).ne'
  have he : clearedMassSymbol b m u t (embed q) =
      (((∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) u t q k ^ 2) /
        refSymbol b m u t q ^ 2 : ℝ) : ℂ) := by
    unfold clearedMassSymbol
    rw [hD]
    simp_rw [hterm, mul_pow, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (pow_ne_zero _ hN)]
    push_cast
    simp_rw [div_pow]
  have hcov : HasDerivAt (fun v => refSymbol b m u v q)
      (-(∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) u t q k ^ 2)) t := by
    unfold refSymbol
    rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro k _
    have ha : HasDerivAt (fun v => aliasA (b ^ m) u v q k) 1 t :=
      (hasDerivAt_id t).const_add _
    convert (hasDerivAt_const t (aliasF (b ^ m) q k ^ 2)).div ha (hA k).ne' using 1
    ring
  change HasDerivAt ((fun v => refSymbol b m u v q)⁻¹) (clearedMassSymbol b m u t (embed q)).re t
  rw [he, ofReal_re]
  simpa only [neg_neg] using hcov.inv hP.ne'


private theorem baseF_diff (s : ℕ) : Differentiable ℂ (baseF s) := by
  unfold baseF referenceChainCenteredFactor
  fun_prop

private theorem baseF_smooth (s : ℕ) : ContDiff ℝ 1 (baseF s) := by
  have H : ContDiff ℂ 1 (baseF s) := by unfold baseF referenceChainCenteredFactor; fun_prop
  exact H.restrict_scalars ℝ

private theorem omegaC_smooth : ContDiff ℝ 1 omegaC := by
  have H : ContDiff ℂ 1 omegaC := by unfold omegaC; fun_prop
  exact H.restrict_scalars ℝ

private theorem aliasC_smooth (s : ℕ) (k : Fin 4 → Fin s) : ContDiff ℝ 1 (fun q => aliasC s q k) := by
  have H : ContDiff ℂ 1 (fun q => aliasC s q k) := by unfold aliasC; fun_prop
  exact H.restrict_scalars ℝ

private theorem smooth_functions (b m : ℕ) :
    ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => clearedNumerator b m p.1.1 p.1.2 p.2) ∧
    ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => clearedDenominator b m p.1.1 p.1.2 p.2) ∧
    ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => ∑ k, clearedTerm (b ^ m) p.1.1 p.1.2 p.2 k ^ 2) := by
  have ha (k : Fin 4 → Fin (b ^ m)) :
      ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => aliasC (b ^ m) p.2 k) :=
    (aliasC_smooth _ _).comp contDiff_snd
  have hw (k : Fin 4 → Fin (b ^ m)) :
      ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => omegaC (aliasC (b ^ m) p.2 k)) :=
    omegaC_smooth.comp (ha k)
  have hcast : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
  have hfst : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => (p.1.1 : ℂ)) :=
    hcast.comp (contDiff_fst.comp contDiff_fst)
  have hsnd : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => (p.1.2 : ℂ)) :=
    hcast.comp (contDiff_snd.comp contDiff_fst)
  have he (k : Fin 4 → Fin (b ^ m)) :
      ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => eigenE (b ^ m) p.1.1 p.1.2 p.2 k) := by
    unfold eigenE baseE baseB
    fun_prop (disch := assumption)
  have hf (k : Fin 4 → Fin (b ^ m)) :
      ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => baseF (b ^ m) (aliasC (b ^ m) p.2 k)) :=
    (baseF_smooth _).comp (ha k)
  have hj (k : Fin 4 → Fin (b ^ m)) :
      ContDiff ℝ 1 (fun p : (ℝ × ℝ) × CM => clearedTerm (b ^ m) p.1.1 p.1.2 p.2 k) := by
    unfold clearedTerm except baseB
    fun_prop (disch := assumption)
  unfold clearedNumerator clearedDenominator
  constructor
  · fun_prop (disch := assumption)
  constructor
  · unfold clearedNumerator
    fun_prop (disch := assumption)
  · fun_prop (disch := assumption)

public theorem clearedDenominator_smooth (b m : ℕ) :
    ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (Fin 4 → ℂ) => clearedDenominator b m p.1.1 p.1.2 p.2) :=
  (smooth_functions b m).2.1

public theorem clearedPrecision_smooth (b m : ℕ) (p : (ℝ × ℝ) × (Fin 4 → ℂ))
    (hp : clearedDenominator b m p.1.1 p.1.2 p.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × (Fin 4 → ℂ) =>
      clearedNumerator b m p.1.1 p.1.2 p.2 / clearedDenominator b m p.1.1 p.1.2 p.2) p := by
  simp only [div_eq_mul_inv]
  exact (smooth_functions b m).1.contDiffAt.mul ((smooth_functions b m).2.1.contDiffAt.fun_inv hp)

public theorem clearedMass_smooth (b m : ℕ) (p : (ℝ × ℝ) × (Fin 4 → ℂ))
    (hp : clearedDenominator b m p.1.1 p.1.2 p.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × (Fin 4 → ℂ) => clearedMassSymbol b m p.1.1 p.1.2 p.2) p := by
  simp only [clearedMassSymbol, div_eq_mul_inv]
  exact (smooth_functions b m).2.2.contDiffAt.mul
    (((smooth_functions b m).2.1.contDiffAt.pow 2).fun_inv (pow_ne_zero _ hp))

public theorem clearedMass_holomorphic (b m : ℕ) (u t : ℝ) (q : Fin 4 → ℂ)
    (hq : clearedDenominator b m u t q ≠ 0) :
    DifferentiableAt ℂ (clearedMassSymbol b m u t) q := by
  have ha (k : Fin 4 → Fin (b ^ m)) : Differentiable ℂ (fun q => aliasC (b ^ m) q k) := by unfold aliasC; fun_prop
  have hw : Differentiable ℂ omegaC := by unfold omegaC; fun_prop
  have hE (k : Fin 4 → Fin (b ^ m)) : Differentiable ℂ (fun q => eigenE (b ^ m) u t q k) := by
    unfold eigenE baseE baseB
    fun_prop (disch := assumption)
  have hF (k : Fin 4 → Fin (b ^ m)) : Differentiable ℂ (fun q => baseF (b ^ m) (aliasC (b ^ m) q k)) :=
    (baseF_diff _).comp (ha k)
  have hJ (k : Fin 4 → Fin (b ^ m)) : Differentiable ℂ (fun q => clearedTerm (b ^ m) u t q k) := by
    unfold clearedTerm except baseB
    fun_prop (disch := assumption)
  have hD : Differentiable ℂ (clearedDenominator b m u t) := by
    unfold clearedDenominator clearedNumerator
    fun_prop (disch := assumption)
  have hN : Differentiable ℂ (fun q => ∑ k, clearedTerm (b ^ m) u t q k ^ 2) := by
    fun_prop (disch := assumption)
  change DifferentiableAt ℂ (fun q => (∑ k, clearedTerm (b ^ m) u t q k ^ 2) /
    clearedDenominator b m u t q ^ 2) q
  have hD' : DifferentiableAt ℂ (fun z => clearedDenominator b m u t z ^ 2) q :=
    hD.differentiableAt.fun_pow 2
  simpa only [div_eq_mul_inv] using hN.differentiableAt.fun_mul (hD'.fun_inv (pow_ne_zero _ hq))

end Phi44.Proofs.Z4Totals
