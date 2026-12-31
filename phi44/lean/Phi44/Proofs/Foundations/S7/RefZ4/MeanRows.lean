module

public import Phi44.Defs.S7.ReferenceZ4
public import Phi44.Defs.Fnd.Defs
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Fourier symbols of rows of the multi-step conditional mean. -/

open MeasureTheory Complex

namespace Phi44.Proofs

private noncomputable def plane (q : Fin 4 → ℝ) (x : Site) : ℂ :=
  exp (momentumDot q x * I)

private theorem plane_to_alias_phase (b : ℕ) [NeZero b] (q : Fin 4 → ℝ) (k : Fin 4 → Fin b)
    (x y : Site) :
    plane (aliasMomentum b q k) x * plane q (-y) =
      exp ((∑ j, aliasMomentum b q k j * ((x j : ℝ) - b * (y j : ℝ)) : ℝ) * I) := by
  let p := aliasMomentum b q k
  let w : ℤ := ∑ j, (k j : ℕ) * y j
  have hp (j) : p j * (b : ℝ) = q j + 2 * Real.pi * (k j : ℕ) := by
    unfold p aliasMomentum
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne b))]
  have he : momentumDot p x + momentumDot q (-y) =
      (∑ j, p j * ((x j : ℝ) - b * (y j : ℝ))) + (w : ℝ) * (2 * Real.pi) := by
    unfold momentumDot w
    push_cast
    simp only [Pi.neg_apply, Int.cast_neg, mul_neg, ← Finset.sum_add_distrib, Finset.sum_mul, mul_sub]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hp j]
    ring
  unfold plane
  rw [← exp_add, ← add_mul, ← ofReal_add, he]
  push_cast
  have h :
      (((∑ j, (p j : ℂ) * ((x j : ℂ) - b * (y j : ℂ))) + (w : ℂ) * (2 * Real.pi)) * I) =
      (∑ j, (p j : ℂ) * ((x j : ℂ) - b * (y j : ℂ))) * I + (w : ℂ) * (2 * Real.pi * I) := by ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The row of the folded multiplier in formula (617) of the paper. -/
@[expose] public noncomputable def referenceChainMeanRow (b : ℕ) [NeZero b] (i m : ℕ)
    (ν t : ℝ) (x : Site) (q : Fin 4 → ℝ) : ℂ :=
  ((b : ℂ) ^ (m - i))⁻¹ ^ 3 * ∑ k : Fin 4 → Fin (b ^ (m - i)),
    (condMeanSymbol b i m ν t q k : ℂ) * exp (momentumDot (aliasMomentum (b ^ (m - i)) q k) x * I)

private theorem box_eq : momentumBox = brillouinZone := by
  rw [momentumBox, brillouinZone, Set.pi_univ_Icc]

/-- The real part of the Fourier coefficient is the lattice kernel. -/
public theorem referenceChain_meanRowCoeff (b : ℕ) [NeZero b] (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
    (fourierCoeff4 (referenceChainMeanRow b i m ν t x) (-y)).re = condMeanZ4 b i m ν t x y := by
  let s := b ^ (m - i)
  let P (k : Fin 4 → Fin s) (q : Fin 4 → ℝ) : ℝ :=
    ∑ j, aliasMomentum s q k j * ((x j : ℝ) - s * (y j : ℝ))
  have he (q : Fin 4 → ℝ) :
      referenceChainMeanRow b i m ν t x q * plane q (-y) =
        ((b : ℂ) ^ (m - i))⁻¹ ^ 3 * ∑ k : Fin 4 → Fin s,
          (condMeanSymbol b i m ν t q k : ℂ) * exp (P k q * I) := by
    change (((b : ℂ) ^ (m - i))⁻¹ ^ 3 * ∑ k : Fin 4 → Fin s,
      (condMeanSymbol b i m ν t q k : ℂ) * plane (aliasMomentum s q k) x) * plane q (-y) = _
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, plane_to_alias_phase]
  have hi' : IntegrableOn (fun q => ∑ k : Fin 4 → Fin s,
      (condMeanSymbol b i m ν t q k : ℂ) * exp (P k q * I)) momentumBox := by
    refine integrable_finsetSum _ fun k _ => ?_
    have hm : Measurable (fun q => exp (P k q * I)) := by unfold P aliasMomentum; fun_prop
    have hc : IntegrableOn (fun q => (condMeanSymbol b i m ν t q k : ℂ)) momentumBox :=
      ((referenceChainSymbolsIntegrable b m hν ht).2.2.2.2 i hi k).ofReal
    exact hc.mul_bdd (c := 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le)
  unfold fourierCoeff4 condMeanZ4
  rw [← box_eq]
  change (((2 * Real.pi)⁻¹ ^ 4 : ℝ) *
    ∫ q in momentumBox, referenceChainMeanRow b i m ν t x q * plane q (-y)).re = _
  simp_rw [he]
  rw [integral_const_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, inv_pow ((b : ℝ) ^ (m - i)) 3]
  change ((2 * Real.pi)⁻¹ ^ 4 * (((b : ℝ) ^ (m - i)) ^ 3)⁻¹) * RCLike.re
    (∫ q in momentumBox, ∑ k : Fin 4 → Fin s, (condMeanSymbol b i m ν t q k : ℂ) * exp (P k q * I)) = _
  rw [← integral_re hi']
  congr 1
  apply setIntegral_congr_fun (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  intro q _
  change (∑ k : Fin 4 → Fin s, (condMeanSymbol b i m ν t q k : ℂ) * exp (P k q * I)).re =
    ∑ k : Fin 4 → Fin s, condMeanSymbol b i m ν t q k * Real.cos (P k q)
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem aliasShift (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (j : Fin 4) (k : Fin 4 → Fin s) :
    ∃ v : Site, aliasMomentum s (Function.update q j (q j + 2 * Real.pi)) k =
      fun i => aliasMomentum s q (k + Pi.single j 1) i + 2 * Real.pi * (v i : ℝ) := by
  classical
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  let v : Site := Pi.single j (if (k j : ℕ) + 1 = s then 1 else 0)
  refine ⟨v, funext fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    have hval : ((k j + 1 : Fin s) : ℕ) = if (k j : ℕ) + 1 = s then 0 else (k j : ℕ) + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · have hk := (k j).isLt
        exact Nat.mod_eq_of_lt (by omega)
    simp only [aliasMomentum, v, Pi.add_apply, Pi.single_eq_same, Function.update_self, hval]
    split_ifs with hk
    · have hcast : ((k j : ℕ) : ℝ) = s - 1 := by
        have hcast' : ((k j : ℕ) : ℝ) + 1 = s := by exact_mod_cast hk
        exact eq_sub_of_add_eq hcast'
      rw [hcast]
      field_simp [hs]
      push_cast
      ring
    · push_cast
      ring
  · simp [v, aliasMomentum, hi]

private theorem plane_translate (q : Fin 4 → ℝ) (x v : Site) :
    plane (fun j => q j + 2 * Real.pi * (v j : ℝ)) x = plane q x := by
  have h : (momentumDot (fun j => q j + 2 * Real.pi * (v j : ℝ)) x : ℂ) * I =
      (momentumDot q x : ℂ) * I + ((∑ j, v j * x j : ℤ) : ℂ) * (2 * Real.pi * I) := by
    unfold momentumDot
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (congrArg exp h).trans (by rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]; rfl)

private theorem factor_translate (s : ℕ) [NeZero s] (hs : Odd s) (p : ℝ) (v : ℤ) :
    aliasFactor s (p + 2 * Real.pi * v) = aliasFactor s p := by
  have hp : Function.Periodic (aliasFactor s) (2 * Real.pi) := aliasFactor_add_two_pi hs
  simpa only [zsmul_eq_mul, mul_comm (2 * Real.pi)] using (hp.int_mul v) p

private theorem meanRow_periodic (b : ℕ) [NeZero b] (hb : Odd b) (i m : ℕ) (ν t : ℝ) (x : Site)
    (q : Fin 4 → ℝ) (j : Fin 4) :
    referenceChainMeanRow b i m ν t x (Function.update q j (q j + 2 * Real.pi)) =
      referenceChainMeanRow b i m ν t x q := by
  unfold referenceChainMeanRow
  congr 1
  let s := b ^ (m - i)
  refine Fintype.sum_equiv (Equiv.addRight (Pi.single j (1 : Fin s))) _ _ fun k => ?_
  obtain ⟨v, hv⟩ := aliasShift s q j k
  have he (p : Fin 4 → ℝ) (l : Fin 4 → Fin s) :
      (condMeanSymbol b i m ν t p l : ℂ) * exp (momentumDot (aliasMomentum s p l) x * I) =
        (condMeanSymbol b i m ν t p l : ℂ) * plane (aliasMomentum s p l) x := rfl
  simp only [Equiv.coe_addRight]
  rw [he, he]
  have hf : aliasF s (Function.update q j (q j + 2 * Real.pi)) k = aliasF s q (k + Pi.single j 1) := by
    unfold aliasF
    rw [hv]
    exact Finset.prod_congr rfl fun l _ => factor_translate s hb.pow _ _
  rw [condMeanSymbol, condMeanSymbol, hf, hv, plane_translate,
    referenceChain_refSymbolTranslate b hb, refSymbol_periodic b m hb]

/-- A property of the row Fourier expansion can be checked on the momentum
box and transferred to all its integer translates. -/
private theorem translate_pred (P : (Fin 4 → ℝ) → Prop)
    (hp : ∀ q j, P (Function.update q j (q j + 2 * Real.pi)) = P q)
    (q : Fin 4 → ℝ) (v : Site) :
    P (fun j => q j + 2 * Real.pi * (v j : ℝ)) = P q := by
  classical
  have hcoord (p : Fin 4 → ℝ) (j : Fin 4) :
      Function.Periodic (fun w => P (Function.update p j w)) (2 * Real.pi) := by
    intro w
    simpa only [Function.update_idem, Function.update_self] using hp (Function.update p j w) j
  have h (s : Finset (Fin 4)) :
      P (fun j => if j ∈ s then q j + 2 * Real.pi * (v j : ℝ) else q j) = P q := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert j s hj ih =>
      rw [← ih]
      convert (hcoord (fun k => if k ∈ s then q k + 2 * Real.pi * (v k : ℝ) else q k) j).int_mul
        (v j) (q j) using 2
      · funext k
        by_cases hk : k = j
        · subst k
          simp [mul_comm]
        · simp [Finset.mem_insert, hk]
      · funext k
        by_cases hk : k = j
        · subst k
          simp [hj]
        · simp [Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using h Finset.univ

private theorem ae_periodic_on_box {P : (Fin 4 → ℝ) → Prop}
    (hper : ∀ p : Fin 4 → ℝ, ∀ v : Site, P (fun j => p j + 2 * Real.pi * (v j : ℝ)) = P p)
    (hP : ∀ᵐ q ∂volume.restrict momentumBox, P q) : ∀ᵐ q ∂volume, P q := by
  have hm : MeasurableSet momentumBox := (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  have hbox := (ae_restrict_iff' hm).mp hP
  have hshift (v : Site) :
      ∀ᵐ q ∂volume, (fun j => q j - 2 * Real.pi * (v j : ℝ)) ∈ momentumBox → P q := by
    let shift : Fin 4 → ℝ := fun j => -(2 * Real.pi * (v j : ℝ))
    have h := (measurePreserving_add_right volume shift).quasiMeasurePreserving.ae hbox
    filter_upwards [h] with q hq hmem
    have he : (fun j => q j - 2 * Real.pi * (v j : ℝ)) = q + shift := by
      funext j
      simp only [Pi.add_apply, shift, sub_eq_add_neg]
    have hr : (fun j => (q + shift) j + 2 * Real.pi * (v j : ℝ)) = q := by
      funext j
      simp only [Pi.add_apply, shift, neg_add_cancel_right]
    rw [← hr, hper]
    exact hq (by rwa [← he])
  filter_upwards [ae_all_iff.mpr hshift] with q hq
  have hh : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  let v (j : Fin 4) := toIcoDiv hh (-Real.pi) (q j)
  apply hq v
  intro j _
  have hp := toIcoMod_mem_Ico hh (-Real.pi) (q j)
  have he : q j - 2 * Real.pi * (v j : ℝ) = toIcoMod hh (-Real.pi) (q j) := by
    simpa only [v, zsmul_eq_mul, mul_comm (2 * Real.pi)] using
      self_sub_toIcoDiv_zsmul hh (-Real.pi) (q j)
  change q j - 2 * Real.pi * (v j : ℝ) ∈ Set.Icc (-Real.pi) Real.pi
  rw [he]
  exact ⟨hp.1, hp.2.le.trans_eq (by ring)⟩

private theorem ae_alias {P : (Fin 4 → ℝ) → Prop} (hP : ∀ᵐ q ∂volume, P q) (s : ℕ) [NeZero s]
    (k : Fin 4 → Fin s) : ∀ᵐ q ∂volume, P (aliasMomentum s q k) := by
  have hs : (s : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne s))
  have hmap := Measure.map_addHaar_smul (volume : Measure (Fin 4 → ℝ)) hs
  let e : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) := (Homeomorph.smul (Units.mk0 (s : ℝ)⁻¹ hs)).toMeasurableEquiv
  have hs' : ∀ᵐ q ∂Measure.map e volume, P q := by
    change ∀ᵐ q ∂Measure.map (fun p : Fin 4 → ℝ => (s : ℝ)⁻¹ • p) volume, P q
    rw [hmap]
    exact Measure.ae_smul_measure hP _
  have he := e.measurableEmbedding.ae_map_iff.mp hs'
  let shift : Fin 4 → ℝ := fun j => 2 * Real.pi * (k j : ℕ)
  have hh := (measurePreserving_add_right volume shift).quasiMeasurePreserving.ae he
  filter_upwards [hh] with q hq
  exact (show e (q + shift) = aliasMomentum s q k by
    funext j
    change (s : ℝ)⁻¹ * (q j + shift j) = _
    rw [inv_mul_eq_div]
    rfl) ▸ hq

/-- A row Fourier expansion on the momentum box is valid at almost every
alias used in the next block average. -/
public theorem referenceChain_meanRow_at_alias (b : ℕ) [NeZero b] (hb : Odd b) (i m : ℕ)
    (ν t : ℝ) (x : Site)
    (h : ∀ᵐ q ∂volume.restrict momentumBox,
      HasSum (fun z : Site => (condMeanZ4 b i m ν t x z : ℂ) * exp (momentumDot q z * I))
        (referenceChainMeanRow b i m ν t x q)) :
    ∀ᵐ q ∂volume.restrict momentumBox, ∀ k : Fin 4 → Fin b,
      HasSum (fun z : Site => (condMeanZ4 b i m ν t x z : ℂ) *
        exp (momentumDot (aliasMomentum b q k) z * I))
        (referenceChainMeanRow b i m ν t x (aliasMomentum b q k)) := by
  let P (q : Fin 4 → ℝ) :=
    HasSum (fun z : Site => (condMeanZ4 b i m ν t x z : ℂ) * exp (momentumDot q z * I))
      (referenceChainMeanRow b i m ν t x q)
  have hper (q j) : P (Function.update q j (q j + 2 * Real.pi)) = P q := by
    unfold P
    rw [meanRow_periodic b hb]
    have hphase (z : Site) : plane (Function.update q j (q j + 2 * Real.pi)) z = plane q z := by
      let v : Site := Pi.single j 1
      have hv : Function.update q j (q j + 2 * Real.pi) = fun k => q k + 2 * Real.pi * (v k : ℝ) := by
        funext k
        by_cases hk : k = j <;> simp [v, hk]
      rw [hv, plane_translate]
    simp_rw [← show ∀ p z, plane p z = exp (momentumDot p z * I) from fun _ _ => rfl, hphase]
  have hp := ae_periodic_on_box (translate_pred P hper) h
  exact ae_restrict_of_ae (ae_all_iff.mpr fun k => ae_alias hp b k)

end Phi44.Proofs
