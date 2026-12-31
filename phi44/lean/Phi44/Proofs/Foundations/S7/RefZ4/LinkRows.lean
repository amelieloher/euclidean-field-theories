module

public import Phi44.Defs.S7.ReferenceZ4
public import Phi44.Defs.Fnd.Defs
import Phi44.Proofs.Foundations.S7.RefZ4.RegularizedSymbol
import Phi44.Proofs.Foundations.S7.RefZ4.FourierRows
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Mathlib.MeasureTheory.Group.Integral

/-! Reconstruction and absolute summability of the one-step links on `ℤ⁴`. -/

open MeasureTheory Complex
open scoped ComplexConjugate Pointwise

namespace Phi44.Proofs

public theorem referenceChain_refSymbolTranslate (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) (ν t : ℝ)
    (q : Fin 4 → ℝ) (v : Site) :
    refSymbol b m ν t (fun j => q j + 2 * Real.pi * (v j : ℝ)) = refSymbol b m ν t q := by
  classical
  have H (p : Fin 4 → ℝ) (j : Fin 4) :
      Function.Periodic (fun w => refSymbol b m ν t (Function.update p j w)) (2 * Real.pi) := by
    intro w
    simpa only [Function.update_idem, Function.update_self] using
      refSymbol_periodic b m hb ν t (Function.update p j w) j
  have h (s : Finset (Fin 4)) :
      refSymbol b m ν t (fun j => if j ∈ s then q j + 2 * Real.pi * (v j : ℝ) else q j) =
        refSymbol b m ν t q := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert j s hj ih =>
      rw [← ih]
      convert (H (fun k => if k ∈ s then q k + 2 * Real.pi * (v k : ℝ) else q k) j).int_mul (v j)
        (q j) using 2
      · funext k
        by_cases hk : k = j
        · subst k
          simp [Function.update_self, mul_comm]
        · simp [Finset.mem_insert, hk]
      · funext k
        by_cases hk : k = j
        · subst k
          simp [hj]
        · simp [Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using h Finset.univ

private theorem alias_neg_translation (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    ∃ v : Site, aliasMomentum s (-q) k = fun j =>
      -(aliasMomentum s q (-k) j) + (v j : ℝ) * (2 * Real.pi) := by
  let v : Site := fun j => if k j = 0 then 0 else 1
  refine ⟨v, funext fun j => ?_⟩
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  by_cases hk : k j = 0
  · simp [v, aliasMomentum, hk, neg_div]
  · have hpos : 0 < (k j : ℕ) := Nat.pos_of_ne_zero (fun hz => hk (Fin.ext hz))
    have hj : (k j : ℕ) < s := (k j).isLt
    have hval : ((-k j : Fin s) : ℕ) = s - (k j : ℕ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    simp only [v, ite_eq_right hk, Int.cast_one, one_mul, aliasMomentum, Pi.neg_apply, hval,
      Nat.cast_sub hj.le]
    field_simp [hs]
    ring

private theorem aliasFactor_neg (s : ℕ) (p : ℝ) : aliasFactor s (-p) = aliasFactor s p := by
  simp only [aliasFactor, neg_div, Real.sin_neg, neg_eq_zero, mul_neg, Real.cos_neg, div_neg, neg_neg]

private theorem aliasF_neg_alias (s : ℕ) [NeZero s] (hs : Odd s) (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : aliasF s (-q) k = aliasF s q (-k) := by
  obtain ⟨v, hv⟩ := alias_neg_translation s q k
  unfold aliasF
  rw [hv]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : aliasFactor s (-(aliasMomentum s q (-k) j) + (v j : ℝ) * (2 * Real.pi)) =
      aliasFactor s (-(aliasMomentum s q (-k) j)) := by
    apply Complex.ofReal_injective
    rw [← referenceChainCenteredFactor_ofReal _ hs, ← referenceChainCenteredFactor_ofReal _ hs]
    push_cast
    exact referenceChainCenteredFactor_add_period s _ (v j)
  rw [h, aliasFactor_neg]

private theorem omega_neg_alias (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    omegaSymbol (aliasMomentum s (-q) k) = omegaSymbol (aliasMomentum s q (-k)) := by
  obtain ⟨v, hv⟩ := alias_neg_translation s q k
  unfold omegaSymbol
  rw [hv]
  exact Finset.sum_congr rfl fun j _ => by rw [Real.cos_add_int_mul_two_pi, Real.cos_neg]

private theorem refSymbol_neg (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) :
    refSymbol b m ν t (-q) = refSymbol b m ν t q := by
  unfold refSymbol
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by
    simp only [Equiv.neg_apply, aliasA, aliasF_neg_alias (b ^ m) hb.pow, omega_neg_alias]

private theorem refSymbol_neg_alias (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ)
    (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin b) :
    refSymbol b m ν t (aliasMomentum b (-q) k) =
      refSymbol b m ν t (aliasMomentum b q (-k)) := by
  obtain ⟨v, hv⟩ := alias_neg_translation b q k
  have h : aliasMomentum b (-q) k = fun j => (-aliasMomentum b q (-k)) j + 2 * Real.pi * (v j : ℝ) := by
    rw [hv]
    simp only [mul_comm (2 * Real.pi), Pi.neg_apply]
  rw [h, referenceChain_refSymbolTranslate b hb, refSymbol_neg b hb]

private theorem linkSymbol_neg (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ)
    (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin b) :
    linkSymbol b m ν t (-q) k = linkSymbol b m ν t q (-k) := by
  have hd : linkDenom b m ν t (-q) = linkDenom b m ν t q := by
    unfold linkDenom
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun l => by
      simp only [Equiv.neg_apply, aliasF_neg_alias b hb, refSymbol_neg_alias b hb]
  rw [linkSymbol, linkSymbol, hd, aliasF_neg_alias b hb, refSymbol_neg_alias b hb]

private noncomputable def plane (q : Fin 4 → ℝ) (x : Site) : ℂ :=
  exp (momentumDot q x * I)

private theorem plane_neg (q : Fin 4 → ℝ) (x : Site) : plane (-q) x = conj (plane q x) := by
  unfold plane momentumDot
  rw [← Complex.exp_conj]
  simp only [map_mul, conj_ofReal, conj_I, mul_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    ofReal_neg]

private theorem plane_translate (q : Fin 4 → ℝ) (x v : Site) :
    plane (fun j => q j + (v j : ℝ) * (2 * Real.pi)) x = plane q x := by
  have h : (momentumDot (fun j => q j + (v j : ℝ) * (2 * Real.pi)) x : ℂ) * I =
      (momentumDot q x : ℂ) * I + ((∑ j, v j * x j : ℤ) : ℂ) * (2 * Real.pi * I) := by
    unfold momentumDot
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (congrArg exp h).trans (by rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]; rfl)

private theorem plane_alias_neg (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (x : Site) (k : Fin 4 → Fin s) :
    plane (aliasMomentum s (-q) k) x = conj (plane (aliasMomentum s q (-k)) x) := by
  obtain ⟨v, hv⟩ := alias_neg_translation s q k
  rw [hv]
  exact (plane_translate (-aliasMomentum s q (-k)) x v).trans (plane_neg _ _)

/-- The coarse-frequency row multiplier in the formula of line 608. -/
@[expose] public noncomputable def referenceChainLinkRow (b : ℕ) [NeZero b]
    (m : ℕ) (ν t : ℝ) (x : Site) (q : Fin 4 → ℝ) : ℂ :=
  (b : ℂ)⁻¹ * ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) *
    exp (momentumDot (aliasMomentum b q k) x * I)

private theorem linkRow_conj (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) (ν t : ℝ)
    (x : Site) (q : Fin 4 → ℝ) :
    referenceChainLinkRow b m ν t x (-q) = conj (referenceChainLinkRow b m ν t x q) := by
  unfold referenceChainLinkRow
  simp only [map_mul, map_inv₀, map_natCast, map_sum, conj_ofReal]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by
    simpa only [Equiv.neg_apply, linkSymbol_neg b hb, plane] using
      congrArg ((linkSymbol b m ν t q (-k) : ℂ) * ·) (plane_alias_neg b q x k)

private theorem brillouin_eq : brillouinZone = momentumBox := by
  rw [brillouinZone, momentumBox, Set.pi_univ_Icc]

private theorem brillouin_neg_preimage : (fun q : Fin 4 → ℝ => -q) ⁻¹' brillouinZone = brillouinZone := by
  ext q
  rw [brillouin_eq]
  simp only [Set.mem_preimage, momentumBox, Set.mem_univ_pi, Set.mem_Icc, Pi.neg_apply]
  constructor <;> intro h j <;> have hj := h j <;> constructor <;> linarith only [hj.1, hj.2]

private theorem fourierCoeff_conj_of_reflect {F : (Fin 4 → ℝ) → ℂ}
    (hF : ∀ q, F (-q) = conj (F q)) (z : Site) :
    conj (fourierCoeff4 F z) = fourierCoeff4 F z := by
  unfold fourierCoeff4
  simp only [map_mul, conj_ofReal, ← integral_conj]
  congr 1
  let G (q : Fin 4 → ℝ) := F q * plane q z
  have he : (fun q => conj (G q)) = fun q => G (-q) := by
    funext q
    simp only [G, map_mul, plane_neg, hF]
  simp only [← map_mul]
  change (∫ q in brillouinZone, conj (G q)) = ∫ q in brillouinZone, G q
  rw [he]
  conv_lhs => rw [← brillouin_neg_preimage]
  exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding G brillouinZone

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

private theorem re_coeff_row (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
    (fourierCoeff4 (referenceChainLinkRow b m ν t x) (-y)).re = refJZ4 b m ν t x y := by
  have he (q : Fin 4 → ℝ) :
      referenceChainLinkRow b m ν t x q * plane q (-y) =
        (b : ℂ)⁻¹ * ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) *
          exp ((∑ j, aliasMomentum b q k j * ((x j : ℝ) - b * (y j : ℝ)) : ℝ) * I) := by
    change ((b : ℂ)⁻¹ * ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) *
      plane (aliasMomentum b q k) x) * plane q (-y) = _
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, plane_to_alias_phase]
  let P (k : Fin 4 → Fin b) (q : Fin 4 → ℝ) : ℝ :=
    ∑ j, aliasMomentum b q k j * ((x j : ℝ) - b * (y j : ℝ))
  have hi : IntegrableOn (fun q => ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) * exp (P k q * I))
      momentumBox := by
    refine integrable_finsetSum _ fun k _ => ?_
    have hm : Measurable (fun q => exp (P k q * I)) := by unfold P aliasMomentum; fun_prop
    have hc : IntegrableOn (fun q => (linkSymbol b m ν t q k : ℂ)) momentumBox :=
      (referenceChainSymbolsIntegrable b m hν ht).2.2.2.1 k |>.ofReal
    exact hc.mul_bdd (c := 1) hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by simp)
  unfold fourierCoeff4 refJZ4
  rw [brillouin_eq]
  change (((2 * Real.pi)⁻¹ ^ 4 : ℝ) *
    ∫ q in momentumBox, referenceChainLinkRow b m ν t x q * plane q (-y)).re = _
  simp_rw [he]
  rw [integral_const_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  change ((2 * Real.pi)⁻¹ ^ 4 * (b : ℝ)⁻¹) * RCLike.re
    (∫ q in momentumBox, ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) * exp (P k q * I)) = _
  rw [← integral_re hi]
  congr 1
  apply setIntegral_congr_fun (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  intro q _
  change (∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) * exp (P k q * I)).re =
    ∑ k : Fin 4 → Fin b, linkSymbol b m ν t q k * Real.cos (P k q)
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem linkRow_decay (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Site) :
    Summable (fun y : Site => ‖refJZ4 b m ν t x y‖) ∧
      ∀ᵐ q ∂volume.restrict momentumBox,
        HasSum (fun y : Site => (refJZ4 b m ν t x y : ℂ) * plane q y)
          (referenceChainLinkRow b m ν t x q) := by
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  obtain ⟨H, N, hdH, hdN, hpH, hpN, hH, he⟩ := referenceChain_regularizedLink b hb m hν₀ ht.1 x
  let R (q : Fin 4 → ℝ) := N (fun j => (q j : ℂ)) / H (fun j => (q j : ℂ))
  let F := referenceChainLinkRow b m ν t x
  have hbox : MeasurableSet momentumBox := (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  have hne : ∀ᵐ q ∂volume.restrict momentumBox, q ≠ (0 : Fin 4 → ℝ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)
  have heq : R =ᵐ[volume.restrict momentumBox] F := by
    filter_upwards [self_mem_ae_restrict hbox, hne] with q hq hq₀
    exact he q hq hq₀
  have hc (z : Site) : fourierCoeff4 R z = fourierCoeff4 F z := by
    rw [fourierCoeff4, fourierCoeff4, brillouin_eq]
    exact congrArg _ (integral_congr_ae (heq.mul ae_eq_rfl))
  have hr (y : Site) : fourierCoeff4 F (-y) = (refJZ4 b m ν t x y : ℂ) := by
    have hreal := fourierCoeff_conj_of_reflect (linkRow_conj b hb m ν t x) (-y)
    have hre := re_coeff_row b m hν ht x y
    apply Complex.ext hre
    have hi := congrArg Complex.im hreal
    simp only [Complex.conj_im] at hi
    rw [Complex.ofReal_im]
    linarith only [hi]
  obtain ⟨hs, hsum⟩ := referenceChain_fourierOfQuotient H N hdH hdN hpH hpN hH
  change Summable (fun z : Site => ‖fourierCoeff4 R z‖) at hs
  have hs' := (Equiv.neg Site).summable_iff.mpr hs
  change Summable (fun z : Site => ‖fourierCoeff4 R (-z)‖) at hs'
  simp only [hc, hr, Complex.norm_real] at hs'
  refine ⟨hs', ?_⟩
  filter_upwards [heq] with q hq
  have hh := (Equiv.neg Site).hasSum_iff.mpr (hsum q)
  change HasSum (fun y : Site => fourierCoeff4 R (-y) * exp (-(momentumDot q (-y) * I))) (R q) at hh
  simpa only [hq, hc, hr, momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib, Complex.ofReal_neg, neg_mul, neg_neg, plane] using hh

/-- The link rows are absolutely summable and Fourier inversion on the
coarse torus recovers their folded link symbols. -/
public theorem referenceChain_hasSum_linkRow (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Site) :
    Summable (fun y : Site => ‖refJZ4 b m ν t x y‖) ∧
      ∀ᵐ q ∂volume.restrict momentumBox,
        HasSum (fun y : Site => (refJZ4 b m ν t x y : ℂ) * exp (momentumDot q y * I))
          (referenceChainLinkRow b m ν t x q) :=
  linkRow_decay b hb m hν ht x

end Phi44.Proofs
