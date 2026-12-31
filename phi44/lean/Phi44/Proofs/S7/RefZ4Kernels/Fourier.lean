module

public import Phi44.Defs.S7.ReferenceZ4
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.Foundations.S7.RefZ4.FourierRows
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Absolutely summable Fourier kernels at positive mass

Paper lines 643 and 660–663 use folding and strip analyticity. For fixed
positive mass, the folded symbols are quotients of entire periodic functions
whose denominators are nonzero on the real torus.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs
namespace RefZ4Fourier

private abbrev CM := Fin 4 → ℂ
private abbrev RM := Fin 4 → ℝ

private def embed (q : RM) : CM := fun j => q j

private noncomputable def shifted (q : CM) (v : Site) : CM := fun j => q j + (v j : ℂ) * (2 * Real.pi)

private def periodic (F : CM → ℂ) : Prop := ∀ q v, F (shifted q v) = F q

private theorem update_eq_shifted (q : CM) (j : Fin 4) :
    Function.update q j (q j + 2 * Real.pi) = shifted q (Pi.single j 1) := by
  funext k
  by_cases h : k = j <;> simp [h, shifted]

private structure QuotientOnReal (F : RM → ℂ) where
  num : CM → ℂ
  den : CM → ℂ
  num_diff : Differentiable ℂ num
  den_diff : Differentiable ℂ den
  num_periodic : periodic num
  den_periodic : periodic den
  den_ne (q : RM) : den (embed q) ≠ 0
  ofReal (q : RM) : num (embed q) / den (embed q) = F q

private noncomputable def QuotientOnReal.congr {F G : RM → ℂ} (h : QuotientOnReal F) (e : ∀ q, F q = G q) :
    QuotientOnReal G :=
  ⟨h.num, h.den, h.num_diff, h.den_diff, h.num_periodic, h.den_periodic, h.den_ne,
    fun q => (h.ofReal q).trans (e q)⟩

private noncomputable def QuotientOnReal.add {F G : RM → ℂ} (h : QuotientOnReal F) (g : QuotientOnReal G) :
    QuotientOnReal (fun q => F q + G q) where
  num q := h.num q * g.den q + h.den q * g.num q
  den q := h.den q * g.den q
  num_diff := (h.num_diff.mul g.den_diff).add (h.den_diff.mul g.num_diff)
  den_diff := h.den_diff.mul g.den_diff
  num_periodic q v := by dsimp only; rw [h.num_periodic, g.den_periodic, g.num_periodic, h.den_periodic]
  den_periodic q v := by dsimp only; rw [h.den_periodic, g.den_periodic]
  den_ne q := mul_ne_zero (h.den_ne q) (g.den_ne q)
  ofReal q := by rw [← h.ofReal, ← g.ofReal, div_add_div _ _ (h.den_ne q) (g.den_ne q)]

private noncomputable def QuotientOnReal.mul {F G : RM → ℂ} (h : QuotientOnReal F) (g : QuotientOnReal G) :
    QuotientOnReal (fun q => F q * G q) where
  num q := h.num q * g.num q
  den q := h.den q * g.den q
  num_diff := h.num_diff.mul g.num_diff
  den_diff := h.den_diff.mul g.den_diff
  num_periodic q v := by dsimp only; rw [h.num_periodic, g.num_periodic]
  den_periodic q v := by dsimp only; rw [h.den_periodic, g.den_periodic]
  den_ne q := mul_ne_zero (h.den_ne q) (g.den_ne q)
  ofReal q := by rw [← h.ofReal, ← g.ofReal, div_mul_div_comm]

private noncomputable def QuotientOnReal.inv {F : RM → ℂ} (h : QuotientOnReal F) (hn : ∀ q, F q ≠ 0) :
    QuotientOnReal (fun q => (F q)⁻¹) where
  num := h.den
  den := h.num
  num_diff := h.den_diff
  den_diff := h.num_diff
  num_periodic := h.den_periodic
  den_periodic := h.num_periodic
  den_ne q e := hn q (by rw [← h.ofReal, e, zero_div])
  ofReal q := by rw [← h.ofReal, inv_div]

private noncomputable def entire_quotient (F : CM → ℂ) (hd : Differentiable ℂ F) (hp : periodic F) :
    QuotientOnReal (fun q => F (embed q)) :=
  ⟨F, fun _ => 1, hd, differentiable_const _, hp, fun _ _ => rfl, fun _ => one_ne_zero,
    fun _ => div_one _⟩

private noncomputable def const_quotient (c : ℂ) : QuotientOnReal (fun _ => c) :=
  entire_quotient _ (differentiable_const _) (fun _ _ => rfl)

private theorem QuotientOnReal.data {F : RM → ℂ} (h : QuotientOnReal F) :
    Continuous F ∧ (∀ q j, F (Function.update q j (q j + 2 * Real.pi)) = F q) ∧
      Summable (fun z : Site => ‖fourierCoeff4 F z‖) := by
  have hc : Continuous embed := continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)
  have he : ∀ q j, embed (Function.update q j (q j + 2 * Real.pi)) =
      Function.update (embed q) j (embed q j + 2 * Real.pi) := by
    intro q j
    funext k
    by_cases hkj : k = j <;> simp [hkj, embed]
  have hp (G : CM → ℂ) (hG : periodic G) (q : CM) (j : Fin 4) :
      G (Function.update q j (q j + 2 * Real.pi)) = G q :=
    (congrArg G (update_eq_shifted q j)).trans (hG q (Pi.single j 1))
  have hs := referenceChain_fourierOfQuotient h.den h.num h.den_diff h.num_diff
    (hp _ h.den_periodic) (hp _ h.num_periodic) (fun q _ => h.den_ne q)
  change Summable (fun z : Site => ‖fourierCoeff4 (fun q => h.num (embed q) / h.den (embed q)) z‖) ∧ _ at hs
  simp only [h.ofReal] at hs
  refine ⟨?_, ?_, hs.1⟩
  · have hh := (h.num_diff.continuous.comp hc).div (h.den_diff.continuous.comp hc) h.den_ne
    change Continuous (fun q => h.num (embed q) / h.den (embed q)) at hh
    simpa only [h.ofReal] using hh
  · intro q j
    rw [← h.ofReal, he, hp _ h.num_periodic, hp _ h.den_periodic, h.ofReal]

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

private noncomputable def QuotientOnReal.fold {F : RM → ℂ} (h : QuotientOnReal F) (s : ℕ) [NeZero s] :
    QuotientOnReal (fun q => ∑ k : Fin 4 → Fin s, F (aliasMomentum s q k)) := by
  let a (q : CM) (k : Fin 4 → Fin s) := h.den (aliasC s q k)
  let c (q : CM) (k : Fin 4 → Fin s) := h.num (aliasC s q k)
  have ha (k) : Differentiable ℂ (fun q => a q k) := h.den_diff.comp (by unfold aliasC; fun_prop)
  have hc (k) : Differentiable ℂ (fun q => c q k) := h.num_diff.comp (by unfold aliasC; fun_prop)
  have hp (u : Finset (Fin 4 → Fin s)) :
      Differentiable ℂ (fun q => ∏ k ∈ u, a q k) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (differentiable_const (c := (1 : ℂ)))
    | insert k u hk ih =>
      simp only [Finset.prod_insert hk]
      exact (ha k).mul ih
  refine ⟨fun q => ∑ k, c q k * except (a q) k, fun q => ∏ k, a q k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Differentiable.fun_sum (u := Finset.univ) (A := fun k q => c q k * except (a q) k) fun k _ => (hc k).mul ?_
    unfold except
    exact hp _
  · exact hp _
  · intro q v
    have han (k) : a (shifted q v) k = a q (shiftAlias s v k) := by
      obtain ⟨z, hz⟩ := alias_shift_simple s q v k
      exact (congrArg h.den hz).trans (h.den_periodic _ z)
    refine Fintype.sum_equiv (shiftAlias s v) _ _ fun k => ?_
    obtain ⟨z, hz⟩ := alias_shift_simple s q v k
    have hcn : c (shifted q v) k = c q (shiftAlias s v k) :=
      (congrArg h.num hz).trans (h.num_periodic _ z)
    rw [hcn, show a (shifted q v) = a q ∘ shiftAlias s v from funext han, except_equiv]
  · intro q v
    refine Fintype.prod_equiv (shiftAlias s v) _ _ fun k => ?_
    obtain ⟨z, hz⟩ := alias_shift_simple s q v k
    exact (congrArg h.den hz).trans (h.den_periodic _ z)
  · intro q
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      simpa only [a, aliasC_real] using h.den_ne (aliasMomentum s q k)
  · intro q
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase _ (a (embed q)) (Finset.mem_univ k)]
    change c (embed q) k * except (a (embed q)) k /
      (a (embed q) k * except (a (embed q)) k) = _
    have hn : except (a (embed q)) k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => by
        simpa only [a, aliasC_real] using h.den_ne (aliasMomentum s q l)
    rw [mul_div_mul_right _ _ hn]
    simpa only [a, c, aliasC_real] using h.ofReal (aliasMomentum s q k)

private noncomputable def omegaC (p : CM) : ℂ := ∑ j, 2 * (1 - cos (p j))

private theorem omegaC_periodic : periodic omegaC := by
  intro q v
  unfold omegaC
  exact Finset.sum_congr rfl fun j _ => cos_add_int_mul_two_pi (q j) (v j) ▸ rfl

private theorem omegaC_real (q : RM) : omegaC (embed q) = (omegaSymbol q : ℂ) := by
  simp only [omegaC, omegaSymbol, ofReal_sum, ofReal_mul, ofReal_sub, ofReal_ofNat, ofReal_one,
    ofReal_cos, embed]

private noncomputable def weight_quotient (s : ℕ) [NeZero s] (hs : Odd s) :
    QuotientOnReal (fun p => ∏ j : Fin 4, (aliasFactor s (p j) : ℂ)) := by
  let G (p : CM) := ∏ j : Fin 4, referenceChainCenteredFactor s (p j)
  have hd : Differentiable ℂ G := by unfold G referenceChainCenteredFactor; fun_prop
  have hp : periodic G := by
    intro q v
    exact Finset.prod_congr rfl fun j _ => referenceChainCenteredFactor_add_period s _ (v j)
  exact (entire_quotient G hd hp).congr fun q => by
    simp only [G, embed, referenceChainCenteredFactor_ofReal s hs]

private noncomputable def covariance_quotient (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) : QuotientOnReal (fun q => (refSymbol b m ν t q : ℂ)) := by
  let s := b ^ m
  let B (q : CM) := 1 - omegaC q / 64
  let E (q : CM) := (ν : ℂ) * (s : ℂ) ^ 2 * omegaC q + (t : ℂ) * B q
  have hw : Differentiable ℂ omegaC := by unfold omegaC; fun_prop
  have hB (q : RM) : B (embed q) = ((1 - omegaSymbol q / 64 : ℝ) : ℂ) := by
    simp [B, omegaC_real]
  have hBpos (q : RM) : 0 < 1 - omegaSymbol q / 64 := by
    have hh : omegaSymbol q ≤ 16 := calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by linarith [Real.neg_one_le_cos (q j)]
      _ = _ := by norm_num
    linarith only [hh]
  have hω (q : RM) : 0 ≤ omegaSymbol q :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q j)))
  have hE (q : RM) :
      E (embed q) = ((ν * (s : ℝ) ^ 2 * omegaSymbol q + t * (1 - omegaSymbol q / 64) : ℝ) : ℂ) := by
    simp only [E, hB, omegaC_real, ofReal_add, ofReal_mul, ofReal_pow, ofReal_natCast]
  have hne (q : RM) : E (embed q) ≠ 0 := by
    rw [hE]
    exact ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hν (sq_nonneg _)) (hω q)) (mul_pos ht (hBpos q))).ne'
  let a : QuotientOnReal (fun q => B (embed q) / E (embed q)) :=
    ⟨B, E, by unfold B; fun_prop, by unfold E B; fun_prop,
      fun q v => by unfold B; rw [omegaC_periodic],
      fun q v => by unfold E B; rw [omegaC_periodic],
      hne, fun _ => rfl⟩
  let w := weight_quotient s hb.pow
  apply ((const_quotient (tau b m)).add ((w.mul w).mul a |>.fold s)).congr
  intro q
  simp only [refSymbol, ofReal_add, ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hA : (aliasA s ν t q k : ℂ) = E (embed (aliasMomentum s q k)) / B (embed (aliasMomentum s q k)) := by
    rw [hE, hB]
    simp only [← ofReal_div]
    apply congrArg Complex.ofReal
    unfold aliasA
    rw [add_div, mul_div_cancel_right₀ _ (hBpos _).ne']
  have hf : (aliasF s q k : ℂ) = ∏ j, (aliasFactor s (aliasMomentum s q k j) : ℂ) := by
    rw [aliasF, ofReal_prod]
  rw [ofReal_div, ofReal_pow, hf, hA, div_div_eq_mul_div, sq, mul_div_assoc]

/-- At positive mass the covariance and precision symbols have summable Fourier coefficients. -/
public theorem covarianceData (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) :
    (Continuous (fun q => (refSymbol b m ν t q : ℂ)) ∧
      Summable (fun z : Site => ‖fourierCoeff4 (fun q => (refSymbol b m ν t q : ℂ)) z‖)) ∧
    (Continuous (fun q => ((refSymbol b m ν t q)⁻¹ : ℝ) |> Complex.ofReal) ∧
      Summable (fun z : Site => ‖fourierCoeff4 (fun q => ((refSymbol b m ν t q)⁻¹ : ℝ) |> Complex.ofReal) z‖)) := by
  let h := covariance_quotient b hb m hν ht
  have hinv := (h.inv fun q => ofReal_ne_zero.mpr (refZ4_cov_pos m hν ht q).ne').data
  exact ⟨⟨h.data.1, h.data.2.2⟩, by simpa only [ofReal_inv] using ⟨hinv.1, hinv.2.2⟩⟩

/-- Fourier phase on the real momentum torus. -/
@[expose] public noncomputable def phase (p : Fin 4 → ℝ) (x : Site) : ℂ :=
  exp (momentumDot p x * I)

public theorem phase_add (p : Fin 4 → ℝ) (x y : Site) :
    phase p (x + y) = phase p x * phase p y := by
  unfold phase momentumDot
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, ofReal_add, add_mul, exp_add]

public theorem phase_sub (p : Fin 4 → ℝ) (x y : Site) :
    phase p (x - y) = phase p x * phase p (-y) := by
  rw [sub_eq_add_neg, phase_add]

public theorem phase_fold (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) (z : Site) :
    phase (aliasMomentum s q k) ((s : ℤ) • z) = phase q z := by
  unfold phase momentumDot
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have he : (∑ j, aliasMomentum s q k j * (((s : ℤ) • z) j : ℝ)) =
      (∑ j, q j * (z j : ℝ)) + (∑ j, ((k j : ℕ) : ℤ) * z j : ℤ) * (2 * Real.pi) := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [aliasMomentum, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    field_simp [hs]
  rw [he, ofReal_add, ofReal_mul, ofReal_intCast]
  rw [show ∀ (u n : ℂ), (u + n * ((2 * Real.pi : ℝ) : ℂ)) * I =
      u * I + n * (2 * Real.pi * I) by intro u n; push_cast; ring]
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private noncomputable def phase_quotient (x : Site) : QuotientOnReal (fun q => phase q x) := by
  let G (q : CM) := exp ((∑ j, q j * (x j : ℂ)) * I)
  have hp : periodic G := by
    intro q v
    unfold G shifted
    simp only [add_mul, Finset.sum_add_distrib]
    have h : (∑ j, (v j : ℂ) * (2 * Real.pi) * (x j : ℂ)) * I =
        ((∑ j, v j * x j : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  exact (entire_quotient G (by unfold G; fun_prop) hp).congr fun q => by
    simp only [G, phase, momentumDot, ofReal_sum, ofReal_mul, ofReal_intCast, embed]

private noncomputable def weightedCov (b : ℕ) [NeZero b] (m s : ℕ) (ν t : ℝ)
    (x : Site) (q : RM) : ℂ :=
  ∑ k : Fin 4 → Fin s, (aliasF s q k : ℂ) * (refSymbol b m ν t (aliasMomentum s q k) : ℂ) *
    phase (aliasMomentum s q k) x

private noncomputable def weightedCov_quotient (b : ℕ) [NeZero b] (hb : Odd b) (m s : ℕ)
    [NeZero s] (hs : Odd s) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x : Site) :
    QuotientOnReal (weightedCov b m s ν t x) :=
  (((weight_quotient s hs).mul (covariance_quotient b hb m hν ht)).mul (phase_quotient x) |>.fold s).congr
    fun q => by simp only [weightedCov, aliasF, ofReal_prod]

private noncomputable def denom_quotient (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) : QuotientOnReal (fun q => (linkDenom b m ν t q : ℂ)) := by
  let w := weight_quotient b hb
  apply ((const_quotient ((b : ℂ) ^ 2)).add ((w.mul w).mul (covariance_quotient b hb m hν ht) |>.fold b)).congr
  intro q
  simp only [linkDenom, aliasF, ofReal_add, ofReal_natCast, ofReal_sum, ofReal_mul,
    ofReal_prod, sq]

private theorem denom_ne (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (q : RM) : (linkDenom b m ν t q : ℂ) ≠ 0 := by
  apply ofReal_ne_zero.mpr
  unfold linkDenom
  exact (add_pos_of_pos_of_nonneg (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
      (referenceChain_refSymbol_nonneg m hν ht (aliasMomentum b q k)))).ne'

/-- The multiplier for the conditioned covariance with two lattice sites fixed. -/
@[expose] public noncomputable def gammaMultiplier (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)
    (x y : Site) (q : Fin 4 → ℝ) : ℂ :=
  ((b : ℂ) ^ 4)⁻¹ * ∑ k : Fin 4 → Fin b, ∑ l : Fin 4 → Fin b,
    (gammaSymbol b m ν t q k l : ℂ) * phase (aliasMomentum b q k) x * phase (aliasMomentum b q l) (-y)

/-- The multiplier for the one-step conditional mean with two lattice sites fixed. -/
@[expose] public noncomputable def linkMultiplier (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)
    (x y : Site) (q : Fin 4 → ℝ) : ℂ :=
  (b : ℂ)⁻¹ * (∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) *
    phase (aliasMomentum b q k) x) * phase q (-y)

/-- The multiplier for the conditional mean between two arbitrary levels. -/
@[expose] public noncomputable def meanMultiplier (b : ℕ) [NeZero b] (i m : ℕ) (ν t : ℝ)
    (x y : Site) (q : Fin 4 → ℝ) : ℂ :=
  (((b : ℂ) ^ (m - i)) ^ 3)⁻¹ *
    (∑ k : Fin 4 → Fin (b ^ (m - i)), (condMeanSymbol b i m ν t q k : ℂ) *
      phase (aliasMomentum (b ^ (m - i)) q k) x) * phase q (-y)

private noncomputable def gamma_quotient (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    QuotientOnReal (gammaMultiplier b m ν t x y) := by
  let a := (covariance_quotient b hb m hν ht).mul (phase_quotient (x - y)) |>.fold b
  let v := weightedCov_quotient b hb m b hb hν ht x
  let w := weightedCov_quotient b hb m b hb hν ht (-y)
  let d := (denom_quotient b hb m hν ht).inv (denom_ne b m hν ht.le)
  refine ((const_quotient (((b : ℂ) ^ 4)⁻¹)).mul
    (a.add ((const_quotient (-1)).mul ((v.mul w).mul d)))).congr fun q => ?_
  classical
  unfold gammaMultiplier
  congr 1
  simp only [gammaSymbol, ofReal_sub, ofReal_mul, ofReal_div, sub_mul, Finset.sum_sub_distrib,
    neg_one_mul, ← sub_eq_add_neg, weightedCov]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [phase_sub]
    rw [Finset.sum_eq_single k]
    · simp [mul_assoc]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- The folded covariance multiplier is continuous, periodic and has summable coefficients. -/
public theorem gammaData (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    Continuous (gammaMultiplier b m ν t x y) ∧
    (∀ q j, gammaMultiplier b m ν t x y (Function.update q j (q j + 2 * Real.pi)) =
      gammaMultiplier b m ν t x y q) ∧
    Summable (fun z : Site => ‖fourierCoeff4 (gammaMultiplier b m ν t x y) z‖) :=
  (gamma_quotient b hb m hν ht x y).data

private noncomputable def link_quotient (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    QuotientOnReal (linkMultiplier b m ν t x y) := by
  let v := weightedCov_quotient b hb m b hb hν ht x
  let d := (denom_quotient b hb m hν ht).inv (denom_ne b m hν ht.le)
  refine (((const_quotient ((b : ℂ)⁻¹)).mul (v.mul d)).mul (phase_quotient (-y))).congr fun q => ?_
  unfold linkMultiplier
  congr 1
  congr 1
  simp only [weightedCov, linkSymbol, div_eq_mul_inv, ofReal_inv, ofReal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The folded one-step mean multiplier is continuous, periodic and has summable coefficients. -/
public theorem linkData (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    Continuous (linkMultiplier b m ν t x y) ∧
    (∀ q j, linkMultiplier b m ν t x y (Function.update q j (q j + 2 * Real.pi)) =
      linkMultiplier b m ν t x y q) ∧
    Summable (fun z : Site => ‖fourierCoeff4 (linkMultiplier b m ν t x y) z‖) :=
  (link_quotient b hb m hν ht x y).data

private noncomputable def mean_quotient (b : ℕ) [NeZero b] (hb : Odd b) (i m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    QuotientOnReal (meanMultiplier b i m ν t x y) := by
  let s := b ^ (m - i)
  have hs : 0 < ((b : ℝ) ^ (m - i)) ^ 2 :=
    pow_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) _
  let v := weightedCov_quotient b hb i s hb.pow hν (div_pos ht hs) x
  let d := (covariance_quotient b hb m hν ht).inv (fun q => ofReal_ne_zero.mpr (refZ4_cov_pos m hν ht q).ne')
  refine (((const_quotient ((((b : ℂ) ^ (m - i)) ^ 3)⁻¹)).mul (v.mul d)).mul
    (phase_quotient (-y))).congr fun q => ?_
  unfold meanMultiplier
  congr 1
  congr 1
  simp only [weightedCov, condMeanSymbol, div_eq_mul_inv, ofReal_inv, ofReal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by dsimp only [s]; ring

/-- The folded mean multiplier is continuous, periodic and has summable coefficients. -/
public theorem meanData (b : ℕ) [NeZero b] (hb : Odd b) (i m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    Continuous (meanMultiplier b i m ν t x y) ∧
    (∀ q j, meanMultiplier b i m ν t x y (Function.update q j (q j + 2 * Real.pi)) =
      meanMultiplier b i m ν t x y q) ∧
    Summable (fun z : Site => ‖fourierCoeff4 (meanMultiplier b i m ν t x y) z‖) :=
  (mean_quotient b hb i m hν ht x y).data

end RefZ4Fourier
end Phi44.Proofs
