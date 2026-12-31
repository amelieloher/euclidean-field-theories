module

public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.S7.RefZ4Kernels.Fourier
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cosine inversion on the four-dimensional momentum torus

Rescale by the period to use the Fourier basis of the unit additive torus.
For a real even multiplier, reflection makes each coefficient real.
-/

open Filter MeasureTheory Complex Set
open scoped Pointwise Topology ComplexConjugate

namespace Phi44.Proofs.Z4Kernels

open RefZ4Fourier

private noncomputable def circleProjection (t : Fin 4 → ℝ) : UnitAddTorus (Fin 4) :=
  fun i => (t i : UnitAddCircle)

private theorem circleProjection_quotient : Topology.IsQuotientMap circleProjection := by
  let f : Fin 4 → ℝ → UnitAddCircle := fun _ t => (t : UnitAddCircle)
  have hf (i : Fin 4) : IsOpenQuotientMap (f i) :=
    ⟨Quotient.mk_surjective, AddCircle.continuous_mk' 1, QuotientAddGroup.isOpenMap_coe⟩
  exact (IsOpenQuotientMap.piMap hf).isQuotientMap

private theorem periodic_translate (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (t : Fin 4 → ℝ) (v : Site) :
    h (fun i => 2 * Real.pi * (t i + v i)) = h (fun i => 2 * Real.pi * t i) := by
  classical
  have hp' (q : Fin 4 → ℝ) (i : Fin 4) (m : ℤ) :
      h (Function.update q i (q i + (m : ℝ) * (2 * Real.pi))) = h q := by
    have H : Function.Periodic (fun u => h (Function.update q i u)) (2 * Real.pi) := by
      intro u
      simpa only [Function.update_self, Function.update_idem] using hp (Function.update q i u) i
    simpa only [Function.update_eq_self] using (H.int_mul m) (q i)
  have H (s : Finset (Fin 4)) :
      h (fun i => if i ∈ s then 2 * Real.pi * (t i + v i) else 2 * Real.pi * t i) =
        h (fun i => 2 * Real.pi * t i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert i s hi ih =>
      rw [← ih]
      convert hp' (fun k => if k ∈ s then 2 * Real.pi * (t k + v k) else 2 * Real.pi * t k) i (v i) using 2
      ext k
      by_cases hk : k = i
      · subst k
        simp only [Finset.mem_insert, true_or, ite_true, Function.update_self, hi, ite_false]
        ring
      · simp only [Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using H Finset.univ

private noncomputable def periodicOnCircle (h : (Fin 4 → ℝ) → ℂ) : UnitAddTorus (Fin 4) → ℂ :=
  fun x => h ((2 * Real.pi) • (circleProjection_quotient.surjective.hasRightInverse.choose x))

private theorem periodicOnCircle_apply (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) (t : Fin 4 → ℝ) :
    periodicOnCircle h (circleProjection t) = h ((2 * Real.pi) • t) := by
  let u := circleProjection_quotient.surjective.hasRightInverse.choose (circleProjection t)
  have hu : circleProjection u = circleProjection t :=
    circleProjection_quotient.surjective.hasRightInverse.choose_spec _
  have hx (i : Fin 4) : ∃ n : ℤ, (n : ℝ) = u i - t i := by
    have hi : ((u i - t i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, show (u i : UnitAddCircle) = (t i : UnitAddCircle) from congrFun hu i, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hi
  choose v hv using hx
  have hu' : u = fun i => t i + v i := by ext i; rw [hv]; ring
  change h ((2 * Real.pi) • u) = _
  rw [hu']
  exact periodic_translate h hp t v

private theorem continuous_periodicOnCircle (h : (Fin 4 → ℝ) → ℂ) (hc : Continuous h)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) :
    Continuous (periodicOnCircle h) := by
  apply circleProjection_quotient.continuous_iff.mpr
  simpa only [Function.comp_def, periodicOnCircle_apply h hp, Pi.smul_apply, id_eq] using hc.comp
    (continuous_id.const_smul (2 * Real.pi) : Continuous (fun t : Fin 4 → ℝ => (2 * Real.pi) • t))

private theorem mFourier_at_projection (w : Site) (t : Fin 4 → ℝ) :
    UnitAddTorus.mFourier w (circleProjection t) =
      exp (momentumDot ((2 * Real.pi) • t) w * I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, circleProjection, fourier_coe_apply,
    Complex.exp_sum, momentumDot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem periodicCoeff (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (z : Site) : UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z) = fourierCoeff4 h z := by
  let a : Fin 4 → ℝ := fun _ => -(1 / 2)
  let F : (Fin 4 → ℝ) → ℂ := fun q => h q * exp (momentumDot q z * I)
  have hbox : {x : Fin 4 → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)} = Set.univ.pi
      (fun i => Ioc (a i) (-a i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioc, a]
    have ha' : -(1 / 2 : ℝ) + 1 = -(-(1 / 2)) := by norm_num
    simp only [ha']
  have hscale : (2 * Real.pi) • Icc a (-a) = brillouinZone := by
    have hp' : 0 < 2 * Real.pi := by positivity
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hp'.ne']
    change (a ≤ (2 * Real.pi)⁻¹ • x ∧ (2 * Real.pi)⁻¹ • x ≤ -a) ↔
      (∀ i, -Real.pi ≤ x i) ∧ (∀ i, x i ≤ Real.pi)
    simp only [Pi.le_def, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, a, inv_mul_eq_div]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨fun i => by have hi := (le_div_iff₀ hp').mp (hl i); linarith,
        fun i => by have hi := (div_le_iff₀ hp').mp (hu i); linarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨fun i => (le_div_iff₀ hp').mpr (by linarith [hl i]),
        fun i => (div_le_iff₀ hp').mpr (by linarith [hu i])⟩
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ a]
  simp only [neg_neg]
  change (∫ x in _, UnitAddTorus.mFourier z (circleProjection x) • periodicOnCircle h (circleProjection x)) = _
  simp_rw [mFourier_at_projection, periodicOnCircle_apply h hp, smul_eq_mul, mul_comm (exp _)]
  change (∫ x in _, F ((2 * Real.pi) • x)) = _
  have hbox' : Set.univ.pi (fun i => Ioc (a i) (-a i)) =ᵐ[volume] Icc a (-a) :=
    Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)
  rw [hbox, setIntegral_congr_set hbox',
    Measure.setIntegral_comp_smul_of_pos volume F _ (by positivity), hscale]
  simp only [Module.finrank_pi, Fintype.card_fin, fourierCoeff4, F, Complex.real_smul, inv_pow]

private theorem periodicFourier_inversion (h : (Fin 4 → ℝ) → ℂ) (hc : Continuous h)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (hs : Summable (fun z : Site => ‖fourierCoeff4 h z‖)) (t : Fin 4 → ℝ) :
    HasSum (fun z : Site => fourierCoeff4 h z * exp (-(momentumDot ((2 * Real.pi) • t) z * I)))
      (h ((2 * Real.pi) • t)) := by
  let f : C(UnitAddTorus (Fin 4), ℂ) := ⟨periodicOnCircle h, continuous_periodicOnCircle h hc hp⟩
  have hs' : Summable (UnitAddTorus.mFourierCoeff f) := by
    apply (Equiv.neg Site).summable_iff.mp
    change Summable (fun z : Site => UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z))
    simpa only [periodicCoeff h hp] using hs.of_norm
  have H := ((Equiv.neg Site).hasSum_iff).mpr
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (circleProjection t))
  change HasSum (fun z : Site => UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z) •
    UnitAddTorus.mFourier (-z) (circleProjection t)) (periodicOnCircle h (circleProjection t)) at H
  rw [periodicOnCircle_apply h hp] at H
  refine H.congr_fun fun z => ?_
  rw [periodicCoeff h hp, mFourier_at_projection, smul_eq_mul]
  congr 2
  simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, neg_mul]

private theorem coeff_re {F : (Fin 4 → ℝ) → ℂ} (hF : Continuous F) (z : Site) :
    (fourierCoeff4 F z).re = (2 * Real.pi)⁻¹ ^ 4 *
      ∫ q in momentumBox, (F q * phase q z).re := by
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hp : Continuous (fun q => phase q z) := by unfold phase momentumDot; fun_prop
  have hi : IntegrableOn (fun q => F q * phase q z) momentumBox :=
    (hF.mul hp).continuousOn.integrableOn_compact hc
  have he : brillouinZone = momentumBox := by rw [brillouinZone, momentumBox, Set.pi_univ_Icc]
  rw [fourierCoeff4, he, re_ofReal_mul]
  congr 1
  exact (integral_re hi).symm

private theorem coeff_real {S : (Fin 4 → ℝ) → ℝ} (hS : Continuous (fun q => (S q : ℂ))) (z : Site) :
    (fourierCoeff4 (fun q => (S q : ℂ)) z).re = (2 * Real.pi)⁻¹ ^ 4 *
      ∫ q in momentumBox, S q * Real.cos (∑ j, q j * (z j : ℝ)) := by
  simp only [coeff_re hS, phase, momentumDot, re_ofReal_mul, exp_ofReal_mul_I_re]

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
  let G (q : Fin 4 → ℝ) := F q * phase q z
  have hphase (q : Fin 4 → ℝ) : phase (-q) z = conj (phase q z) := by
    simp [phase, momentumDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← exp_conj]
  have he : (fun q => conj (G q)) = fun q => G (-q) := by
    funext q
    simp only [G, map_mul, ← hphase, hF]
  simp only [← map_mul]
  change (∫ q in brillouinZone, conj (G q)) = ∫ q in brillouinZone, G q
  rw [he]
  conv_lhs => rw [← brillouin_neg_preimage]
  exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding G brillouinZone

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

public theorem refSymbol_neg (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) :
    refSymbol b m ν t (-q) = refSymbol b m ν t q := by
  unfold refSymbol
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by
    simp only [Equiv.neg_apply, aliasA, aliasF_neg_alias (b ^ m) hb.pow, omega_neg_alias]

/-- The absolutely convergent cosine series of an even periodic multiplier. -/
public theorem cosineInversion (F : (Fin 4 → ℝ) → ℝ) (K : Site → ℝ) (hc : Continuous F)
    (hp : ∀ q j, F (Function.update q j (q j + 2 * Real.pi)) = F q)
    (he : ∀ q, F (-q) = F q)
    (hK : ∀ z, K z = (2 * Real.pi)⁻¹ ^ 4 *
      ∫ q in momentumBox, F q * Real.cos (∑ j, q j * (z j : ℝ)))
    (hs : Summable (fun z => ‖K z‖)) (q : Fin 4 → ℝ) :
    HasSum (fun z : Site => K z * Real.cos (∑ j, q j * (z j : ℝ))) (F q) := by
  let G (q : Fin 4 → ℝ) : ℂ := F q
  have hcG := Complex.continuous_ofReal.comp hc
  have hpG (q j) : G (Function.update q j (q j + 2 * Real.pi)) = G q :=
    congrArg Complex.ofReal (hp q j)
  have heG (q) : G (-q) = conj (G q) := by simp only [G, he, conj_ofReal]
  have hcoeff (z : Site) : fourierCoeff4 G z = (K z : ℂ) := by
    have hr := coeff_real hcG z
    have hi := congrArg Complex.im (fourierCoeff_conj_of_reflect heG z)
    apply Complex.ext
    · simpa only [ofReal_re, ← hK z] using hr
    · simpa only [conj_im, ofReal_im] using (show (fourierCoeff4 G z).im = 0 by
        rw [conj_im] at hi
        linarith)
  have hsG : Summable (fun z => ‖fourierCoeff4 G z‖) := by
    simpa only [hcoeff, norm_real] using hs
  let t := (2 * Real.pi)⁻¹ • q
  have ht : (2 * Real.pi) • t = q := smul_inv_smul₀ (by positivity [Real.pi_pos]) q
  have hh := periodicFourier_inversion G hcG hpG hsG t
  rw [ht] at hh
  have hr := Complex.reCLM.hasSum hh
  simpa only [ContinuousLinearMap.coe_restrictScalars', reCLM_apply, G, ofReal_re, hcoeff,
    re_ofReal_mul, ← ofReal_neg, ← neg_mul, exp_ofReal_mul_I_re, Real.cos_neg, momentumDot] using hr

end Phi44.Proofs.Z4Kernels
