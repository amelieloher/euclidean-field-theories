module

public import YMFlow.M1.Proofs.Symbols.ConjPair
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Haar.Haar03

/-!
# (e.conj), pairing: the alias change of variables for the quadratic form
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix MeasureTheory

theorem ff_bound (g : Field ℤ ℝ) (hg : Summable fun e => |g e|) (i i' : Dir) (k k' : Dir → ℝ) :
    ‖star (fourierField g k i) * fourierField g k' i'‖ ≤ (∑' e, |g e|) * ∑' e, |g e| := by
  rw [norm_mul, norm_star]
  exact mul_le_mul (Lib.Haar.norm_fourierField_le g hg k i) (Lib.Haar.norm_fourierField_le g hg k' i')
    (norm_nonneg _) ((norm_nonneg _).trans (Lib.Haar.norm_fourierField_le g hg k i))

theorem integral_pair_entry {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (g : Field ℤ ℝ)
    (hg : Summable fun e => |g e|) (i i' : Dir) :
    ∫ k in kbox, star (fourierField g (((b : ℝ) ^ j) • k) i) * conjEntry b r j Y i i' k *
        fourierField g (((b : ℝ) ^ j) • k) i' =
      ∫ k in kbox, star (fourierField g k i) * conjSymbol b r j Y k i i' * fourierField g k i' := by
  have hbj : Odd (b ^ j) := hb.pow
  have hcs : Continuous fun k : Dir → ℝ => ((b : ℝ) ^ j) • k := continuous_const_smul _
  have hΦ : IntegrableOn (fun k => star (fourierField g (((b : ℝ) ^ j) • k) i) *
      conjEntry b r j Y i i' k * fourierField g (((b : ℝ) ^ j) • k) i') kbox :=
    integrableOn_sandwich (fun k => fourierField g (((b : ℝ) ^ j) • k) i)
      (fun k => fourierField g (((b : ℝ) ^ j) • k) i') _
      ((Lib.Haar.continuous_fourierField g hg i).comp hcs) ((Lib.Haar.continuous_fourierField g hg i').comp hcs) _
      (fun k => ff_bound g hg i i' _ _) (integrableOn_conjEntry hb r j Y hY i i')
  have hdec := Lib.Haar.integral_kbox_decomp hbj _ hΦ
  have e : ∀ z : Pt ℤ, (fun k => star (fourierField g (((b : ℝ) ^ j) • Lib.Haar.fm ((b ^ j : ℕ) : ℝ) z k) i) *
      conjEntry b r j Y i i' (Lib.Haar.fm ((b ^ j : ℕ) : ℝ) z k) *
        fourierField g (((b : ℝ) ^ j) • Lib.Haar.fm ((b ^ j : ℕ) : ℝ) z k) i') =
      fun k => star (fourierField g k i) * conjEntry b r j Y i i' (fineMom b j k z) *
        fourierField g k i' := by
    intro z
    funext k
    rw [← Lib.Haar.fineMom_eq, smul_fineMom hb, fourierField_add_int, fourierField_add_int]
  have hz : ∀ z ∈ centredCube (b ^ j), Integrable (fun k => star (fourierField g k i) *
      conjEntry b r j Y i i' (fineMom b j k z) * fourierField g k i') (volume.restrict kbox) :=
    fun z hz => integrableOn_sandwich (fun k => fourierField g k i) (fun k => fourierField g k i') _
      (Lib.Haar.continuous_fourierField g hg i) (Lib.Haar.continuous_fourierField g hg i') _
      (fun k => ff_bound g hg i i' _ _) (integrableOn_conjEntry_fm hb r j Y hY i i' hz)
  rw [hdec]
  simp_rw [e]
  have hL : ∫ k in kbox, star (fourierField g k i) * conjSymbol b r j Y k i i' *
      fourierField g k i' = (ellC b j)⁻¹ ^ 4 * ∑ z ∈ centredCube (b ^ j), ∫ k in kbox,
        star (fourierField g k i) * conjEntry b r j Y i i' (fineMom b j k z) *
          fourierField g k i' := by
    calc _ = ∫ k in kbox, (ellC b j)⁻¹ ^ 4 * ∑ z ∈ centredCube (b ^ j),
          (star (fourierField g k i) * conjEntry b r j Y i i' (fineMom b j k z) *
            fourierField g k i') := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          simp only
          rw [conjSymbol_apply]
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [integral_const_mul, integral_finsetSum _ hz]
  rw [hL, Complex.real_smul]
  simp only [ellC]
  push_cast
  rw [inv_pow]

theorem quad_expand (v w : Dir → ℂ) (M : Matrix Dir Dir ℂ) :
    star v ⬝ᵥ (M *ᵥ w) = ∑ i, ∑ i', star (v i) * M i i' * w i' := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

theorem pairing_identity {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (g : Field ℤ ℝ)
    (hg : Summable fun e => |g e|) :
    fourierPair Y ((Tpow b r j).transpose.act g) ((Tpow b r j).transpose.act g) =
      fourierPair (conjSymbol b r j Y) g g := by
  have hcs : Continuous fun k : Dir → ℝ => ((b : ℝ) ^ j) • k := continuous_const_smul _
  unfold fourierPair
  congr 2
  have eL : ∀ k : Dir → ℝ, star (fourierField ((Tpow b r j).transpose.act g) k) ⬝ᵥ
      (Y k *ᵥ fourierField ((Tpow b r j).transpose.act g) k) = ∑ i, ∑ i',
        star (fourierField g (((b : ℝ) ^ j) • k) i) * conjEntry b r j Y i i' k *
          fourierField g (((b : ℝ) ^ j) • k) i' := by
    intro k
    rw [quad_expand]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    have h1 : fourierField ((Tpow b r j).transpose.act g) k = fun i =>
        star (tdiag b r j i k) * fourierField g (((b : ℝ) ^ j) • k) i :=
      funext fun i => fourierField_transpose hb r j g hg k i
    rw [h1, conjEntry_eq]
    simp only [star_mul', star_star]
    ring
  have eR : ∀ k : Dir → ℝ, star (fourierField g k) ⬝ᵥ (conjSymbol b r j Y k *ᵥ fourierField g k) =
      ∑ i, ∑ i', star (fourierField g k i) * conjSymbol b r j Y k i i' * fourierField g k i' :=
    fun k => quad_expand _ _ _
  simp_rw [eL, eR]
  have hL : ∀ i i', IntegrableOn (fun k => star (fourierField g (((b : ℝ) ^ j) • k) i) *
      conjEntry b r j Y i i' k * fourierField g (((b : ℝ) ^ j) • k) i') kbox := fun i i' =>
    integrableOn_sandwich (fun k => fourierField g (((b : ℝ) ^ j) • k) i)
      (fun k => fourierField g (((b : ℝ) ^ j) • k) i') _
      ((Lib.Haar.continuous_fourierField g hg i).comp hcs) ((Lib.Haar.continuous_fourierField g hg i').comp hcs) _
      (fun k => ff_bound g hg i i' _ _) (integrableOn_conjEntry hb r j Y hY i i')
  have hR : ∀ i i', IntegrableOn (fun k => star (fourierField g k i) * conjSymbol b r j Y k i i' *
      fourierField g k i') kbox := fun i i' =>
    integrableOn_sandwich (fun k => fourierField g k i) (fun k => fourierField g k i') _
      (Lib.Haar.continuous_fourierField g hg i) (Lib.Haar.continuous_fourierField g hg i') _
      (fun k => ff_bound g hg i i' _ _) (integrableOn_conjSymbol hb r j Y hY i i')
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun i' _ => hL i i'),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun i' _ => hR i i')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun i' _ => hL i i'), integral_finsetSum _ (fun i' _ => hR i i')]
  exact Finset.sum_congr rfl fun i' _ => integral_pair_entry hb r j Y hY g hg i i'

end YMFlow.M1.Symbols
