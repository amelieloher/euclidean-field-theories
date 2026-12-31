module

public import YMFlow.M1.Proofs.Symbols.ConjFour
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import YMFlow.Lib.Haar.Haar01

/-!
# (e.conj), pairing: `((T^*)^j g)^ (k) = T̂_j(k)* ĝ(ℓ_j k)`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix MeasureTheory

/-- The column sum of `T^j` at a fixed direction against a conjugated plane wave. -/
theorem row_conj {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) (i : Dir) (f : Link ℤ) :
    ∑' x : Pt ℤ, (Tpow b r j f (x, i) : ℂ) * star (ewave k x) =
      star (ewave (((b : ℝ) ^ j) • k) f.1 * That b r j (realK k) f.2 i) := by
  rw [← row_wave_single hb r j k i f, star_sum]
  let F : Link ℤ → ℂ := fun e => (Tpow b r j f e : ℂ) * (if e.2 = i then star (ewave k e.1) else 0)
  have h1 : ∑ e ∈ rowS b r j f, star ((Tpow b r j f e : ℂ) * (ewave k e.1 *
      (Pi.single i 1 : Dir → ℂ) e.2)) = ∑ e ∈ rowS b r j f, F e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [F, Pi.single_apply]
    split_ifs <;> simp
  rw [h1]
  have h2 : ∑ e ∈ rowS b r j f, F e = ∑' e, F e :=
    (tsum_eq_sum fun e he => by simp [F, Tpow_eq_zero_of_not_mem b r j f e he]).symm
  rw [h2]
  have hs : Summable F := summable_of_hasFiniteSupport
    ((rowS b r j f).finite_toSet.subset fun e he => by
      by_contra h
      exact he (by simp [F, Tpow_eq_zero_of_not_mem b r j f e h]))
  rw [hs.tsum_prod' fun x => (hs.prod_factor x)]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single i]
  · simp [F]
  · intro i' hi'
    simp [F, hi']

theorem fourierField_transpose {b : ℕ} (hb : Odd b) (r j : ℕ) (g : Field ℤ ℝ)
    (hg : Summable fun e => |g e|) (k : Dir → ℝ) (i : Dir) :
    fourierField ((Tpow b r j).transpose.act g) k i =
      star (tdiag b r j i k) * fourierField g (((b : ℝ) ^ j) • k) i := by
  unfold fourierField
  have e1 : ∀ x : Pt ℤ, (((Tpow b r j).transpose.act g (x, i) : ℝ) : ℂ) * star (ewave k x) =
      ∑' f : Link ℤ, ((Tpow b r j f (x, i) : ℂ) * (g f : ℂ)) * star (ewave k x) := by
    intro x
    rw [act_transpose_apply, Complex.ofReal_tsum, tsum_mul_right]
    simp
  simp_rw [e1]
  let φ : Pt ℤ → Link ℤ → ℂ := fun x f => ((Tpow b r j f (x, i) : ℂ) * (g f : ℂ)) * star (ewave k x)
  have hsr : Summable (fun p : Pt ℤ × Link ℤ => |Tpow b r j p.2 (p.1, i) * g p.2|) := by
    have := (summable_coeff hb r j g hg).comp_injective (i := fun p : Pt ℤ × Link ℤ =>
      ((p.2, (p.1, i)) : Link ℤ × Link ℤ)) (fun p q h => by
        have h1 := (Prod.ext_iff.1 h).1
        have h2 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
        exact Prod.ext h2 h1)
    refine this.congr fun p => ?_
    simp only [Function.comp, abs_mul, abs_of_nonneg (Tpow_nonneg b r j _ _)]
  have hs : Summable (Function.uncurry φ) := by
    refine Summable.of_norm (hsr.congr fun p => ?_)
    simp [φ, Function.uncurry, norm_ewave, abs_mul, abs_of_nonneg (Tpow_nonneg b r j _ _)]
  have h1 : ∀ x, Summable (φ x) := fun x => hs.prod_factor x
  have h2 : ∀ f, Summable (fun x => φ x f) := fun f => (hs.prod_symm).prod_factor f
  rw [← hs.tsum_comm' h1 h2]
  have hψ : Summable (fun f : Link ℤ => ∑' x, φ x f) := hs.prod_symm.prod
  have e2 : ∀ f : Link ℤ, ∑' x, φ x f =
      (g f : ℂ) * star (ewave (((b : ℝ) ^ j) • k) f.1 * That b r j (realK k) f.2 i) := by
    intro f
    simp only [φ]
    rw [← row_conj hb r j k i f, ← tsum_mul_left]
    exact tsum_congr fun x => by ring
  have hψ' : Summable (fun f : Link ℤ => (g f : ℂ) *
      star (ewave (((b : ℝ) ^ j) • k) f.1 * That b r j (realK k) f.2 i)) := hψ.congr e2
  rw [tsum_congr e2]
  refine (Summable.tsum_prod' hψ' fun y => Summable.of_finite).trans ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [tsum_eq_single i]
  · simp only [tdiag, star_mul']
    ring
  · intro i' hi'
    rw [That_offdiag b r j k hi']
    simp

theorem fourierField_add_int (g : Field ℤ ℝ) (k : Dir → ℝ) (n : Pt ℤ) (i : Dir) :
    fourierField g (k + fun α => 2 * Real.pi * (n α : ℝ)) i = fourierField g k i := by
  unfold fourierField
  simp_rw [Lib.Haar.ewave_add_int]

theorem integrableOn_sandwich (A B Z : (Dir → ℝ) → ℂ) (hA : Continuous A) (hB : Continuous B)
    (c : ℝ) (hc : ∀ k, ‖star (A k) * B k‖ ≤ c) (hZ : IntegrableOn Z kbox) :
    IntegrableOn (fun k => star (A k) * Z k * B k) kbox := by
  have := hZ.bdd_mul (f := fun k => star (A k) * B k) (hA.star.mul hB).aestronglyMeasurable
    (Filter.Eventually.of_forall hc)
  refine this.congr (Filter.Eventually.of_forall fun k => ?_)
  simp only
  ring

theorem integrableOn_conjEntry {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (i i' : Dir) :
    IntegrableOn (fun k => conjEntry b r j Y i i' k) kbox := by
  have hc : Continuous fun k : Dir → ℝ => tdiag b r j i k * star (tdiag b r j i' k) :=
    (continuous_tdiag b r j i).mul (continuous_tdiag b r j i').star
  have h2 := (hY i i').bdd_mul (c := ((b : ℝ) ^ j) * ((b : ℝ) ^ j)) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => by
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_tdiag_le hb r j i _) (norm_tdiag_le hb r j i' _) (norm_nonneg _)
        (by positivity))
  refine Integrable.congr h2 (Filter.Eventually.of_forall fun k => ?_)
  simp only [conjEntry_eq]
  ring

end YMFlow.M1.Symbols
