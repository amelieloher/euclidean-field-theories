module

public import KPZ.Proofs.Sec08.BoundedInput.Cubes
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KPZ.Proofs.Sec08.Chaining.Minkowski
import KPZ.Proofs.Sec08.Chaining.Level
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A weighted lattice maximum from pointwise moments
(Step 2 of the proof of Lemma 8.11). -/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.BoundedInputProof

/-- At moment order at least 64 the lattice counting cost in dimension at most four
is absorbed by the available factor `r^(-1/8)`. -/
public theorem lattice_moment {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} (hι : Fintype.card ι ≤ 4) {q B r : ℝ} (hq : 64 ≤ q)
    (hB : 0 ≤ B) (hr : 1 ≤ r) {X : (ι → ℤ) → Ω → ℝ}
    (hX : ∀ k, Measurable (X k))
    (hXnorm : ∀ k, eLpNorm (X k) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (B * r ^ (-(1 / 8) : ℝ))) :
    ∃ T : Ω → ℝ, MemLp T (ENNReal.ofReal q) P ∧
      eLpNorm T (ENNReal.ofReal q) P ≤ ENNReal.ofReal (80 * B) ∧
      ∀ᵐ ω ∂P, 0 ≤ T ω ∧ ∀ (k : ι → ℤ) (w : ℝ), 0 ≤ w →
        (∀ j, |(k j : ℝ)| ≤ r * w) → |X k ω| ≤ T ω * (1 + w) := by
  have hql : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 := zero_lt_one.trans_le hr
  let R (j : ℕ) := (2 : ℝ) ^ (j + 1) * r
  let c (j : ℕ) := ((2 : ℝ) ^ j)⁻¹
  let Y (j : ℕ) (ω : Ω) :=
    ENNReal.ofReal (c j) * (latticeCube ι (R j)).sup (fun k => ENNReal.ofReal |X k ω|)
  have hR (j : ℕ) : 1 ≤ R j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hr
  have hc (j : ℕ) : 0 < c j := by dsimp only [c]; positivity
  have hm (k : ι → ℤ) : AEMeasurable (fun ω => ENNReal.ofReal |X k ω|) P :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hX k))).aemeasurable
  have hsupm (j : ℕ) := Chaining.aemeasurable_finset_sup (latticeCube ι (R j))
    (fun k ω => ENNReal.ofReal |X k ω|) (fun k _ => hm k)
  have hYm (j : ℕ) : AEMeasurable (Y j) P := aemeasurable_const.mul (hsupm j)
  let Te (ω : Ω) := ∑' j, Y j ω
  have hTm : AEMeasurable Te P := AEMeasurable.tsum hYm
  have hY (j : ℕ) :
      eLpNorm (Y j) (ENNReal.ofReal q) P ≤ ENNReal.ofReal ((20 * B) * (3 / 4 : ℝ) ^ j) := by
    have hcard : ((latticeCube ι (R j)).card : ℝ≥0∞) ≤ ENNReal.ofReal ((5 * R j) ^ 4) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (latticeCube_card (hR j) |>.trans
        (pow_le_pow_right₀ (by linarith [hR j]) hι))
    have hj : 0 ≤ 1 / q := by positivity
    have hcn :
        ((latticeCube ι (R j)).card : ℝ≥0∞) ^ (1 / q) ≤ ENNReal.ofReal ((5 * R j) ^ (1 / 16 : ℝ)) := by
      refine (ENNReal.rpow_le_rpow hcard hj).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hj, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      have hex : (4 : ℝ) * (1 / q) ≤ 1 / 16 := by
        rw [← mul_div_assoc, mul_one]
        exact (div_le_iff₀ hq0).2 (by linarith only [hq])
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith [hR j]) (by simpa using hex))
    have hsup := Chaining.eLpNorm_sup_le (latticeCube ι (R j))
      (fun k ω => ENNReal.ofReal |X k ω|) (fun k _ => hm k) hq0
      (b := ENNReal.ofReal (B * r ^ (-(1 / 8) : ℝ))) fun k _ => by
        apply le_trans _ (hXnorm k)
        apply eLpNorm_mono_enorm_ae (hm k).aestronglyMeasurable
        exact ae_of_all _ fun ω => by rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
    have hco : c j * ((5 * R j) ^ (1 / 16 : ℝ) * (B * r ^ (-(1 / 8) : ℝ))) ≤
        (20 * B) * (3 / 4 : ℝ) ^ j := by
      have hR' : 5 * R j = 10 * (2 : ℝ) ^ j * r := by dsimp only [R]; rw [pow_succ]; ring
      rw [hR', Real.mul_rpow (by positivity) hr0.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hneg : r ^ (1 / 16 : ℝ) * r ^ (-(1 / 8) : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hr0, ← Real.rpow_zero r]
        exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      have hten : (10 : ℝ) ^ (1 / 16 : ℝ) ≤ 20 := by
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
          (by norm_num : (1 / 16 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; norm_num)
      have htwo : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 3 / 2 := by
        apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 16)).1
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (1 / 16 : ℝ) * 16 = 1 by norm_num,
          Real.rpow_one, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      calc
        _ = (10 : ℝ) ^ (1 / 16 : ℝ) * B *
              (r ^ (1 / 16 : ℝ) * r ^ (-(1 / 8) : ℝ)) *
              (((2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 / 16 : ℝ)) ^ j) := by
          dsimp only [c]
          rw [mul_pow, inv_pow]
          ring
        _ ≤ _ := by
          have hratio : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 3 / 4 := by linarith
          calc
            _ ≤ (20 * B) * 1 * (3 / 4 : ℝ) ^ j :=
              mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_right hten hB) hneg (by positivity) (by positivity))
                (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (by positivity)
            _ = _ := by rw [mul_one]
    calc
      _ ≤ ENNReal.ofReal (c j) *
          eLpNorm (fun ω => (latticeCube ι (R j)).sup fun k => ENNReal.ofReal |X k ω|)
            (ENNReal.ofReal q) P := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (hYm j).aestronglyMeasurable
        exact ae_of_all _ fun _ => by simp only [enorm_eq_self, Y, le_refl]
      _ ≤ ENNReal.ofReal (c j) * (ENNReal.ofReal ((5 * R j) ^ (1 / 16 : ℝ)) *
          ENNReal.ofReal (B * r ^ (-(1 / 8) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsup.trans (mul_le_mul_of_nonneg_right hcn (by positivity))) (by positivity)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hc j).le]
        exact ENNReal.ofReal_le_ofReal hco
  have hTnorm : eLpNorm Te (ENNReal.ofReal q) P ≤ ENNReal.ofReal (80 * B) := by
    apply (Chaining.eLpNorm_tsum_le Y hYm (by simpa using ENNReal.ofReal_le_ofReal hql)
      ENNReal.ofReal_ne_top).trans
    calc
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((20 * B) * (3 / 4 : ℝ) ^ j) := ENNReal.tsum_le_tsum hY
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left _)]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)]
        congr 1
        ring
  have hmem : eLpNorm Te (ENNReal.ofReal q) P < ⊤ := hTnorm.trans_lt ENNReal.ofReal_lt_top
  have hfin : ∀ᵐ ω ∂P, Te ω ≠ ⊤ := by
    have hmom : (∫⁻ ω, (Te ω) ^ q ∂P) ≠ ⊤ := by
      intro htop
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity : ENNReal.ofReal q ≠ 0)
        ENNReal.ofReal_ne_top hTm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hmem
      simp only [enorm_eq_self, htop, ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / q), lt_irrefl] at hmem
    filter_upwards [ae_lt_top' (hTm.pow_const q) hmom] with ω hω
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos hq0] at hω
    exact (lt_irrefl _ hω)
  let T (ω : Ω) := (Te ω).toReal
  have hreal : eLpNorm T (ENNReal.ofReal q) P ≤ eLpNorm Te (ENNReal.ofReal q) P := by
    apply eLpNorm_mono_enorm_ae hTm.ennreal_toReal.aestronglyMeasurable
    filter_upwards [hfin] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω, enorm_eq_self]
  refine ⟨T, hreal.trans_lt hmem, hreal.trans hTnorm, ?_⟩
  filter_upwards [hfin] with ω hω
  refine ⟨ENNReal.toReal_nonneg, fun k w hw hk => ?_⟩
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (le_add_of_nonneg_right hw : 1 ≤ 1 + w)
    (by norm_num : (1 : ℝ) < 2)
  have hkR : k ∈ latticeCube ι (R j) := mem_latticeCube fun i => (hk i).trans (by
    change r * w ≤ (2 : ℝ) ^ (j + 1) * r
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_right (by linarith only [hj']) hr0.le)
  have hsum : ENNReal.ofReal (c j * |X k ω|) ≤ Te ω := by
    rw [ENNReal.ofReal_mul (hc j).le]
    exact (mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun k => ENNReal.ofReal |X k ω|) hkR)
      (by positivity)).trans (ENNReal.le_tsum (f := fun i => Y i ω) j)
  have hule : c j * |X k ω| ≤ T ω := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    simpa only [T, ENNReal.ofReal_toReal hω] using hsum
  have hle : |X k ω| ≤ T ω * (2 : ℝ) ^ j := by
    dsimp only [c] at hule
    rw [← div_eq_inv_mul] at hule
    exact (div_le_iff₀ (by positivity)).1 hule
  exact hle.trans (mul_le_mul_of_nonneg_left hj ENNReal.toReal_nonneg)

end KPZ.BoundedInputProof
