module

public import Phi44.Proofs.P1.DynExist.Chaining
public import Phi44.Proofs.P1.DynExist.CoreBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A second-moment bound for the chaining majorant

If the increments of `b` over `[0,T]` have fourth moment at most `c₄ (t-s)²`, then `𝔼 (chainSup b T)² ≤ 30 T (1 + c₄)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- AM–GM: `D² ≤ λ/2 + D⁴/(2λ)`. -/
theorem sq_le_amgm {D l : ℝ} (hl : 0 < l) : D ^ 2 ≤ l / 2 + D ^ 4 / (2 * l) := by
  rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (D ^ 2 - l)]

omit [IsProbabilityMeasure P] in
theorem aemeasurable_sup'_fun {g : ℕ → Ω → ℝ} (s : Finset ℕ) (hs : s.Nonempty) (hg : ∀ k ∈ s, AEMeasurable (g k) P) :
    AEMeasurable (fun ω => s.sup' hs fun k => g k ω) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (by simp)
  | cons a s ha hs ih =>
    have := (hg a (by simp)).sup (ih fun k hk => hg k (by simp [hk]))
    convert this using 1
    funext ω
    rw [Finset.sup'_cons hs]
    rfl

omit [IsProbabilityMeasure P] in
theorem aemeasurable_Dn {b : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T) (hm : ∀ s ∈ Set.Icc 0 T, AEMeasurable (b s) P)
    (n : ℕ) : AEMeasurable (fun ω => Dn (b · ω) T n) P := by
  unfold Dn
  refine aemeasurable_sup'_fun (g := fun k ω => |b (((k : ℝ) + 1) * T / 2 ^ n) ω - b ((k : ℝ) * T / 2 ^ n) ω|) _ _ ?_
  intro k hk
  have hk' : k < 2 ^ n := Finset.mem_range.mp hk
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((k : ℝ) + 1) * T / 2 ^ n ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hpow]
    have : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk'
    nlinarith
  have h2 : (k : ℝ) * T / 2 ^ n ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hpow]
    have : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk'.le
    nlinarith
  exact ((hm _ h1).sub (hm _ h2)).norm

theorem lintegral_Dn_sq_le {b : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 < T) (hm : ∀ s ∈ Set.Icc 0 T, AEMeasurable (b s) P)
    {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s ≤ t →
      ∫⁻ ω, ENNReal.ofReal ((b t ω - b s ω) ^ 4) ∂P ≤ ENNReal.ofReal (c * (t - s) ^ 2)) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Dn (b · ω) T n ^ 2) ∂P ≤
      ENNReal.ofReal (T / 2 * ((3 / 4 : ℝ) ^ n + c * (2 / 3 : ℝ) ^ n)) := by
  set l : ℝ := T * (3 / 4 : ℝ) ^ n with hl
  have hl0 : 0 < l := by positivity
  set Δ : ℕ → Ω → ℝ := fun k ω => b (((k : ℝ) + 1) * T / 2 ^ n) ω - b ((k : ℝ) * T / 2 ^ n) ω with hΔ
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have hmem : ∀ k ∈ Finset.range (2 ^ n), ((k : ℝ) * T / 2 ^ n ∈ Set.Icc 0 T ∧
      ((k : ℝ) + 1) * T / 2 ^ n ∈ Set.Icc 0 T) := by
    intro k hk
    have hk' : k < 2 ^ n := Finset.mem_range.mp hk
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · rw [div_le_iff₀ hpow]
      have : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk'.le
      nlinarith
    · rw [div_le_iff₀ hpow]
      have : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk'
      nlinarith
  have hΔm : ∀ k ∈ Finset.range (2 ^ n), AEMeasurable (Δ k) P := fun k hk =>
    (hm _ (hmem k hk).2).sub (hm _ (hmem k hk).1)
  have hΔ4 : ∀ k ∈ Finset.range (2 ^ n), ∫⁻ ω, ENNReal.ofReal (Δ k ω ^ 4) ∂P ≤
      ENNReal.ofReal (c * (T / 2 ^ n) ^ 2) := by
    intro k hk
    refine (hinc _ (hmem k hk).1 _ (hmem k hk).2 ?_).trans (le_of_eq ?_)
    · rw [div_le_div_iff_of_pos_right hpow]; nlinarith
    · congr 2
      field_simp
      ring
  have hpt : ∀ ω, Dn (b · ω) T n ^ 2 ≤ l / 2 + (1 / (2 * l)) * ∑ k ∈ Finset.range (2 ^ n), Δ k ω ^ 4 := fun ω => by
    refine (sq_le_amgm hl0).trans ?_
    rw [one_div, ← div_eq_inv_mul]
    gcongr
    exact Dn_pow_four_le (b · ω) T n
  calc ∫⁻ ω, ENNReal.ofReal (Dn (b · ω) T n ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (l / 2 + (1 / (2 * l)) * ∑ k ∈ Finset.range (2 ^ n), Δ k ω ^ 4) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (l / 2) + ENNReal.ofReal (1 / (2 * l)) *
          ∑ k ∈ Finset.range (2 ^ n), ∫⁻ ω, ENNReal.ofReal (Δ k ω ^ 4) ∂P := by
        rw [lintegral_ofReal_add (fun ω => by positivity)
          (fun ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by positivity)) aemeasurable_const]
        rw [lintegral_const, measure_univ, mul_one, lintegral_ofReal_const_mul (by positivity),
          lintegral_ofReal_sum (fun k ω => by positivity) (fun k hk => (hΔm k hk).pow_const 4)]
    _ ≤ ENNReal.ofReal (l / 2) + ENNReal.ofReal (1 / (2 * l)) *
          ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (c * (T / 2 ^ n) ^ 2) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum hΔ4))
    _ = ENNReal.ofReal (l / 2 + 1 / (2 * l) * (2 ^ n * (c * (T / 2 ^ n) ^ 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h1 : ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (T / 2 * ((3 / 4 : ℝ) ^ n + c * (2 / 3 : ℝ) ^ n)) := by
        congr 1
        rw [hl]
        have h34 : (0 : ℝ) < (3 / 4) ^ n := by positivity
        have key : (2 : ℝ) ^ n * ((3 / 4) ^ n * (2 / 3) ^ n) = 1 := by
          rw [← mul_pow, ← mul_pow]; norm_num
        have hy : ((2 : ℝ) / 3) ^ n = 1 / ((3 / 4) ^ n * 2 ^ n) := by
          field_simp; linarith
        rw [hy]
        field_simp

private theorem geom_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun n _ => by positivity

theorem lintegral_partial_sq_le {b : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 < T)
    (hm : ∀ s ∈ Set.Icc 0 T, AEMeasurable (b s) P) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s ≤ t →
      ∫⁻ ω, ENNReal.ofReal ((b t ω - b s ω) ^ 4) ∂P ≤ ENNReal.ofReal (c * (t - s) ^ 2)) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2) ∂P ≤
      ENNReal.ofReal (30 * T * (1 + c)) := by
  set a : ℕ → ℝ := fun n => (7 / 8 : ℝ) ^ n with ha
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have hpt : ∀ ω, (∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2 ≤
      (∑ n ∈ Finset.range (N + 1), a n) * ∑ n ∈ Finset.range (N + 1), (Dn (b · ω) T n ^ 2 / a n) := fun ω =>
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun n _ => (ha0 n).le)
      (fun n _ => div_nonneg (sq_nonneg _) (ha0 n).le) (fun n _ => by
        rw [mul_div_cancel₀ _ (ha0 n).ne'])
  have hA : ∑ n ∈ Finset.range (N + 1), a n ≤ 8 := by
    have := geom_bound (7 / 8) (by norm_num) (by norm_num) (N + 1)
    norm_num at this
    simpa [ha] using this
  have hA0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), a n := Finset.sum_nonneg fun n _ => (ha0 n).le
  have hD : ∀ n, AEMeasurable (fun ω => Dn (b · ω) T n ^ 2 / a n) P := fun n =>
    (((aemeasurable_Dn hT.le hm n).pow_const 2).div_const _)
  calc ∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N + 1), a n) *
          ∑ n ∈ Finset.range (N + 1), (Dn (b · ω) T n ^ 2 / a n)) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), a n) *
          ∑ n ∈ Finset.range (N + 1), ∫⁻ ω, ENNReal.ofReal (Dn (b · ω) T n ^ 2 / a n) ∂P := by
        rw [lintegral_ofReal_const_mul hA0,
          lintegral_ofReal_sum (fun n ω => div_nonneg (sq_nonneg _) (ha0 n).le) (fun n _ => hD n)]
    _ ≤ ENNReal.ofReal 8 * ∑ n ∈ Finset.range (N + 1),
          ENNReal.ofReal (T / 2 * ((6 / 7 : ℝ) ^ n + c * (16 / 21 : ℝ) ^ n)) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal hA) (Finset.sum_le_sum fun n _ => ?_)
        have h1 : ∫⁻ ω, ENNReal.ofReal (Dn (b · ω) T n ^ 2 / a n) ∂P =
            ENNReal.ofReal (1 / a n) * ∫⁻ ω, ENNReal.ofReal (Dn (b · ω) T n ^ 2) ∂P := by
          rw [← lintegral_ofReal_const_mul (by have := ha0 n; positivity)]
          congr 1; funext ω; congr 1; ring
        rw [h1]
        refine (mul_le_mul' le_rfl (lintegral_Dn_sq_le hT hm hc hinc n)).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by have := ha0 n; positivity)]
        congr 1
        simp only [ha]
        have e1 : ((3 / 4 : ℝ) ^ n) / (7 / 8) ^ n = (6 / 7) ^ n := by rw [← div_pow]; norm_num
        have e2 : ((2 / 3 : ℝ) ^ n) / (7 / 8) ^ n = (16 / 21) ^ n := by rw [← div_pow]; norm_num
        have h78 : (0 : ℝ) < (7 / 8) ^ n := by positivity
        field_simp
        rw [← e1, ← e2]
        field_simp
    _ = ENNReal.ofReal (8 * ∑ n ∈ Finset.range (N + 1), (T / 2 * ((6 / 7 : ℝ) ^ n + c * (16 / 21 : ℝ) ^ n))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
    _ ≤ ENNReal.ofReal (30 * T * (1 + c)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have g1 := geom_bound (6 / 7) (by norm_num) (by norm_num) (N + 1)
        have g2 := geom_bound (16 / 21) (by norm_num) (by norm_num) (N + 1)
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        norm_num at g1 g2
        nlinarith [mul_le_mul_of_nonneg_left g2 hc, hT]

omit [IsProbabilityMeasure P] in
theorem aemeasurable_partial {b : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T) (hm : ∀ s ∈ Set.Icc 0 T, AEMeasurable (b s) P)
    (N : ℕ) : AEMeasurable (fun ω => ∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) P :=
  Finset.aemeasurable_fun_sum _ fun n _ => aemeasurable_Dn hT hm n

/-- **The chaining majorant has bounded second moment.** -/
theorem lintegral_chainSup_sq_le {b : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 < T)
    (hm : ∀ s ∈ Set.Icc 0 T, AEMeasurable (b s) P) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s ≤ t →
      ∫⁻ ω, ENNReal.ofReal ((b t ω - b s ω) ^ 4) ∂P ≤ ENNReal.ofReal (c * (t - s) ^ 2)) :
    ∫⁻ ω, chainSup (b · ω) T ^ 2 ∂P ≤ ENNReal.ofReal (30 * T * (1 + c)) := by
  have hmono : ∀ ω, Monotone fun N : ℕ => ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2 :=
    fun ω N M hNM => by
      refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ => Dn_nonneg _ _ _
  have hsq : ∀ ω, chainSup (b · ω) T ^ 2 =
      ⨆ N : ℕ, ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2 := fun ω => by
    unfold chainSup
    have hm' : Monotone fun N : ℕ => ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) :=
      fun N M hNM => ENNReal.ofReal_le_ofReal
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ => Dn_nonneg _ _ _)
    exact (Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ 2)
      (ENNReal.continuous_pow 2).continuousAt (fun x y hxy => pow_le_pow_left' hxy 2) (by simp)).symm ▸ rfl
  simp_rw [hsq]
  rw [lintegral_iSup' (f := fun (N : ℕ) (ω : Ω) =>
      ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2)
    (fun N => ((ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_partial hT.le hm N)).pow_const 2))
    (Filter.Eventually.of_forall hmono)]
  refine iSup_le fun N => ?_
  have := lintegral_partial_sq_le hT hm hc hinc N
  calc ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2 ∂P
      = ∫⁻ ω, ENNReal.ofReal ((∑ n ∈ Finset.range (N + 1), Dn (b · ω) T n) ^ 2) ∂P := by
        congr 1; funext ω
        rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun n _ => Dn_nonneg _ _ _)]
    _ ≤ _ := this

end Phi44.Proofs.DynExist
