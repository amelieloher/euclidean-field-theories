module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Corollary 3.5 of the SHF paper on a torus: lattice averaging of an `L²` bound

`paper-shf/sections/03-junction.tex:243` uses the bound `e^{Ct}` of the three-particle semigroup
on `L²` of the torus; the library has it on `L²` of the plane (`Strong.semigroupAllTimes`, with the
periodised potential). This file proves the abstract transfer (`avg_pairing_sq_le`):

Let `τ : ℤ^ι → E` be a lattice of translations of a group `E` with a translation invariant
measure, `D` a fundamental domain (its translates are disjoint and cover `E`), `K ≥ 0` a kernel
invariant under the lattice, with `‖K f‖₂ ≤ c ‖f‖₂` on `L²(E)`. Then for `F ≥ 0` vanishing off `D`
and `G ≥ 0` periodic,
`(∫ F (K G))² ≤ c² ‖F‖²_{L²(E)} ‖G‖²_{L²(D)}`.

Proof (lattice averaging): truncate `G` to the cells of an `R`-box (`G_R`); for `λ` in an `N`-box,
`⟨F, K G_R⟩ = ⟨F(·-λ), K G_R(·-λ)⟩ ≤ ⟨F(·-λ), K G'⟩` with `G'` the truncation to an
`(N+2R)`-box; summing over `λ` and Cauchy–Schwarz,
`N^m ⟨F, K G_R⟩ ≤ c ‖∑_λ F(·-λ)‖ ‖G'‖ = c N^{m/2} (N+2R)^{m/2} ‖F‖ ‖G‖_D`; let `N → ∞`, then
`R → ∞` (monotone convergence). No decay of `K` is used.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace KPZ.SHF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box `[a, b)^ι` of integer vectors. -/
@[expose] public def avgBox (a b : ℤ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico a b

public theorem avgBox_card (a b : ℤ) :
    (avgBox (ι := ι) a b).card = (b - a).toNat ^ Fintype.card ι := by
  simp [avgBox, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const]

public theorem mem_avgBox {a b : ℤ} {k : ι → ℤ} : k ∈ avgBox a b ↔ ∀ i, a ≤ k i ∧ k i < b := by
  simp [avgBox, Fintype.mem_piFinset, Finset.mem_Ico]

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] [MeasurableSub E]
  {μ : Measure E} [μ.IsAddRightInvariant]

/-- The union of the cells `D + τ k`, `k ∈ S`. -/
@[expose] public def avgCells (τ : (ι → ℤ) →+ E) (D : Set E) (S : Finset (ι → ℤ)) : Set E :=
  {b | ∃ k ∈ S, b - τ k ∈ D}

omit [Fintype ι] [DecidableEq ι] [MeasurableAdd E] in
public theorem measurableSet_avgCells (τ : (ι → ℤ) →+ E) {D : Set E} (hD : MeasurableSet D)
    (S : Finset (ι → ℤ)) : MeasurableSet (avgCells τ D S) := by
  have : avgCells τ D S = ⋃ k ∈ S, (fun b => b - τ k) ⁻¹' D := by
    ext b
    simp [avgCells]
  rw [this]
  exact Finset.measurableSet_biUnion S fun k _ => measurable_sub_const _ hD

omit [Fintype ι] [DecidableEq ι] [MeasurableSub E] in
/-- Translating both variables of a pairing by a lattice vector. -/
private theorem avg_pairing_translate (τ : (ι → ℤ) →+ E) {K : E → E → ℝ≥0∞}
    (hKinv : ∀ k a b, K (a + τ k) (b + τ k) = K a b) (F H : E → ℝ≥0∞) (k : ι → ℤ) :
    ∫⁻ a, F a * ∫⁻ b, K a b * H b ∂μ ∂μ =
      ∫⁻ a, F (a - τ k) * ∫⁻ b, K a b * H (b - τ k) ∂μ ∂μ := by
  rw [← lintegral_add_right_eq_self (μ := μ)
    (fun a => F (a - τ k) * ∫⁻ b, K a b * H (b - τ k) ∂μ) (τ k)]
  refine lintegral_congr fun a => ?_
  simp only [add_sub_cancel_right]
  congr 1
  rw [← lintegral_add_right_eq_self (μ := μ) (fun b => K (a + τ k) b * H (b - τ k)) (τ k)]
  refine lintegral_congr fun b => ?_
  simp only [add_sub_cancel_right, hKinv]

omit [Fintype ι] [DecidableEq ι] in
/-- **The translates of `F` have disjoint supports**: `‖∑_{k ∈ S} F(·-τk)‖² = |S| ‖F‖²`. -/
private theorem avg_sum_sq (τ : (ι → ℤ) →+ E) {D : Set E}
    (hdisj : ∀ k k' x, x - τ k ∈ D → x - τ k' ∈ D → k = k') {F : E → ℝ≥0∞} (hF : Measurable F)
    (hFD : ∀ x, x ∉ D → F x = 0) (S : Finset (ι → ℤ)) :
    ∫⁻ a, (∑ k ∈ S, F (a - τ k)) ^ 2 ∂μ = S.card * ∫⁻ a, F a ^ 2 ∂μ := by
  have hpt (a : E) : (∑ k ∈ S, F (a - τ k)) ^ 2 = ∑ k ∈ S, F (a - τ k) ^ 2 := by
    by_cases h : ∃ k ∈ S, a - τ k ∈ D
    · obtain ⟨k₀, hk₀, hD₀⟩ := h
      have hz (k : ι → ℤ) (hk : k ≠ k₀) : F (a - τ k) = 0 :=
        hFD _ fun hD => hk (hdisj k k₀ a hD hD₀)
      rw [Finset.sum_eq_single k₀ (fun k _ hk => hz k hk) (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k _ hk => by rw [hz k hk]; simp)
          (fun h => absurd hk₀ h)]
    · push Not at h
      have hz (k : ι → ℤ) (hk : k ∈ S) : F (a - τ k) = 0 := hFD _ (h k hk)
      rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero fun k hk => by rw [hz k hk]; simp]
      simp
  simp_rw [hpt]
  rw [lintegral_finsetSum]
  · simp_rw [lintegral_sub_right_eq_self (μ := μ) (fun a => F a ^ 2)]
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro k _
    exact (hF.comp (measurable_sub_const _)).pow_const 2

omit [Fintype ι] [DecidableEq ι] in
/-- **A periodic function on finitely many cells**: `‖G 1_{cells}‖² ≤ |S| ‖G‖²_{L²(D)}`. -/
private theorem avg_cells_sq (τ : (ι → ℤ) →+ E) {D : Set E} (hD : MeasurableSet D)
    {G : E → ℝ≥0∞} (hG : Measurable G) (hGper : ∀ k x, G (x + τ k) = G x)
    (S : Finset (ι → ℤ)) :
    ∫⁻ b, (avgCells τ D S).indicator G b ^ 2 ∂μ ≤ S.card * ∫⁻ b in D, G b ^ 2 ∂μ := by
  have hpt (b : E) : (avgCells τ D S).indicator G b ^ 2 ≤
      ∑ k ∈ S, D.indicator (fun x => G x ^ 2) (b - τ k) := by
    by_cases hb : b ∈ avgCells τ D S
    · obtain ⟨k₀, hk₀, hD₀⟩ := hb
      rw [indicator_of_mem (show b ∈ avgCells τ D S from ⟨k₀, hk₀, hD₀⟩)]
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => D.indicator
        (fun x => G x ^ 2) (b - τ k)) (fun _ _ => zero_le) hk₀)
      rw [indicator_of_mem hD₀]
      have := hGper k₀ (b - τ k₀)
      rw [sub_add_cancel] at this
      rw [this]
    · rw [indicator_of_notMem hb]
      simp
  calc ∫⁻ b, (avgCells τ D S).indicator G b ^ 2 ∂μ
      ≤ ∫⁻ b, ∑ k ∈ S, D.indicator (fun x => G x ^ 2) (b - τ k) ∂μ := lintegral_mono hpt
    _ = ∑ k ∈ S, ∫⁻ b, D.indicator (fun x => G x ^ 2) b ∂μ := by
        rw [lintegral_finsetSum]
        · simp_rw [lintegral_sub_right_eq_self (μ := μ) (D.indicator fun x => G x ^ 2)]
        · intro k _
          exact ((hG.pow_const 2).indicator hD).comp (measurable_sub_const _)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, lintegral_indicator hD]

omit [AddCommGroup E] [MeasurableAdd E] [MeasurableSub E] [μ.IsAddRightInvariant] in
/-- Cauchy–Schwarz, squared. -/
private theorem avg_cs {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [ENNReal.rpow_two, Pi.mul_apply] at h
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ a, f a * g a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (zero_le) h 2
    _ = _ := by rw [mul_pow, hsq, hsq]

/-- `x ≤ ((N + r)/N)^m b` for all `N ≥ 1` gives `x ≤ b`. -/
private theorem avg_limit {x b : ℝ} (r : ℝ) (m : ℕ)
    (h : ∀ N : ℕ, 1 ≤ N → x ≤ (((N : ℝ) + r) / N) ^ m * b) : x ≤ b := by
  have ht : Tendsto (fun N : ℕ => (((N : ℝ) + r) / N) ^ m * b) atTop (𝓝 ((1 + 0) ^ m * b)) := by
    refine ((Tendsto.const_add 1 (tendsto_const_div_atTop_nhds_zero_nat r)).congr' ?_).pow m
      |>.mul_const b
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [add_zero, one_pow, one_mul] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨1, h⟩)

variable [SFinite μ]

/-- **Lattice averaging** of an `L²` bound: for `F ≥ 0` vanishing off the fundamental domain
`D` and periodic `G ≥ 0`, `(∫ F (K G))² ≤ c² ‖F‖² ‖G‖²_{L²(D)}`. -/
public theorem avg_pairing_sq_le (τ : (ι → ℤ) →+ E) {D : Set E} (hD : MeasurableSet D)
    (hdisj : ∀ k k' x, x - τ k ∈ D → x - τ k' ∈ D → k = k') (hcov : ∀ x, ∃ k, x - τ k ∈ D)
    {K : E → E → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    (hKinv : ∀ k a b, K (a + τ k) (b + τ k) = K a b) {c : ℝ≥0∞}
    (hop : ∀ f : E → ℝ≥0∞, Measurable f →
      ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ 2 ∂μ ≤ c ^ 2 * ∫⁻ y, f y ^ 2 ∂μ)
    {F G : E → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (hFD : ∀ x, x ∉ D → F x = 0)
    (hGper : ∀ k x, G (x + τ k) = G x) :
    (∫⁻ a, F a * ∫⁻ b, K a b * G b ∂μ ∂μ) ^ 2 ≤
      c ^ 2 * (∫⁻ a, F a ^ 2 ∂μ) * ∫⁻ b in D, G b ^ 2 ∂μ := by
  set B := c ^ 2 * (∫⁻ a, F a ^ 2 ∂μ) * ∫⁻ b in D, G b ^ 2 ∂μ with hB
  let U : ℕ → Set E := fun R => avgCells τ D (avgBox (-(R : ℤ)) R)
  have hUm (R : ℕ) : MeasurableSet (U R) := measurableSet_avgCells τ hD _
  have hInner (H : E → ℝ≥0∞) (hH : Measurable H) :
      Measurable fun a => ∫⁻ b, K a b * H b ∂μ :=
    (hK.mul (hH.comp measurable_snd)).lintegral_prod_right'
  -- the bound for each truncation `G 1_{U R}`
  have hR (R : ℕ) : (∫⁻ a, F a * ∫⁻ b, K a b * (U R).indicator G b ∂μ ∂μ) ^ 2 ≤ B := by
    set X := ∫⁻ a, F a * ∫⁻ b, K a b * (U R).indicator G b ∂μ ∂μ with hXdef
    by_cases hBt : B = ⊤
    · rw [hBt]
      exact le_top
    have hN (N : ℕ) (hNpos : 0 < N) : ((N : ℝ≥0∞) ^ Fintype.card ι) * X ^ 2 ≤
        (((N + 2 * R : ℕ) : ℝ≥0∞) ^ Fintype.card ι) * B := by
      set S := avgBox (ι := ι) 0 N
      set S' := avgBox (ι := ι) (-(R : ℤ)) (N + R)
      set G' := (avgCells τ D S').indicator G
      have hG' : Measurable G' := hG.indicator (measurableSet_avgCells τ hD S')
      have hcS : (S.card : ℝ≥0∞) = (N : ℝ≥0∞) ^ Fintype.card ι := by
        rw [avgBox_card]
        simp
      have hcS' : (S'.card : ℝ≥0∞) = ((N + 2 * R : ℕ) : ℝ≥0∞) ^ Fintype.card ι := by
        rw [avgBox_card]
        have : ((N : ℤ) + R - -(R : ℤ)).toNat = N + 2 * R := by omega
        rw [this]
        simp
      -- each translate is at most the pairing with `G'`
      have hk (k : ι → ℤ) (hk : k ∈ S) :
          X ≤ ∫⁻ a, F (a - τ k) * ∫⁻ b, K a b * G' b ∂μ ∂μ := by
        rw [hXdef, avg_pairing_translate τ hKinv F ((U R).indicator G) k]
        refine lintegral_mono fun a => mul_le_mul' le_rfl (lintegral_mono fun b => ?_)
        refine mul_le_mul' le_rfl ?_
        by_cases hb : b - τ k ∈ U R
        · obtain ⟨j, hj, hjD⟩ := hb
          have hmem : b ∈ avgCells τ D S' := by
            refine ⟨k + j, ?_, by rwa [map_add, ← sub_sub]⟩
            rw [mem_avgBox] at hj hk ⊢
            intro i
            have h1 := hj i
            have h2 := hk i
            simp only [Pi.add_apply]
            constructor <;> omega
          have hG'b : G' b = G b := indicator_of_mem hmem G
          rw [indicator_of_mem (show b - τ k ∈ U R from ⟨j, hj, hjD⟩), hG'b]
          have := hGper k (b - τ k)
          rw [sub_add_cancel] at this
          rw [this]
        · rw [indicator_of_notMem hb]
          exact zero_le
      have hsum : (S.card : ℝ≥0∞) * X ≤
          ∫⁻ a, (∑ k ∈ S, F (a - τ k)) * ∫⁻ b, K a b * G' b ∂μ ∂μ := by
        calc (S.card : ℝ≥0∞) * X = ∑ _k ∈ S, X := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ S, ∫⁻ a, F (a - τ k) * ∫⁻ b, K a b * G' b ∂μ ∂μ :=
              Finset.sum_le_sum hk
          _ = _ := by
              rw [← lintegral_finsetSum]
              · simp_rw [Finset.sum_mul]
              · intro k _
                exact (hF.comp (measurable_sub_const _)).mul (hInner G' hG')
      have hcs := avg_cs (μ := μ)
        (f := fun a => ∑ k ∈ S, F (a - τ k)) (g := fun a => ∫⁻ b, K a b * G' b ∂μ)
        (Finset.measurable_sum _ fun k _ => hF.comp (measurable_sub_const _)).aemeasurable
        (hInner G' hG').aemeasurable
      rw [avg_sum_sq τ hdisj hF hFD S] at hcs
      have hop' := (hop G' hG').trans
        (mul_le_mul' le_rfl (avg_cells_sq τ hD hG hGper S'))
      -- `(|S| X)² ≤ |S| ‖F‖² c² |S'| ‖G‖²_D`
      have h2 : ((S.card : ℝ≥0∞) * X) ^ 2 ≤
          (S.card : ℝ≥0∞) * (S'.card * B) := by
        calc ((S.card : ℝ≥0∞) * X) ^ 2
            ≤ (∫⁻ a, (∑ k ∈ S, F (a - τ k)) * ∫⁻ b, K a b * G' b ∂μ ∂μ) ^ 2 := by gcongr
          _ ≤ (S.card * ∫⁻ a, F a ^ 2 ∂μ) *
              ∫⁻ a, (∫⁻ b, K a b * G' b ∂μ) ^ 2 ∂μ := hcs
          _ ≤ (S.card * ∫⁻ a, F a ^ 2 ∂μ) *
              (c ^ 2 * (S'.card * ∫⁻ b in D, G b ^ 2 ∂μ)) := by gcongr
          _ = (S.card : ℝ≥0∞) * (S'.card * B) := by rw [hB]; ring
      have hS0 : (S.card : ℝ≥0∞) ≠ 0 := by
        rw [hcS]
        exact pow_ne_zero _ (by exact_mod_cast hNpos.ne')
      have hSt : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [mul_pow, sq (S.card : ℝ≥0∞), mul_assoc] at h2
      have h3 := (ENNReal.mul_le_mul_iff_right hS0 hSt).1 h2
      rw [← hcS, ← hcS']
      exact h3
    -- let `N → ∞`
    have hX1 := hN 1 one_pos
    simp only [Nat.cast_one, one_pow, one_mul] at hX1
    have hYt : X ^ 2 ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hBt)
        hX1
    have key (N : ℕ) (hN1 : 1 ≤ N) : (N : ℝ) ^ Fintype.card ι * (X ^ 2).toReal ≤
        ((N : ℝ) + 2 * R) ^ Fintype.card ι * B.toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hBt) (hN N hN1)
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
      push_cast at h
      simpa [ENNReal.toReal_pow] using h
    rw [← ENNReal.ofReal_toReal hYt, ← ENNReal.ofReal_toReal hBt]
    refine ENNReal.ofReal_le_ofReal (avg_limit (2 * R) (Fintype.card ι) fun N hN1 => ?_)
    have hNp : (0 : ℝ) < (N : ℝ) ^ Fintype.card ι := by
      have : (0 : ℝ) < N := by exact_mod_cast hN1
      positivity
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hNp, mul_comm]
    exact key N hN1
  -- monotone convergence in `R`
  have hmono : Monotone U := by
    intro R R' hRR' b ⟨k, hk, hkD⟩
    refine ⟨k, ?_, hkD⟩
    rw [mem_avgBox] at hk ⊢
    intro i
    have := hk i
    constructor <;> omega
  have hsup (b : E) : ⨆ R, (U R).indicator G b = G b := by
    refine le_antisymm (iSup_le fun R => indicator_le_self _ _ b) ?_
    obtain ⟨k, hk⟩ := hcov b
    refine le_iSup_of_le (∑ i, (k i).natAbs + 1) ?_
    rw [indicator_of_mem]
    refine ⟨k, ?_, hk⟩
    rw [mem_avgBox]
    intro i
    have h := Finset.single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    generalize (∑ i, (k i).natAbs) = S at h ⊢
    have h' : |k i| ≤ (S : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    have h'' := abs_le.1 h'
    push_cast
    constructor <;> omega
  have hX : ∫⁻ a, F a * ∫⁻ b, K a b * G b ∂μ ∂μ =
      ⨆ R, ∫⁻ a, F a * ∫⁻ b, K a b * (U R).indicator G b ∂μ ∂μ := by
    have hin (a : E) : ∫⁻ b, K a b * G b ∂μ = ⨆ R, ∫⁻ b, K a b * (U R).indicator G b ∂μ := by
      have hmR (R : ℕ) : Measurable fun b => K a b * (U R).indicator G b :=
        (Measurable.of_uncurry_left hK).mul (hG.indicator (hUm R))
      rw [← lintegral_iSup hmR (fun R R' h b => mul_le_mul' le_rfl
          (indicator_le_indicator_of_subset (hmono h) (fun _ => zero_le) b))]
      refine lintegral_congr fun b => ?_
      rw [← ENNReal.mul_iSup, hsup]
    simp_rw [hin, ENNReal.mul_iSup]
    have hmR (R : ℕ) : Measurable fun a => F a * ∫⁻ b, K a b * (U R).indicator G b ∂μ :=
      hF.mul (hInner _ (hG.indicator (hUm R)))
    rw [lintegral_iSup hmR]
    intro R R' h a
    exact mul_le_mul' le_rfl (lintegral_mono fun b => mul_le_mul' le_rfl
      (indicator_le_indicator_of_subset (hmono h) (fun _ => zero_le) b))
  -- conclusion
  have hsq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsq' (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hle : ∫⁻ a, F a * ∫⁻ b, K a b * G b ∂μ ∂μ ≤ B ^ (1 / 2 : ℝ) := by
    rw [hX]
    refine iSup_le fun R => ?_
    rw [← hsq (∫⁻ a, F a * ∫⁻ b, K a b * (U R).indicator G b ∂μ ∂μ)]
    exact ENNReal.rpow_le_rpow (hR R) (by norm_num)
  calc (∫⁻ a, F a * ∫⁻ b, K a b * G b ∂μ ∂μ) ^ 2 ≤ (B ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = B := hsq' B

end KPZ.SHF
