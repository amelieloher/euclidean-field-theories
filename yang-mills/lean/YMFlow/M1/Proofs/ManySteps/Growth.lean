module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.PSeries
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Proofs.ManySteps.Moments
public import YMFlow.M1.Proofs.ManySteps.Sums
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Torus.Torus01

/-!
# Almost sure polynomial growth (Borel–Cantelli and Chebyshev, note:1844 (2))
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- Chebyshev's inequality for the tail. -/
theorem tail_bound {P : Measure Ω₀} {f : Ω₀ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f ω ^ 2) P) {t : ℝ} (ht : 0 < t) :
    P {ω | t < f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ^ 2 ∂P) / t ^ 2) := by
  have hsub : {ω | t < f ω} ⊆ {ω | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (f ω ^ 2)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine (measure_mono hsub).trans ?_
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (f ω ^ 2)) P :=
    (hf.pow_const 2).ennreal_ofReal.aemeasurable
  refine (meas_ge_le_lintegral_div hm (by simpa using ht.ne') ENNReal.ofReal_ne_top).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]

theorem shell_arith (S W : ℝ) (hS : 0 ≤ S) (hW : 0 ≤ W) (a : ℕ) (c u : ℝ) (hu : 1 ≤ u)
    (hc : c ≤ S * u ^ 4) :
    c * (W * u ^ a / (u ^ (a + 3)) ^ 2) ≤ S * W / u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have h1 : (u ^ (a + 3)) ^ 2 = u ^ (a + 4) * u ^ (a + 2) := by ring
  have h2 : u ^ 2 ≤ u ^ (a + 2) := pow_le_pow_right₀ hu (by omega)
  rw [h1]
  calc c * (W * u ^ a / (u ^ (a + 4) * u ^ (a + 2)))
      ≤ (S * u ^ 4) * (W * u ^ a / (u ^ (a + 4) * u ^ (a + 2))) := by gcongr
    _ = S * W / u ^ (a + 2) := by field_simp; ring
    _ ≤ S * W / u ^ 2 := by gcongr

/-- Almost surely only finitely many exceptions to a polynomial bound (Chebyshev + Borel–Cantelli). -/
theorem ae_polyGrowth {ι : Type} (ρ : ι → ℕ) (shell : ℕ → Finset ι) {S W : ℝ} (hS : 0 ≤ S)
    (hW : 0 ≤ W) (a : ℕ) (hs1 : ∀ i, i ∈ shell (ρ i)) (hs2 : ∀ r, ∀ i ∈ shell r, ρ i ≤ r)
    (hs3 : ∀ r : ℕ, ((shell r).card : ℝ) ≤ S * (1 + (r : ℝ)) ^ 4)
    {P : Measure Ω₀} [IsProbabilityMeasure P] (f : ι → Ω₀ → ℝ) (hf : ∀ i, Measurable (f i))
    (hf0 : ∀ i ω, 0 ≤ f i ω)
    (hm : ∀ i, Integrable (fun ω => f i ω ^ 2) P ∧
      ∫ ω, f i ω ^ 2 ∂P ≤ W * (1 + (ρ i : ℝ)) ^ a) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ i, f i ω ≤ C * (1 + (ρ i : ℝ)) ^ (a + 3) := by
  classical
  set E : ℕ → Set Ω₀ := fun r => ⋃ i ∈ shell r, {ω | (1 + (r : ℝ)) ^ (a + 3) < f i ω} with hE
  have hbound : ∀ r : ℕ, P (E r) ≤ ENNReal.ofReal (S * W / (1 + (r : ℝ)) ^ 2) := by
    intro r
    set u : ℝ := 1 + (r : ℝ) with hu
    have hu1 : 1 ≤ u := by rw [hu]; have := Nat.cast_nonneg (α := ℝ) r; linarith
    have hu0 : 0 < u := by linarith
    have hi : ∀ i ∈ shell r, P {ω | u ^ (a + 3) < f i ω} ≤ ENNReal.ofReal (W * u ^ a / (u ^ (a + 3)) ^ 2) := by
      intro i hi
      refine (tail_bound (hf i) (hm i).1 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      refine (hm i).2.trans ?_
      gcongr
      · rw [hu]; have := (Nat.cast_le (α := ℝ)).2 (hs2 r i hi); linarith
    calc P (E r) ≤ ∑ i ∈ shell r, P {ω | u ^ (a + 3) < f i ω} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ shell r, ENNReal.ofReal (W * u ^ a / (u ^ (a + 3)) ^ 2) := Finset.sum_le_sum hi
      _ = ENNReal.ofReal ((shell r).card * (W * u ^ a / (u ^ (a + 3)) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (shell_arith S W hS hW a _ u hu1 (hs3 r))
  have hsum : Summable fun r : ℕ => S * W / (1 + (r : ℝ)) ^ 2 := by
    have h1 : Summable fun r : ℕ => 1 / ((r : ℝ) + 1) ^ 2 :=
      by simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h1.mul_left (S * W)).congr fun r => ?_
    rw [add_comm]; ring
  have hfin : ∑' r, P (E r) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' r : ℕ, ENNReal.ofReal (S * W / (1 + (r : ℝ)) ^ 2)) ?_
      (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨R, hR⟩ := eventually_atTop.1 hω
  set T : Finset ι := (Finset.range R).biUnion shell with hT
  refine ⟨1 + ∑ i ∈ T, f i ω, fun i => ?_⟩
  have hC1 : (1 : ℝ) ≤ 1 + ∑ i ∈ T, f i ω := by
    have : 0 ≤ ∑ i ∈ T, f i ω := Finset.sum_nonneg fun i _ => hf0 i ω
    linarith
  have hp1 : (1 : ℝ) ≤ (1 + (ρ i : ℝ)) ^ (a + 3) :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (ρ i); linarith)
  by_cases hi : ρ i < R
  · have hmem : i ∈ T := Finset.mem_biUnion.2 ⟨ρ i, Finset.mem_range.2 hi, hs1 i⟩
    have : f i ω ≤ ∑ j ∈ T, f j ω :=
      Finset.single_le_sum (f := fun j => f j ω) (fun j _ => hf0 j ω) hmem
    nlinarith [hf0 i ω]
  · push Not at hi
    have := hR (ρ i) hi
    simp only [hE, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at this
    have h2 := this i (hs1 i)
    nlinarith

open YMFlow

theorem mem_ballPts (x : Pt ℤ) : x ∈ Lib.Torus.cubeN (pdist x 0) := by
  unfold Lib.Torus.cubeN
  rw [Fintype.mem_piFinset]
  intro j
  have h := Lib.LatticeSym.natAbs_le_pdist x (0 : Pt ℤ) j
  simp only [Pi.zero_apply, sub_zero] at h
  rw [Finset.mem_Icc]
  omega

theorem card_ballPts (r : ℕ) : ((Lib.Torus.cubeN r).card : ℝ) ≤ 81 * (1 + (r : ℝ)) ^ 4 := by
  unfold Lib.Torus.cubeN
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ]
  have : ((Fintype.card Dir : ℕ)) = 4 := by simp [Dir]
  rw [this]
  have h2 : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [h2]
  push_cast
  have hr := Nat.cast_nonneg (α := ℝ) r
  calc ((2 : ℝ) * (r : ℝ) + 1) ^ 4 ≤ (3 * (1 + (r : ℝ))) ^ 4 := by gcongr; linarith
    _ = 81 * (1 + (r : ℝ)) ^ 4 := by ring

theorem card_ballLinks (r : ℕ) : ((ballLinks r).card : ℝ) ≤ 324 * (1 + (r : ℝ)) ^ 4 := by
  have : (ballLinks r).card = (Lib.Torus.cubeN r).card * 4 := by
    unfold ballLinks Lib.Torus.cubeN
    rw [Finset.card_product]
    simp [Dir]
  rw [this]
  push_cast
  have := card_ballPts r
  nlinarith

theorem mem_ballLinks (e : Link ℤ) : e ∈ ballLinks (pdist e.1 0) := by
  unfold ballLinks
  rw [Finset.mem_product]
  exact ⟨mem_ballPts e.1, Finset.mem_univ _⟩

theorem pdist_le_of_mem_ballPts {x : Pt ℤ} {r : ℕ} (h : x ∈ Lib.Torus.cubeN r) : pdist x 0 ≤ r := by
  unfold Lib.Torus.cubeN at h
  rw [Fintype.mem_piFinset] at h
  refine pdist_le_of _ _ _ fun j => ?_
  have := Finset.mem_Icc.1 (h j)
  simp only [Pi.zero_apply, sub_zero]
  omega

theorem pdist_le_of_mem_ballLinks {e : Link ℤ} {r : ℕ} (h : e ∈ ballLinks r) : pdist e.1 0 ≤ r := by
  unfold ballLinks at h
  exact pdist_le_of_mem_ballPts (Finset.mem_product.1 h).1

variable {N : ℕ}

theorem momBound_nonneg {P : Measure Ω₀} {Y : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
    (hM : MomBound P Y M) (n : ℕ) : 0 ≤ M n := by
  have := (hM n ⟨0, 0⟩).2
  exact (integral_nonneg fun ω => by positivity).trans this

/-- Almost surely the field has polynomial growth (note:1844 (2)). -/
theorem ae_growsPoly {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    (hYm : Measurable Y) {M : ℕ → ℝ} (hM : MomBound P Y M) :
    ∀ᵐ ω ∂P, GrowsPoly (Y ω) := by
  have := ae_polyGrowth (fun e : Link ℤ => pdist e.1 0) (fun r => ballLinks r) (S := 324)
    (W := M 2) (by norm_num) (momBound_nonneg hM 2) 0 mem_ballLinks
    (fun r e he => pdist_le_of_mem_ballLinks he) card_ballLinks (fun e ω => ‖Y ω e‖)
    (fun e => (measurable_Y_apply hYm e).norm) (fun e ω => norm_nonneg _)
    (fun e => ⟨(hM 2 e).1, by simpa using (hM 2 e).2⟩) (P := P)
  filter_upwards [this] with ω ⟨C, hC⟩
  exact ⟨C, 3, fun e => by simpa using hC e⟩

end YMFlow.M1.ManySteps
