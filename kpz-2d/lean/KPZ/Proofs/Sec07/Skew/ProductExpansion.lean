module

public import KPZ.Proofs.Sec07.Skew.TestExpansion
public import KPZ.Proofs.Sec07.Skew.CubicRemainder
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The cubic expectation expansion at arbitrary observation times,
with a uniform (O(v^{5/2})) error at fixed cutoff and period. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Skew

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_cube_bound {M : Ω → ℝ} (hM : AEStronglyMeasurable M P)
    (hM₀ : ∀ ω, 0 ≤ M ω) {B : ℝ} (hB : 0 ≤ B)
    (hMN : eLpNorm M 3 P ≤ ENNReal.ofReal B) :
    Integrable (fun ω => M ω ^ 3) P ∧ (∫ ω, M ω ^ 3 ∂P) ≤ B^3 := by
  have he := eLpNorm_norm_rpow (μ := P) (p := 1) M hM (show (0 : ℝ) < 3 by norm_num)
  simp only [Real.norm_of_nonneg (hM₀ _), ENNReal.ofReal_ofNat, one_mul, Real.rpow_ofNat,
    ENNReal.rpow_ofNat] at he
  have hn : eLpNorm (fun ω => M ω ^ 3) 1 P ≤ ENNReal.ofReal (B^3) := by
    rw [he, ENNReal.ofReal_pow hB]
    gcongr
  have hi : Integrable (fun ω => M ω ^ 3) P := memLp_one_iff_integrable.mp
    (hn.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi] at hn
  simp only [Real.norm_of_nonneg (pow_nonneg (hM₀ _) _)] at hn
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hB _)).mp hn

private theorem abs_L3_bound {f : Ω → ℝ} {D : ℝ} (hf : eLpNorm f 3 P ≤ ENNReal.ofReal D) :
    eLpNorm (fun ω => |f ω|) 3 P ≤ ENNReal.ofReal D := by
  have hm : MemLp f 3 P := hf.trans_lt ENNReal.ofReal_lt_top
  simpa only [Real.norm_eq_abs] using (eLpNorm_norm f hm.aestronglyMeasurable).trans_le hf

/-- The probability version of the cubic remainder, with constants given by
L³ bounds on the coefficients. -/
private theorem cubic_expectation_expansion {s B : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hB : 0 ≤ B)
    (a b e : Fin 3 → Ω → ℝ)
    (ha : ∀ i, eLpNorm (a i) 3 P ≤ ENNReal.ofReal B)
    (hb : ∀ i, eLpNorm (b i) 3 P ≤ ENNReal.ofReal B)
    (he : ∀ i, eLpNorm (e i) 3 P ≤ ENNReal.ofReal B) :
    let A := fun ω => cubicLead (fun i => a i ω)
    let B₁ := fun ω => cubicCorrection (fun i => a i ω) (fun i => b i ω)
    let X := fun ω => cubicLead (fun i => s * a i ω + s^2 * b i ω + s^3 * e i ω)
    Integrable X P ∧ Integrable A P ∧ Integrable B₁ P ∧
      |(∫ ω, X ω ∂P) - s^3 * (∫ ω, A ω ∂P) - s^4 * (∫ ω, B₁ ω ∂P)| ≤
        (7 * (9*B)^3) * s^5 := by
  let m (i : Fin 3) (ω : Ω) := |a i ω| + |b i ω| + |e i ω|
  let M := ∑ i : Fin 3, m i
  have hm₀ (i : Fin 3) (ω : Ω) : 0 ≤ m i ω := by unfold m; positivity
  have hM₀ (ω : Ω) : 0 ≤ M ω := by
    simp only [M, Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => hm₀ i ω
  have hf i : eLpNorm (m i) 3 P ≤ ENNReal.ofReal (B+B+B) := by
    have hab : eLpNorm ((fun ω => |a i ω|) + (fun ω => |b i ω|)) 3 P ≤ ENNReal.ofReal (B+B) := by
      rw [ENNReal.ofReal_add hB hB]
      exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans
        (add_le_add (abs_L3_bound (ha i)) (abs_L3_bound (hb i)))
    change eLpNorm (((fun ω => |a i ω|) + (fun ω => |b i ω|)) + (fun ω => |e i ω|)) 3 P ≤ _
    rw [ENNReal.ofReal_add (add_nonneg hB hB) hB]
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans
      (add_le_add hab (abs_L3_bound (he i)))
  have hMN : eLpNorm M 3 P ≤ ENNReal.ofReal (9*B) := by
    calc
      _ ≤ ∑ i : Fin 3, eLpNorm (m i) 3 P := eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ _i : Fin 3, ENNReal.ofReal (B+B+B) := Finset.sum_le_sum (fun i _ => hf i)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        change (3 : ℝ≥0∞) * ENNReal.ofReal (B+B+B) = _
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hMem : MemLp M 3 P := hMN.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hMI, hMb⟩ := integral_cube_bound hMem.aestronglyMeasurable hM₀ (by positivity) hMN
  have haM (i : Fin 3) : AEStronglyMeasurable (a i) P :=
    (show MemLp (a i) 3 P from (ha i).trans_lt ENNReal.ofReal_lt_top).aestronglyMeasurable
  have hbM (i : Fin 3) : AEStronglyMeasurable (b i) P :=
    (show MemLp (b i) 3 P from (hb i).trans_lt ENNReal.ofReal_lt_top).aestronglyMeasurable
  have heM (i : Fin 3) : AEStronglyMeasurable (e i) P :=
    (show MemLp (e i) 3 P from (he i).trans_lt ENNReal.ofReal_lt_top).aestronglyMeasurable
  have hbnd : ∀ᵐ ω ∂P, ∀ i, |a i ω| + |b i ω| + |e i ω| ≤ M ω :=
    Filter.Eventually.of_forall fun ω i => by
      simp only [M, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => m i ω) (fun i _ => hm₀ i ω) (Finset.mem_univ _)
  obtain ⟨hi, hiA, hiB, h⟩ := integral_cubic_remainder hs hs₁ a b e haM hbM heM hMI hbnd
  exact ⟨hi, hiA, hiB, h.trans ((mul_le_mul_of_nonneg_left hMb (by positivity)).trans_eq (by ring))⟩

public theorem cubicLead_integrable (a : Fin 3 → Ω → ℝ)
    (ha : ∀ i, MemLp (a i) 3 P) :
    Integrable (fun ω => cubicLead (fun i => a i ω)) P := by
  let B := ∑ i : Fin 3, (eLpNorm (a i) 3 P).toReal
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hh (i : Fin 3) : eLpNorm (a i) 3 P ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (ha i).ne]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i =>
      (eLpNorm (a i) 3 P).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ _))
  exact (cubic_expectation_expansion (s := 0) le_rfl zero_le_one hB a (fun _ _ => 0)
    (fun _ _ => 0) hh (fun _ => by simp) (fun _ => by simp)).2.1

public theorem cubicCorrection_integrable (a b : Fin 3 → Ω → ℝ)
    (ha : ∀ i, MemLp (a i) 3 P) (hb : ∀ i, MemLp (b i) 3 P) :
    Integrable (fun ω => cubicCorrection (fun i => a i ω) (fun i => b i ω)) P := by
  have h₀ := cubicLead_integrable ![b 0, a 1, a 2] (fun i => by
    fin_cases i
    · exact hb 0
    · exact ha 1
    · exact ha 2)
  have h₁ := cubicLead_integrable ![a 0, b 1, a 2] (fun i => by
    fin_cases i
    · exact ha 0
    · exact hb 1
    · exact ha 2)
  have h₂ := cubicLead_integrable ![a 0, a 1, b 2] (fun i => by
    fin_cases i
    · exact ha 0
    · exact ha 1
    · exact hb 2)
  exact (h₀.add h₁).add h₂

/-- The order-three and order-four coefficients of the product of three
normalised height tests at arbitrary observation times. -/
public theorem tested_product_expansion (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (h : Fin 3 → Plane → ℝ) (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (hp : ∀ i, IsPeriodic l (h i)) (hz : ∀ i, cellMean l (h i) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
      ∀ r : Fin 3 → ℝ,
      let L := stationaryHeatHeight η d 1 ξ
      let Q := heatCorrection η d ξ
      let a := fun i ω => heightLinearTest l (h i) (L (r i) ω)
      let b := fun i ω => (∫ x in cell l, h i x * Q (r i) ω x) + heightLocalQuadratic l (h i) (L (r i) ω)
      let X := fun ω => cubicLead (fun i => normalizedHeightTest l (h i) (H (r i) ω))
      let A := fun ω => cubicLead (fun i => a i ω)
      let D := fun ω => cubicCorrection (fun i => a i ω) (fun i => b i ω)
      |(∫ ω, X ω ∂P) - (Real.sqrt v)^3 * (∫ ω, A ω ∂P) -
        v^2 * (∫ ω, D ω ∂P)| ≤ B * (Real.sqrt v)^5 := by
  have hm i := tested_coefficients_moments η hd hl hlt (hh i).continuous
  have he i := testExpansion_rescaled_error η hd hl hlt (hh i) (hp i) (hz i)
  choose C hC hCm using hm
  choose D hD hDe using he
  let K := ∑ i : Fin 3, (C i + D i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hD i)
  refine ⟨7 * (9*K)^3, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ H hH r L Q a b X A D₁
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.2 hv
  have hs₁ : s ≤ 1 := by simpa only [s, Real.sqrt_one] using Real.sqrt_le_sqrt hv₁
  have hs₂ : s^2 = v := Real.sq_sqrt hv.le
  let e (i : Fin 3) (ω : Ω) :=
    (normalizedHeightTest l (h i) (H (r i) ω) - s * a i ω - s^2 * b i ω) / s^3
  have hKC (i : Fin 3) : C i ≤ K :=
    (le_add_of_nonneg_right (hD i)).trans
      (Finset.single_le_sum (f := fun j => C j + D j) (fun j _ => add_nonneg (hC j) (hD j)) (Finset.mem_univ _))
  have hKD (i : Fin 3) : D i ≤ K :=
    (le_add_of_nonneg_left (hC i)).trans
      (Finset.single_le_sum (f := fun j => C j + D j) (fun j _ => add_nonneg (hC j) (hD j)) (Finset.mem_univ _))
  have hab (i : Fin 3) : eLpNorm (a i) 3 P ≤ ENNReal.ofReal K ∧
      eLpNorm (b i) 3 P ≤ ENNReal.ofReal K := by
    have hm := hCm i Ω P ξ hξ (r i)
    exact ⟨hm.1.trans (ENNReal.ofReal_le_ofReal (hKC i)),
      hm.2.1.trans (ENNReal.ofReal_le_ofReal (hKC i))⟩
  have heb (i : Fin 3) : eLpNorm (e i) 3 P ≤ ENNReal.ofReal K :=
    (hDe i Ω P ξ hξ v hv hv₁ H hH (r i)).trans (ENNReal.ofReal_le_ofReal (hKD i))
  have hEstimate := (cubic_expectation_expansion hs.le hs₁ hK a b e
    (fun i => (hab i).1) (fun i => (hab i).2) heb).2.2.2
  have hX (ω : Ω) (i : Fin 3) :
      s * a i ω + s^2 * b i ω + s^3 * e i ω =
        normalizedHeightTest l (h i) (H (r i) ω) := by
    unfold e
    field_simp [hs.ne']
    ring
  have hs₄ : s^4 = v^2 := by rw [← hs₂]; ring
  simp only [hX, hs₄] at hEstimate
  exact hEstimate

end KPZ.Skew
