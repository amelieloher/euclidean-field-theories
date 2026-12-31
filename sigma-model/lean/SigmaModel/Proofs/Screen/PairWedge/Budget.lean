module

public import SigmaModel.Proofs.Screen.PairWedge.Geometry
public import SigmaModel.Proofs.Screen.PairWedge.Tensor
public import SigmaModel.Proofs.Screen.SeparatedDual.LogTelescope
public import SigmaModel.Proofs.Cost.PathLength.Rotations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Squared tensor budgets and the logarithmic summation, L5945–L5969. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenPairWedge

open FormCalc Bg CostExteriorTwo

variable {n t w L J k j : ℕ}

noncomputable section

private theorem geometric_sum (hL : 2 ≤ L) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ((L : ℝ) ^ m)⁻¹ ≤ 2 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  calc
    _ ≤ ∑ m ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro m _
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by simpa only [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < L)
          (by norm_num : (0 : ℝ) < 2)).2 hL') _
    _ ≤ _ := by
      have hs := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have h := hs.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
      norm_num at h ⊢
      exact h

/-- Weighted Cauchy–Schwarz on a finite tensor telescope. -/
theorem tensor_square_bound (hL : 2 ≤ L) (N : ℕ)
    (a : ℕ → ℝ) (ha : ∀ m ≤ N, 0 ≤ a m) (b : ℝ) :
    (2 * (1 + (L : ℝ)) * ∑ m ∈ Finset.range (N + 1), ((L : ℝ) ^ m)⁻¹ * √(a m) +
      ((L : ℝ) ^ N)⁻¹ * b) ^ 2 ≤
      16 * (1 + (L : ℝ)) ^ 2 *
        (∑ m ∈ Finset.range (N + 1), ((L : ℝ) ^ m)⁻¹ * a m) +
        2 * ((L : ℝ) ^ N)⁻¹ * b ^ 2 := by
  let w (m : ℕ) := ((L : ℝ) ^ m)⁻¹
  let S := Finset.range (N + 1)
  have hw (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  have ha' (m : ℕ) (hm : m ∈ S) : 0 ≤ a m := ha m (by simpa [S] using hm)
  have hsum : 0 ≤ ∑ m ∈ S, w m * a m :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hw m) (ha' m hm)
  have hcs : (∑ m ∈ S, w m * √(a m)) ^ 2 ≤
      (∑ m ∈ S, w m) * ∑ m ∈ S, w m * a m := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => hw i)
      (fun i hi => mul_nonneg (hw i) (ha' i hi))
    intro i hi
    rw [mul_pow, Real.sq_sqrt (ha' i hi)]
    ring_nf
    rfl
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_right (geometric_sum hL N) hsum)
  have hN : w N ≤ 1 := by
    dsimp [w]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega)))
  have hN' : w N ^ 2 ≤ w N := by nlinarith only [mul_nonneg (hw N) (sub_nonneg.mpr hN)]
  change (2 * (1 + (L : ℝ)) * ∑ m ∈ S, w m * √(a m) + w N * b)^2 ≤
    16 * (1 + (L : ℝ)) ^ 2 * (∑ m ∈ S, w m * a m) + 2 * w N * b^2
  have h1 := mul_le_mul_of_nonneg_left hcs' (sq_nonneg (2 * (1 + (L : ℝ))))
  have h2 := mul_le_mul_of_nonneg_right hN' (sq_nonneg b)
  nlinarith only [h1, h2, sq_nonneg (2 * (1 + (L : ℝ)) * (∑ m ∈ S, w m * √(a m)) - w N * b)]

/-- Recover a squared integral bound from a finite L² norm. -/
theorem integral_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) (hf : MemLp f 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal C) :
    (∫ q, ‖f q‖ ^ 2 ∂μ) ≤ C ^ 2 := by
  have he := hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  rw [he] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff hC).mp h
  exact (Real.sqrt_le_iff.mp h').2

/-- The moment of two nonnegative costs is bounded by the product of their L² budgets. -/
theorem integral_cost_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ q, 0 ≤ f q) (hg₀ : ∀ q, 0 ≤ g q)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : eLpNorm f 2 μ ≤ ENNReal.ofReal C) (hG : eLpNorm g 2 μ ≤ ENNReal.ofReal D) :
    Integrable (fun q => f q * g q) μ ∧ (∫ q, f q * g q ∂μ) ≤ C * D := by
  have hfi := integral_sq_bound f hf hC hF
  have hgi := integral_sq_bound g hg hD hG
  simp_rw [Real.norm_of_nonneg (hf₀ _)] at hfi
  simp_rw [Real.norm_of_nonneg (hg₀ _)] at hgi
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf₀) (.of_forall hg₀)
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) μ)
    (by simpa using hg : MemLp g (ENNReal.ofReal 2) μ)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  refine ⟨?_, hcs.trans ?_⟩
  · exact hf.integrable_mul hg
  · simpa only [Real.sqrt_sq hC, Real.sqrt_sq hD] using
      mul_le_mul (Real.sqrt_le_sqrt hfi) (Real.sqrt_le_sqrt hgi)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Common scale and Gibbs-box data for the two one-form estimates. -/
structure ScaleContext (n L J k j t w : ℕ) (K β : ℝ) (B : ℕ → ℝ)
    (a : Site t w) (μ : Measure (Config (Site t w) n)) : Prop where
  hn : 3 ≤ n
  hL : 2 ≤ L
  hK : 0 < K
  scale : IsScreenScaleData n L J K β B
  hJ : J ≤ k
  hj : j ≤ k
  box : IsScreenBox t w (L ^ k)
  inv : μ.bind (condUpdate β (square a (L ^ k))) = μ
  trace_fin : screenTraceBound L (L ^ J) J β B (square a (L ^ k)) μ < ⊤

theorem ScaleContext.beta_pos {K β : ℝ} {B : ℕ → ℝ} {a : Site t w}
    {μ : Measure (Config (Site t w) n)} (S : ScaleContext n L J k j t w K β B a μ) :
    0 < β := zero_lt_one.trans_le S.scale.1

/-- The second moment of the minimum for every smaller subdivision of a tile. -/
theorem tile_rotation_moment {K β : ℝ} {B : ℕ → ℝ} {a : Site t w}
    {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (S : ScaleContext n L J k j t w K β B a μ)
    (D Y : Finset (Site t w)) (hD : D ∈ screenTiles (square a (L ^ k)) a (L ^ j))
    (hDY : D ⊆ Y) (hYX : Y ⊆ square a (L ^ k)) (A : Fin n × Fin n) (hA : A ∈ planes n)
    (i : ℕ) (hi : i ≤ min J j) :
    let f := fun η => ‖boxPair (𝕜 := ℝ) β ((L : ℝ) ^ i) Y
      (supportedField D (planeGen A.1 A.2)) η‖ ^ 2
    Measurable f ∧ MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal
      (((n : ℝ) - 1) * D.card * √(screenTraceBound L (L ^ J) J β B
        (square a (L ^ k)) μ).toReal * screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) / β) := by
  intro f
  classical
  let X := square a (L ^ k)
  have hL0 : 0 < L := by have := S.hL; omega
  obtain ⟨T, hT, hdis, hcover⟩ := subdivide S.box (pow_pos hL0 j) (pow_pos hL0 i)
    (pow_dvd_pow L S.hj) (pow_dvd_pow L (hi.trans (min_le_right ..))) hD
  let I := ↥T
  let E (i : I) := i.val
  choose b hb hbe hbs using fun i : I => hT i.val i.property
  have hcard : ∑ i : I, (E i).card = D.card := by
    rw [← hcover, Finset.card_biUnion hdis]
    exact Finset.sum_coe_sort T (fun D => D.card)
  have h := rotation_L2 S.hn S.hL (hi.trans (min_le_left ..)) S.beta_pos B
    (S.scale.2.2 i (hi.trans (min_le_left ..))).1 X Y D hYX hDY μ S.inv S.trace_fin I b E
    (fun i => ⟨hbe i, hb i, hbs i⟩)
    (fun i j hij => hdis i.property j.property (fun e => hij (Subtype.ext e)))
    (fun x hx => by
      rw [← hcover] at hx
      obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
      exact ⟨⟨D, hD⟩, hxD⟩)
    hcard A hA
  refine ⟨?_, ?_⟩
  · exact ((CostTraceLow.boxPair_measurable (by have := S.hn; omega : 0 < n)
      β ((L : ℝ) ^ i) Y _
      (Measurable.of_eval fun I => (supportedRotation_continuous D (planeGen A.1 A.2)
        (I 0)).measurable)).1).pow_const 2
  · simpa only [f, supportedField_eq_rotArr] using h

/-- The real one-form minima in a tensor telescope. -/
@[expose] def rotationTerm (β : ℝ) (L N : ℕ) (Q E : Fin 2 → Finset (Site t w))
    (A : Fin 2 → Fin n × Fin n) (m : ℕ) (i : Fin 2) (η : Config (Site t w) n) : ℝ :=
  ‖boxPair (𝕜 := ℝ) β ((L : ℝ) ^ (N - m)) (Q i)
    (supportedField (E i) (planeGen (A i).1 (A i).2)) η‖ ^ 2

/-- A measurable positive upper bound for the squared tensor budget. -/
@[expose] def tensorEnvelope (β : ℝ) (L N : ℕ) (Q E : Fin 2 → Finset (Site t w))
    (A : Fin 2 → Fin n × Fin n) (η : Config (Site t w) n) : ℝ :=
  16 * (1 + (L : ℝ)) ^ 2 * ∑ m ∈ Finset.range (N + 1),
    ((L : ℝ) ^ m)⁻¹ * (rotationTerm β L N Q E A m 0 η * rotationTerm β L N Q E A m 1 η) +
  2 * ((L : ℝ) ^ N)⁻¹ * (81 * (n : ℝ)) ^ 2 * (E 0).card * (E 1).card

theorem tensorEnvelope_nonneg (β : ℝ) (L N : ℕ) (Q E : Fin 2 → Finset (Site t w))
    (A : Fin 2 → Fin n × Fin n) (η : Config (Site t w) n) :
    0 ≤ tensorEnvelope β L N Q E A η := by
  unfold tensorEnvelope rotationTerm
  positivity

theorem tensor_budget_le (hComplex : FormComplexify.Stmt) (hn : 0 < n) (hL : 2 ≤ L)
    (β : ℝ) (N : ℕ) (Q E : Fin 2 → Finset (Site t w)) (A : Fin 2 → Fin n × Fin n)
    (hA : ∀ i, A i ∈ planes n) (hcard : ∀ i, (Q i).card ≤ 81 * (E i).card)
    (η : Config (Site t w) n) :
    let φ (i : Fin 2) := boxCls β (Q i) (oneField (E i) (planeGen (A i).1 (A i).2)) η
    tensorBudget (φ 0) (φ 1) ((L : ℝ) ^ N / √β) (L : ℝ) N ^ 2 ≤
      tensorEnvelope β L N Q E A η := by
  intro φ
  have hcost (m : ℕ) (hm : m ≤ N) (i : Fin 2) :
      minCost (fun _ => ((L : ℝ) ^ N / √β) / (L : ℝ) ^ m) (φ i) =
        rotationTerm β L N Q E A m i η := by
    have hspeed : ((L : ℝ) ^ N / √β) / (L : ℝ) ^ m = (L : ℝ) ^ (N - m) / √β := by
      rw [div_div, mul_comm (√β), ← div_div, div_eq_mul_inv ((L : ℝ) ^ N),
        ← pow_sub₀ (L : ℝ) (by positivity) hm]
    rw [hspeed]
    exact (complex_one_cost hComplex hn β ((L : ℝ) ^ (N - m)) (Q i) (E i) η
      _ (plane_skew (A i))).2
  have hnorm (i : Fin 2) : ‖φ i‖ ^ 2 ≤ 81 * (n : ℝ) * (E i).card := by
    have hpa : (A i).1 < (A i).2 := (Finset.mem_filter.mp (hA i)).2
    have h := supportedRotation_norm_sq_le hn β (Q i) (E i) (planeGen (A i).1 (A i).2)
      (plane_skew (A i)) (CostPathLength.plane_norm _ _ hpa).le η
    rw [(complex_one_cost hComplex hn β 1 (Q i) (E i) η _ (plane_skew (A i))).1]
    refine h.trans ?_
    have hc : ((Q i).card : ℝ) ≤ 81 * (E i).card := by exact_mod_cast hcard i
    nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)]
  unfold tensorBudget
  refine (tensor_square_bound hL N
    (fun m => minCost (fun _ => ((L : ℝ) ^ N / √β) / (L : ℝ) ^ m) (φ 0) *
      minCost (fun _ => ((L : ℝ) ^ N / √β) / (L : ℝ) ^ m) (φ 1))
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (‖φ 0‖ * ‖φ 1‖)).trans ?_
  unfold tensorEnvelope
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun m hm => ?_
    rw [hcost m (by simpa using hm) 0, hcost m (by simpa using hm) 1]
  · have hh : (‖φ 0‖ * ‖φ 1‖) ^ 2 ≤ (81 * (n : ℝ)) ^ 2 * (E 0).card * (E 1).card := by
      rw [mul_pow]
      refine (mul_le_mul (hnorm 0) (hnorm 1) (sq_nonneg _) (by positivity)).trans_eq ?_
      ring
    calc
      _ ≤ (2 * ((L : ℝ) ^ N)⁻¹) *
          ((81 * (n : ℝ)) ^ 2 * (E 0).card * (E 1).card) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring

/-- Integrability and the logarithmic estimate for the tensor envelope. -/
theorem tensor_envelope_integral {K β C : ℝ} {B : ℕ → ℝ} {a : Site t w}
    {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (S : ScaleContext n L J k j t w K β B a μ)
    (hlog : ∑ m ∈ Finset.range (min J j + 1), ((L : ℝ) ^ m)⁻¹ *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ (min J j - m)) ^ 2 ≤
      C * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) ^ 2)
    (Q E : Fin 2 → Finset (Site t w))
    (hE : ∀ i, E i ∈ screenTiles (square a (L ^ k)) a (L ^ j))
    (hEQ : ∀ i, E i ⊆ Q i) (hQX : ∀ i, Q i ⊆ square a (L ^ k))
    (A : Fin 2 → Fin n × Fin n) (hA : ∀ i, A i ∈ planes n) :
    let M := (screenTraceBound L (L ^ J) J β B (square a (L ^ k)) μ).toReal
    let N := min J j
    Integrable (tensorEnvelope β L N Q E A) μ ∧
      (∫ η, tensorEnvelope β L N Q E A η ∂μ) ≤
        (16 * (1 + (L : ℝ)) ^ 2 * ((n : ℝ) - 1) ^ 2 + 2 * (81 * (n : ℝ)) ^ 2 * K ^ 2) *
          C * M * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) ^ 2 / β ^ 2 *
          (E 0).card * (E 1).card := by
  intro M N
  let b (m : ℕ) := screenLog (L ^ J : ℕ) ((L : ℝ) ^ (N - m))
  let w (m : ℕ) := ((L : ℝ) ^ m)⁻¹
  let f (m : ℕ) (i : Fin 2) := rotationTerm β L N Q E A m i
  let R := Finset.range (N + 1)
  let T := M / β ^ 2 * (E 0).card * (E 1).card
  have hβ := S.beta_pos
  have hn : (1 : ℝ) ≤ n := by have := S.hn; exact_mod_cast (show 1 ≤ n by omega)
  have hM : 1 ≤ M := by
    have h : (1 : ℝ≥0∞) ≤ screenTraceBound L (L ^ J) J β B (square a (L ^ k)) μ :=
      le_sup_left
    simpa only [M, ENNReal.toReal_one] using ENNReal.toReal_mono S.trace_fin.ne h
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hb (m : ℕ) : 0 ≤ b m := zero_le_one.trans (ScreenHoleLabelEnergy.log_pos ..)
  have hw (m : ℕ) : 0 ≤ w m := by
    have := S.hL
    dsimp [w]
    positivity
  have hf (m : ℕ) :
      Integrable (fun η => f m 0 η * f m 1 η) μ ∧
        (∫ η, f m 0 η * f m 1 η ∂μ) ≤ ((n : ℝ) - 1) ^ 2 * T * b m ^ 2 := by
    have h (i : Fin 2) := tile_rotation_moment S (E i) (Q i) (hE i) (hEQ i) (hQX i)
      (A i) (hA i) (N - m) (Nat.sub_le _ _)
    let c (i : Fin 2) := ((n : ℝ) - 1) * (E i).card * √M * b m / β
    have hc (i : Fin 2) : 0 ≤ c i := by
      have hm := hb m
      dsimp [c]
      positivity
    obtain ⟨hi, hprod⟩ := integral_cost_product (f m 0) (f m 1) (h 0).2.1 (h 1).2.1
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (hc 0) (hc 1)
      (h 0).2.2 (h 1).2.2
    refine ⟨hi, hprod.trans_eq ?_⟩
    dsimp [c, T]
    have hsq := Real.sq_sqrt (zero_le_one.trans hM)
    field_simp
    nlinarith only [congrArg (fun x : ℝ =>
      ((n : ℝ) - 1) ^ 2 * (E 0).card * (E 1).card * b m ^ 2 * x) hsq]
  have hlast : w N * b N ^ 2 ≤ ∑ m ∈ R, w m * b m ^ 2 :=
    Finset.single_le_sum (fun m _ => mul_nonneg (hw m) (sq_nonneg _)) (by simp [R])
  have hβb : β ≤ K * b N := by simpa [b, N] using S.scale.2.1
  have htail : 2 * w N * (81 * (n : ℝ)) ^ 2 * (E 0).card * (E 1).card ≤
      2 * (81 * (n : ℝ)) ^ 2 * K ^ 2 * T * (∑ m ∈ R, w m * b m ^ 2) := by
    have hβ2 := pow_le_pow_left₀ hβ.le hβb 2
    have h1 : 1 ≤ K ^ 2 * M * b N ^ 2 / β ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hβ)).mpr
      calc
        _ = β ^ 2 := one_mul _
        _ ≤ K ^ 2 * b N ^ 2 := by simpa only [mul_pow] using hβ2
        _ ≤ K ^ 2 * M * b N ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM (sq_nonneg K))
            (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤
      2 * w N * (81 * (n : ℝ)) ^ 2 * (E 0).card * (E 1).card by positivity)
    calc
      _ ≤ 2 * (81 * (n : ℝ)) ^ 2 * K ^ 2 * T * (w N * b N ^ 2) := by
        dsimp [T]
        convert h2 using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlast (by positivity)
  have hfin : Integrable (fun η => ∑ m ∈ R, w m * (f m 0 η * f m 1 η)) μ :=
    integrable_finsetSum _ fun m _ => (hf m).1.const_mul _
  have hmain : (∫ η, ∑ m ∈ R, w m * (f m 0 η * f m 1 η) ∂μ) ≤
      ((n : ℝ) - 1) ^ 2 * T * ∑ m ∈ R, w m * b m ^ 2 := by
    rw [integral_finsetSum _ fun m _ => (hf m).1.const_mul _, Finset.mul_sum]
    simp_rw [integral_const_mul]
    apply Finset.sum_le_sum
    intro m _
    calc
      _ ≤ w m * (((n : ℝ) - 1) ^ 2 * T * b m ^ 2) :=
        mul_le_mul_of_nonneg_left (hf m).2 (hw m)
      _ = _ := by ring
  let c := 16 * (1 + (L : ℝ)) ^ 2 * ((n : ℝ) - 1) ^ 2 +
    2 * (81 * (n : ℝ)) ^ 2 * K ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  unfold tensorEnvelope
  refine ⟨(hfin.const_mul _).add (integrable_const _), ?_⟩
  rw [integral_add (hfin.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  calc
    _ ≤ c * T * ∑ m ∈ R, w m * b m ^ 2 := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity :
        0 ≤ 16 * (1 + (L : ℝ)) ^ 2)) htail
      convert h using 1
      dsimp [c]
      ring
    _ ≤ c * T * (C * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hc hT)
    _ = _ := by dsimp [c, T]; ring

end

end SigmaModel.ScreenPairWedge
