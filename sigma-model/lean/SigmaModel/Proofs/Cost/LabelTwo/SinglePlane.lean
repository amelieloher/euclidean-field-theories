module

public import SigmaModel.Proofs.Cost.LabelTwo.Decomposition
public import SigmaModel.Proofs.Cost.LabelTwo.Summation

/-! The bound for one fixed pair of rotation planes, combining L4894–L4911. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelTwo

open FormCalc

/-- Uniform bound on the averaged copy of two specified coordinate planes. -/
theorem singlePlaneEstimate (hExt : CostTwoExterior.Stmt)
    (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (p p₀ c m Cres : ℝ)
    (hp : 2 ≤ p) (hp₀ : 1 ≤ p₀) (hc : 0 ≤ c) (hm : 1 < m) (hmp : m < p)
    (hCr : 0 ≤ Cres) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ j, NeZero (t j)]
      {β r : ℝ} {Q inner : Finset (Site (t 0) (t 0))}
      (B : ℕ → ℝ) (_hβ : 0 < β) (_hk : 1 ≤ B k)
      (_hB : ∀ l ≤ k, IsRemaining n β ((L : ℝ) ^ l) (B l))
      (_htrace : ∀ l ≤ k, ∀ a : Site (t 0) (t 0),
        eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ l * B l ^ (-p₀)) a (L ^ l))
          (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β (t 0) (t 0) n) ≤
            ENNReal.ofReal (B l ^ c * (B l / β)))
      (_hR : 3 ≤ t 0) (_hr : (L : ℝ) ^ k ≤ r),
      let q := 2 / (m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ))
      ∀ (D : CopyData n L J k φ t β q (c + 4) Cres Q inner)
        (T : PairTest n (t 0) β r m Q) (τ σ : Bg.RotPlane n),
        |T.planePair τ σ D.raw| ≤
          C * ((L : ℝ) ^ k) ^ 2 * (B k / β) * B k ^ c * D.majorant := by
  classical
  obtain ⟨Cext, hCe, ext⟩ := exterior_ordered hExt n L hn hL p p₀ c m hp hp₀ hc hm hmp
  obtain ⟨K, hK, hcount⟩ := weighted_site_count L hL
  obtain ⟨S, G, hS, hG, hsum, hg⟩ := normalized_sums L hL c hc
  let Rscale := (1 + 2 * stiffGamma n L) ^ (1 + c)
  let M := max 1 (Cres * (1 + 2 ^ (c + 4)))
  let Cstage := Cext * M * Real.sqrt K * Rscale
  let Crem := 2 * (n : ℝ) * Rscale * (Real.sqrt K * G + Cres)
  have hRs : 0 ≤ Rscale := Real.rpow_nonneg
    (by linarith [(SpinPredictionBounds.gamma_pos hn hL).le]) _
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hCs : 0 ≤ Cstage := by positivity
  have hCr' : 0 ≤ Crem := by positivity
  refine ⟨Cstage * S + Crem, by positivity, ?_⟩
  intro J k φ t _ β r Q inner B hβ hk hB htrace hR hr q D T τ σ
  let μ := torusLaw β (t 0) (t 0) n
  let u (i : ℕ) := (L : ℝ) ^ i
  let gain (i : ℕ) := B i / β * B i ^ c
  let w (z : (rectChain t t).Grp (0 + k) × (rectChain t t).Grp (0 + k)) :=
    (D.bound z.1 z.2) ^ 2
  let N := D.majorant
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hu (i : ℕ) : 0 < u i := pow_pos hL' _
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hBk (l : ℕ) (hl : l ≤ k) : 1 ≤ B l :=
    hk.trans (SpinPredictionBounds.remaining_anti hn hL (hB l hl) (hB k le_rfl) hl)
  have hgain (l : ℕ) (hl : l ≤ k) : 0 ≤ gain l := by
    dsimp [gain]
    exact mul_nonneg (div_nonneg (by linarith [hBk l hl]) hβ.le)
      (Real.rpow_nonneg (by linarith [hBk l hl]) _)
  have hratio (l : ℕ) (hl : l ≤ k) :
      gain l ≤ (Rscale * (1 + (k - l : ℕ) : ℝ) ^ (1 + c)) * gain k :=
    scaleRatio hn hL hβ hk hB hc l hl
  have hq₂ : 2 * m ≤ q := exteriorMoment_ge p m hp hm hmp
  have hq : 2 ≤ q := by linarith
  have ⟨hcount₁, hcount₀⟩ := hcount D.compatible k D.level w (fun _ => sq_nonneg _)
  have hstage {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) :
      |T.planePair τ σ (D.stage i l)| ≤
        Cstage * (u k) ^ 2 * gain k * N *
          ((L : ℝ)⁻¹ ^ (k - i) * (1 + (k - l : ℕ) : ℝ) ^ (1 + c) *
            (if l = i then 1 else (1 + (k - l : ℕ) : ℝ) ^ (-(c + 4)))) := by
    let E := D.stageCells hli hi
    let b₀ := if l = i then (1 : ℝ) else (1 + (k - l : ℕ) : ℝ) ^ (-(c + 4))
    have hb₀ : 0 ≤ b₀ := by unfold b₀; split_ifs <;> positivity
    have hl := hli.trans hi
    have hd : L ^ l ∣ t 0 :=
      ⟨t l, side_eq D.compatible (hl.trans D.level)⟩
    have hrl : u l ≤ r := (pow_le_pow_right₀ hL1 hl).trans hr
    have he := ext (t 0) l _ hR hd β B hβ (hBk l hl)
      (fun i hi => hB i (hi.trans hl)) (fun i hi => htrace i (hi.trans hl)) Q r hrl T E τ σ
    have hfield : (fun x y => E.coeff (E.owner x) (E.owner y)) = D.stage i l :=
      funext fun x => funext fun y => D.stageCells_field hli hi x y
    rw [hfield, D.stageCells_sum hli hi] at he
    have harea := D.stage_area hli hi (show 0 ≤ (K : ℝ) by positivity) (hcount₁ i hi)
    change |T.planePair τ σ (D.stage i l)| ≤
      Cext * (u l) ^ 2 * (B l / β) * B l ^ c * Real.sqrt (D.stageSquareSum i l) at he
    change (u l) ^ 2 * Real.sqrt (D.stageSquareSum i l) ≤
      M * b₀ * (Real.sqrt K * u k * u i) * N at harea
    calc
      _ ≤ Cext * (u l) ^ 2 * (B l / β) * B l ^ c * Real.sqrt (D.stageSquareSum i l) := he
      _ = (Cext * gain l) * ((u l) ^ 2 * Real.sqrt (D.stageSquareSum i l)) := by
        unfold gain
        ring
      _ ≤ (Cext * gain l) * (M * b₀ * (Real.sqrt K * u k * u i) * N) :=
        mul_le_mul_of_nonneg_left harea (mul_nonneg hCe (hgain l hl))
      _ ≤ (Cext * ((Rscale * (1 + (k - l : ℕ) : ℝ) ^ (1 + c)) * gain k)) *
          (M * b₀ * (Real.sqrt K * u k * u i) * N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hratio l hl) hCe)
          (by positivity)
      _ = Cstage * gain k * N * (u k * u i) *
          ((1 + (k - l : ℕ) : ℝ) ^ (1 + c) * b₀) := by unfold Cstage; ring
      _ = _ := by
        rw [show u k * u i = (u k) ^ 2 * (L : ℝ)⁻¹ ^ (k - i) from area_ratio _ hL' hi]
        change _ = Cstage * (u k) ^ 2 * gain k * N *
          ((L : ℝ)⁻¹ ^ (k - i) * (1 + (k - l : ℕ) : ℝ) ^ (1 + c) * b₀)
        ring
  have hsep :
      (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (i + 1),
        |T.planePair τ σ (D.stage i l)|) ≤ Cstage * (u k) ^ 2 * gain k * N * S := by
    let f (i l : ℕ) := (L : ℝ)⁻¹ ^ (k - i) * (1 + (k - l : ℕ) : ℝ) ^ (1 + c) *
        (if l = i then 1 else (1 + (k - l : ℕ) : ℝ) ^ (-(c + 4)))
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (i + 1),
          Cstage * (u k) ^ 2 * gain k * N * f i l :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl =>
          hstage (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = (Cstage * (u k) ^ 2 * gain k * N) *
          ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (i + 1), f i l := by
        simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum k)
        (by positivity [hgain k le_rfl])
  have hrem :
      |T.planePair τ σ D.remainder| ≤ Crem * (u k) ^ 2 * gain k * N := by
    have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β _ _
    have hordinary := T.ordinary_pair_bound (by omega : 0 < n) hm τ σ D.remainder
      (fun x y => (D.remainder_control x y).1) (fun x y =>
        (D.remainder_control x y).2.1.mono_exponent (ENNReal.ofReal_le_ofReal hq₂))
    have hre : Real.sqrt (∑ z : Site (t 0) (t 0) × Site (t 0) (t 0),
          lpNorm (D.remainder z.1 z.2) (ENNReal.ofReal (2 * m)) μ ^ 2) ≤
        Real.sqrt (∑ z : Site (t 0) (t 0) × Site (t 0) (t 0),
          lpNorm (D.remainder z.1 z.2) (ENNReal.ofReal q) μ ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro z _
      exact pow_le_pow_left₀ lpNorm_nonneg
        (lpNorm_exponent_mono hq₂ (D.remainder_control z.1 z.2).2.1) 2
    have harea := D.remainder_area (show 0 ≤ (K : ℝ) by positivity) hcount₀
    let b₀ := Cres * (1 + (k : ℝ)) ^ (-(c + 4))
    let poly := (1 + (k : ℝ)) ^ (1 + c)
    have hb₀ : 0 ≤ b₀ := by positivity
    have hpoly : 0 ≤ poly := by positivity
    have hzero : 1 ≤ gain 0 := by
      have hb0 : B 0 = β :=
        isRemaining_unique hn (by simpa using hB 0 (Nat.zero_le k))
          (isRemaining_one (hB 0 (Nat.zero_le k)).2.1)
      unfold gain
      rw [hb0, div_self hβ.ne', one_mul]
      exact Real.one_le_rpow (hb0 ▸ hBk 0 (Nat.zero_le k)) hc
    have hgk : 1 ≤ Rscale * poly * gain k := by
      exact hzero.trans (by simpa [poly] using hratio 0 (Nat.zero_le k))
    have hku : u k = (u k) ^ 2 * (L : ℝ)⁻¹ ^ k := by
      simpa [u] using area_ratio (L : ℝ) hL' (Nat.zero_le k)
    have hpol : poly * (1 + (k : ℝ)) ^ (-(c + 4)) = (1 + (k : ℝ)) ^ (-3 : ℝ) := by
      unfold poly
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    have htail : (1 + (k : ℝ)) ^ (-3 : ℝ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (x := (1 : ℝ)) (by norm_num)
        (show (1 : ℝ) ≤ 1 + (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])
        (show (-3 : ℝ) ≤ 0 by norm_num)
      simpa using h
    have hsmall : (L : ℝ)⁻¹ ^ k * poly ≤ G := hg k
    calc
      _ ≤ 2 * (n : ℝ) * ((Real.sqrt K * u k + b₀ * (u k) ^ 2) * N) :=
        hordinary.trans (mul_le_mul_of_nonneg_left (hre.trans harea) (by positivity))
      _ ≤ 2 * (n : ℝ) * (Rscale * poly * gain k) *
          ((Real.sqrt K * u k + b₀ * (u k) ^ 2) * N) := by
        have h := mul_le_mul_of_nonneg_right hgk
          (show 0 ≤ 2 * (n : ℝ) * ((Real.sqrt K * u k + b₀ * (u k) ^ 2) * N) by positivity)
        nlinarith only [h]
      _ = (2 * (n : ℝ) * Rscale * (u k) ^ 2 * gain k * N) *
          (Real.sqrt K * ((L : ℝ)⁻¹ ^ k * poly) +
            Cres * (1 + (k : ℝ)) ^ (-3 : ℝ)) := by
        nth_rw 1 [hku]
        rw [← hpol]
        unfold b₀
        ring
      _ ≤ _ := by
        unfold Crem
        calc
          _ ≤ (2 * (n : ℝ) * Rscale * (u k) ^ 2 * gain k * N) *
              (Real.sqrt K * G + Cres) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _))
                ((mul_le_mul_of_nonneg_left htail hCr).trans_eq (mul_one _)))
              (by positivity [hgain k le_rfl])
          _ = _ := by ring
  calc
    _ ≤ _ := (D.pairing_decomposition T hq τ σ).trans (add_le_add hrem hsep)
    _ = _ := by change _ = (Cstage * S + Crem) * (u k) ^ 2 * (B k / β) * B k ^ c * N
                unfold gain
                ring

end SigmaModel.CostLabelTwo
