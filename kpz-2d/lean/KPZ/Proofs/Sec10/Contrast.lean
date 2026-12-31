module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec10.Contrast
public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec10.Localisation
public import KPZ.Statements.Foundations.GeneralGaussian
import KPZ.Proofs.Sec10.Contrast.Association
import KPZ.Proofs.Sec10.Contrast.Increment
import KPZ.Proofs.Common.Localisation
import KPZ.Proofs.Sec10.Contrast.Lower
import KPZ.Proofs.Common.HeightMoments
import KPZ.Proofs.Sec10.Contrast.Upper
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-! # Proposition 10.8, contrast of the stationary covariance

The finite-distance upper bound
uses clipped restricted logarithmic masses and conditional independence.
The lower bound uses the two futures at zero and the quadratic increment.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Contrast Foundations

private theorem scale_comparison {A U Cu e s u : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hsu : s ≤ u) (hu : u ≤ 2 * s) (he : e ≤ 1) (hCu : 0 < Cu)
    (h : U / A ≤ Cu * (u / s) ^ e) :
    U ≤ (2 * max 1 Cu) * A ∧
      Real.sqrt (u * U) ≤ (4 * max 1 Cu) * Real.sqrt (s * A) := by
  let G := 2 * max 1 Cu
  have hG : 2 ≤ G := by dsimp [G]; linarith [le_max_left (1 : ℝ) Cu]
  have hr₁ : 1 ≤ u / s := (le_div_iff₀ hs).2 (by simpa using hsu)
  have hr₂ : u / s ≤ 2 := (div_le_iff₀ hs).2 hu
  have hp : (u / s) ^ e ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hr₁ he).trans (by simpa only [Real.rpow_one] using hr₂)
  have hU : U ≤ G * A := by
    refine (div_le_iff₀ hA).1 (h.trans ?_)
    exact (mul_le_mul_of_nonneg_left hp hCu.le).trans (by
      dsimp only [G]; linarith [le_max_right (1 : ℝ) Cu])
  refine ⟨hU, ?_⟩
  have h' : u * U ≤ (2 * G) ^ 2 * (s * A) := by
    calc
      _ ≤ u * (G * A) := mul_le_mul_of_nonneg_left hU (hs.le.trans hsu)
      _ ≤ (2 * s) * (G * A) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ _ := by
        have hle : 2 * G ≤ (2 * G) ^ 2 := le_self_pow₀ (by linarith) (by decide)
        exact (le_of_eq (by ring : 2 * s * (G * A) = (2 * G) * (s * A))).trans
          (mul_le_mul_of_nonneg_right hle (by positivity))
  have hr := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hr
  convert hr using 1
  dsimp only [G]
  ring

private theorem second_moment_from_root {E : Type} [MeasurableSpace E] {Q : Measure E}
    {M : E → ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (hM : MemLp (fun q => M q ^ (2 : ℝ)⁻¹) (ENNReal.ofReal 2) Q)
    (h : eLpNorm (fun q => M q ^ (2 : ℝ)⁻¹) (ENNReal.ofReal 2) Q ≤ ENNReal.ofReal D) :
    (∫⁻ q, M q ∂Q) ≤ ENNReal.ofReal (D ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
    hM.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num),
    one_div] at h
  simp only [enorm_eq_self, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one] at h
  have hh := (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).1 h
  have hh' := ENNReal.ofReal_rpow_of_nonneg hD (by norm_num : (0 : ℝ) ≤ 2)
  exact hh.trans_eq (by norm_num at hh' ⊢; exact hh')

private theorem local_rate {J r r' D p : ℝ} (hJ : 0 < J) (hr : 0 < r) (hr' : 0 < r')
    (hrr : r' ≤ J * r) (hp : 0 ≤ p) (hD : 4 * r' ≤ D) :
    let M := D / (4 * r')
    let δ := (1 + D / r) ^ (-p)
    M ^ (-(4 * p)) ≤ (1 + 4 * J) ^ (4 * p) * δ ^ 4 := by
  intro M δ
  have hm₁ : 1 ≤ M := (le_div_iff₀ (by positivity : 0 < 4 * r')).2 (by linarith)
  have hm₀ : 0 < M := zero_lt_one.trans_le hm₁
  have hratio : D / r ≤ 4 * J * M := by
    have hh := mul_le_mul_of_nonneg_right hrr (show 0 ≤ 4 * M by positivity)
    have he : r' * (4 * M) = D := by dsimp only [M]; field_simp
    rw [he] at hh
    apply (div_le_iff₀ hr).2
    exact hh.trans_eq (by ring)
  have hb : 1 + D / r ≤ (1 + 4 * J) * M := by linarith only [hm₁, hratio]
  have hbase : 0 < 1 + D / r := by
    have hD₀ : 0 ≤ D := by linarith
    positivity
  have hpow := Real.rpow_le_rpow (le_of_lt hbase) hb (show 0 ≤ 4 * p by positivity)
  rw [Real.mul_rpow (by positivity) hm₀.le] at hpow
  have hden : 0 < (1 + D / r) ^ (4 * p) := Real.rpow_pos_of_pos hbase _
  have hm : 0 < M ^ (4 * p) := Real.rpow_pos_of_pos hm₀ _
  rw [Real.rpow_neg hm₀.le]
  have hδ : δ ^ 4 = ((1 + D / r) ^ (4 * p))⁻¹ := by
    dsimp only [δ]
    rw [← Real.rpow_natCast _ (4 : ℕ), ← Real.rpow_mul hbase.le,
      show -p * (4 : ℕ) = -(4 * p) by norm_num; ring, Real.rpow_neg hbase.le]
  rw [hδ, ← div_eq_mul_inv]
  exact (le_div_iff₀ hden).2 (by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hm).2 hpow)

public theorem stationaryCovarianceContrast_of (h1 : IndependentFutureContrast.Stmt)
    (h2 : StationaryHeightBounds.Stmt) (h3 : StationaryPathLocalisation.Stmt) : StationaryCovarianceContrast.Stmt := by
  intro η Cw hCw
  obtain ⟨K₁, T₀, c₁, hK₁, hT₀, hc₁, hfuture⟩ := h1 η Cw hCw
  obtain ⟨K₂, hK₂, hheight⟩ := h2 η Cw hCw
  obtain ⟨K₃, hK₃, hlocal⟩ := h3 η Cw hCw
  obtain ⟨e, Cu, he, hgrowth⟩ := growthUpperBound η Cw hCw
  obtain ⟨C₂, _, hlocal₂⟩ := hlocal 2 (by norm_num)
  obtain ⟨J₂, hJ₂, hmoment⟩ := hlocal₂ 2 (by norm_num)
  let J := 4 * max 1 Cu
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [le_max_left (1 : ℝ) Cu]
  let K := max K₁ (max K₂ (K₃ * J))
  let Cinc := 2 * J₂ ^ 2
  have hCinc : 0 < Cinc := by dsimp only [Cinc]; positivity
  let c := min (1 / 4) (min (c₁ / 4) (c₁ / (4 * (Cinc + 1))))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc₄ : c ≤ 1 / 4 := min_le_left _ _
  have hc₁' : c ≤ c₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcc : Cinc * c ^ 2 ≤ c₁ / 4 := by
    have hc' : c ≤ c₁ / (4 * (Cinc + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (Cinc + 1))).1 hc'
    have hz : Cinc * c * c ≤ Cinc * c := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (show c ≤ 1 by linarith) (by positivity : 0 ≤ Cinc * c))
    nlinarith only [hh, hz, hc.le]
  refine ⟨K, T₀, c, hK₁.trans (le_max_left _ _), hT₀, hc, hc₄, ?_⟩
  intro p hp
  obtain ⟨C₄, hC₄, hheight₄⟩ := hheight 4 (by norm_num)
  obtain ⟨Cl, hCl, hlocal₄⟩ := hlocal (4 * p) (by linarith)
  obtain ⟨_, _, htail⟩ := hlocal₄ 2 (by norm_num)
  let B := C₄ ^ 4 + 1
  let Γ := Cl * (1 + 4 * J) ^ (4 * p)
  let R := 2 * C₄ ^ 4 + 16 * Γ
  let C := max Cinc (max (2 * B * (1 + 4 * J) ^ p) (3 * B + 4 * R))
  refine ⟨C, hCinc.trans_le (le_max_left _ _), ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ T hT hK
  dsimp only
  let A (s : ℝ) := twoEndedGrowthSize η d v P ξ s
  let r (s : ℝ) := growthRadius η d v P ξ s
  let S := max T 2
  let κ (t : ℝ) := stationaryMeanCovariance η d v μ Pl ξl t T 0
  have hS : 2 ≤ S := le_max_right _ _
  have hS₀ : 0 < S := by linarith
  have hA (s : ℝ) : 1 ≤ A s :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hr (s : ℝ) (hs : 0 < s) : 0 < r s := Real.sqrt_pos.2
    (mul_pos hs (zero_lt_one.trans_le (hA s)))
  have hrS := hr S hS₀
  have hr₁ (s : ℝ) (hs : 2 ≤ s) : 1 ≤ r s := by
    change 1 ≤ Real.sqrt (s * A s)
    have hsa : 1 ≤ s * A s := le_trans (by linarith) (le_mul_of_one_le_right (by linarith) (hA s))
    exact (Real.le_sqrt zero_le_one (zero_le_one.trans hsa)).2 (by simpa using hsa)
  have hdl : ENNReal.ofReal d ≤ l :=
    (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans (by norm_num : (1 : ℝ) ≤ 8))).trans
      (by simpa only [ENNReal.ofReal_ofNat] using hl)
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod Pl
  let ζ (f : NoiseSpace l) (q : Height × Ωl) := ξl f q.2
  have hζ := StationaryProof.product_noise hξl μ
  have hstart : Q.map Prod.fst = μ := measurePreserving_fst.map_eq
  have hind := StationaryProof.product_indep hξl μ (Ici 0 ×ˢ univ)
  have hKb (k : ℝ) (hk : k ≤ K) : k * r S ≤ l.toReal :=
    (mul_le_mul_of_nonneg_right hk hrS.le).trans hK
  have hK₂' := hKb K₂ ((le_max_left K₂ _).trans (le_max_right K₁ _))
  have hK₃' := hKb K₃
    ((le_mul_of_one_le_right (by linarith) hJ).trans ((le_max_right K₂ _).trans (le_max_right K₁ _)))
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) (x : Plane) :
      let W (q : Height × Ωl) := smoothedHeight T (flow η d v ξl 0 t q.1 q.2) x -
        smoothedHeight 1 q.1 x - velocity η d v P ξ * t
      MemLp W 4 Q ∧ eLpNorm W 4 Q ≤ ENNReal.ofReal (C₄ * A S) := by
    have h := (hheight₄ l hl hlt Ω P ξ hξ _ Q ζ hζ d v hw μ hμ Prod.fst measurable_fst
      hstart hind x).2 t T ht.1 hT
    rw [max_eq_right (ht.2.trans (le_max_left _ _))] at h
    have hh := h hK₂'
    have hflow (q : Height × Ωl) :
        flow η d v ζ 0 t q.1 q = flow η d v ξl 0 t q.1 q.2 := by rfl
    simpa only [ENNReal.ofReal_ofNat, hflow] using hh
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) (x : Plane) :
      MemLp (fun q : Height × Ωl => smoothedHeight T (flow η d v ξl 0 t q.1 q.2) x)
        2 Q :=
    future_memLp hw.d_pos hw.v_pos.le hdl hlt hμ x
      ((hW t ht x).1.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4))
  have hTT : T ∈ Icc 0 T := ⟨by linarith, le_rfl⟩
  have hSpread :
      (∫⁻ h, liftedSecondMoment T 0 h ∂μ) ≤ ENNReal.ofReal ((J₂ * r S) ^ 2) := by
    have h := (hmoment l hl hlt Ω P ξ hξ _ Q ζ hζ d v hw μ hμ Prod.fst measurable_fst
      hstart hind).2 T hT hK₃'
    have he : (∫⁻ q : Height × Ωl, liftedSecondMoment T 0 q.1 ∂Q) =
        ∫⁻ h, liftedSecondMoment T 0 h ∂μ := by
      have hp : Measurable (fun h : Height => (h, (0 : Plane))) :=
        measurable_id.prodMk measurable_const
      have hm := (measurable_liftedSecondMoment T).comp hp
      have hh := (measurePreserving_fst (μ := μ) (ν := Pl)).lintegral_comp hm
      exact hh
    rw [← he]
    have hM := second_moment_from_root (M := fun q : Height × Ωl =>
        ∫⁻ y, ENNReal.ofReal (‖y‖ ^ (2 : ℝ)) ∂maximiser T q.1 0) (by positivity) h.1 h.2
    have hpw (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by norm_num
    simpa only [liftedSecondMoment, sub_zero, hpw] using hM
  have hInc (z : Plane) : κ T 0 - κ T z ≤ Cinc * A S ^ 2 * ‖z‖ ^ 2 / r S ^ 2 := by
    have ht : 0 < T := by linarith
    have hh := covariance_increment_of_moment hw.d_pos hw.v_pos.le hdl hlt hξl hμ ht ht
      (sq_nonneg (J₂ * r S)) z (hV T hTT 0) (hV T hTT z) hSpread
    have hAs := zero_lt_one.trans_le (hA S)
    have hr₂ : r S ^ 2 = S * A S := Real.sq_sqrt (mul_nonneg hS₀.le hAs.le)
    have hST : S ≤ 2 * T := max_le (by linarith) (by linarith)
    have hratio : S / T ≤ 2 := (div_le_iff₀ ht).2 hST
    have hh' : (S / T) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (div_nonneg hS₀.le ht.le) hratio 2
      norm_num at this
      exact this
    calc
      _ ≤ (‖z‖ ^ 2 / T ^ 2) * (J₂ * r S) ^ 2 / 2 := hh
      _ = J₂ ^ 2 * ‖z‖ ^ 2 * A S / (2 * S) * (S / T) ^ 2 := by
        rw [mul_pow, hr₂]
        field_simp
      _ ≤ J₂ ^ 2 * ‖z‖ ^ 2 * A S / (2 * S) * 4 :=
        mul_le_mul_of_nonneg_left hh' (by positivity)
      _ = Cinc * A S ^ 2 * ‖z‖ ^ 2 / r S ^ 2 := by
        rw [hr₂]
        dsimp only [Cinc]
        field_simp
        ring
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hV t ht, fun z => ?_⟩
    refine ⟨(KPZ.frozen_covariance_pair (hV t ht 0) (hV t ht z)).1,
      stationary_covariance_nonneg hw.d_pos hw.v_pos.le hdl hlt hξl hμ ht.1
        (by linarith) 0 z (hV t ht 0) (hV t ht z), ?_⟩
    rcases ht.1.eq_or_lt with he₀ | ht₀
    · subst t
      simp only [stationaryMeanCovariance, flow_at_zero, covariance_const_left, integral_zero]
      have hC : 0 ≤ C := hCinc.le.trans (le_max_left _ _)
      have hd' : 0 ≤ torusNorm l z := Metric.infDist_nonneg
      exact mul_nonneg (mul_nonneg hC (sq_nonneg _))
        (Real.rpow_nonneg (by positivity : 0 ≤ 1 + torusNorm l z / r S) _)
    let u := max (t + T) 2
    have hSu : S ≤ u := max_le (le_max_of_le_left (by linarith [ht.1])) (le_max_right _ _)
    have hu₂ : u ≤ 2 * S := max_le (by linarith [ht.2, le_max_left T 2]) (by linarith)
    have hv := (hgrowth Ω P ξ hξ d v hw S u hS hSu)
    have hCu : 0 < Cu := by
      have h := (hgrowth Ω P ξ hξ d v hw S S hS le_rfl)
      have ha := zero_lt_one.trans_le (hA S)
      change A S / A S ≤ Cu * (S / S) ^ e at h
      rw [div_self ha.ne', div_self hS₀.ne', Real.one_rpow, mul_one] at h
      linarith
    have hscale := scale_comparison (zero_lt_one.trans_le (hA S)) hS₀ hSu hu₂
      (by linarith) hCu hv
    have hru : r u ≤ J * r S := hscale.2
    have hru₀ : 0 < r u := hr u (hS₀.trans_le hSu)
    have hru₁ := hr₁ u (hS.trans hSu)
    let D := torusNorm l z
    have hD₀ : 0 ≤ D := Metric.infDist_nonneg
    let δ := (1 + D / r S) ^ (-p)
    have hb₁ : 1 ≤ 1 + D / r S := le_add_of_nonneg_right (div_nonneg hD₀ hrS.le)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb₁) _
    have hδ₁ : δ ≤ 1 := by
      dsimp only [δ]
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hb₁ (show -p ≤ 0 by linarith)
    have hL₂ (x : Plane) :
        let W (q : Height × Ωl) := smoothedHeight T (flow η d v ξl 0 t q.1 q.2) x -
          smoothedHeight 1 q.1 x - velocity η d v P ξ * t
        MemLp W 2 Q ∧ (∫ q, W q ^ 2 ∂Q) ≤ B * A S ^ 2 :=
      ⟨(hW t ht x).1.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4),
        KPZ.second_moment_from_fourth (zero_lt_one.trans_le (hA S)) (hW t ht x).1
          (hW t ht x).2 hC₄.le⟩
    change κ t z ≤ C * A S ^ 2 * δ
    by_cases hnear : D < 4 * r u
    · have hsmall : 1 + D / r S ≤ 1 + 4 * J := by
        have hh : D / r S ≤ 4 * J := (div_le_iff₀ hrS).2 (by linarith)
        linarith
      have hδ' : 1 ≤ (1 + 4 * J) ^ p * δ := by
        dsimp only [δ]
        rw [Real.rpow_neg (zero_lt_one.trans_le hb₁).le, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb₁) _)]
        exact Real.rpow_le_rpow (zero_lt_one.trans_le hb₁).le hsmall (by linarith)
      have hC : 2 * B * (1 + 4 * J) ^ p ≤ C :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc
        _ ≤ 2 * (B * A S ^ 2) := covariance_crude_upper z _ (hV t ht) (m := velocity η d v P ξ * t) hL₂
        _ ≤ 2 * B * (1 + 4 * J) ^ p * A S ^ 2 * δ := by
          have hh := mul_le_mul_of_nonneg_left hδ' (show 0 ≤ 2 * B * A S ^ 2 by positivity)
          convert hh using 1 <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hδ.le
    · have hfar := le_of_not_gt hnear
      let ρ := D / 4
      let M := D / (4 * r u)
      have hM : 1 ≤ M := (le_div_iff₀ (by positivity : 0 < 4 * r u)).2 (by linarith)
      have hsep : 2 * (ρ + d / 8) < D := by dsimp only [ρ]; linarith [hw.d_le_one]
      have hKl : K₃ * r u ≤ l.toReal :=
        (mul_le_mul_of_nonneg_left hru (by linarith)).trans
          (by rw [← mul_assoc]; exact hKb (K₃ * J) ((le_max_right _ _).trans (le_max_right _ _)))
      have hloc := (htail l hl hlt Ω P ξ hξ _ Q ζ hζ d v hw μ hμ Prod.fst measurable_fst
        hstart hind).1 t T ht.1 hT hKl
      let L := A S / δ
      have hL : 0 < L := div_pos (zero_lt_one.trans_le (hA S)) hδ
      have htail' : Cl * M ^ (-(4 * p)) ≤ Γ * δ ^ 4 :=
        (mul_le_mul_of_nonneg_left
          (local_rate (zero_lt_one.trans_le hJ) hrS hru₀ hru (by linarith) hfar) hCl.le).trans_eq
          (by unfold Γ; ring)
      have hC : 3 * B + 4 * R ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      refine (covariance_upper_by_approximation hξl.toIsWhiteNoise hsep (hV t ht)
        (zero_lt_one.trans_le (hA S)) (by positivity : 0 ≤ B) (by positivity : 0 ≤ R) hδ hδ₁
        (m := velocity η d v P ξ * t) hL₂ ?_).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hδ.le)
      intro x
      obtain ⟨ν, hν, hνe, _, hTail⟩ := hloc x
      let : IsMarkovKernel ν := hν
      have hrad : M * r u = ρ := by dsimp only [M, ρ]; field_simp
      have hT' := hTail M hM
      rw [hrad] at hT'
      obtain ⟨f, hfm, hf, he⟩ :=
        local_log_approximation hw.d_pos hw.v_pos.le hdl hlt hξl hμ ht₀
          (by linarith) x hL (by positivity : 0 ≤ Γ * δ ^ 4) ν hνe _
          (hT'.trans (ENNReal.ofReal_le_ofReal htail')) (hW t ht x).1
      refine ⟨f, hfm, hf, he.trans ?_⟩
      have h₄ := KPZ.fourth_moment_bound (mul_nonneg hC₄.le (zero_le_one.trans (hA S)))
        (hW t ht x).1 (hW t ht x).2
      have ha₄ : (2 / L ^ 2) * (C₄ * A S) ^ 4 =
          (2 * C₄ ^ 4) * A S ^ 2 * δ ^ 2 := by dsimp only [L]; field_simp
      have hL₂ : 1 ≤ L := (le_div_iff₀ hδ).2 (by linarith [hA S])
      have hL₄ : 1 ≤ L ^ 2 := one_le_pow₀ hL₂
      have htail₄ : 8 * (1 + L ^ 2) * (Γ * δ ^ 4) ≤
          (16 * Γ) * A S ^ 2 * δ ^ 2 := calc
        _ ≤ (16 * L ^ 2) * (Γ * δ ^ 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by dsimp only [L]; field_simp
      exact (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity)) htail₄).trans_eq (by
        rw [ha₄]; dsimp only [R]; ring)
  · intro z
    exact (hInc z).trans (by gcongr; exact le_max_left _ _)
  · intro hT₀' z hz
    have hTS : S = T := max_eq_left (hT₀.trans hT₀')
    have hK₁' : K₁ * r T ≤ l.toReal := by
      rw [← hTS]
      exact hKb K₁ (le_max_left _ _)
    have hdiag := diagonal_lower (μ := μ) (P := P) (ξ := ξ) (Pl := Pl)
      (fun Ω' _ P' _ ξ₁ ξ₂ hξ₁ hξ₂ H₀ hH₀ hmap hi₁ hi₂ =>
        hfuture l hl hlt Ω P ξ hξ Ω' P' ξ₁ ξ₂ hξ₁ hξ₂ d v hw μ hμ H₀ hH₀ hmap hi₁ hi₂
          T T hT₀' (.inr rfl) hK₁') hξl hμ hc₁.le (hV T hTT 0)
    change c₁ * A T ^ 2 / 2 ≤ κ T 0 at hdiag
    have hdiag' : c₁ * A S ^ 2 / 2 ≤ κ T 0 := by simpa only [hTS] using hdiag
    have hdist : ‖z‖ ^ 2 ≤ c ^ 2 * r S ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hshrink := (hInc z).trans (show Cinc * A S ^ 2 * ‖z‖ ^ 2 / r S ^ 2 ≤
        (c₁ / 4) * A S ^ 2 from by
      calc
        _ ≤ Cinc * A S ^ 2 * (c ^ 2 * r S ^ 2) / r S ^ 2 := by gcongr
        _ = (Cinc * c ^ 2) * A S ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcc (sq_nonneg _))
    change c * A S ^ 2 ≤ κ T z
    exact (mul_le_mul_of_nonneg_right hc₁' (sq_nonneg (A S))).trans
      (by linarith only [hshrink, hdiag'])

end KPZ
