module

import KPZ.Proofs.Common.ExpansionBounds
public import KPZ.Statements.Weak.DynamicObservation
public import KPZ.Proofs.Observation.Dynamic.Rate
import KPZ.Proofs.Sec07.Measurements.Coefficients
import KPZ.Proofs.Sec07.Measurements.InvertRate
import KPZ.Proofs.Sec07.Measurements.Coupling
import KPZ.Proofs.Closed.DirectionalLinearCovariancePartBounds
import KPZ.Proofs.Observation.Law

/-!
# Uniform numerical estimates for Proposition 7.5 at a general law

Copied from `KPZ/Proofs/Sec07/Measurements/Uniform.lean` (original paper, law β_τ), with β_τ replaced by
a law ν on (0, τ], τ ≤ 1, and the lower bound cτ on the skew coefficient replaced by c.
-/

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal Topology

namespace KPZ.Observation.DynamicProof
open KPZ.Measurements (Coefficient Quadratic bound_one rate_expansion coupling_estimates
  continuousOn_of_slopes real_coefficients)
/-- The measured entries and the estimates available before solving for the rate. -/
public structure EntrySampleAt (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (C c : ℝ)
    (a : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ) where
  d : ℝ
  l : ℝ≥0∞
  d_mem : d ∈ Ioc (0 : ℝ) 1
  l_ge : 1 ≤ l
  l_lt : l < ⊤
  u : ℝ
  entry : Fin 3 → ℝ
  error : ∀ i, ExpansionError (fun x : ℝ => ‖x‖ₑ) 2 C u (entry i) (a i d l)
  diagonal : a 0 d l 0 = covarianceDeficit ν (directionalCovariance η ψ d l) 1
  variance : a 1 d l 0 = directionalCovariance η ψ d l 0
  skew_ge : c ≤ a 2 d l 0

public theorem linearEnergyAt_eq_deficit (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (l : ℝ≥0∞) (N : ℝ) :
    linearDirectionalEnergy ν η ψ d l N = covarianceDeficit ν (directionalCovariance η ψ d l) N / N := by
  unfold linearDirectionalEnergy covarianceDeficit
  ring

private theorem scale_error_mono {θ θ' d l : ℝ}
    (hθ : θ' ≤ θ) (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) :
    d ^ θ + l ^ (-θ) ≤ d ^ θ' + l ^ (-θ') :=
  add_le_add (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hθ)
    (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hθ))

private theorem scale_error_bounds {θ d l : ℝ} (hθ : θ ≤ 1) (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) :
    d ^ 2 + l⁻¹ ≤ d ^ θ + l ^ (-θ) := by
  rw [← Real.rpow_natCast d 2, ← Real.rpow_neg_one]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (hθ.trans (by norm_num)))
    (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hθ))

private theorem coeff_bound {τ K : ℝ} {ν : Measure ℝ} (hν : IsObservationLaw τ ν) (hτ₁ : τ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0))
    {j : ℕ} (hj : j ≤ 3) (hb : ∀ t ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin j f (Ici 0) t| ≤ K) :
    |covarianceDeficitCoeff ν f j| ≤ 2 * K := by
  have H := covarianceDeficit_coeff_bound (C := K) hν hτ₁ hf
    (contDiffOn_const (c := (0 : ℝ))) hj (g := fun _ => 0)
  rw [show covarianceDeficitCoeff ν (fun _ => 0) j = 0 by
    simp [covarianceDeficitCoeff], sub_zero] at H
  exact H (fun t ht => by simpa using hb t ht)

private theorem extract_small {ι : Type*} (u : ι → ℝ) {p : ι → Prop}
    (h : ∀ᶠ i in (𝓝[>] (0 : ℝ)).comap u, p i) :
    ∃ r > 0, ∀ i, 0 < u i → u i ≤ r → p i := by
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_comap.mp h)
  exact ⟨r, hr, fun i h₀ h₁ => h ⟨h₀, h₁⟩ i rfl⟩

public theorem uniform_estimates (η : Mollifier) (ψ : MatrixBump)
    {τ C c θ : ℝ} {ν : Measure ℝ} (hν : IsObservationLaw τ ν) (hτ₁ : τ ≤ 1) (hC : 0 < C) (hc : 0 < c)
    (hθ : 0 < θ)
    (a : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ) (aLim : Fin 3 → ℕ → ℝ)
    (ha : ∀ i, ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      ExpansionCoefficients (fun x : ℝ => ‖x‖ₑ) 2 C θ d l.toReal (a i d l) (aLim i)) :
    ∃ r θ' K c₀ c₁ : ℝ, 0 < r ∧ 0 < θ' ∧ 0 < K ∧
      ∀ p : EntrySampleAt ν η ψ C c a, 0 < p.u → p.u ≤ r →
        let D := covarianceDeficit ν (directionalCovariance η ψ p.d p.l)
        let q := p.entry 0 * (a 0 p.d p.l 0)⁻¹
        let y := p.entry 1 * (a 1 p.d p.l 0)⁻¹
        let z := p.entry 2 * (a 2 p.d p.l 0)⁻¹
        let Rate := fun n => 0 < n ∧ D n = D 1 + D 1 * (q * y⁻¹ - 1)
        0 < a 0 p.d p.l 0 ∧ 0 < a 1 p.d p.l 0 ∧ 0 < a 2 p.d p.l 0 ∧
        0 < q ∧ 0 < y ∧ 0 < z ∧ (∃! n, Rate n) ∧ |q - 1| ≤ K * p.u ∧
        ∀ n, Rate n →
          |n - 1| + |z / q^2 - 1| ≤ K * p.u ∧
          |n^3 * q^3 / z^2 - 1 - c₀ * p.u - c₁ * p.u^2| ≤
            K * p.u * (p.u^2 + p.d ^ θ' + p.l.toReal ^ (-θ')) := by
  let I := EntrySampleAt ν η ψ C c a
  let u : I → ℝ := EntrySampleAt.u
  let F : Filter I := (𝓝[>] (0 : ℝ)).comap u
  let θ' := min θ 1
  have hθ' : 0 < θ' := lt_min hθ one_pos
  let δ (p : I) := p.d ^ θ' + p.l.toReal ^ (-θ')
  have hu₀ : ∀ᶠ p in F, 0 < u p ∧ u p ≤ 1 ∧ 0 ≤ δ p := by
    apply eventually_comap.mpr
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with x hx p hp
    exact ⟨hp ▸ hx.1, hp ▸ hx.2, add_nonneg (Real.rpow_nonneg p.d_mem.1.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)⟩
  have hu : ∀ᶠ p in F, |u p| ≤ 1 := hu₀.mono fun _ h => (abs_of_pos h.1).symm ▸ h.2.1
  have hut : Tendsto u F (𝓝 0) := Filter.tendsto_comap.mono_right nhdsWithin_le_nhds
  obtain ⟨L, hL, hbound⟩ := directionalLinearCovariance_partBounds η ψ
  let f (p : I) := directionalCovariance η ψ p.d p.l
  let g := directionalCovariance η ψ 0 ⊤
  let D (p : I) := covarianceDeficit ν (f p)
  let b := 2 * L⁻¹ * ∫ t, t ∂ν
  let B := 2 * L * ∫ t, t ∂ν
  have hb : 0 < b := covarianceDeficit_slope_pos hν (inv_pos.mpr hL)
  have hlo (p : I) := (hbound p.d p.d_mem p.l p.l_ge p.l_lt).2.2.2.2.1
  have hder (p : I) := (hbound p.d p.d_mem p.l p.l_ge p.l_lt).2.2.2.2.2
  have hf (p : I) : ContDiffOn ℝ 3 (f p) (Ici 0) := (hbound p.d p.d_mem p.l p.l_ge p.l_lt).2.1
  have hg (p : I) : ContDiffOn ℝ 3 g (Ici 0) := (hbound p.d p.d_mem p.l p.l_ge p.l_lt).2.2.1
  have hslopes (p : I) (n m : ℝ) (hn : 0 ≤ n) (hnm : n ≤ m) (hm : m ≤ 2) :
      b * (m-n) ≤ D p m - D p n ∧ D p m - D p n ≤ B * (m-n) :=
    covarianceDeficit_slopes hν hτ₁ (hf p) (hlo p)
      (fun t ht => by simpa only [iteratedDerivWithin_one] using (hder p t ht 1 (by decide)).1) hn hnm hm
  let m := min b (min L⁻¹ c)
  have hm : 0 < m := lt_min hb (lt_min (inv_pos.mpr hL) hc)
  have hbase (p : I) (i : Fin 3) : m ≤ a i p.d p.l 0 := by
    fin_cases i
    · change m ≤ a 0 p.d p.l 0
      rw [p.diagonal]
      have h := (hslopes p 0 1 le_rfl zero_le_one (by norm_num)).1
      simp only [D, sub_zero, mul_one, covarianceDeficit_zero] at h
      exact (min_le_left _ _).trans h
    · change m ≤ a 1 p.d p.l 0
      rw [p.variance]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (hbound p.d p.d_mem p.l p.l_ge p.l_lt).2.2.2.1
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans p.skew_ge
  have hAB (i : Fin 3) (j : ℕ) (hj : j ≤ 2) (p : I) :
      |a i p.d p.l j| ≤ C ∧ |a i p.d p.l j - aLim i j| ≤ C * δ p := by
    obtain ⟨hb, he⟩ := real_coefficients hC.le p.d_mem.1.le ENNReal.toReal_nonneg
      (ha i p.d p.d_mem p.l p.l_ge p.l_lt) hj
    have hl : 1 ≤ p.l.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono p.l_lt.ne p.l_ge
    exact ⟨hb, he.trans (mul_le_mul_of_nonneg_left (scale_error_mono (min_le_left _ _) p.d_mem hl) hC.le)⟩
  let coef (i : Fin 3) (j : ℕ) (hj : j ≤ 2) : Coefficient F δ :=
    ⟨fun p : I => a i p.d p.l j, aLim i j, bound_one (Eventually.of_forall fun p => (hAB i j hj p).1),
      IsBigO.of_bound C (hu₀.mono fun p hp => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg hp.2.2] using (hAB i j hj p).2)⟩
  let E (i : Fin 3) : Quadratic F u δ (fun p : I => p.entry i) :=
    ⟨(coef i 0 (by decide)).lower m, coef i 1 (by decide), coef i 2 le_rfl,
      IsBigO.of_bound C (hu₀.mono fun p hp => by
        simpa only [coef, KPZ.Measurements.Coefficient.lower, max_eq_right (hbase p i), Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hp.1.le _)] using
          KPZ.abs_quadratic_remainder hC.le hp.1.le (p.error i))⟩
  have hE (i : Fin 3) (p : I) : (E i).a₀.value p = a i p.d p.l 0 := max_eq_right (hbase p i)
  let normalized (i : Fin 3) := (E i).normalize hu hm
    (Eventually.of_forall fun p => le_max_left m (a i p.d p.l 0)) (hm.trans_le (le_max_left _ _))
  let Q := normalized 0
  let Y := normalized 1
  let Z := normalized 2
  have hY := Y.positive hu hut one_pos (by exact Eventually.of_forall fun _ => le_rfl)
  let Yi := Y.inv hu one_pos (by norm_num) (Eventually.of_forall fun _ => le_rfl) one_pos hY
  let one : Quadratic F u δ (fun _ => 1) := Quadratic.constant (.const 1)
  let R := (Q.mul Yi hu).sub one
  let v (i : Fin 3) (p : I) := p.entry i * ((E i).a₀.value p)⁻¹
  let z (p : I) := D p 1 * (v 0 p * (v 1 p)⁻¹ - 1)
  let Dz : Coefficient F δ := (E 0).a₀
  let Zr : Quadratic F u δ z :=
    ((Quadratic.constant Dz).mul R hu).transfer (g := z) ((isBigO_zero _ _).congr_left (fun p => by
      change 0 = z p - Dz.value p * (v 0 p * (v 1 p)⁻¹ - 1)
      have hd : Dz.value p = D p 1 := (hE 0 p).trans p.diagonal
      rw [hd]
      exact (sub_self _).symm))
  have hZr : Zr.a₀.value =ᶠ[F] fun _ => 0 := Eventually.of_forall fun p => by
    change Dz.value p * (1 * (1 : ℝ)⁻¹ + -1) = 0
    simp
  let RateCoeff (j : ℕ) (hj : j ≤ 3) : Coefficient F δ :=
    ⟨fun p => covarianceDeficitCoeff ν (f p) j, covarianceDeficitCoeff ν g j,
      bound_one (Eventually.of_forall fun p =>
        coeff_bound hν hτ₁ (hf p) hj (fun t ht => (hder p t ht j hj).1)),
      IsBigO.of_bound (2 * L) (hu₀.mono fun p hp => by
        have hl : 1 ≤ p.l.toReal := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono p.l_lt.ne p.l_ge
        have he := covarianceDeficit_coeff_bound hν hτ₁ (hf p) (hg p) hj
          (fun t ht => (hder p t ht j hj).2)
        rw [Real.norm_eq_abs, Real.norm_of_nonneg hp.2.2]
        refine he.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (scale_error_bounds (min_le_right _ _) p.d_mem hl) hL.le) two_pos.le)⟩
  let A := (RateCoeff 1 (by decide)).lower b
  let B₂ := RateCoeff 2 (by decide)
  have hA (p : I) : A.value p = covarianceDeficitCoeff ν (f p) 1 :=
    max_eq_right (covarianceDeficit_coeff_pos hν hτ₁ (hf p) (hlo p))
  obtain ⟨n, N, hn₀, _, hn⟩ := rate_expansion hu hut Zr hZr A B₂ hb
    (Eventually.of_forall fun _ => le_max_left _ _) (hb.trans_le (le_max_left _ _))
    (Eventually.of_forall fun p => covarianceDeficit_strictMono hν
      (hbound p.d p.d_mem p.l p.l_ge p.l_lt).1 (hf p).continuousOn)
    (Eventually.of_forall fun p => continuousOn_of_slopes hb.le (hslopes p))
    (Eventually.of_forall fun p n m hn hnm hm => (hslopes p n m hn hnm hm).1)
    ⟨2 * L, Eventually.of_forall fun p n hn => by
      rw [hA p]
      exact covarianceDeficit_taylor hν hτ₁ (hf p) hL.le
        (fun t ht => (hder p t ht 3 le_rfl).1) hn⟩
  obtain ⟨K, c₀, c₁, hK, hcouple⟩ :=
    coupling_estimates N Q Z hn₀ rfl rfl rfl rfl hu₀ hut
  have hfinal : ∀ᶠ p : I in F,
      let q := v 0 p
      let y := v 1 p
      let z := v 2 p
      let Rate := fun n => 0 < n ∧ D p n = D p 1 + D p 1 * (q * y⁻¹ - 1)
      0 < a 0 p.d p.l 0 ∧ 0 < a 1 p.d p.l 0 ∧ 0 < a 2 p.d p.l 0 ∧
      0 < q ∧ 0 < y ∧ 0 < z ∧ (∃! n, Rate n) ∧ |q - 1| ≤ K * u p ∧
      ∀ n, Rate n →
        |n - 1| + |z / q^2 - 1| ≤ K * u p ∧
        |n^3 * q^3 / z^2 - 1 - c₀ * u p - c₁ * (u p)^2| ≤ K * u p * ((u p)^2 + δ p) := by
    filter_upwards [hn, hcouple, hY] with p hn he hy
    refine ⟨hm.trans_le (hbase p 0), hm.trans_le (hbase p 1), hm.trans_le (hbase p 2),
      he.1, (by norm_num : (0 : ℝ) < 1/2).trans_le hy, he.2.1,
      ⟨n p, ⟨hn.1, hn.2.1⟩, fun m hm => hn.2.2 m hm.1 hm.2⟩, he.2.2.1, ?_⟩
    intro m hm
    have h := hn.2.2 m hm.1 hm.2
    rw [h]
    exact ⟨he.2.2.2.1, he.2.2.2.2⟩
  obtain ⟨r, hr, hfinal⟩ := extract_small u hfinal
  refine ⟨r, θ', K, c₀, c₁, hr, hθ', hK, fun p hp hpr => ?_⟩
  simpa only [v, hE, D, f, u, δ, ← add_assoc] using hfinal p hp hpr

end KPZ.Observation.DynamicProof
