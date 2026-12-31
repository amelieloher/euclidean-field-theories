module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskTest
import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskEq
import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskLimit
import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskLimitTails
import KPZ.Proofs.SHF.Transfer.Unconditional

/-!
# Theorem C(e): Lemma 6.2 and the left tail for a reference limit point

Source: `paper-shf/sections/06-fluctuations.tex:152-157` and `06:176`. For a reference limit point
`Z₀`, `T ≥ T₂(d)` and `Y = log Z₀_{0,T}(B_{d√T} × ℝ²) - log T` (the paper's `D^* + log(πd²)`):
the mass is positive, `‖Y - γ_*T‖_p ≤ C(p,d) A_*(T)`, the high values (e.disk.high), and the
Gaussian left tail `P[Y ≤ γ_*T - xA_*(T)] ≤ K(d) e^{-x²/K(d)}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.SHF.PartEProof

open Transfer

/-- The real inequality behind the left tail. -/
theorem left_tail_real {x a s K : ℝ} (hs : 1 ≤ s) (hK1 : 200 * s ^ 2 ≤ K)
    (hK2 : 100 * Real.exp (a ^ 2 / (100 * s ^ 2)) ≤ K) :
    100 * Real.exp (-((x - a) / s) ^ 2 / 100) ≤ K * Real.exp (-x ^ 2 / K) := by
  have hs0 : 0 < s := by linarith
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hK1
  set u := 1 / s ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have e1 : ((x - a) / s) ^ 2 = (x - a) ^ 2 * u := by rw [hu, div_pow]; ring
  have e2 : a ^ 2 / (100 * s ^ 2) = a ^ 2 * u / 100 := by rw [hu]; field_simp
  have h1 : -((x - a) / s) ^ 2 / 100 ≤ a ^ 2 / (100 * s ^ 2) + -(x ^ 2 * u / 200) := by
    rw [e1, e2]
    nlinarith [mul_nonneg hu0 (sq_nonneg (x - 2 * a))]
  have h2 : -(x ^ 2 * u / 200) ≤ -x ^ 2 / K := by
    have h3 : x ^ 2 / K ≤ x ^ 2 * u / 200 := by
      rw [div_le_div_iff₀ hK (by norm_num), hu]
      have : x ^ 2 * 200 ≤ x ^ 2 * (1 / s ^ 2) * K := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      linarith
    rw [neg_div]
    linarith
  calc 100 * Real.exp (-((x - a) / s) ^ 2 / 100)
      ≤ 100 * Real.exp (a ^ 2 / (100 * s ^ 2) + -x ^ 2 / K) := by
        gcongr
        linarith
    _ = 100 * Real.exp (a ^ 2 / (100 * s ^ 2)) * Real.exp (-x ^ 2 / K) := by
        rw [Real.exp_add]; ring
    _ ≤ K * Real.exp (-x ^ 2 / K) := by gcongr

/-- **Lemma 6.2 and the left tail for a reference limit point.** -/
theorem disk_star (η : Mollifier) : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d →
    ∃ T₂ Kd : ℝ, 3 ≤ T₂ ∧ 0 < Kd ∧ ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ → ∀ T : ℝ, T₂ ≤ T →
      (∀ᵐ ω ∂P, 0 < (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal) ∧
      (∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T -
          flowFreeEnergy P Z₀ 1 * T) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cpd p * flowSize P Z₀ 1 T)) ∧
      (∀ z : ℝ, 0 ≤ z →
        ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2) / 2) ≤
          P {ω | flowFreeEnergy P Z₀ 1 * T + z * flowSize P Z₀ 1 (T - 1 / 2) - 2 * Real.log T -
            C * (1 + z) ^ 2 - Kd ≤
            Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T}) ∧
      (∀ x : ℝ, 0 ≤ x →
        P {ω | Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T ≤
          flowFreeEnergy P Z₀ 1 * T - x * flowSize P Z₀ 1 T} ≤
          ENNReal.ofReal (Kd * Real.exp (-x ^ 2 / Kd))) := by
  obtain ⟨C, hC, hb⟩ := disk_eq_bounds η
  refine ⟨C, hC, fun d hd => ?_⟩
  obtain ⟨T₁, Cd, s, hT₁, hCd, hs1, Cpd, hCpd, hbd⟩ := hb d hd
  set L := Real.log (Real.pi * d ^ 2)
  set a₁ := |L| + 1 with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  set Kd := Cd + a₁ + 200 * s ^ 2 + 100 * Real.exp (a₁ ^ 2 / (100 * s ^ 2)) + a₁ ^ 2 + 3
    with hKd
  have hKd0 : 0 < Kd := by positivity
  refine ⟨max T₁ 3, Kd, le_max_right _ _, hKd0, fun p => 2 * Cpd p + 1 + a₁,
    fun p => by have := hCpd p; positivity, ?_⟩
  intro Ω _ P _ Z₀ hZ₀ T hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hd0 : 0 < d * Real.sqrt T := mul_pos hd (Real.sqrt_pos.2 hT0)
  obtain ⟨vs, N, hN⟩ := exists_refSeqLimit hZ₀
  obtain ⟨hseqT, hγ⟩ := transfer_partSequence η vs hN.1 hN.2.1 N Ω P Z₀ hN.2.2.1 hN.2.2.2
  have hA : Tendsto (eqA η vs N T) atTop (𝓝 (flowSize P Z₀ 1 T)) := (hseqT T (by linarith)).2.1
  have hA' : Tendsto (eqA η vs N (T - 1 / 2)) atTop (𝓝 (flowSize P Z₀ 1 (T - 1 / 2))) :=
    (hseqT (T - 1 / 2) (by linarith)).2.1
  have hγ' : Tendsto (eqγ η vs N) atTop (𝓝 (flowFreeEnergy P Z₀ 1)) := hγ
  have hev := hN.eventually_le_one.mono fun k hk =>
    hbd (vs k) (hN.1 k) hk (N.Ω k) (N.P k) (N.ξ k) (N.white k) T ((le_max_left _ _).trans hT)
  have htail : ∀ᶠ k in atTop, ∀ y : ℝ, 0 ≤ y →
      N.P k {ω | eqD η vs N T (d * Real.sqrt T) k ω ≤ eqγ η vs N k * T - y * eqA η vs N T k} ≤
        ENNReal.ofReal (100 * Real.exp (-(y / s) ^ 2 / 100)) := hev.mono fun k h => h.2.2
  have hpos := limit_pos hN hd hT0 (by linarith : (0 : ℝ) < s) hγ' hA htail
  set γ := flowFreeEnergy P Z₀ 1
  set A := flowSize P Z₀ 1 T with hAdef
  have hA1 : 1 ≤ A := Transfer.one_le_flowSize P Z₀ 1 T
  refine ⟨hpos, fun p hp => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · -- the moments
    have h := limit_lp hN hd hT0 hpos hγ' hA hp (hCpd p).le (hev.mono fun k h => h.1 p hp)
    set Y := fun ω => Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T
    have hc : eLpNorm (fun _ : Ω => L) (ENNReal.ofReal p) P ≤ ENNReal.ofReal |L| := by
      refine (eLpNorm_le_of_ae_bound aestronglyMeasurable_const
        (ae_of_all _ fun _ => le_of_eq (Real.norm_eq_abs L))).trans ?_
      rw [measure_univ, ENNReal.one_rpow, one_mul]
    have he : (fun ω => Y ω - γ * T) = fun ω => (Y ω - (γ * T + L)) + L := by
      funext ω; ring
    rw [he]
    refine (eLpNorm_add_le (f := fun ω => Y ω - (γ * T + L)) (g := fun _ => L)
      (ENNReal.one_le_ofReal.2 hp)).trans ((add_le_add h hc).trans ?_)
    rw [← ENNReal.ofReal_add (by have := hCpd p; positivity) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hCpd p
    nlinarith
  · -- the high values
    have h := limit_high hN hd hT0 hpos hγ' hA' hz (b := 2 * Real.log T + C * (1 + z) ^ 2 + Cd)
      (a := ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2) / 2))
      (hev.mono fun k h => (h.2.1 z hz).trans (measure_mono fun ω hω => by
        have hω : eqγ η vs N k * T + z * eqA η vs N (T - 1 / 2) k - 2 * Real.log T -
          C * (1 + z) ^ 2 - Cd ≤ eqD η vs N T (d * Real.sqrt T) k ω := hω
        show _ ≤ _
        linarith))
    refine h.trans (measure_mono fun ω hω => ?_)
    have hω : γ * T + z * flowSize P Z₀ 1 (T - 1 / 2) - (2 * Real.log T + C * (1 + z) ^ 2 + Cd) -
      1 + L ≤ Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T := hω
    show γ * T + z * flowSize P Z₀ 1 (T - 1 / 2) - 2 * Real.log T - C * (1 + z) ^ 2 - Kd ≤
      Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T
    have h1 := neg_abs_le L
    have h2 : Cd + a₁ ≤ Kd := by rw [hKd]; have := Real.exp_pos (a₁ ^ 2 / (100 * s ^ 2)); nlinarith
    linarith
  · -- the left tail
    rcases le_or_gt a₁ x with hxa | hxa
    · refine (limit_left hN hd hT0 hpos hγ' hA htail hxa).trans (ENNReal.ofReal_le_ofReal ?_)
      refine left_tail_real hs1 ?_ ?_
      · rw [hKd]; have := Real.exp_pos (a₁ ^ 2 / (100 * s ^ 2)); nlinarith
      · rw [hKd]; nlinarith
    · refine prob_le_one.trans ?_
      have hx2 : x ^ 2 ≤ Kd := by
        have : x ^ 2 ≤ a₁ ^ 2 := by nlinarith
        rw [hKd]; have := Real.exp_pos (a₁ ^ 2 / (100 * s ^ 2)); nlinarith
      have h1 : -1 ≤ -x ^ 2 / Kd := by
        rw [neg_div, neg_le_neg_iff, div_le_one hKd0]; exact hx2
      have h2 : Real.exp (-1) * 3 ≥ 1 := by
        rw [Real.exp_neg, ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos 1), one_mul]
        linarith [Real.exp_one_lt_d9]
      have h3 : 3 ≤ Kd := by
        rw [hKd]; have := Real.exp_pos (a₁ ^ 2 / (100 * s ^ 2)); nlinarith
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := Real.exp_le_exp.2 h1
      nlinarith [Real.exp_pos (-1)]

end KPZ.SHF.PartEProof
