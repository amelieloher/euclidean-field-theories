module

public import KPZ.Statements.Weak.TheoremA
public import KPZ.Statements.Weak.Measurements
public import KPZ.Statements.Sec08.Disk
import KPZ.Proofs.Weak.Measurements
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.DiskProblem.Matching
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec06.TheoremAi.WeakRadius
import KPZ.Proofs.Sec05.Interval.Constants

/-!
# Theorem A of paper 1

From Proposition 6.16 (`KPZ.Weak.secondOrder`), Proposition 6.17 (`KPZ.Weak.summationOverScales`)
and Proposition 5.4 (`KPZ.diskProblem`), as in the proof of Theorem A
(`paper-weak/sections/06-expansion.tex:714-725`). The bridge from the printed hypothesis
0 < u_R ≤ u⋆ (u_R by the formula (e.u)) to `KPZ.WeakCoupling` is
`KPZ.Weak.weakCoupling_of_runningCoupling`: u_R > 0 forces u_ε > 0, hence u_ε ≥ v (the test
function f = 1 in the disk problem), so v ≤ u_ε ≤ u_R ≤ u⋆ lies in the range of Proposition 5.4,
where u_R is the disk-problem value `referenceCoupling η (ε/R) v`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak

/-- The disk-problem energy of the constant function one is −v. -/
private theorem diskEnergy_one (η : Mollifier) (v : ℝ) :
    diskEnergy η 1 v (1 + 0) = -v := by
  have hg (z : Plane) : gradient (1 : Plane → ℝ) z = 0 := gradient_const z 1
  have hρ : (∫ x, rescale 1 η.autocorr x) = 1 := by
    have hρn : ∀ x, 0 ≤ rescale 1 η.autocorr x := resolvent_rescale_autocorr_nonneg η
    have hρi : Integrable (rescale 1 η.autocorr) := by
      refine (resolvent_continuous_rescale_autocorr η 1).integrable_of_hasCompactSupport
        (HasCompactSupport.intro' (isCompact_closedBall 0 1) Metric.isClosed_closedBall ?_)
      intro x hx
      apply resolvent_rescale_autocorr_vanishes η one_pos
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      linarith
    have he := ofReal_integral_eq_lintegral_ofReal hρi (ae_of_all _ hρn)
    rw [resolvent_lintegral_rescale_autocorr η one_pos, ← ENNReal.ofReal_one] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hρn) zero_le_one).mp he
  have hdisk := DiskProblem.integral_pairPotential_disk η (v := v) one_pos le_rfl (fun _ => (1 : ℝ))
  simp only [mul_one] at hdisk
  have hint (z : Plane) : ‖gradient (1 : Plane → ℝ) z‖ ^ 2 -
      pairPotential η 1 v z * (1 : Plane → ℝ) z ^ 2 = -pairPotential η 1 v z := by
    rw [hg, norm_zero, Pi.one_apply]
    ring
  unfold diskEnergy
  rw [add_zero]
  simp_rw [hint]
  rw [integral_neg]
  change -(∫ x, pairPotential η 1 v x ∂diskVolume) = -v
  rw [hdisk]
  simp only [pairPotential]
  rw [integral_const_mul, hρ, mul_one]

/-- The cutoff coupling is either Lean's value 0 (energies unbounded below) or at least v. -/
public theorem cutoffCoupling_eq_zero_or_le (η : Mollifier) (v : ℝ) :
    cutoffCoupling η v = 0 ∨ v ≤ cutoffCoupling η v := by
  unfold cutoffCoupling referenceCoupling
  by_cases hb : BddBelow ((fun φ => diskEnergy η 1 v (1 + φ)) '' smoothDiskVariations)
  · right
    have h0 : (0 : Plane → ℝ) ∈ smoothDiskVariations :=
      ⟨contDiff_const, by simp [tsupport_zero]⟩
    have hle : sInf ((fun φ => diskEnergy η 1 v (1 + φ)) '' smoothDiskVariations) ≤
        diskEnergy η 1 v (1 + 0) := csInf_le hb ⟨0, h0, rfl⟩
    rw [diskEnergy_one] at hle
    linarith
  · left
    rw [Real.sInf_of_not_bddBelow hb, neg_zero]

/-- The printed hypothesis of paper 1, 0 < u_R ≤ u⋆ with u_R from (e.u), implies the weak range
`KPZ.WeakCoupling η u⋆ (ε/R) v` when u⋆ ≤ v₁ (Proposition 5.4), and then u_R is the disk-problem
value and v ≤ u_ε ≤ u_R. -/
public theorem weakCoupling_of_runningCoupling (η : Mollifier) :
    ∃ v₁ C : ℝ, 0 < v₁ ∧ 0 ≤ C ∧
      ∀ uStar v ε R : ℝ, uStar ≤ v₁ → 0 < v → 0 < ε → ε ≤ R →
        0 < runningCoupling η v ε R → runningCoupling η v ε R ≤ uStar →
        WeakCoupling η uStar (ε / R) v ∧
        referenceCoupling η (ε / R) v = runningCoupling η v ε R ∧
        v ≤ cutoffCoupling η v ∧ cutoffCoupling η v ≤ v + C * v ^ 2 ∧
        cutoffCoupling η v ≤ runningCoupling η v ε R := by
  obtain ⟨v₁, C, hv₁, hC, _, _, _, hcut, hdisk⟩ := KPZ.diskProblem η
  refine ⟨v₁, C, hv₁, hC, ?_⟩
  intro uStar v ε R hu₁ hv hε hεR hpos hle
  have hR : 0 < R := hε.trans_le hεR
  set X := 1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R / ε) with hX
  have hX0 : 0 < X := inv_pos.mp hpos
  have hlog : 0 ≤ Real.log (R / ε) := Real.log_nonneg ((one_le_div hε).mpr hεR)
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hXle : X ≤ 1 / cutoffCoupling η v := by
    have := mul_nonneg hπ.le hlog
    linarith
  have hcpos : 0 < cutoffCoupling η v := one_div_pos.mp (hX0.trans_le hXle)
  have hvc : v ≤ cutoffCoupling η v := (cutoffCoupling_eq_zero_or_le η v).resolve_left hcpos.ne'
  have hcR : cutoffCoupling η v ≤ runningCoupling η v ε R := by
    change cutoffCoupling η v ≤ X⁻¹
    rw [← one_div_one_div (cutoffCoupling η v), one_div (1 / _)]
    exact inv_anti₀ hX0 hXle
  have hvv₁ : v ≤ v₁ := hvc.trans (hcR.trans (hle.trans hu₁))
  have hd : 0 < ε / R := div_pos hε hR
  have hd₁ : ε / R ≤ 1 := (div_le_one hR).mpr hεR
  have hratio : Real.log (1 / (ε / R)) = Real.log (R / ε) := by rw [one_div_div]
  have hbelow : (2 * Real.pi)⁻¹ * Real.log (1 / (ε / R)) < 1 / cutoffCoupling η v := by
    rw [hratio]
    linarith
  have heq := (hdisk v hv hvv₁ (ε / R) hd hd₁ hbelow).1
  rw [hratio, ← hX] at heq
  have href : referenceCoupling η (ε / R) v = runningCoupling η v ε R := by
    change _ = X⁻¹
    rw [← heq, one_div, inv_inv]
  have hu := (hcut v ⟨hv.le, hvv₁⟩)
  refine ⟨⟨hd, hd₁, hv, hbelow, href ▸ hpos, href ▸ hle⟩, href, hvc, hu.2, hcR⟩

private theorem cutoff_rpow {ε θ : ℝ} (hε : 0 < ε) (k : ℕ) :
    (ε / (ε * 2 ^ k)) ^ θ = (2 : ℝ) ^ (-(k : ℝ) * θ) := by
  have h : ε / (ε * 2 ^ k) = ((2 : ℝ) ^ k)⁻¹ := by field_simp
  rw [h, ← Real.rpow_natCast 2 k, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]

private theorem runningCoupling_mono {η : Mollifier} {v ε R R' : ℝ} (hε : 0 < ε)
    (hεR : ε ≤ R) (hRR' : R ≤ R') (hpos : 0 < runningCoupling η v ε R') :
    0 < runningCoupling η v ε R ∧ runningCoupling η v ε R ≤ runningCoupling η v ε R' := by
  unfold runningCoupling at *
  have hX' := inv_pos.mp hpos
  have hlog : Real.log (R / ε) ≤ Real.log (R' / ε) :=
    Real.log_le_log (div_pos (hε.trans_le hεR) hε) (div_le_div_of_nonneg_right hRR' hε.le)
  have hπ : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hle : 1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R' / ε) ≤
      1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R / ε) := by
    have := mul_le_mul_of_nonneg_left hlog hπ
    linarith
  exact ⟨inv_pos.mpr (hX'.trans_le hle), inv_anti₀ hX' hle⟩

/-- **Theorem A of paper 1** (`paper-weak/sections/01-introduction.tex:142-155`). -/
public theorem TheoremA.proof : TheoremA.Stmt := by
  intro η
  obtain ⟨u₁, θ₁, C₁, c₀, c₁, hu₁, hθ₁, hC₁, hSO⟩ := secondOrder η
  let θ := min θ₁ (1 / 2)
  have hθ : 0 < θ := lt_min hθ₁ (by norm_num)
  have hθ1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hθθ₁ : θ ≤ θ₁ := min_le_left _ _
  obtain ⟨u₂, C₂, hu₂, hC₂, hsum⟩ := summationOverScales θ C₁ c₀ c₁ hθ hC₁
  obtain ⟨v₁, Cd, hv₁, hCd, hbr⟩ := weakCoupling_of_runningCoupling η
  let uStar := min (min u₁ u₂) (min v₁ (1 / 2))
  have huS : 0 < uStar := lt_min (lt_min hu₁ hu₂) (lt_min hv₁ (by norm_num))
  have huS₁ : uStar ≤ u₁ := (min_le_left _ _).trans (min_le_left _ _)
  have huS₂ : uStar ≤ u₂ := (min_le_left _ _).trans (min_le_right _ _)
  have huSv : uStar ≤ v₁ := (min_le_right _ _).trans (min_le_left _ _)
  have huSh : uStar ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hc₀ := abs_nonneg c₀
  have hc₁ := abs_nonneg c₁
  let C := C₁ + (|c₀| + |c₁| + 3 * C₁ + Cd) + C₂
  have hCC₁ : C₁ ≤ C := by dsimp only [C]; linarith
  have hCC₂ : C₂ ≤ C := by dsimp only [C]; linarith
  have hCii : |c₀| + |c₁| + 3 * C₁ + Cd ≤ C := by dsimp only [C]; linarith
  refine ⟨uStar, θ, C, huS, huSh.trans_lt (by norm_num), hθ, hθ1, by positivity, ?_⟩
  intro Ω _ P _ v ε R L hv hε hεR hRL hpos hle
  have hR : 0 < R := hε.trans_le hεR
  have hL : 0 < L := hR.trans_le hRL
  -- every radius R' with ε ≤ R' ≤ R is in the weak range
  have hrad (R' : ℝ) (h₁ : ε ≤ R') (h₂ : R' ≤ R) :
      WeakCoupling η u₁ (ε / R') v ∧
      referenceCoupling η (ε / R') v = runningCoupling η v ε R' ∧
      0 < runningCoupling η v ε R' ∧ runningCoupling η v ε R' ≤ uStar := by
    obtain ⟨hp', hle'⟩ := runningCoupling_mono hε h₁ h₂ hpos
    have hle'' := hle'.trans hle
    obtain ⟨hw, href, -⟩ := hbr uStar v ε R' huSv hv hε h₁ hp' hle''
    exact ⟨Interval.weakCoupling_mono hw huS₁, href, hp', hle''⟩
  -- Proposition 6.16 at every such radius
  have hmeas (R' : ℝ) (h₁ : ε ≤ R') (h₂ : R' ≤ R) (μ : Measure Height)
      (hμ : IsStationaryLaw η (ε / R') v (ENNReal.ofReal (L / R')) μ)
      (ξ : NoiseSpace (ENNReal.ofReal (L / R')) → Ω → ℝ)
      (hξ : IsRegularWhiteNoise (ENNReal.ofReal (L / R')) ξ P) :
      0 < measuredCoupling η (ε / R') v μ P ξ ∧
      |spread μ - 1| ≤ C₁ * runningCoupling η v ε R' ∧
      |pointVariance η (ε / R') v μ P ξ - runningCoupling η v ε R'| +
        |measuredNoise η (ε / R') v μ P ξ - runningCoupling η v ε R'| ≤
          C₁ * runningCoupling η v ε R' ^ 2 ∧
      |(measuredCoupling η (ε / R') v μ P ξ)⁻¹ - (runningCoupling η v ε R')⁻¹ - c₀ -
          c₁ * runningCoupling η v ε R'| ≤
        C₁ * (runningCoupling η v ε R' ^ 2 + (ε / R') ^ θ₁ + (R' / L) ^ θ₁) := by
    obtain ⟨hw, href, -, -⟩ := hrad R' h₁ h₂
    obtain ⟨hl, hlt, hlr⟩ := periodAtRadius hε h₁ (h₂.trans hRL)
    obtain ⟨hg, hN, hVQ, hc⟩ := hSO Ω P _ ξ hξ hl hlt (ε / R') v hw μ hμ
    rw [href] at hN hVQ hc
    rw [hlr, periodRatioRpow (hε.trans_le h₁) hL] at hc
    exact ⟨hg, hN, hVQ, hc⟩
  refine ⟨fun μ hμ ξ hξ => ?_, ?_⟩
  · -- (i) and (ii)
    obtain ⟨hg, hN, hVQ, hc⟩ := hmeas R hεR le_rfl μ hμ ξ hξ
    obtain ⟨-, -, hu0, huS⟩ := hrad R hεR le_rfl
    obtain ⟨-, -, hvc, hcv, -⟩ := hbr uStar v ε R huSv hv hε hεR hpos hle
    intro u g
    have hu1 : u ≤ 1 := huS.trans (huSh.trans (by norm_num))
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have hV : |pointVariance η (ε / R) v μ P ξ - u| ≤ C₁ * u ^ 2 :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) hVQ
    have hQ : |measuredNoise η (ε / R) v μ P ξ - u| ≤ C₁ * u ^ 2 :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) hVQ
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    refine ⟨hg, hN.trans (mul_le_mul_of_nonneg_right hCC₁ hu0.le),
      hV.trans (mul_le_mul_of_nonneg_right hCC₁ hsq),
      hQ.trans (mul_le_mul_of_nonneg_right hCC₁ hsq), ?_⟩
    -- |1/g - 1/u| ≤ |c₀| + |c₁| + 3 C₁
    have hd1 : (ε / R) ^ θ₁ ≤ 1 :=
      Real.rpow_le_one (div_pos hε hR).le ((div_le_one hR).mpr hεR) hθ₁.le
    have hl1 : (R / L) ^ θ₁ ≤ 1 :=
      Real.rpow_le_one (div_pos hR hL).le ((div_le_one hL).mpr hRL) hθ₁.le
    have hgu : |g⁻¹ - u⁻¹| ≤ |c₀| + |c₁| + 3 * C₁ := by
      have hsplit : g⁻¹ - u⁻¹ = (g⁻¹ - u⁻¹ - c₀ - c₁ * u) + c₀ + c₁ * u := by ring
      have hcu : |c₁ * u| ≤ |c₁| := by
        rw [abs_mul, abs_of_pos hu0]
        exact mul_le_of_le_one_right hc₁ hu1
      have herr : C₁ * (u ^ 2 + (ε / R) ^ θ₁ + (R / L) ^ θ₁) ≤ 3 * C₁ := by
        nlinarith
      rw [hsplit]
      calc _ ≤ |g⁻¹ - u⁻¹ - c₀ - c₁ * u| + |c₀| + |c₁ * u| := abs_add_three _ _ _
        _ ≤ _ := by linarith
    -- |1/u_ε - 1/v| ≤ Cd
    have hcpos : 0 < cutoffCoupling η v := hv.trans_le hvc
    have hcv' : |1 / cutoffCoupling η v - 1 / v| ≤ Cd := by
      have h0 : 1 / cutoffCoupling η v ≤ 1 / v := one_div_le_one_div_of_le hv hvc
      rw [abs_of_nonpos (sub_nonpos.mpr h0), neg_sub, div_sub_div _ _ hv.ne' hcpos.ne',
        div_le_iff₀ (mul_pos hv hcpos)]
      nlinarith [mul_le_mul_of_nonneg_left hvc (mul_nonneg hCd hv.le)]
    have huinv : u⁻¹ = 1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R / ε) := by
      change (runningCoupling η v ε R)⁻¹ = _
      rw [runningCoupling, inv_inv]
    have hsplit : g⁻¹ - (v⁻¹ - (2 * Real.pi)⁻¹ * Real.log (R / ε)) =
        (g⁻¹ - u⁻¹) + (1 / cutoffCoupling η v - 1 / v) := by
      rw [huinv, one_div v]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hgu hcv').trans hCii)
  · -- (iii)
    intro i j hij Rk hRj μ hμ ξ hξ g
    have hRk (k : ℕ) (hk : k ∈ Finset.Icc i j) : ε ≤ Rk k ∧ Rk k ≤ R := by
      refine ⟨le_mul_of_one_le_right hε.le (one_le_pow₀ one_le_two), ?_⟩
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hk).2)
        hε.le).trans hRj
    have hj : j ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
    obtain ⟨-, -, hpj, hlej⟩ := hrad (Rk j) (hRk j hj).1 (hRk j hj).2
    have hstep (k : ℕ) (hk : k ∈ Finset.Icc i j) : 0 < g k ∧
        |(g k)⁻¹ - (runningCoupling η v ε (Rk k))⁻¹ - c₀ - c₁ * runningCoupling η v ε (Rk k)| ≤
          C₁ * (runningCoupling η v ε (Rk k) ^ 2 + (2 : ℝ) ^ (-(k : ℝ) * θ) +
            (Rk k / L) ^ θ) := by
      obtain ⟨h₁, h₂⟩ := hRk k hk
      have hRkp : 0 < Rk k := hε.trans_le h₁
      obtain ⟨hg, -, -, hc⟩ := hmeas (Rk k) h₁ h₂ (μ k) (hμ k hk) (ξ k) (hξ k hk)
      refine ⟨hg, hc.trans (mul_le_mul_of_nonneg_left ?_ hC₁)⟩
      have e₁ : (ε / Rk k) ^ θ₁ ≤ (2 : ℝ) ^ (-(k : ℝ) * θ) := by
        rw [← cutoff_rpow hε k]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hε hRkp) ((div_le_one hRkp).mpr h₁) hθθ₁
      have e₂ : (Rk k / L) ^ θ₁ ≤ (Rk k / L) ^ θ :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hRkp hL) ((div_le_one hL).mpr (h₂.trans hRL))
          hθθ₁
      linarith
    have key := hsum η ε L v hε (hεR.trans hRL) hv g i j hij hpj (hlej.trans huS₂)
      ((hRk j hj).2.trans hRL) hstep
    rw [← cutoff_rpow hε i] at key
    refine key.trans (mul_le_mul_of_nonneg_right hCC₂ ?_)
    have hgj := (hstep j hj).1
    positivity

end KPZ.Weak
