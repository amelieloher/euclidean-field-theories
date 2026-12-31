module

public import Phi44Eps.Statements.S1314.Exits
import Phi44Eps.Proofs.S1314.CriticalMagnetisation.Main
import Phi44Eps.Proofs.S1314.Exits.Start
import Phi44Eps.Proofs.S1314.Exits.Timing
import Phi44Eps.Proofs.S1314.MassDerivative.Main
import Phi44Eps.Proofs.S7.Uncut.Proof
import Phi44Eps.Proofs.S8.CriticalMass.Exit
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Response.Main

/-!
# The two exits

Paper `paper/phi44eps.tex`, lines 4942–4974, Lemma 13.5 (`l.magn.exits`). `Start.lean` gives the start in the strip for `|t| ≤ t₀`, then Proposition 8.3 gives the exit length, and `y_R` lies between its values at `λ_c` and `λ_t` for the
masses between them. The bounds e.magn.timing are the integral of Lemma 13.4 over these masses (`Timing.lean`), and the bounds of `χ(λ_t)` and `M(λ_t)` are Lemma 7.2 and Proposition 13.3(ii) at the exit length.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace NearCriticalExit

open _root_.Phi44Eps.Proofs.CriticalMassFlow

variable {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {t₀ t R : ℝ}

/-- All laws with masses between `λ_c` and `λ_t` are weak as long as the law with the mass `λ_t` is in the strip (line 4963). -/
private theorem weakOn_between (S : Start K ε g t₀) (ht : |t| ≤ t₀) (hR : K.Rstar ≤ R) (hw : WeakOn K ε g (nearCriticalMass ε g t) (Icc K.Rstar R)) :
    ∀ s ∈ uIcc 0 t, |s| ≤ t₀ ∧ WeakOn K ε g (nearCriticalMass ε g s) (Icc K.Rstar R) := by
  intro s hs
  have H := S.rules
  have hst : |s| ≤ t₀ := by
    have h1 := abs_sub_left_of_mem_uIcc hs
    rw [sub_zero, sub_zero] at h1
    exact h1.trans ht
  have h0 : |(0 : ℝ)| ≤ t₀ := by rw [abs_zero]; exact (abs_nonneg t).trans ht
  refine ⟨hst, H.weak _ (S.ferro s hst) R hR fun r hr => (H.mem_iff hr.1).1 ?_⟩
  have hδ := H.delta_pos
  have hr0 := H.pos hr.1
  have hc : level ε g (nearCriticalMass ε g 0) r ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ)) := by
    obtain ⟨c1, c2, c3⟩ := S.critical r hr.1
    rw [nearCriticalMass_zero]
    exact (H.mem_iff hr.1).2 ⟨c1, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hl := (H.mem_iff hr.1).2 ⟨(hw r hr).chi_lt_top, (hw r hr).mass⟩
  have hanti {a b : ℝ} (ha : |a| ≤ t₀) (hb : |b| ≤ t₀) (hab : a ≤ b) : level ε g (nearCriticalMass ε g b) r ≤ level ε g (nearCriticalMass ε g a) r :=
    level_antitone H.eps_mem hr0 (S.ferro a ha) (S.ferro b hb) ((strictMono_mass ε g).monotone hab)
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at hs
    exact ⟨hl.1.trans (hanti hst ht hs.2), (hanti h0 hst hs.1).trans hc.2⟩
  · rw [uIcc_of_ge h] at hs
    exact ⟨hc.1.trans (hanti hst h0 hs.2), (hanti ht hst hs.1).trans hl.2⟩

end NearCriticalExit

open _root_.Phi44Eps.Proofs.NearCriticalExit _root_.Phi44Eps.Proofs.CriticalMassFlow

/-- **Lemma 13.5, The two exits** (`l.magn.exits`, line 4942), the exit length. -/
theorem nearCriticalExitLength : Phi44Eps.NearCriticalExit.partLength.Stmt := by
  filter_upwards [exists_start, criticalMassFlowExit] with Cw h1 h2
  refine (h1.and h2).mono fun K _ ⟨⟨t₀, ht₀, ε₁, hε₁, r1⟩, ε₂, hε₂, r2⟩ => ⟨t₀, ht₀, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε he hε g hg t ht0 ht => ?_⟩
  have S := r1 ε he (hε.trans_le (min_le_left _ _)) g hg
  obtain ⟨-, hE⟩ := r2 ε he.le (hε.trans_le (min_le_right _ _)) g hg
  have hδ := S.rules.delta_pos
  obtain ⟨s1, s2⟩ := S.start t ht
  obtain ⟨s3, s4⟩ := abs_le.1 s2
  have key : ∃ R, IsExitLength K ε g (nearCriticalMass ε g t) R ∧ runningMass ε g (nearCriticalMass ε g t) R = (if 0 < t then 1 - K.δ else 1 + K.δ) ∧
      WeakOn K ε g (nearCriticalMass ε g t) (Icc K.Rstar R) := by
    have hmono := strictMono_mass ε g
    rcases lt_or_gt_of_ne ht0 with h | h
    · rw [ite_eq_right h.le.not_gt]
      exact (hE _ (S.ferro t ht)).2 (by simpa only [nearCriticalMass_zero] using hmono h) s1 (by linarith)
    · rw [ite_eq_left h]
      exact (hE _ (S.ferro t ht)).1 (by simpa only [nearCriticalMass_zero] using hmono h) (by linarith)
  obtain ⟨R, hR, hy, hw⟩ := key
  rw [← hR.eq_exitLength]
  refine ⟨hR, hR.1.1.lt_of_ne fun h => ?_, hy, fun s hs => (weakOn_between S ht hR.1.1 hw s hs).2⟩
  have h3 := hR.1.2
  rw [← h] at h3
  linarith

/-- **Lemma 13.5** (line 4942), the relation between `t` and `R_t`, with e.magn.timing. -/
theorem nearCriticalExitTiming : Phi44Eps.NearCriticalExit.partTiming.Stmt := by
  filter_upwards [exists_start, nearCriticalExitLength, massDerivative, responseLowerBound] with Cw h1 h2 h3 ⟨c₂, hc₂, C₂, h4⟩
  refine ((h1.and h2).and (h3.and h4)).mono fun K _ ⟨⟨⟨t₁, ht₁, ε₁, hε₁, r1⟩, t₂, ht₂, ε₂, hε₂, r2⟩, ⟨c₁, C₁, hc₁, ε₃, hε₃, r3⟩, ε₄, hε₄, r4⟩ => ?_
  -- the constants must stand before `ε`, so `0 < δ` and `1 ≤ R_*` are read off at one admissible pair
  have H0 := (r1 (min ε₁ 1 / 2) (by positivity) (by linarith [min_le_left ε₁ 1]) 1 one_pos).rules
  have hδ := H0.delta_pos
  have hK := H0.one_le
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  set κ := K.δ / 2 / (|C₁| + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set ν := κ / (2 * |C₂| + 1) with hν
  have hν0 : 0 < ν := by positivity
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, min (√ν) κ, lt_min (Real.sqrt_pos.2 hν0) hκ0, max (1 / c₁) (K.Rstar / (c₂ * c₁)), min (min ε₁ ε₂) (min ε₃ ε₄),
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), fun ε he hε g hg t ht0 ht R hR => ?_⟩
  simp only [lt_min_iff] at hε
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hε
  have S := r1 ε he e1 g hg
  have H := S.rules
  have hδ1 := H.delta_le
  obtain ⟨-, hlt, hy, hw⟩ := r2 ε he e2 g hg t ht0 (ht.trans (min_le_right _ _))
  rw [← hR] at hlt hy hw
  have hR0 : 0 < R := hK0.trans hlt
  have hW (s : ℝ) (hs : s ∈ uIcc 0 t) := weakOn_between S (ht.trans (min_le_left _ _)) hlt.le (hw t right_mem_uIcc) s hs
  have hθ (s : ℝ) (hs : s ∈ uIcc 0 t) (r : ℝ) (hr : r ∈ Icc K.Rstar R) :=
    r4 ε he.le e4 g _ (S.ferro s (hW s hs).1) r R hr.1 hr.2 ((hW s hs).2.mono (Icc_subset_Icc_left hr.1))
  -- the difference of the logarithms over the interval of masses
  have hyd (s : ℝ) (hs : s ∈ uIcc 0 t) : Real.log (runningMass ε g (nearCriticalMass ε g s) R) = Real.log (cutMass ε R) + Real.log (cutChi ε g (nearCriticalMass ε g s) R) :=
    Real.log_mul (dMass_pos H.eps_mem hR0).ne' (hθ s hs K.Rstar ⟨le_rfl, hlt.le⟩).1.chi_pos.ne'
  have hy0 := (S.critical R hlt.le).2
  rw [← nearCriticalMass_zero] at hy0
  have hu : uIcc 0 t = Icc (min 0 t) (max 0 t) := rfl
  have hL : K.δ / 2 ≤ Real.log (cutChi ε g (nearCriticalMass ε g (min 0 t)) R) - Real.log (cutChi ε g (nearCriticalMass ε g (max 0 t)) R) ∧
      Real.log (cutChi ε g (nearCriticalMass ε g (min 0 t)) R) - Real.log (cutChi ε g (nearCriticalMass ε g (max 0 t)) R) ≤ 1 := by
    have l0 := hyd 0 left_mem_uIcc
    have lt := hyd t right_mem_uIcc
    rcases lt_or_gt_of_ne ht0 with h | h
    · rw [ite_eq_right h.le.not_gt] at hy
      rw [min_eq_right h.le, max_eq_left h.le]
      have := log_sub_bounds (δ := K.δ) (p := runningMass ε g (nearCriticalMass ε g t) R) (q := runningMass ε g (nearCriticalMass ε g 0) R) (by linarith)
        (by rw [hy]; nlinarith) (by rw [hy]; linarith) (by rw [hy]; linarith)
      rw [l0, lt] at this
      constructor <;> linarith
    · rw [ite_eq_left h] at hy
      rw [min_eq_left h.le, max_eq_right h.le]
      have := log_sub_bounds (δ := K.δ) (p := runningMass ε g (nearCriticalMass ε g 0) R) (q := runningMass ε g (nearCriticalMass ε g t) R) (by rw [hy]; linarith)
        (by rw [hy]; nlinarith) (by linarith) (by rw [hy]; linarith)
      rw [l0, lt] at this
      constructor <;> linarith
  have hlen : max 0 t - min 0 t = |t| := by rw [max_sub_min_eq_abs', zero_sub, abs_neg]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := timing (c₁ := c₁) (C₁ := |C₁|) (c₂ := c₂) (C₂ := |C₂|) (min_le_max (a := 0) (b := t)) hK hlt.le (abs_nonneg _) (abs_nonneg _) hc₂
    (fun s hs => ⟨⟨he.le, H.eps_le, S.ferro s (hW s hs).1⟩, ((hW s hs).2 R ⟨hlt.le, le_rfl⟩).chi_lt_top, (hθ s hs K.Rstar ⟨le_rfl, hlt.le⟩).1.chi_pos⟩)
    (fun s hs => by
      obtain ⟨b1, D, b2, b3, b4⟩ := r3 ε he e3 g hg s R hlt.le (hW s hs).2
      refine ⟨b1, D, b2, b3, b4.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ?_)⟩
      refine add_nonneg (le_trans ?_ (hθ s hs K.Rstar ⟨le_rfl, hlt.le⟩).2.2.2.1) (intervalIntegral.integral_nonneg hlt.le fun r hr => ?_)
      · positivity
      · have hr0 : 0 < r := hK0.trans_le hr.1
        exact div_nonneg (le_trans (by positivity) (hθ s hs r hr).2.2.2.1) hr0.le)
    (fun s hs r hr => ⟨(hθ s hs r hr).2.2.2.1, (hθ s hs r hr).2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (div_nonneg hR0.le (hK0.trans_le hr.1).le) _))⟩)
  rw [hlen] at a5 a6
  -- from the oriented integral to the one between the minimum and the maximum
  have habs (F : ℝ → ℝ) : |∫ s in (0 : ℝ)..t, F s| = |∫ s in (min 0 t)..(max 0 t), F s| := by
    rcases le_total 0 t with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
  have hii {F : ℝ → ℝ} (h : IntervalIntegrable F volume (min 0 t) (max 0 t)) : IntervalIntegrable F volume 0 t := by
    rcases le_total 0 t with h1 | h1
    · rwa [min_eq_left h1, max_eq_right h1] at h
    · rw [min_eq_right h1, max_eq_left h1] at h
      exact h.symm
  have ht1 : 0 < |t| := abs_pos.2 ht0
  have hθ0 : 0 ≤ ∫ s in (min 0 t)..(max 0 t), response ε g (nearCriticalMass ε g s) R K.Rstar := le_trans (by positivity) a5
  have hup : ∫ s in (min 0 t)..(max 0 t), response ε g (nearCriticalMass ε g s) R K.Rstar ≤ 1 / c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]
    exact a3.trans hL.2
  have hlow : κ ≤ ∫ s in (min 0 t)..(max 0 t), (response ε g (nearCriticalMass ε g s) R K.Rstar + ∫ r in K.Rstar..R, response ε g (nearCriticalMass ε g s) R r / r) := by
    rw [hκ, div_le_iff₀ (by positivity)]
    have b1 := hL.1.trans a4
    have b2 : 0 ≤ ∫ s in (min 0 t)..(max 0 t), (response ε g (nearCriticalMass ε g s) R K.Rstar + ∫ r in K.Rstar..R, response ε g (nearCriticalMass ε g s) R r / r) := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos (abs_nonneg C₁) hn.le]
    linarith
  refine ⟨?_, ?_, hii a1, fun s hs => (r3 ε he e3 g hg s R hlt.le (hW s hs).2).1, hii a2, ?_, ?_⟩
  · -- `c |t|^{-1/2} ≤ R`
    have b1 : ν * |t|⁻¹ ≤ R ^ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht1, hν, div_le_iff₀ (by positivity)]
      have b2 : 0 ≤ R ^ 2 * |t| := by positivity
      linarith [hlow.trans a6]
    have b3 : √ν * |t| ^ (-(1 / 2 : ℝ)) = √(ν * |t|⁻¹) := by
      rw [Real.sqrt_mul hν0.le, Real.sqrt_inv, Real.sqrt_eq_rpow |t|, Real.rpow_neg ht1.le]
    calc min (√ν) κ * |t| ^ (-(1 / 2 : ℝ)) ≤ √ν * |t| ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht1.le _)
      _ = √(ν * |t|⁻¹) := b3
      _ ≤ R := Real.sqrt_le_iff.2 ⟨hR0.le, b1⟩
  · -- `R ≤ C |t|⁻¹`
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 ht1.le))
    have b1 := a5.trans hup
    rw [← div_eq_mul_inv, le_div_iff₀ ht1, le_div_iff₀ (by positivity)]
    calc R * |t| * (c₂ * c₁) = c₂ * (R / K.Rstar) * |t| * (c₁ * K.Rstar) := by field_simp
      _ ≤ 1 / c₁ * (c₁ * K.Rstar) := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = K.Rstar := by field_simp
  · rw [habs, abs_of_nonneg hθ0]
    exact hup.trans (le_max_left _ _)
  · rw [habs]
    exact (min_le_right _ _).trans (hlow.trans (le_abs_self _))

/-- **Lemma 13.5** (line 4942), e.magn.exitchi and e.magn.exitM. -/
theorem nearCriticalExitObservables : Phi44Eps.NearCriticalExit.partObservables.Stmt := by
  filter_upwards [exists_start, nearCriticalExitLength, spontaneousMagnetisation] with Cw h1 h2 h3
  refine ((h1.and h2).and h3).mono fun K _ ⟨⟨⟨t₁, ht₁, ε₁, hε₁, r1⟩, t₂, ht₂, ε₂, hε₂, r2⟩, c₃, C₃, hc₃, r3⟩ => ?_
  have H0 := (r1 (min ε₁ 1 / 2) (by positivity) (by linarith [min_le_left ε₁ 1]) 1 one_pos).rules
  have hδ := H0.delta_pos
  have hδ1 := H0.delta_le
  obtain ⟨m, hm, M, hM⟩ := InsertionMass.exists_cutMass_bounds (le_refl (1 : ℝ))
  have hM0 : 0 < M := by
    obtain ⟨b1, b2⟩ := hM 0 ⟨le_rfl, by norm_num⟩
    exact hm.trans_le (b1.trans b2)
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, min ((1 - K.δ) / M) c₃, lt_min (div_pos (by linarith) hM0) hc₃, max (1 / (m * K.δ)) C₃, min ε₁ ε₂, lt_min hε₁ hε₂,
    fun ε he hε g hg t ht0 ht R hR => ?_⟩
  have S := r1 ε he (hε.trans_le (min_le_left _ _)) g hg
  have H := S.rules
  obtain ⟨-, hlt, hy, hw⟩ := r2 ε he (hε.trans_le (min_le_right _ _)) g hg t ht0 (ht.trans (min_le_right _ _))
  rw [← hR] at hlt hy hw
  have hR0 : 0 < R := H.pos hlt.le
  have hgb := S.ferro t (ht.trans (min_le_left _ _))
  have w := hw t right_mem_uIcc R ⟨hlt.le, le_rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left h] at hy
    obtain ⟨-, u1, u2⟩ := uncutSusceptibility ε g _ R ⟨he.le, H.eps_le, hgb⟩ hR0 w.chi_lt_top (by rw [hy]; linarith)
    rw [hy, sub_sub_cancel] at u2
    have hfin : susceptibility ε g (nearCriticalMass ε g t) 0 < ⊤ := u2.trans_lt ENNReal.ofReal_lt_top
    have hX : cutChi ε g (nearCriticalMass ε g t) R = (1 - K.δ) / cutMass ε 1 * R ^ alphaExp ε := by
      have hd : cutMass ε R = cutMass ε 1 * (R ^ alphaExp ε)⁻¹ := by
        rw [cutMass, cutMass, Real.one_rpow, Real.rpow_neg hR0.le]
        ring
      have hd1 : 0 < cutMass ε 1 := dMass_pos H.eps_mem one_pos
      have hRa : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR0 _
      rw [runningMass, hd] at hy
      rw [← hy]
      field_simp
    obtain ⟨d1, d2⟩ := hM ε H.eps_mem
    have hRa : 0 ≤ R ^ alphaExp ε := Real.rpow_nonneg hR0.le _
    refine ⟨hfin, ?_, ?_⟩
    · calc min ((1 - K.δ) / M) c₃ * R ^ alphaExp ε ≤ (1 - K.δ) / cutMass ε 1 * R ^ alphaExp ε :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (div_le_div_of_nonneg_left (by linarith) (hm.trans_le d1) d2)) hRa
        _ = cutChi ε g (nearCriticalMass ε g t) R := hX.symm
        _ ≤ _ := ENNReal.toReal_mono hfin.ne u1
    · calc (susceptibility ε g (nearCriticalMass ε g t) 0).toReal ≤ cutChi ε g (nearCriticalMass ε g t) R / K.δ :=
            ENNReal.toReal_le_of_le_ofReal (div_nonneg ENNReal.toReal_nonneg hδ.le) u2
        _ = (1 - K.δ) / (cutMass ε 1 * K.δ) * R ^ alphaExp ε := by rw [hX]; ring
        _ ≤ max (1 / (m * K.δ)) C₃ * R ^ alphaExp ε := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) hRa
          exact div_le_div₀ zero_le_one (by linarith) (by positivity) (mul_le_mul_of_nonneg_right d1 hδ.le)
  · rw [ite_eq_right h.le.not_gt] at hy
    obtain ⟨u1, u2, u3, u4⟩ := r3 ε he.le H.eps_le g _ R hgb hR0 w hy
    have hA : 0 ≤ R ^ (-((3 - alphaExp ε) / 2)) := Real.rpow_nonneg hR0.le _
    have hB : 0 ≤ runningCoupling ε g (nearCriticalMass ε g t) R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg u2.le _
    exact ⟨u1, u2, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hA) hB).trans u3,
      u4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) hB)⟩

end Phi44Eps.Proofs
