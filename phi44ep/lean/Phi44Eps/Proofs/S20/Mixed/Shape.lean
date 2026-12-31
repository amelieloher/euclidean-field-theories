module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Mixed.Conv
import Phi44Eps.Proofs.S20.Mixed.Level
import Phi44Eps.Proofs.S20.Mixed.Unfold
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S6.Cube.Compare

/-!
# The quartic cumulant for a long wave

Paper `paper/phi44eps.tex`, lines 9088–9115: Step 3 of the proof of Lemma 20.11. The quartic cumulant of the torus, tested with `𝒦_{s,t}`, `𝒞_{s,t}`, `𝒞_{s,t}`, is `6 g_* r_s^{-ε} ∑ (G_s⁰𝒦_{s,t})(G_s⁰𝒞_{s,t})²` up to
`Ξ^C e^{-(t-s)} ε² r_s^{-(3-α)}`. The steps are: the critical field in place of the torus (`torus_sub_critical_le`), the tree in place of the cumulant (`quartic_test`), `g_*` in place of `g_r y_r`, and `G_s⁰` in place of the
two-point function (`exists_level`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace LongWave

open MovingWeights LowerKernel

/-- The arithmetic of the four errors. -/
private theorem assemble {Q Qc TP T₀ E M e ε p ρ z d χ g gs C D Cw : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hCw : 0 ≤ Cw) (hM : 0 ≤ M) (he : 0 ≤ e) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hp : 0 < p) (hρ : 0 < ρ) (hz : 0 < z) (hd : 0 < d)
    (hχ : 0 ≤ χ) (hg : 0 ≤ g) (hgs : 0 ≤ gs) (hu : p ^ 2 * ρ * z = 1) (hdp : d * p ≤ E) (hχp : χ ≤ E * p) (hy : 1 ≤ d * χ) (hy' : d * χ ≤ 1 + D * ε) (hgC : g ≤ C * ε) (hgD : gs ≤ D * ε) (hgg : |g - gs| ≤ D * ε ^ 2)
    (h1 : |Q - Qc| ≤ 64 * (M * e) * (M * ρ) ^ 2 * (g ^ 2 * (p ^ 2 * ρ⁻¹)))
    (h2 : |Qc - 6 * g * χ * z * TP| ≤ χ ^ 4 * z * (2 * (64 * (M * e) * (M * ρ * (3 * (M * ρ)))) * (Cw * g ^ 2)))
    (h3 : |TP| ≤ 64 * (M * e) * (E * p) * (M * ρ * (E * p)) ^ 2)
    (h4 : |TP - T₀| ≤ E * (M * e) * ε * p * (M * ρ * (E * p)) ^ 2 + 64 * (M * e) * (E * p) * (E * (M * ρ) * ε * p * (M * ρ * (E * p) + M * ρ * (E * p)))) :
    |d * Q - 6 * gs * z * T₀| ≤ (64 * C ^ 2 * E + 384 * (1 + D) * E ^ 3 * Cw * C ^ 2 + 384 * (D + C * D) * E ^ 3 + 774 * D * E ^ 3) * (M ^ 3 * e * ε ^ 2 * (p * ρ)) := by
  have hz' : z = (p ^ 2 * ρ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    linarith
  set u := M ^ 3 * e * ε ^ 2 * (p * ρ) with hud
  have hu0 : 0 ≤ u := by positivity
  have hg2 : g ^ 2 ≤ C ^ 2 * ε ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hg hgC 2
  have e1 : d * |Q - Qc| ≤ 64 * C ^ 2 * E * u := by
    calc d * |Q - Qc| ≤ d * (64 * (M * e) * (M * ρ) ^ 2 * (C ^ 2 * ε ^ 2 * (p ^ 2 * ρ⁻¹))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hd.le
          gcongr
      _ = 64 * C ^ 2 * (d * p) * u := by rw [hud]; field_simp
      _ ≤ _ := by gcongr
  have hdχ : d * χ ≤ 1 + D := hy'.trans (by nlinarith)
  have e2 : d * |Qc - 6 * g * χ * z * TP| ≤ 384 * (1 + D) * E ^ 3 * Cw * C ^ 2 * u := by
    calc d * |Qc - 6 * g * χ * z * TP| ≤ d * (χ ^ 4 * z * (2 * (64 * (M * e) * (M * ρ * (3 * (M * ρ)))) * (Cw * (C ^ 2 * ε ^ 2)))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hd.le
          gcongr
      _ = (d * χ) * χ ^ 3 * (z * (2 * (64 * (M * e) * (M * ρ * (3 * (M * ρ)))) * (Cw * (C ^ 2 * ε ^ 2)))) := by ring
      _ ≤ (1 + D) * (E * p) ^ 3 * (z * (2 * (64 * (M * e) * (M * ρ * (3 * (M * ρ)))) * (Cw * (C ^ 2 * ε ^ 2)))) := by gcongr
      _ = 384 * (1 + D) * E ^ 3 * Cw * C ^ 2 * u := by rw [hud, hz']; field_simp; ring
  have hgy : |g * (d * χ) - gs| ≤ (D + C * D) * ε ^ 2 := by
    have h5 : g * (d * χ) - gs = (g - gs) + g * (d * χ - 1) := by ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hg, abs_of_nonneg (by linarith : 0 ≤ d * χ - 1)]
    have h6 : g * (d * χ - 1) ≤ C * ε * (D * ε) := mul_le_mul hgC (by linarith) (by linarith) (by positivity)
    nlinarith
  have e3 : 6 * z * (|g * (d * χ) - gs| * |TP|) ≤ 384 * (D + C * D) * E ^ 3 * u := by
    calc _ ≤ 6 * z * ((D + C * D) * ε ^ 2 * (64 * (M * e) * (E * p) * (M * ρ * (E * p)) ^ 2)) := by gcongr
      _ = _ := by rw [hud, hz']; field_simp; ring
  have e4 : 6 * z * (gs * |TP - T₀|) ≤ 774 * D * E ^ 3 * u := by
    calc _ ≤ 6 * z * (D * ε * (E * (M * e) * ε * p * (M * ρ * (E * p)) ^ 2 + 64 * (M * e) * (E * p) * (E * (M * ρ) * ε * p * (M * ρ * (E * p) + M * ρ * (E * p))))) := by gcongr
      _ = _ := by rw [hud, hz']; field_simp; ring
  have h7 : d * Q - 6 * gs * z * T₀ = d * (Q - Qc) + d * (Qc - 6 * g * χ * z * TP) + (6 * z * ((g * (d * χ) - gs) * TP) + 6 * z * (gs * (TP - T₀))) := by ring
  rw [h7]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  rw [abs_mul d, abs_mul d, abs_mul (6 * z), abs_mul (6 * z), abs_of_pos hd, abs_of_pos (by positivity : 0 < 6 * z), abs_mul (g * (d * χ) - gs), abs_mul gs, abs_of_nonneg hgs]
  linarith

/-- (e.lower.quartic): the bound for all blocks with the properties `Late`. -/
private theorem shape_bound (S : StaticConstants) (G : GoodTorusConstants) (c C c₁ D : ℝ) (hC : 0 < C) (hD : 1 ≤ D) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (B : LowerBlock) (R : ℝ), Late S G c C c₁ D B R → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
      |B.quartic s (fun y => B.op (B.symKer s t) (x - y)) (fun z => B.op (B.symCov s t) (x - z)) (fun z => B.op (B.symCov s t) (x - z)) -
          6 * B.gStar * B.len s ^ (-B.ε) * ∑ z, B.op (B.symG s * B.symKer s t) z * B.op (B.symG s * B.symCov s t) z ^ 2| ≤
        B.Ξ ^ C' * Real.exp (-(t - s)) * B.ε ^ 2 * B.len s ^ (-(3 - B.α)) := by
  obtain ⟨E, hE, hlev⟩ := exists_level hC hD
  set K := 64 * C ^ 2 * E + 384 * (1 + D) * E ^ 3 * S.Cw * C ^ 2 + 384 * (D + C * D) * E ^ 3 + 774 * D * E ^ 3 with hK
  have hE0 : 0 < E := one_pos.trans_le hE
  have hD0 : 0 < D := one_pos.trans_le hD
  refine ⟨3 * D + 2 * |K|, by positivity, fun B R h s t hs hst ht x => ?_⟩
  have hCw := h.Cw_nonneg
  have hK0 : 0 ≤ K := by positivity
  have hsm : s ∈ Set.Icc 0 B.last := ⟨hs, hst.trans ht⟩
  have hsm' : s ∈ Set.Icc (-1) B.last := ⟨by linarith, hst.trans ht⟩
  obtain ⟨l1, -, l3, l4, l5⟩ := hlev S G c c₁ B R h s t hs hst ht
  obtain ⟨k1, k2, k3⟩ := kernel_bounds h hs hst ht
  have hl := B.len_pos h.r_pos s
  have h0 := h.ε_pos
  have hd := h.d_pos s
  have hΞ : 0 < B.Ξ := by linarith [h.two_le]
  have hs2 := CubeSet.hasSum_twoPoint ⟨h0.le, h.ε_le⟩ h.critical hl (h.chi s hsm)
  obtain ⟨P, hP⟩ := exists_isPeriodisation (N := B.N) hs2.summable
  obtain ⟨p1, p2, p3⟩ := l5 P hP
  set r := B.len s with hr
  set M := B.Ξ ^ D with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hΞ _
  set e := Real.exp (-(t - s)) with he
  have he0 : 0 < e := Real.exp_pos _
  set p := r ^ B.α with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hl _
  set ρ := r ^ (-3 : ℝ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hl _
  have k1' : ∑ y, |B.op (B.symKer s t) y| ≤ 64 * (M * e) := k1.trans (by
    have : Real.exp (-(2 * (t - s))) ≤ e := Real.exp_le_exp.2 (by linarith)
    gcongr)
  set Kk := B.op (B.symKer s t) with hKk
  set Cc := B.op (B.symCov s t) with hCc
  -- the quartic cumulant
  have q0 : B.quartic s (fun y => Kk (x - y)) (fun z => Cc (x - z)) (fun z => Cc (x - z)) =
      B.d s * ∑ q : PinnedFamily (TorusSite B.N) 4, signedCumulant (torusCutLaw B.N B.ε B.g B.lam r 0) q.1 * tri Kk Cc q.1 := by
    rw [LowerBlock.quartic, ← sum_quartic_tri]
  have hflow : IsFlowParam B.ε B.g (criticalMass B.ε B.g) := ⟨h0.le, h.eps_le, h.critical⟩
  have htri (v : Fin 4 → TorusSite B.N) : |tri Kk Cc v| ≤ 64 * (M * e) * (M * ρ) ^ 2 := (abs_tri_le k2 v).trans (mul_le_mul_of_nonneg_right k1' (sq_nonneg _))
  have hLip (a b a' b' : Site) : |tri Kk Cc (fun i => torusProj B.N ((![0, 0, a, b] : Fin 4 → Site) i)) - tri Kk Cc (fun i => torusProj B.N ((![0, 0, a', b'] : Fin 4 → Site) i))| ≤
      64 * (M * e) * (M * ρ * (3 * (M * ρ))) * (‖scaledSite r a - scaledSite r a'‖ + ‖scaledSite r b - scaledSite r b'‖) := by
    refine (tri_lipschitz hl k2 (by positivity) k3 a b a' b').trans ?_
    gcongr
  have q2 := quartic_test hCw hflow hl (h.chi s hsm) (by positivity) (h.weak s hsm) hP htri hLip
  have q3 := summable_tri hflow hl (h.chi s hsm) htri
  have q1 := torus_sub_critical_le h.good (h.mem hsm') hl htri q3
  -- the cubic sums
  have t0 (U : ℝ → ℝ) (w : TorusSite B.N) : B.op (B.symG s * U) w = ∑ y, B.op U (w - y) * B.op (B.symG s) y := by
    refine (torusLaplaceKernel_mul (N := B.N) (B.symG s) U w).trans ?_
    rw [conv_comm]
    exact sum_congr rfl fun y _ => mul_comm _ _
  simp only [t0]
  have a1 : ∑ w, |∑ y, Kk (w - y) * P y| ≤ 64 * (M * e) * (E * p) := (sum_abs_conv_le _ _).trans (by gcongr)
  have a2 : ∑ w, |∑ y, Kk (w - y) * B.op (B.symG s) y| ≤ 64 * (M * e) * (E * p) := (sum_abs_conv_le _ _).trans (by gcongr)
  have a3 (w : TorusSite B.N) : |∑ y, Cc (w - y) * P y| ≤ M * ρ * (E * p) := (abs_conv_le_sup k2 w).trans (by gcongr)
  have a4 (w : TorusSite B.N) : |∑ y, Cc (w - y) * B.op (B.symG s) y| ≤ M * ρ * (E * p) := (abs_conv_le_sup k2 w).trans (by gcongr)
  have t1 := abs_cubic_le a1 a3
  have t2 := cubic_sub_le p2 a2 a3 a4 p3
  -- the powers of `r`
  have hu : p ^ 2 * ρ * r ^ (-B.ε) = 1 := by
    rw [hp, hρ, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl, ← Real.rpow_add hl]
    convert Real.rpow_zero r using 2
    unfold LowerBlock.α alphaExp
    push_cast
    ring
  have hpow : r ^ (3 + 2 * alphaExp B.ε) = p ^ 2 * ρ⁻¹ := by
    rw [hp, hρ, ← Real.rpow_neg hl.le, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    congr 1
    unfold LowerBlock.α
    push_cast
    ring
  have hpρ : p * ρ = r ^ (-(3 - B.α)) := by
    rw [hp, hρ, ← Real.rpow_add hl]
    congr 1
    ring
  rw [hpow] at q1
  have hχ0 : 0 ≤ cutChi B.ε B.g (criticalMass B.ε B.g) r := ENNReal.toReal_nonneg
  have hfin := assemble hC.le hD0.le hCw hM0.le he0.le h0.le (by linarith [h.eps_le]) hp0 hρ0 (Real.rpow_pos_of_pos hl (-B.ε)) hd hχ0 (h.coupling_pos s hsm').le h.star.1.le hu l1 l3 (h.mass s hsm).1 (h.mass s hsm).2
    (h.coupling_le s hsm') h.star.2 (h.near s hsm) q1 q2 t1 t2
  rw [q0]
  refine hfin.trans ?_
  rw [hpρ, ← hK]
  have hKΞ : K ≤ B.Ξ ^ (2 * |K|) := by
    have h1 := le_rpow_self h.two_le (abs_nonneg K)
    exact (le_abs_self K).trans h1
  have hr' : 0 ≤ r ^ (-(3 - B.α)) := Real.rpow_nonneg hl.le _
  calc K * (M ^ 3 * e * B.ε ^ 2 * r ^ (-(3 - B.α))) ≤ B.Ξ ^ (2 * |K|) * (M ^ 3 * e * B.ε ^ 2 * r ^ (-(3 - B.α))) := by gcongr
    _ = _ := by
      rw [Real.rpow_add hΞ, hM, ← Real.rpow_natCast, ← Real.rpow_mul hΞ.le, mul_comm D, Nat.cast_ofNat]
      ring

end LongWave

/-- **The quartic cumulant for a long wave** (e.lower.quartic, Step 3 of the proof of Lemma 20.11, lines 9088–9115). The reduction is not used. -/
theorem lowerFourthCumulantShape_of (_h1 : Phi44Eps.LowerMixedReduction.Stmt) (h2 : Phi44Eps.FixedPointData.Stmt) : Phi44Eps.LowerFourthCumulantShape.Stmt :=
  LongWave.forLowerBlocks_of_late h2 fun S G c C c₁ D _ _ hC hD => LongWave.shape_bound S G c C c₁ D hC hD

end Phi44Eps.Proofs
