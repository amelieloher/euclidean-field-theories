module

public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.S15.GoodBounds.Cutoff
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeLaws.Coupling
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S6.Cube.Compare
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S9.ZeroSource.Limit
import Phi44Eps.Proofs.S9.ZeroSource.Proof
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# Bounds on a good torus (e.vol.row, e.vol.row4)

Paper `paper/phi44eps.tex`, lines 5519–5526. The critical field is weak at every length `r ≥ R_*` (Proposition 8.3(i)), so Proposition 9.1 applies to it, and part (i) of Definition 15.2 carries its bounds to
the torus. For the bounds of `χ_r` one uses `d_r χ̄_r = y_r ∈ [1, 1 + C g_r]` and `d_r = r^{-α}/Γ(1-α/2)`, where `1 - α/2 ∈ [1/5, 1/4]`. The condition `g_w ≤ m/2`, with `m` the minimum of `Γ` on `[1/5,1]`, gives the lower
bound of `χ_r` on the torus.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace GoodBounds

variable {K : GoodTorusConstants} {Rstar ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {N : ℕ} [NeZero N] {R r c₀ C₀ c : ℝ}

private theorem exp_le {c c' s t r : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hs : 0 ≤ t) (hcc : c ≤ c') (hst : s ≤ t) : Real.exp (c * s / r) ≤ Real.exp (c' * t / r) :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hst hc).trans (mul_le_mul_of_nonneg_right hcc hs)) hr.le)

/-- (e.vol.row), with the two constants separated. -/
private theorem row (hp : IsFlowParam ε g (criticalMass ε g)) (hG : IsGoodUpTo K Rstar ε g lam N R) (hr : r ∈ Set.Icc Rstar R) (hr0 : 0 < r)
    (hc : 0 ≤ c) (hcK : c ≤ K.c) (hc₀ : c ≤ c₀)
    (h : (Summable fun x : Site => Real.exp (c₀ * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x) ∧
      ∑' x : Site, Real.exp (c₀ * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x ≤ C₀ * r ^ alphaExp ε) :
    ∑ x : TorusSite N, Real.exp (c * torusNorm x / r) * twoPoint (torusCutLaw N ε g lam r 0) x ≤
      runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε + C₀ * r ^ alphaExp ε := by
  obtain ⟨i1, b1⟩ := hG.covariance r hr
  have H := weighted_sum_le (ρ := (torusRep : TorusSite N → Site)) (F := twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0)) (G := twoPoint (criticalCutLaw ε g r 0))
    (w := fun x => Real.exp (c * torusNorm x / r)) (W₁ := fun x => Real.exp (K.c * siteNorm x / r)) (W₂ := fun x => Real.exp (c₀ * siteNorm x / r))
    FiniteSet.torusRep_injective (fun x => FlowRunning.twoPoint_nonneg hp hr0 x) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun x => exp_le hr0 hc (FiniteSet.siteNorm_nonneg (torusRep x)) hcK le_rfl) (fun x => exp_le hr0 hc (FiniteSet.siteNorm_nonneg (torusRep x)) hc₀ le_rfl) i1 b1 h.1 h.2
  refine (sum_congr rfl fun x _ => ?_).trans_le H
  rw [twoPoint_rep, ObsLaws.cutLawTop_ofReal hr0]

/-- (e.vol.row4), with the two constants separated. -/
private theorem row4 (hp : IsFlowParam ε g (criticalMass ε g)) (hG : IsGoodUpTo K Rstar ε g lam N R) (hr : r ∈ Set.Icc Rstar R) (hr0 : 0 < r)
    (hc : 0 ≤ c) (hcK : c ≤ K.c) (hc₀ : c ≤ c₀) {B : ℝ}
    (h : (Summable fun x : PinnedFamily Site 4 => Real.exp (c₀ * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1) ∧
      ∑' x : PinnedFamily Site 4, Real.exp (c₀ * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1 ≤ B) :
    ∑ x : PinnedFamily (TorusSite N) 4, Real.exp (c * torusDiam x.1 / r) * signedCumulant (torusCutLaw N ε g lam r 0) x.1 ≤
      runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ (3 + 2 * alphaExp ε) + B := by
  obtain ⟨i1, b1⟩ := hG.fourthCumulant r hr
  have h0 (x : PinnedFamily Site 4) : 0 ≤ signedCumulant (criticalCutLaw ε g r 0) x.1 :=
    FlowRunning.cumulant_nonneg hp hr0 (Fin 4) (by rw [Fintype.card_fin]; exact even_two_mul 2) (by rw [Fintype.card_fin]; exact four_pos) x.1
  have H := weighted_sum_le (ρ := (repFamily : PinnedFamily (TorusSite N) 4 → PinnedFamily Site 4))
    (F := fun x => signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1) (G := fun x => signedCumulant (criticalCutLaw ε g r 0) x.1)
    (w := fun x => Real.exp (c * torusDiam x.1 / r)) (W₁ := fun x => Real.exp (K.c * siteDiam x.1 / r)) (W₂ := fun x => Real.exp (c₀ * siteDiam x.1 / r))
    repFamily_injective h0 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun x => exp_le hr0 hc (ZeroSource.siteDiam_nonneg (repFamily x).1) hcK (torusDiam_le x))
    (fun x => exp_le hr0 hc (ZeroSource.siteDiam_nonneg (repFamily x).1) hc₀ (torusDiam_le x)) i1 b1 h.1 h.2
  refine (sum_congr rfl fun x _ => ?_).trans_le H
  rw [signedCumulant_rep, ObsLaws.cutLawTop_ofReal hr0]

/-- "The susceptibility `χ_r` of the torus differs from that of the critical field by at most `g_r² r^α`." -/
private theorem chi_sub (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g)) (hχ : cutSusceptibility ε g (criticalMass ε g) r < ⊤)
    (hG : IsGoodUpTo K Rstar ε g lam N R) (hr : r ∈ Set.Icc Rstar R) (hr0 : 0 < r) :
    |∑ x : TorusSite N, twoPoint (torusCutLaw N ε g lam r 0) x - cutChi ε g (criticalMass ε g) r| ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε := by
  obtain ⟨i1, b1⟩ := hG.covariance r hr
  have H := abs_sum_sub_tsum_le (ρ := (torusRep : TorusSite N → Site)) (F := twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0)) FiniteSet.torusRep_injective
    (fun x hx => twoPoint_notMem hx)
    (fun x => Real.one_le_exp (div_nonneg (mul_nonneg K.c_pos.le (FiniteSet.siteNorm_nonneg x)) hr0.le)) (CubeSet.hasSum_twoPoint hε hgb hr0 hχ) i1 b1
  simpa only [twoPoint_rep, ObsLaws.cutLawTop_ofReal hr0] using H

/-- The arithmetic of the last two bounds: `χ` is the susceptibility of the torus, `X` that of the critical field, `p = r^α`, `γ = Γ(1-α/2)`, `d = d_r = 1/(pγ)`. -/
private theorem mass_bounds {χ X p γ m gr C₁ : ℝ} (hm : 0 < m) (hγ : m ≤ γ) (hp : 0 < p) (hg0 : 0 < gr) (hg1 : gr ≤ 1) (hgm : gr ≤ m / 2) (h : |χ - X| ≤ gr ^ 2 * p)
    (h1 : 1 ≤ (p * γ)⁻¹ * X) (h2 : (p * γ)⁻¹ * X ≤ 1 + C₁ * gr) : m / 2 * p ≤ χ ∧ |(p * γ)⁻¹ * χ - 1| ≤ (|C₁| + m⁻¹) * gr := by
  have hγ0 : 0 < γ := hm.trans_le hγ
  have hpγ : 0 < p * γ := mul_pos hp hγ0
  have hsq : gr ^ 2 ≤ gr := by nlinarith
  constructor
  · have h3 : p * γ ≤ X := by rwa [inv_mul_eq_div, one_le_div hpγ] at h1
    have h4 : p * m ≤ p * γ := mul_le_mul_of_nonneg_left hγ hp.le
    have h5 : gr ^ 2 * p ≤ m / 2 * p := mul_le_mul_of_nonneg_right (hsq.trans hgm) hp.le
    linarith [(abs_le.1 h).1]
  · have h3 : |(p * γ)⁻¹ * (χ - X)| ≤ m⁻¹ * gr := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hpγ)]
      calc (p * γ)⁻¹ * |χ - X| ≤ (p * γ)⁻¹ * (gr ^ 2 * p) := mul_le_mul_of_nonneg_left h (inv_pos.2 hpγ).le
        _ = γ⁻¹ * gr ^ 2 := by field_simp
        _ ≤ m⁻¹ * gr := mul_le_mul (inv_anti₀ hm hγ) hsq (sq_nonneg _) (inv_pos.2 hm).le
    have h4 : C₁ * gr ≤ |C₁| * gr := mul_le_mul_of_nonneg_right (le_abs_self _) hg0.le
    have h5 : 0 ≤ |C₁| * gr := mul_nonneg (abs_nonneg _) hg0.le
    have h6 := abs_le.1 h3
    rw [mul_sub] at h6
    exact abs_le.2 ⟨by linarith, by linarith⟩

end GoodBounds

open GoodBounds

/-- **Bounds on a good torus** (e.vol.row, e.vol.row4 and the facts of lines 5519–5526). -/
theorem goodTorusBounds : Phi44Eps.GoodTorusBounds.Stmt := by
  obtain ⟨m, hm, M, -, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  filter_upwards [decayAtZeroSource, criticalMassFlowCritical] with Cw ⟨c₀, hc₀, C₀, _, hD⟩ ⟨C₁, hC⟩ K
  have hKC := K.C_pos
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  refine ⟨min (min K.c c₀) (m / 2), 1 + |C₀| + K.C + (|C₁| + m⁻¹), lt_min (lt_min K.c_pos hc₀) (half_pos hm), by positivity, ?_⟩
  refine ((hD.and hC).and (forStaticConstants_bounds Cw one_pos (G := fun _ => min 1 (m / 2)) (fun _ _ => lt_min one_pos (half_pos hm)) fun _ _ => 1)).mono ?_
  rintro S - ⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, ⟨-, hgw⟩, hS⟩
  refine ⟨min (min ε₁ ε₂) (1 / 10), lt_min (lt_min hε₁ hε₂) (by norm_num), fun ε h0 hε g hg lam N _ R hG => ?_⟩
  have hεl : ε < min ε₁ ε₂ := hε.trans_le (min_le_left _ _)
  have hε10 : ε < 1 / 10 := hε.trans_le (min_le_right _ _)
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, by linarith⟩
  refine ⟨fun r hr => ?_, fun s hs => ?_⟩
  · obtain ⟨-, hgb, hweak, hmass, -⟩ := h2 ε h0.le (hεl.trans_le (min_le_right _ _)) g hg
    have hr0 : 0 < r := zero_lt_one.trans_le (hS.trans hr.1)
    have hW := hweak r hr.1
    have hp : IsFlowParam ε g (criticalMass ε g) := ⟨h0.le, hε10.le, hgb⟩
    obtain ⟨d1, d2, -⟩ := h1 ε h0.le (hεl.trans_le (min_le_left _ _)) g _ hgb r hr.1 fun t ht => hweak t ht.1
    have hgr := (runningCouplingPositive ε hε5 g _ r hgb hr0 hW.chi_lt_top).2.2
    have hc : 0 ≤ min (min K.c c₀) (m / 2) := (lt_min (lt_min K.c_pos hc₀) (half_pos hm)).le
    have hcl : min (min K.c c₀) (m / 2) ≤ min K.c c₀ := min_le_left _ _
    have b1 := row hp hG hr hr0 hc (hcl.trans (min_le_left _ _)) (hcl.trans (min_le_right _ _)) d1
    have b2 := row4 hp hG hr hr0 hc (hcl.trans (min_le_left _ _)) (hcl.trans (min_le_right _ _)) d2
    have b3 := chi_sub hε5 hgb hW.chi_lt_top hG hr hr0
    have hmr := hmass r hr.1
    have hd : cutMass ε r = (r ^ alphaExp ε * Real.Gamma (1 - alphaExp ε / 2))⁻¹ := by rw [cutMass, Real.rpow_neg hr0.le, mul_inv, div_eq_mul_inv]
    rw [runningMass, hd] at hmr
    dsimp only
    rw [hd]
    set gr := runningCoupling ε g (criticalMass ε g) r
    have hgl : gr ≤ min 1 (m / 2) := hW.coupling.trans hgw
    have hg1 : gr ≤ 1 := hgl.trans (min_le_left _ _)
    have hsq : gr ^ 2 ≤ gr := by nlinarith
    have hp1 : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos hr0 _
    have hp2 : 0 < r ^ (3 + 2 * alphaExp ε) := Real.rpow_pos_of_pos hr0 _
    have hγ := (hΓ (1 - alphaExp ε / 2) ⟨by unfold alphaExp; linarith, by unfold alphaExp; linarith⟩).1
    obtain ⟨b4, b5⟩ := mass_bounds hm hγ hp1 hgr hg1 (hgl.trans (min_le_right _ _)) b3 hmr.1 hmr.2
    have hC₀ : C₀ ≤ |C₀| := le_abs_self _
    have hA := abs_nonneg C₀
    have hA1 := abs_nonneg C₁
    refine ⟨hgr, by linarith, b1.trans ?_, b2.trans ?_, b3, le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp1.le) b4, b5.trans ?_⟩
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hp1.le
    · rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hp2.le
      calc gr ^ 2 + C₀ * gr ≤ gr + |C₀| * gr := add_le_add hsq (mul_le_mul_of_nonneg_right hC₀ hgr.le)
        _ = (1 + |C₀|) * gr := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hgr.le
    · exact mul_le_mul_of_nonneg_right (by linarith) hgr.le
  · have hCl : K.C ≤ 1 + |C₀| + K.C + (|C₁| + m⁻¹) := by linarith [abs_nonneg C₀, abs_nonneg C₁]
    refine infrared_cut hε5 hG.ferroParam (fun ℓ hℓ => (hG.infrared ℓ hℓ).trans ?_) hs
    exact mul_le_mul_of_nonneg_right hCl (Real.rpow_nonneg (zero_le_one.trans hℓ) _)

end Phi44Eps.Proofs
