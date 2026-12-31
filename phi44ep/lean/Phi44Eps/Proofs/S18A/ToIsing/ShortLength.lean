module

public import Phi44Eps.Statements.S18A.HeatBathStatements
public import Phi44Eps.Statements.Foundations.FndB.HeatBathIsing
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.HeatBath.WeakBonds
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S15.Poincare.Scales
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S18A.HeatBath.Conditioning
import Phi44Eps.Proofs.S9.Tangent.Response
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The variance of a function of the Ising spins at a fixed length

Paper `paper/phi44eps.tex`, lines 9441–9450, for the proof of Lemma A.3(ii). Off the diagonal the interaction `J_r` is the part of (e.subordination) with the heat times `t < r²`. So its row sums are
`c_α ∫₀^{r²} (1 - p_t(0)) t^{-1-α/2} dt ≤ 60 r^{2/5}` for `r ≤ 1`, on every torus (`bond_row_le`). If `b ≤ C`, the bonds are weak at the length `r₀ = shortLength C`, which depends on `C` only. Then
`var_{r₀,k}(F) ≤ 2 𝓗_{r₀,k}(F)`, and the variance along the lengths with Lemma A.2(i) gives `var_{s,h}(F) ≤ 2 e^{χ_s d_{r₀}} 𝓗_{s,h}(F)` for `s ≥ 1` (`variance_le_heatBathForm`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ToIsing

variable {N : ℕ} [NeZero N] {ε lam : ℝ}

private theorem lapSymbol_le (p : Space) : lapSymbol p ≤ 12 := by
  unfold lapSymbol
  rw [Fin.sum_univ_three]
  linarith [Real.neg_one_le_cos (p 0), Real.neg_one_le_cos (p 1), Real.neg_one_le_cos (p 2)]

/-- `Γ ≥ 1` on `(0,1]`. -/
private theorem one_le_gamma {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : 1 ≤ Real.Gamma s :=
  Real.Gamma_one.symm.le.trans (Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨hs, hs1⟩ ⟨one_pos, le_rfl⟩ hs1)

/-- `d_t ≤ t^{-α}`. -/
theorem cutMass_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {t : ℝ} (ht : 0 < t) : cutMass ε t ≤ t ^ (-alphaExp ε) :=
  div_le_self (Real.rpow_nonneg ht.le _) (one_le_gamma (by rw [alphaExp]; linarith [hε.2]) (by rw [alphaExp]; linarith [hε.1]))

/-- `p_0(0) - p_t(0)` as a mean over the momenta. -/
private theorem heat_sub (t : ℝ) : torusHeatKernel N 0 0 - torusHeatKernel N t 0 = (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, (1 - Real.exp (-t * lapSymbol (torusMomentum k))) := by
  have h (k : TorusSite N) : Real.cos (momentumDot (torusMomentum k) (torusRep (0 : TorusSite N))) = 1 := by simp [momentumDot, torusRep]
  simp only [torusHeatKernel, torusLaplaceKernel, h, mul_one, neg_zero, zero_mul, Real.exp_zero, ← mul_sub, Finset.sum_sub_distrib]

private theorem heat_sub_le {t : ℝ} (ht : 0 ≤ t) : torusHeatKernel N 0 0 - torusHeatKernel N t 0 ≤ 12 * t := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  rw [heat_sub]
  have h1 (k : TorusSite N) : 1 - Real.exp (-t * lapSymbol (torusMomentum k)) ≤ 12 * t := by
    have h2 := Real.add_one_le_exp (-t * lapSymbol (torusMomentum k))
    have h3 := mul_le_mul_of_nonneg_left (lapSymbol_le (torusMomentum k)) ht
    linarith
  have h4 := Finset.sum_le_sum fun (k : TorusSite N) (_ : k ∈ Finset.univ) => h1 k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [TorusSite, ZMod.card]
  rw [hc] at h4
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  field_simp

private theorem integrableOn_heat_sub {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) : IntegrableOn (fun t : ℝ => (torusHeatKernel N 0 0 - torusHeatKernel N t 0) * t ^ (-1 - β)) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, (1 - Real.exp (-t * lapSymbol (torusMomentum k))) * t ^ (-1 - β)) (Ioi 0) :=
    (integrable_finsetSum _ fun k _ => Kernels.integrableOn_one_sub_exp hβ hβ1 (Fourier.lapSymbol_nonneg (torusMomentum k))).const_mul _
  refine h.congr (.of_forall fun t => ?_)
  simp only
  rw [heat_sub, mul_assoc, Finset.sum_mul]

/-- The subordination formula on the torus at the origin. (From the private lemma of `Foundations/Periodisation/Images`.) -/
private theorem torusKineticKernel_zero (hε : 0 ≤ ε) (hε1 : ε < 1) :
    torusKineticKernel N ε 0 = subordConst ε * ∫ t in Ioi (0 : ℝ), (torusHeatKernel N 0 0 - torusHeatKernel N t 0) * t ^ (-1 - alphaExp ε / 2) := by
  set β := alphaExp ε / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef, alphaExp]; linarith
  have hβ1 : β < 1 := by rw [hβdef, alphaExp]; linarith
  have hG : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h (k : TorusSite N) : Real.cos (momentumDot (torusMomentum k) (torusRep (0 : TorusSite N))) = 1 := by simp [momentumDot, torusRep]
  have e (t : ℝ) : (torusHeatKernel N 0 0 - torusHeatKernel N t 0) * t ^ (-1 - β) =
      (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, (1 - Real.exp (-t * lapSymbol (torusMomentum k))) * t ^ (-1 - β) := by
    rw [heat_sub, mul_assoc, Finset.sum_mul]
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => Kernels.integrableOn_one_sub_exp hβ hβ1 (Fourier.lapSymbol_nonneg (torusMomentum k))]
  simp_rw [Kernels.integral_one_sub_exp hβ hβ1 (Fourier.lapSymbol_nonneg _)]
  rw [← Finset.mul_sum, torusKineticKernel, torusLaplaceKernel, subordConst, ← hβdef]
  simp only [h, mul_one]
  field_simp

/-- `A(0) + D_r(0) - d_r ≤ 60 r^{2/5}`. -/
private theorem diag_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    torusKineticKernel N ε 0 + torusCutKernel N ε r 0 - cutMass ε r ≤ 60 * (r ^ 2) ^ (1 / 5 : ℝ) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hr3 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  rw [torusKineticKernel_zero hε.1 (by linarith [hε.2]), torusCutKernel, cutMass, subordConst]
  have hα : r ^ (-alphaExp ε) = (r ^ 2) ^ (-(alphaExp ε / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  rw [hα]
  set β := alphaExp ε / 2 with hβdef
  have hβ : 3 / 4 ≤ β := by rw [hβdef, alphaExp]; linarith [hε.1]
  have hβ1 : β ≤ 4 / 5 := by rw [hβdef, alphaExp]; linarith [hε.2]
  have hβ0 : 0 < β := by linarith
  set G := Real.Gamma (1 - β)
  have hG : 1 ≤ G := one_le_gamma (by linarith) (by linarith)
  set ρ := r ^ 2
  let q : ℝ → ℝ := fun t => (torusHeatKernel N 0 0 - torusHeatKernel N t 0) * t ^ (-1 - β)
  have hq : IntegrableOn q (Ioi 0) := integrableOn_heat_sub hβ0 (by linarith)
  have hp1 : torusHeatKernel N 0 0 ≤ 1 := by
    rw [← Kernels.sum_torusHeatKernel N 0]
    exact Finset.single_le_sum (f := fun y => torusHeatKernel N 0 y) (fun y _ => Kernels.torusHeatKernel_nonneg N le_rfl y) (Finset.mem_univ 0)
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-1 - β)) (Ioi ρ) := integrableOn_Ioi_rpow_of_lt (by linarith) hr2
  have hsplit : ∫ t in Ioi (0 : ℝ), q t = (∫ t in Ioc 0 ρ, q t) + ∫ t in Ioi ρ, q t := by
    rw [← Ioc_union_Ioi_eq_Ioi hr2.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hq.mono_set Ioc_subset_Ioi_self) (hq.mono_set (Ioi_subset_Ioi hr2.le))
  -- the times above `r²`
  have h1 : (∫ t in Ioi ρ, q t) + ∫ t in Ioi ρ, torusHeatKernel N t 0 * t ^ (-1 - β) ≤ ρ ^ (-β) / β := by
    have e : ∫ t in Ioi ρ, t ^ (-1 - β) = ρ ^ (-β) / β := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hr2, show -1 - β + 1 = -β by ring]
      field_simp
    have hi : IntegrableOn (fun t : ℝ => torusHeatKernel N t 0 * t ^ (-1 - β)) (Ioi ρ) := by
      refine ((hpow.const_mul (torusHeatKernel N 0 0)).sub (hq.mono_set (Ioi_subset_Ioi hr2.le))).congr (.of_forall fun t => ?_)
      simp only [q, Pi.sub_apply]
      ring
    rw [← integral_add (hq.mono_set (Ioi_subset_Ioi hr2.le)) hi, ← e]
    refine setIntegral_mono_on ((hq.mono_set (Ioi_subset_Ioi hr2.le)).add hi) hpow measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hr2.trans ht
    have h2 : q t + torusHeatKernel N t 0 * t ^ (-1 - β) = torusHeatKernel N 0 0 * t ^ (-1 - β) := by simp only [q]; ring
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) hp1
  -- the times below `r²`
  have h2 : ∫ t in Ioc 0 ρ, q t ≤ 60 * ρ ^ (1 / 5 : ℝ) := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (-β)) volume 0 ρ := intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi' : IntegrableOn (fun t : ℝ => 12 * t ^ (-β)) (Ioc 0 ρ) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr2.le).1 hi).const_mul 12
    refine (setIntegral_mono_on (hq.mono_set Ioc_subset_Ioi_self) hi' measurableSet_Ioc fun t ht => ?_).trans ?_
    · have e : t ^ (-β) = t * t ^ (-1 - β) := by
        rw [show -β = 1 + (-1 - β) by ring, Real.rpow_add ht.1, Real.rpow_one]
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (heat_sub_le ht.1.le) (Real.rpow_nonneg ht.1.le _)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hr2.le, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
      have h3 : ρ ^ (-β + 1) ≤ ρ ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr2 hr3 (by linarith)
      have h4 : ρ ^ (-β + 1) / (-β + 1) ≤ ρ ^ (1 / 5 : ℝ) / (1 / 5) := div_le_div₀ (by positivity) h3 (by norm_num) (by linarith)
      linarith
  change (β / G * ∫ t in Ioi (0 : ℝ), q t) + _ - _ ≤ _
  have h0 : 0 ≤ 60 * ρ ^ (1 / 5 : ℝ) := by positivity
  have hc : β / G ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hc0 : 0 ≤ β / G := by positivity
  have h5 : ρ ^ (-β) / G = β / G * (ρ ^ (-β) / β) := by field_simp
  rw [h5, hsplit]
  have h6 := mul_le_mul_of_nonneg_left h1 hc0
  have h7 := (mul_le_mul_of_nonneg_left h2 hc0).trans (mul_le_of_le_one_left h0 hc)
  linarith

/-- **The row sums of the bonds at a short length**, uniform in the torus. -/
theorem bond_row_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : TorusSite N) :
    ∑ y, bondMatrix (torusMatrix N ε lam (torusCutKernel N ε r)) x y ≤ 60 * (r ^ 2) ^ (1 / 5 : ℝ) := by
  refine le_trans (le_of_eq ?_) (diag_le (N := N) hε hr hr1)
  obtain ⟨h1, h2⟩ := (kernelRowSums ε hε).2.2.2 N
  have e (y : TorusSite N) : bondMatrix (torusMatrix N ε lam (torusCutKernel N ε r)) x y =
      -(torusKineticKernel N ε (x - y) + torusCutKernel N ε r (x - y)) + if x = y then torusKineticKernel N ε 0 + torusCutKernel N ε r 0 else 0 := by
    rcases eq_or_ne x y with rfl | hy
    · rw [HeatBath.bondMatrix_self, sub_self]
      simp
    · rw [HeatBath.bondMatrix_of_ne _ hy, torusMatrix]
      simp [hy]
  simp only [e, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have a1 : ∑ y, torusKineticKernel N ε (x - y) = 0 := ((Equiv.subLeft x).sum_comp (torusKineticKernel N ε)).trans h1
  have a2 : ∑ y, torusCutKernel N ε r (x - y) = cutMass ε r := ((Equiv.subLeft x).sum_comp (torusCutKernel N ε r)).trans (h2 r hr).2
  rw [a1, a2]
  ring

/-- The length `r₀` at which the bonds are weak if `b ≤ C`. -/
@[expose] noncomputable def shortLength (C : ℝ) : ℝ := √((120 * (C + 1))⁻¹ ^ 5)

theorem shortLength_pos {C : ℝ} (hC : 0 < C) : 0 < shortLength C := Real.sqrt_pos.2 (by positivity)

theorem shortLength_lt_one {C : ℝ} (hC : 0 < C) : shortLength C < 1 := by
  rw [shortLength, Real.sqrt_lt' one_pos, one_pow]
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by norm_num)

/-- At the length `r₀` the bonds are weak. -/
theorem weak_bonds (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {C : ℝ} (hC : 0 < C) (hlam : lam < 0) (hb : -lam ≤ C) (x : TorusSite N) :
    -lam * ∑ y, bondMatrix (torusMatrix N ε lam (torusCutKernel N ε (shortLength C))) x y ≤ 1 / 2 := by
  have h1 := bond_row_le hε lam (shortLength_pos hC) (shortLength_lt_one hC).le x
  have h2 : (shortLength C ^ 2) ^ (1 / 5 : ℝ) = (120 * (C + 1))⁻¹ := by
    rw [shortLength, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h2] at h1
  refine (mul_le_mul_of_nonneg_left h1 (neg_pos.2 hlam).le).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  have h3 : C * (60 * (120 * (C + 1))⁻¹) = 1 / 2 * (C / (C + 1)) := by field_simp; norm_num
  rw [h3]
  have h4 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  linarith

theorem cutForm_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) {s : ℝ} (hs : 0 < s) (h : TorusField N) {F : TorusField N → ℝ} (hF : Measurable F) :
    0 ≤ heatBathForm (torusCutLaw N ε ⊤ lam s h) F := by
  rw [torusCutLaw, torusLaw, HeatBath.heatBathForm_eq (neg_pos.2 hlam) (ObsEnergy.isFerromagnetic_torusMatrix_cut hε lam hs).1 h hF]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun σ _ => mul_nonneg (HeatBath.gibbs_pos _ _ h σ).le (sq_nonneg _)

theorem chi_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) {s : ℝ} (hs : 0 < s) : 0 ≤ ∑ x, twoPoint (torusCutLaw N ε ⊤ lam s 0) x :=
  Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hε.1 hε.2 ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩ hs x

/-- **The variance of a function of the Ising spins** at a length `s ≥ 1` (line 9450): `var_{s,h}(F) ≤ 2 e^{χ_s d_{r₀}} 𝓗_{s,h}(F)`. -/
theorem variance_le_heatBathForm (hε : ε ∈ Ioc (0 : ℝ) (1 / 5)) {C : ℝ} (hC : 0 < C) (hlam : lam < 0) (hb : -lam ≤ C) {s : ℝ} (hs : 1 ≤ s) (h : TorusField N) {F : TorusField N → ℝ}
    (hF : Measurable F) : Var[F; torusCutLaw N ε ⊤ lam s h] ≤
      Real.exp ((∑ x, twoPoint (torusCutLaw N ε ⊤ lam s 0) x) * cutMass ε (shortLength C)) * (2 * heatBathForm (torusCutLaw N ε ⊤ lam s h) F) := by
  have hb0 : 0 < -lam := neg_pos.2 hlam
  have hg : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => hb0⟩
  have hr := shortLength_pos hC
  have hrs : shortLength C < s := (shortLength_lt_one hC).trans_le hs
  have hs0 : 0 < s := hr.trans hrs
  have hL : MemLp F 2 (torusCutLaw N ε ⊤ lam s h) := HeatBath.memLp_law _ h hb0 hF 2
  refine (varianceAlongScales ε hε ⊤ lam N (shortLength C) s h hg hr hrs.le F hF hL).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  obtain ⟨-, hi, e, -⟩ := Poincare.condMean_facts hε.1.le hε.2 hg.1 hr hrs.le h hF hL
  obtain ⟨hi', hle⟩ := heatBathResponseConditioning ε hε lam N hlam (shortLength C) (.ofReal s) h hr ((ENNReal.ofReal_lt_ofReal_iff hs0).2 hrs)
    ⟨ENNReal.ofReal_pos.2 hs0, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩ F hF
  rw [ObsLaws.cutLawTop_ofReal hs0] at hle
  rw [e]
  refine (integral_mono hi (hi'.const_mul 2) fun k => ?_).trans ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hle two_pos.le))
  exact isingWeakBonds (TorusSite N) (-lam) _ k hb0 (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨hε.1.le, hε.2⟩ lam hr) (weak_bonds ⟨hε.1.le, hε.2⟩ hC hlam hb) F hF

end Phi44Eps.Proofs.ToIsing
