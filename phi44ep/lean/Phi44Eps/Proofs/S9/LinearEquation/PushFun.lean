module

public import Phi44Eps.Proofs.S9.LinearEquation.Push
public import Phi44Eps.Proofs.S9.LinearEquation.HeatJets
import Phi44Eps.Proofs.S9.LinearEquation.HeatSum
import Phi44Eps.Proofs.S9.LinearEquation.Fast
import Phi44Eps.Proofs.S9.BackwardPath.Rates
import Phi44Eps.Proofs.S9.Transfer.TwoLawKernel

/-!
# The direction `Q_r ∂^{|I|+1}W̄_r(h)[v_I]`

Paper `paper/phi44eps.tex`, line 3270. In units of `r` this direction is a smooth function `φ`, a sum over the lattices of heat kernels. Its derivatives are again values of `∂^{|I|+1}W` in the directions `v_I` and a derivative of the heat kernel, so they are bounded by
`pushWeight` (`exists_push`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open Transfer KernelNorm

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r K c : ℝ}

/-! ### The kernel in units of `r` -/

private theorem density_units (hr : 0 < r) {n : ℝ} (hn : 0 < n) (O : Space ≃ₗᵢ[ℝ] Space) (x : Space) (y : Site) (j : ℝ) :
    cutDensity ε r (x - O (scaledSite n y)) * (n ^ (-((3 + alphaExp ε) / 2)) * j) =
      r ^ (-((3 + alphaExp ε) / 2)) * (alphaExp ε * cutMass ε 1 * ((n * r) ^ (-((3 + alphaExp ε) / 2)) * j) * spaceHeatKernel 1 (r⁻¹ • x - O (scaledSite (n * r) y))) := by
  have h1 : spaceHeatKernel 1 (r⁻¹ • x - O (scaledSite (n * r) y)) = r ^ 3 * spaceHeatKernel r (x - O (scaledSite n y)) := by
    have h2 : r⁻¹ • x - O (scaledSite (n * r) y) = r⁻¹ • (x - O (scaledSite n y)) := by
      rw [scaledSite, scaledSite, map_smul, map_smul, smul_sub, smul_smul, mul_inv, mul_comm n⁻¹]
    have h3 := BackPath.spaceHeatKernel_scale (v := r⁻¹ • x - O (scaledSite (n * r) y)) (w := x - O (scaledSite n y)) hr one_pos (by rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, div_eq_inv_mul])
    rwa [mul_one] at h3
  have h4 : cutMass ε r = r ^ (-alphaExp ε) * cutMass ε 1 := by rw [cutMass, cutMass, Real.one_rpow, one_div, div_eq_mul_inv]
  have h5 : r ^ (-((3 + alphaExp ε) / 2)) * r ^ (-((3 + alphaExp ε) / 2)) * r ^ 3 = r ^ (-alphaExp ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  rw [h1, Real.mul_rpow hn.le hr.le, cutDensity, h4, ← h5]
  ring

/-- **The pushed direction** in units of `r`, and its derivatives. -/
theorem exists_push (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (H : IsGoodLength ε N g lam r) (hC : HasCumulants ε N g lam r K c) (HJ : JetSeriesIntegral.Stmt) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {f : Space → ℝ} (hf : IsC2Source f)
    {a : Fin l → Space → ℝ} {q : Fin l → Space → Space → ℝ} (haq : IsFamily a q) {I : Finset (Fin l)} (hI : 2 ≤ I.card) (hI8 : I.card ≤ 8) {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P)
    {C : ℝ} (hCh : ∀ (z : Space) (k : ℕ), k ≤ 4 → ‖iteratedFDeriv ℝ k (spaceHeatKernel 1) z‖ ≤ C * Real.exp (-‖z‖))
    (hfin : ∀ z, pushWeight K c (coupling ε N g lam r ^ (I.card / 2)) (by omega) f (on I a) z ≠ ⊤) :
    ∃ φ : Space → ℝ, ContDiff ℝ 2 φ ∧ (∀ z, HasJet (|alphaExp ε * cutMass ε 1| * (12 * C * P) * (pushWeight K c (coupling ε N g lam r ^ (I.card / 2)) (by omega) f (on I a) z).toReal) φ z) ∧
      twoLawPush ε N g lam O r (scaled ε r f) (direction ε r a q) I = scaled ε r φ := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hCh 0 0 (by norm_num))
  have hP : 0 ≤ P := (hψ.jet 0).nonneg
  have hne : I.Nonempty := card_pos.1 (by omega)
  have haqI : IsFamily (on I a) (on I q) := by
    obtain ⟨A, c, hc, h⟩ := haq.decay
    exact ⟨⟨A, c, hc, fun s => h _⟩, fun s => haq.measurable_weight _, fun s => haq.test _, fun s => haq.measurable_test _⟩
  have hR (i : Fin 2) := rapid_family O H hC hε hf haq i
  set κ := alphaExp ε * cutMass ε 1 with hκ
  let G (i : Fin 2) : Site → ℝ := partialGrad (lawJet ε N g lam i r) (lawSource ε N O i (scaled ε r f)) (fun s => lawSource ε N O i (direction ε r a q s)) I
  let J (i : Fin 2) (y : Site) : ℝ := κ * ((N i * r) ^ (-((3 + alphaExp ε) / 2)) * G i y)
  let p (i : Fin 2) (y : Site) : Space := O i (scaledSite (N i * r) y)
  have hG (i : Fin 2) : Summable (G i) := by
    have h1 : Tempered fun _ : Site => (1 : ℝ) := ⟨0, 1, zero_le_one, fun x => by simp⟩
    simpa using summable_fast_mul ((hR i).grad_fast hne) h1
  have hJ (i : Fin 2) : Summable (J i) := ((hG i).mul_left _).mul_left _
  have hS (i : Fin 2) := heat_sum (hJ i) (p i) hCh
  let F (i : Fin 2) : Space → ℝ := fun z => ∑' y, J i y * spaceHeatKernel 1 (z - p i y)
  let φ : Space → ℝ := fun z => (F 0 z + F 1 z) / 2
  have hφ : ContDiff ℝ 2 φ := ((hS 0).1.add (hS 1).1).div_const 2
  -- the derivatives of one of the two sums
  have key (i : Fin 2) (m : ℕ) (hm : m ≤ 2) (z : Space) : ‖iteratedFDeriv ℝ m (F i) z‖ ≤ |κ| * (12 * C * P) * (pushWeight K c (coupling ε N g lam r ^ (I.card / 2)) (by omega) f (on I a) z).toReal := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun e => ?_
    have hE : 0 ≤ ∏ s, ‖e s‖ := prod_nonneg fun _ _ => norm_nonneg _
    have hjet (w : Space) : HasJet (C * (∏ s, ‖e s‖) * Real.exp (-‖z - w‖)) (heatRow z e) w := (hasJet_heatRow hCh z hm e w).mono (by rw [mul_right_comm])
    have h1 := (hR i).hasSum I (.inl (fast_scaled O H (fun w => (hjet w).abs_le) i))
    have h2 : iteratedFDeriv ℝ m (F i) z e = κ * jetSeries (lawJet ε N g lam i r) (lawSource ε N O i (scaled ε r f)) (subfamilySnoc (fun s => lawSource ε N O i (direction ε r a q s)) I (lawSource ε N O i (scaled ε r (heatRow z e)))) := by
      rw [(hS i).2 m hm z e, ← h1.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [lawSource_scaled O i (H.pos_law i) H.pos]
      simp only [J, G, p, unitSource, Function.comp_apply]
      ring
    have h3 := hC.series_le H HJ hε O i hI hI8 hf haqI hψ (contDiff_heatRow z e) (mul_nonneg hC0 hE) hjet
    rw [h2, Real.norm_eq_abs, abs_mul]
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin z)) h3
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h4
    refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)).trans_eq ?_
    ring
  refine ⟨φ, hφ, fun z m hm => ?_, ?_⟩
  · have h1 (i : Fin 2) : ContDiffAt ℝ m (F i) z := ((hS i).1.of_le (by exact_mod_cast hm)).contDiffAt
    have h2 : iteratedFDeriv ℝ m φ z = (1 / 2 : ℝ) • (iteratedFDeriv ℝ m (F 0) z + iteratedFDeriv ℝ m (F 1) z) := by
      have h4 := iteratedFDeriv_const_smul_apply (f := F 0 + F 1) (a := (1 / 2 : ℝ)) ((h1 0).add (h1 1))
      rw [iteratedFDeriv_add_apply (h1 0) (h1 1)] at h4
      rw [← h4]
      congr 1
      funext z
      simp only [φ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [h2, norm_smul]
    have h3 := (norm_add_le _ _).trans (add_le_add (key 0 m hm z) (key 1 m hm z))
    norm_num
    linarith
  · funext x
    have h1 (i : Fin 2) : ∑' y : Site, cutDensity ε r (x - O i (scaledSite (N i) y)) * (N i ^ (-((3 + alphaExp ε) / 2)) * G i y) = r ^ (-((3 + alphaExp ε) / 2)) * F i (r⁻¹ • x) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun y => density_units H.pos (H.pos_law i) (O i) x y _
    change (∑ i, ∑' y : Site, cutDensity ε r (x - O i (scaledSite (N i) y)) * (N i ^ (-((3 + alphaExp ε) / 2)) * G i y)) / 2 = r ^ (-((3 + alphaExp ε) / 2)) * ((F 0 (r⁻¹ • x) + F 1 (r⁻¹ • x)) / 2)
    rw [Fin.sum_univ_two, h1, h1]
    ring

end Phi44Eps.Proofs.LinearEq
