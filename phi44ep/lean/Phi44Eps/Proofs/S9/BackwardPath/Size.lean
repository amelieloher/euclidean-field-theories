module

public import Phi44Eps.Proofs.S9.BackwardPath.System
public import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.BackwardPath.Smoothing
import Phi44Eps.Proofs.S9.BackwardPath.Tangent
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The size of the backward path for one sample of the noise

Part (ii) of the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3232–3240), for one sample. Let `U` be the path with the value `f^R` at `R`, and let the noise satisfy `|M_v(x)| ≤ 16 T r^{-κ} v^{-s+κ} (1+|x-rb|/v)` for all `v ∈ [r,R]`.
Comparison with a supersolution gives `|U_v| ≤ (R/v)^β V + 4 D v^{-s+κ}(1 + c|x-rb|/v)`, where `V` bounds `f^R`. Then `U_r - f^R - M_r` is smooth, since its derivatives fall on `Q_u`, and the derivatives of the rescaled path at `z`
are at most `C ((r/R)^θ [f]_a (1+|rb/R-a|) + T)(1+|z-b|)` (`IsSystem.path_jets`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed KernelNorm

/-- The powers of `r` and `R`. -/
private theorem powers {ε r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    r ^ ((3 + alphaExp ε) / 2) * b ^ (-((3 + alphaExp ε) / 2)) * (b / r) ^ (alphaExp ε + 1 / 100) = (r / b) ^ pathExponent ε ∧
      r ^ ((3 + alphaExp ε) / 2) * r ^ (-(1 / 100) : ℝ) * r ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) = 1 := by
  have hrb0 : 0 < r / b := div_pos hr hb
  constructor
  · have e1 : (b / r) ^ (alphaExp ε + 1 / 100) = (r / b) ^ (-(alphaExp ε + 1 / 100)) := by rw [Real.rpow_neg hrb0.le, ← Real.inv_rpow hrb0.le, inv_div]
    have e2 : r ^ ((3 + alphaExp ε) / 2) * b ^ (-((3 + alphaExp ε) / 2)) = (r / b) ^ ((3 + alphaExp ε) / 2) := by rw [Real.div_rpow hr.le hb.le, Real.rpow_neg hb.le, div_eq_mul_inv (r ^ _)]
    rw [e1, e2, ← Real.rpow_add hrb0]
    congr 1
    rw [pathExponent]
    ring
  · rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_zero r]
    congr 1
    ring

private theorem one_add_mul_le {A x y : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) (h : x ≤ A + y - 1) (hy : 0 ≤ y) {c : ℝ} (hc : c ≤ 1) : 1 + c * x ≤ A * (1 + y) := by
  have h1 := mul_le_mul_of_nonneg_right hc hx
  nlinarith [mul_nonneg (sub_nonneg.2 hA) hy]

section System

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {ε c β C' a b C₀ : ℝ} {p : I × Site → Space} {ρ : I × Site → X} {κ : I → ℝ} {q : ℝ → X → I × Site → ℝ} {qb : X → I × Site → ℝ≥0∞} {Gb : I → Site → ℝ≥0∞}
  {m : I → ℝ → Field → Site → ℝ} {cv : I → ℝ → Field → Site → Site → ℝ} {G : ℝ → I → Site → ℝ≥0∞} {Q : ℝ → Space → I × Site → ℝ}

/-- **The comparison.** -/
private theorem path_le (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hc : 0 < c) (hβ : β = alphaExp ε + 1 / 100) (ha : 0 < a)
    {U M : ℝ → X → ℝ} {h : X → ℝ} (hU : B.IsPath a b M h U) {r : ℝ} (hr : r ∈ Icc a b) {v : Space → ℝ} (hv : Slow c b v) (hh : ∀ x, |h x| ≤ v (B.pos x)) {D : ℝ≥0∞} {z₀ : Space}
    (hM : ∀ u ∈ Icc r b, ∀ x, ENNReal.ofReal |M u x| ≤ D * ENNReal.ofReal (u ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) * (1 + c * ‖B.pos x - z₀‖ / u))) :
    ∀ u ∈ Icc r b, ∀ x, ENNReal.ofReal |U u x| ≤ ENNReal.ofReal ((b / u) ^ β * v (B.pos x)) + 4 * D * ENNReal.ofReal (u ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) * (1 + c * ‖B.pos x - z₀‖ / u)) := by
  have hUr : Regular (fun x => 1 + ‖B.pos x‖) a b U := ⟨hU.growth, hU.continuousOn⟩
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
  have hβ0 : 0 < β := by rw [hβ]; unfold alphaExp; linarith [hε.1]
  obtain ⟨A, hA⟩ := hU.growth
  refine le_of_two_terms (fun u hu => H.rate_pos u (hsub hu)) hc hβ0 (ha.trans_le hr.1) (by rw [hβ]; unfold alphaExp; linarith [hε.2]) (e := fun u x => ENNReal.ofReal |U u x|)
    (fun u hu x => ENNReal.ofReal_le_ofReal (hA u (hsub hu) x)) hv fun u hu x => ?_
  have hu' := hsub hu
  have e : U u x = (h x + M u x) + ∫ w in u..b, ∑' j : I × Site, q w x j * (κ j.1 * m j.1 w (lawSource ρ κ j.1 (U w)) j.2) := by
    rw [hU.eq u hu' x, add_right_comm]
    congr 1
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le hu.2] at hw
    exact H.drift_eq hc ha hUr ⟨hu'.1.trans hw.1, hw.2⟩ x
  refine ((H.isCoeff_drift hUr).solution_le (d := fun u x => h x + M u x) hu' x e).trans (add_le_add ?_ le_rfl)
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (hh x)) (hM u hu x)))

/-- **The derivatives of the path**, for one sample of the noise. -/
theorem IsSystem.path_jets (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hC₀ : 0 ≤ C₀) (hC' : 0 < C') (hc : 0 < c) (hc1 : c ≤ 1) (hβ : β = alphaExp ε + 1 / 100) (ha : 0 < a)
    {E : (X → ℝ) → Space → ℝ} {D ϱ : ℝ} (hE : IsExt B.pos E D ϱ) (hD : 0 ≤ D) (hϱ : ϱ ≤ 6 * a) {f : Space → ℝ} (hf : IsC2Source f) {U M : ℝ → X → ℝ} (hU : B.IsPath a b M (pointSource ε b B.pos f) U)
    {r : ℝ} (hr : r ∈ Icc a b) (hMe : ContDiff ℝ 2 (E (M r))) {T : ℝ≥0∞} (hT : T ≠ ⊤) {b' : Space}
    (hT1 : ∀ v ∈ Icc r b, ∀ x, ENNReal.ofReal |M v x| ≤ T * ENNReal.ofReal (16 * r ^ (-(1 / 100) : ℝ) * (v ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) * (1 + ‖B.pos x - r • b'‖ / v))))
    (hT2 : ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun z => r ^ ((3 + alphaExp ε) / 2) * E (M r) (r • z)) z‖ ≤ T * ENNReal.ofReal (1 + ‖z - b'‖)) (a₀ : Space) :
    ContDiff ℝ 2 (fun z => r ^ ((3 + alphaExp ε) / 2) * E (U r) (r • z)) ∧ ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun z => r ^ ((3 + alphaExp ε) / 2) * E (U r) (r • z)) z‖ ≤
      (ENNReal.ofReal (D * (63 * (C' + 1) / c) * ((r / b) ^ pathExponent ε * c2Amplitude f a₀ * (1 + ‖(r / b) • b' - a₀‖))) + ENNReal.ofReal (D * (448 * C' / c) + 1) * T) * ENNReal.ofReal (1 + ‖z - b'‖) := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb0 : 0 < b := hr0.trans_le hr.2
  have hβ1 : 1 ≤ β := by rw [hβ]; unfold alphaExp; linarith [hε.1]
  have hβ0 : 0 < β := one_pos.trans_le hβ1
  have hUr : Regular (fun x => 1 + ‖B.pos x‖) a b U := ⟨hU.growth, hU.continuousOn⟩
  lift T to NNReal using hT
  obtain ⟨hp1, hp2⟩ := powers (ε := ε) hr0 hb0
  rw [← hβ] at hp1
  set s := (3 + alphaExp ε) / 2 with hs
  set γ := s - 1 / 100 with hγ
  have hγ1 : 1 ≤ γ := by rw [hγ, hs]; unfold alphaExp; linarith [hε.1]
  set N := c2Amplitude f a₀ with hN
  have hN0 : 0 ≤ N := c2Amplitude_nonneg f a₀
  have hbs : 0 < b ^ (-s) := Real.rpow_pos_of_pos hb0 _
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr0 _
  have hbr1 : 1 ≤ b / r := (one_le_div hr0).2 hr.2
  -- the bound of `f^R`
  set v : Space → ℝ := fun z => b ^ (-s) * (9 * N / c) * (1 + c * ‖z - b • a₀‖ / b) with hv
  have hvs : Slow c b v := (slow_one_add hc.le hb0 (b • a₀)).const_mul (by positivity)
  have hdist {t : ℝ} (ht : 0 < t) (z w : Space) : ‖t⁻¹ • z - w‖ = ‖z - t • w‖ / t := by
    have : t⁻¹ • z - w = t⁻¹ • (z - t • w) := by rw [smul_sub, inv_smul_smul₀ ht.ne']
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_eq_div]
  have hweight (t : ℝ) (ht : 0 ≤ t) : 1 + t ≤ c⁻¹ * (1 + c * t) := by
    have h1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
    have h2 : c⁻¹ * (1 + c * t) = c⁻¹ + t := by field_simp
    linarith
  have hfv {k : ℕ} (hk : k ≤ 2) (z : Space) : b ^ (-s) * ‖iteratedFDeriv ℝ k f (b⁻¹ • z)‖ ≤ v z := by
    have h1 := jet_le_c2Amplitude hf a₀ hk (b⁻¹ • z)
    rw [hdist hb0] at h1
    have h2 := hweight (‖z - b • a₀‖ / b) (by positivity)
    calc _ ≤ b ^ (-s) * (9 * (N * (c⁻¹ * (1 + c * (‖z - b • a₀‖ / b))))) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by rw [hv]; ring
  have hdata (x : X) : |pointSource ε b B.pos f x| ≤ v (B.pos x) := by
    have h1 := hfv (k := 0) (by norm_num) (B.pos x)
    rw [pointSource, abs_mul, ← hs, abs_of_pos hbs]
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  -- the comparison
  set dN : ℝ := 16 / c * T * r ^ (-(1 / 100) : ℝ) with hdN
  have hdN0 : 0 ≤ dN := by positivity
  have hM' : ∀ u ∈ Icc r b, ∀ x, ENNReal.ofReal |M u x| ≤ ENNReal.ofReal dN * ENNReal.ofReal (u ^ (-γ) * (1 + c * ‖B.pos x - r • b'‖ / u)) := by
    intro u hu x
    have hu0 := hr0.trans_le hu.1
    refine (hT1 u hu x).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul T.coe_nonneg, ← ENNReal.ofReal_mul hdN0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hweight (‖B.pos x - r • b'‖ / u) (by positivity)
    calc _ ≤ T * (16 * r ^ (-(1 / 100) : ℝ) * (u ^ (-γ) * (c⁻¹ * (1 + c * (‖B.pos x - r • b'‖ / u))))) := by gcongr
      _ = _ := by rw [hdN]; ring
  have hbound := path_le H hε hc hβ ha hU hr hvs hdata hM'
  -- the smooth part
  have hF := H.isCoeff_drift hUr
  obtain ⟨S, hS, hS1, hS2⟩ := H.exists_smooth hε hC₀ hC'.le hc ha hUr hF hr
  let W : Space → ℝ := fun z => S z + b ^ (-s) * f (b⁻¹ • z)
  have hfb : ContDiff ℝ 2 fun z => f (b⁻¹ • z) := hf.1.comp (contDiff_id.const_smul b⁻¹)
  have hfb' : ContDiff ℝ 2 fun z => b ^ (-s) * f (b⁻¹ • z) := contDiff_const.mul hfb
  have hW : ContDiff ℝ 2 W := hS.add hfb'
  have hUW : U r = fun x => W (B.pos x) + M r x := by
    funext x
    rw [hU.eq r hr x]
    simp only [W, hS1 x, pointSource, ← hs]
    have e : ∫ u in r..b, B.drift u (U u) x / u = ∫ u in r..b, ∑' j : I × Site, q u x j * (κ j.1 * m j.1 u (lawSource ρ κ j.1 (U u)) j.2) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le hr.2] at hw
      exact H.drift_eq hc ha hUr ⟨hr.1.trans hw.1, hw.2⟩ x
    rw [e]
    ring
  let J : Space → ℝ := fun ξ => (C' + 1) * ((b / r) ^ β * v ξ) + 4 * dN * (C' * (r ^ (-γ) * (1 + c * ‖ξ - r • b'‖ / r)))
  have hjW (ξ : Space) (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k W ξ‖ ≤ r⁻¹ ^ k * J ξ := by
    have h0 : 0 ≤ v ξ := hvs.nonneg ξ
    have h1 := lintegral_two_terms H.rate' hC'.le hc hβ0 ha (γ := γ) (by linarith) (e := fun u y => ENNReal.ofReal |U u (ρ y)|) hvs (D := 4 * ENNReal.ofReal dN) (z₀ := r • b') hr (fun u hu y => by
      rw [← H.pos y]
      exact hbound u hu _) ξ
    have h2 := (hS2 k hk ξ).trans (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 : ‖iteratedFDeriv ℝ k (fun z => b ^ (-s) * f (b⁻¹ • z)) ξ‖ ≤ r⁻¹ ^ k * ((b / r) ^ β * v ξ) := by
      have e : (fun z => b ^ (-s) * f (b⁻¹ • z)) = b ^ (-s) • fun z => f (b⁻¹ • z) := rfl
      rw [e, iteratedFDeriv_const_smul_apply (hfb.of_le (by exact_mod_cast hk)).contDiffAt, iteratedFDeriv_comp_const_smul b⁻¹ (hf.1.of_le (by exact_mod_cast hk)), norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hbs.le,
        Real.norm_of_nonneg (inv_nonneg.2 hb0.le), mul_left_comm]
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr0 hr.2) k) ((hfv hk ξ).trans (le_mul_of_one_le_left h0 (Real.one_le_rpow hbr1 hβ0.le))) (by positivity) (by positivity)
    have e : W = S + fun z => b ^ (-s) * f (b⁻¹ • z) := rfl
    rw [e, iteratedFDeriv_add_apply (hS.of_le (by exact_mod_cast hk)).contDiffAt (hfb'.of_le (by exact_mod_cast hk)).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : C' / β * ((b / r) ^ β * v ξ) ≤ C' * ((b / r) ^ β * v ξ) := mul_le_mul_of_nonneg_right (div_le_self hC'.le hβ1) (by positivity)
    have h5 : C' / γ * (r ^ (-γ) * (1 + c * ‖ξ - r • b'‖ / r)) ≤ C' * (r ^ (-γ) * (1 + c * ‖ξ - r • b'‖ / r)) := mul_le_mul_of_nonneg_right (div_le_self hC'.le hγ1) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * dN)
    simp only [J]
    linarith
  -- the extension
  have hEU : (fun z => r ^ s * E (U r) (r • z)) = fun z => r ^ s * E (fun x => W (B.pos x)) (r • z) + r ^ s * E (M r) (r • z) := by
    funext z
    rw [hUW, hE.add, mul_add]
  have hEW := hE.contDiff W hW
  have hc2 : ContDiff ℝ 2 fun z => r ^ s * E (fun x => W (B.pos x)) (r • z) := contDiff_const.mul (hEW.comp (contDiff_id.const_smul r))
  have hc3 : ContDiff ℝ 2 fun z => r ^ s * E (M r) (r • z) := contDiff_const.mul (hMe.comp (contDiff_id.const_smul r))
  rw [hEU]
  refine ⟨hc2.add hc3, fun k hk z => ?_⟩
  -- the bound at one point
  set w := 1 + ‖z - b'‖ with hw
  have hw1 : 1 ≤ w := by rw [hw]; linarith [norm_nonneg (z - b')]
  set y := 1 + ‖(r / b) • b' - a₀‖ with hy
  have hy1 : 1 ≤ y := by rw [hy]; linarith [norm_nonneg ((r / b) • b' - a₀)]
  have hrb1 : r / b ≤ 1 := (div_le_one hb0).2 hr.2
  set J₀ := (C' + 1) * ((b / r) ^ β * (b ^ (-s) * (9 * N / c) * (7 * (y * w)))) + 4 * dN * (C' * (r ^ (-γ) * (7 * w))) with hJ₀
  have hJ (ξ : Space) (hξ : ‖ξ - r • z‖ ≤ ϱ) : J ξ ≤ J₀ := by
    have h6 : ‖ξ - r • z‖ ≤ 6 * r := hξ.trans (hϱ.trans (by linarith [hr.1]))
    have h7 : ‖ξ - r • b'‖ / r ≤ 7 + ‖z - b'‖ - 1 := by
      rw [div_le_iff₀ hr0]
      have h8 := norm_sub_le_norm_sub_add_norm_sub ξ (r • z) (r • b')
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le] at h8
      linarith
    have h9 : ‖ξ - b • a₀‖ / b ≤ 7 + ‖(r / b) • z - a₀‖ - 1 := by
      have h10 := norm_sub_le_norm_sub_add_norm_sub ξ (r • z) (b • a₀)
      have e : r • z - b • a₀ = b • ((r / b) • z - a₀) := by rw [smul_sub, smul_smul, mul_div_cancel₀ _ hb0.ne']
      rw [e, norm_smul, Real.norm_of_nonneg hb0.le] at h10
      rw [div_le_iff₀ hb0]
      linarith [hr.2]
    have h11 : 1 + ‖(r / b) • z - a₀‖ ≤ y * w := by
      have h12 := norm_sub_le_norm_sub_add_norm_sub ((r / b) • z) ((r / b) • b') a₀
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h12
      have h13 := mul_le_mul_of_nonneg_right hrb1 (norm_nonneg (z - b'))
      rw [hy, hw]
      nlinarith [mul_nonneg (norm_nonneg ((r / b) • b' - a₀)) (norm_nonneg (z - b'))]
    have h14 := one_add_mul_le (by norm_num) (by positivity) h7 (norm_nonneg _) hc1
    have h15 := (one_add_mul_le (by norm_num) (by positivity) h9 (norm_nonneg _) hc1).trans (mul_le_mul_of_nonneg_left h11 (by norm_num : (0 : ℝ) ≤ 7))
    rw [← mul_div_assoc] at h14 h15
    simp only [J, hJ₀, hv]
    gcongr
  have hj1 : HasJet (r ^ s * (D * J₀)) (fun z => r ^ s * E (fun x => W (B.pos x)) (r • z)) z := by
    refine hasJet_scale hEW hr0 hrs.le fun k hk => ?_
    refine (hE.jet W hW k hk (r • z) (r⁻¹ ^ k * J₀) fun ξ hξ => (hjW ξ k hk).trans (mul_le_mul_of_nonneg_left (hJ ξ hξ) (by positivity))).trans_eq ?_
    ring
  have hj2 : HasJet (T * w) (fun z => r ^ s * E (M r) (r • z)) z := fun k hk => by
    have h1 := hT2 k hk z
    rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul T.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hθ0 : 0 ≤ (r / b) ^ pathExponent ε := Real.rpow_nonneg (by positivity) _
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((hasJet_add hc2 hc3 hj1 hj2 k hk).trans_eq ?_)
  have e1 : r ^ s * (D * J₀) = D * ((C' + 1) * (r ^ s * b ^ (-s) * (b / r) ^ β * ((9 * N / c) * (7 * (y * w)))) + 4 * (16 / c * T * (C' * (r ^ s * r ^ (-(1 / 100) : ℝ) * r ^ (-γ) * (7 * w))))) := by
    rw [hJ₀, hdN]
    ring
  rw [e1, hp1, hp2]
  ring

end System

end Phi44Eps.Proofs.BackPath
