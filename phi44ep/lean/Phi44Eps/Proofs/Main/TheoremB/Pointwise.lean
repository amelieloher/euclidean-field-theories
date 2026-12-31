module

public import Phi44Eps.Proofs.Main.TheoremB.Increment
import Phi44Eps.Proofs.Main.TheoremB.PowerBounds
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S8.Profile.Moments
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment

/-! Removal of the cutoff in the two-point estimate, lines 2633–2665. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.TheoremB

open Comparison Present

private theorem ratio_inverse_power {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (p : ℝ) :
    (L / r) ^ p = (r / L) ^ (-p) := by
  rw [Real.rpow_neg (div_nonneg hr.le hL.le), ← Real.inv_rpow (div_nonneg hr.le hL.le), inv_div]

private theorem decay_weight {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    (1 + L / r) ^ (-(4 : ℝ)) ≤ (r / L) ^ (4 : ℝ) ∧ (1 + L / r) ^ (-(4 : ℝ)) ≤ 1 := by
  have h := div_pos hL hr
  constructor
  · rw [show (r / L) ^ (4 : ℝ) = (L / r) ^ (-(4 : ℝ)) by simpa only [neg_neg] using (ratio_inverse_power hr hL (-4)).symm]
    exact Real.rpow_le_rpow_of_nonpos h (by linarith) (by norm_num)
  · rw [← Real.one_rpow (-(4 : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos one_pos (by linarith [h.le]) (by norm_num)

/-- Weighted comparison error appearing in the first term of line 2644. -/
private theorem first_short {a L r r₀ gr gL : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ r) (h : r ≤ L)
    (ha : 3 / 2 ≤ a) (hg : 0 ≤ gL)
    (hgr : gr ≤ (L / r) ^ (1 / 8 : ℝ) * gL) (_hgr0 : 0 ≤ gr) :
    r ^ (a - 3) * (gr + (r / r₀) ^ (-(1 / 4 : ℝ))) * (1 + L / r) ^ (-(4 : ℝ)) ≤
      L ^ (a - 3) * (gL + (L / r₀) ^ (-(1 / 4 : ℝ))) * (r / L) := by
  have hr := hr₀.trans_le hR
  have hL := hr.trans_le h
  have ht := div_pos hr hL
  have ht1 := (div_le_one hL).2 h
  let E := (L / r₀) ^ (-(1 / 4 : ℝ))
  have he : (r / r₀) ^ (-(1 / 4 : ℝ)) = E * (r / L) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.mul_rpow (div_nonneg hL.le hr₀.le) ht.le]
    congr 1
    field_simp
  have hgr' : gr ≤ gL * (r / L) ^ (-(1 / 4 : ℝ)) := by
    rw [ratio_inverse_power hr hL] at hgr
    refine hgr.trans ?_
    rw [mul_comm gL]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num : -(1 / 4 : ℝ) ≤ -(1 / 8 : ℝ))) hg
  have hG : gr + (r / r₀) ^ (-(1 / 4 : ℝ)) ≤ (gL + E) * (r / L) ^ (-(1 / 4 : ℝ)) := by
    rw [he, add_mul]
    exact add_le_add hgr' le_rfl
  calc _ ≤ r ^ (a - 3) * ((gL + E) * (r / L) ^ (-(1 / 4 : ℝ))) * (r / L) ^ (4 : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hr.le _)) (decay_weight hr hL).1 (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = L ^ (a - 3) * (gL + E) * (r / L) ^ (a - 3 - 1 / 4 + 4) := by
      rw [rpow_scale hr hL (a - 3), Real.rpow_add ht, sub_eq_add_neg (a - 3), Real.rpow_add ht]
      ring
    _ ≤ _ := by
      have hpow : (r / L) ^ (a - 3 - 1 / 4 + 4) ≤ (r / L) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      rw [Real.rpow_one] at hpow
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem first_long {a L r r₀ gr gL : ℝ} (hr₀ : 0 < r₀) (hL₀ : r₀ ≤ L) (h : L ≤ r)
    (ha' : a ≤ 31 / 20) (hg : 0 ≤ gL)
    (hgr : gr ≤ (r / L) ^ (1 / 8 : ℝ) * gL) (_hgr0 : 0 ≤ gr) :
    r ^ (a - 3) * (gr + (r / r₀) ^ (-(1 / 4 : ℝ))) * (1 + L / r) ^ (-(4 : ℝ)) ≤
      L ^ (a - 3) * (gL + (L / r₀) ^ (-(1 / 4 : ℝ))) * (r / L) ^ (-(1 / 2 : ℝ)) := by
  have hL := hr₀.trans_le hL₀
  have hr := hL.trans_le h
  have ht := div_pos hr hL
  have ht1 := (one_le_div hL).2 h
  let E := (L / r₀) ^ (-(1 / 4 : ℝ))
  have he : (r / r₀) ^ (-(1 / 4 : ℝ)) ≤ E := Real.rpow_le_rpow_of_nonpos (div_pos hL hr₀) (div_le_div_of_nonneg_right h hr₀.le) (by norm_num)
  have hE : 0 ≤ E := Real.rpow_nonneg (div_nonneg hL.le hr₀.le) _
  have hG : gr + (r / r₀) ^ (-(1 / 4 : ℝ)) ≤ (gL + E) * (r / L) ^ (1 / 8 : ℝ) := by
    rw [add_mul]
    exact add_le_add (by simpa only [mul_comm] using hgr) (he.trans (le_mul_of_one_le_right hE (Real.one_le_rpow ht1 (by norm_num))))
  calc _ ≤ r ^ (a - 3) * ((gL + E) * (r / L) ^ (1 / 8 : ℝ)) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hr.le _)) (decay_weight hr hL).2 (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = L ^ (a - 3) * (gL + E) * (r / L) ^ (a - 3 + 1 / 8) := by
      rw [rpow_scale hr hL (a - 3), Real.rpow_add ht]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity)

private theorem contact_power {a L r p q : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hle : (r / L) ^ (a - 3 + p) ≤ (r / L) ^ q) :
    r ^ (-a) * r ^ (-3 : ℝ) * (r ^ (2 * a) * (r / L) ^ p) ≤ L ^ (a - 3) * (r / L) ^ q := by
  calc
    _ = r ^ (a - 3) * (r / L) ^ p := by
      rw [← Real.rpow_add hr, ← mul_assoc, ← Real.rpow_add hr]
      congr 2
      ring
    _ = L ^ (a - 3) * (r / L) ^ (a - 3 + p) := by rw [Real.rpow_add (div_pos hr hL), ← mul_assoc, ← rpow_scale hr hL]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hL.le _)

/-- The convergence of the two covariances as the cutoff goes to infinity. -/
private theorem difference_limit {ε : ℝ} {g : ℝ≥0∞} (hp : IsFlowParam ε g (criticalMass ε g)) (x : Site) :
    Tendsto (difference ε g x) atTop (𝓝 (twoPoint (criticalLaw ε g) x - greenKernel ε x)) := by
  have hε : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hlim := (freeLawLimitsMonotone ε hε g (criticalMass ε g) ⊤ hp.2.2 ENNReal.zero_lt_top).2.1
  have hq : Tendsto (fun r : ℝ => (ENNReal.ofReal r, criticalMass ε g)) atTop (𝓝[≤] (⊤ : ℝ≥0∞) ×ˢ 𝓝[≥] criticalMass ε g) :=
    (tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_ofReal_atTop, .of_forall fun _ => Set.mem_Iic.2 le_top⟩).prodMk (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, .of_forall fun _ => Set.self_mem_Ici⟩)
  have hs := (hlim 2 ![0, x]).2.comp hq
  rw [cutLawTop_top] at hs
  simp only [spinMoment_pair, Matrix.cons_val_zero, Matrix.cons_val_one, ← twoPoint_eq_pairMoment] at hs
  have ha : Tendsto (fun r : ℝ => twoPoint (criticalCutLaw ε g r 0) x) atTop (𝓝 (twoPoint (criticalLaw ε g) x)) := by
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [Function.comp_apply, criticalCutLaw, cutLawTop_ofReal ε g (criticalMass ε g) hr]
  exact ha.sub ((gaussianCutoffKernel ε hε.1 hε.2).2 x)

/-- The initial cutoff contributes an error of order `(R_*/|x|)^1/4`.
The constant here may depend on the fixed starting length (paper line 2664). -/
private theorem initial_bound {ε : ℝ} {g : ℝ≥0∞} {r₀ P X J N : ℝ} (hp : IsFlowParam ε g (criticalMass ε g))
    (hr₀ : 1 ≤ r₀) (hχ : cutSusceptibility ε g (criticalMass ε g) r₀ < ⊤)
    (hP : 0 ≤ P) (hN : 0 ≤ N) (hX : scaledChi ε g (criticalMass ε g) r₀ ≤ X)
    (hm : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂runningProfile ε g (criticalMass ε g) r₀ ≤ ENNReal.ofReal P)
    (hfree : NormLE r₀ 4 (freeWeight ε r₀) N) (hJ : (cutMass ε r₀)⁻¹ ≤ J * r₀ ^ alphaExp ε)
    (x : Site) (hx : r₀ ≤ siteNorm x) :
    siteNorm x ^ (3 - alphaExp ε) * |difference ε g x r₀| ≤ (X * (16 * (1 + P)) + J * N) * r₀ ^ 3 * (siteNorm x / r₀) ^ (-(1 / 4 : ℝ)) := by
  have hr := one_pos.trans_le hr₀
  let L := siteNorm x
  let a := alphaExp ε
  have hL := hr.trans_le hx
  have hs := (runningEquations ε g (criticalMass ε g) r₀ hp hr hχ).1
  have hn := profile_norm hr hs hP hm
  have hX0 : 0 ≤ X := (mul_nonneg (Real.rpow_nonneg hr.le _) hs.chi_pos.le).trans hX
  have hU (f : Site → ℝ) {C : ℝ} (h : NormLE r₀ 4 f C) : |f x| ≤ C * (1 + L / r₀) ^ (-(4 : ℝ)) := by
    have hb := (h.summable.le_tsum x fun y _ => mul_nonneg (abs_nonneg _) (wt_pos hr 4 y).le).trans h.le
    rw [wt, ← Real.rpow_natCast] at hb
    norm_num only [Nat.cast_ofNat] at hb
    change |f x| * (1 + L / r₀) ^ (4 : ℝ) ≤ C at hb
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).2 hb
  have h1 := hU _ hn
  have h2 := hU _ hfree
  have hscale : cutChi ε g (criticalMass ε g) r₀ ≤ X * r₀ ^ a := by
    calc
      cutChi ε g (criticalMass ε g) r₀ = scaledChi ε g (criticalMass ε g) r₀ * r₀ ^ a := by
        rw [scaledChi, mul_right_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hr.le _)
  have hmass := Cutoff.cutMass_pos hp.1 (hp.2.1.trans (by norm_num)) hr
  have hG : 0 ≤ J := nonneg_of_mul_nonneg_left ((inv_nonneg.2 hmass.le).trans hJ) (Real.rpow_pos_of_pos hr a)
  have hU' : |twoPoint (criticalCutLaw ε g r₀ 0) x| ≤ (X * r₀ ^ a) * (16 * (1 + P) * (1 + L / r₀) ^ (-(4 : ℝ))) := by
    have he : twoPoint (criticalCutLaw ε g r₀ 0) x = cutChi ε g (criticalMass ε g) r₀ * profileWeight ε g (criticalMass ε g) r₀ x := by
      rw [profileWeight, mul_div_cancel₀ _ hs.chi_pos.ne']
    rw [he, abs_mul, abs_of_pos hs.chi_pos]
    exact mul_le_mul hscale (by norm_num at h1 ⊢; exact h1) (abs_nonneg _) (by positivity)
  have hV' : |gaussianCutKernel ε r₀ x| ≤ (J * r₀ ^ a) * (N * (1 + L / r₀) ^ (-(4 : ℝ))) := by
    have he : gaussianCutKernel ε r₀ x = (cutMass ε r₀)⁻¹ * freeWeight ε r₀ x := by rw [freeWeight, ← mul_assoc, inv_mul_cancel₀ hmass.ne', one_mul]
    rw [he, abs_mul, abs_of_nonneg (inv_nonneg.2 hmass.le)]
    exact mul_le_mul hJ h2 (abs_nonneg _) (by positivity)
  let C := X * (16 * (1 + P)) + J * N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hshort := (decay_weight hr hL).1
  calc _ ≤ L ^ (3 - a) * (|twoPoint (criticalCutLaw ε g r₀ 0) x| + |gaussianCutKernel ε r₀ x|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg hL.le _)
    _ ≤ L ^ (3 - a) * ((X * r₀ ^ a) * (16 * (1 + P) * (1 + L / r₀) ^ (-(4 : ℝ))) + (J * r₀ ^ a) * (N * (1 + L / r₀) ^ (-(4 : ℝ)))) := mul_le_mul_of_nonneg_left (add_le_add hU' hV') (Real.rpow_nonneg hL.le _)
    _ = C * L ^ (3 - a) * r₀ ^ a * (1 + L / r₀) ^ (-(4 : ℝ)) := by dsimp [C]; ring
    _ ≤ C * L ^ (3 - a) * r₀ ^ a * (r₀ / L) ^ (4 : ℝ) := mul_le_mul_of_nonneg_left hshort (by positivity)
    _ = C * r₀ ^ 3 * (L / r₀) ^ (-1 - a) := by
      rw [rpow_scale hL hr (3 - a), ratio_inverse_power hL hr 4]
      have he : r₀ ^ (3 - a) * r₀ ^ a = r₀ ^ 3 := by
        rw [← Real.rpow_add hr, sub_add_cancel, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      calc _ = C * (r₀ ^ (3 - a) * r₀ ^ a) * ((L / r₀) ^ (3 - a) * (L / r₀) ^ (-4 : ℝ)) := by ring
        _ = _ := by rw [he, ← Real.rpow_add (div_pos hL hr)]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).2 hx) (by linarith [(alphaExp_bounds hp).1])) (by positivity)

/-- The estimate e.thm.B, under the bounds on the critical trajectory from Sections 7 and 8. -/
theorem exists_pointwise_bound {P M X C : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hX : 0 ≤ X) (hC : 0 ≤ C)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) : ∃ A > (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞), IsFlowParam ε g (criticalMass ε g) →
    (∀ r ≥ r₀, cutSusceptibility ε g (criticalMass ε g) r < ⊤ ∧ scaledChi ε g (criticalMass ε g) r ≤ X ∧
      alphaExp ε * runningMass ε g (criticalMass ε g) r ≤ 7 / 4 ∧
      (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂runningProfile ε g (criticalMass ε g) r ≤ ENNReal.ofReal P) ∧
      (∫⁻ z, ENNReal.ofReal (1 + pairDistSum 4 z) ∂runningShape ε g (criticalMass ε g) r 2 ≤ ENNReal.ofReal (M * runningCoupling ε g (criticalMass ε g) r))) →
    (∀ r R : ℝ, r₀ ≤ r → r ≤ R → runningCoupling ε g (criticalMass ε g) r ≤ (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g (criticalMass ε g) R ∧
      runningCoupling ε g (criticalMass ε g) R ≤ (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g (criticalMass ε g) r) →
    (∀ r ≥ r₀, ∀ x : Site, |siteConv (smoothingKernel r) (fun y =>
      siteConvPow (fun z => cutMass ε r * twoPoint (criticalCutLaw ε g r 0) z) 2 y -
      siteConvPow (fun z => cutMass ε r * gaussianCutKernel ε r z) 2 y) x| ≤
        C * (runningCoupling ε g (criticalMass ε g) r + (r / r₀) ^ (-(1 / 4 : ℝ))) * r ^ (-3 : ℝ) * (1 + siteNorm x / r) ^ (-(4 : ℝ))) →
    ∀ x : Site, r₀ ≤ siteNorm x →
      siteNorm x ^ (3 - alphaExp ε) * |twoPoint (criticalLaw ε g) x - greenKernel ε x| ≤
        A * (runningCoupling ε g (criticalMass ε g) (siteNorm x) + (siteNorm x / r₀) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨B, hB, hMarginal⟩ := exists_marginal_bound (X := X) hP hM
  obtain ⟨J, hJ, hmass⟩ := exists_mass_bounds
  obtain ⟨D, hD, hker⟩ := exists_scaledKernel_bound
  obtain ⟨N, hN, hfree⟩ := exists_free_norm 4
  let Q := J * C + J * D * (B * r₀ ^ 3 + B)
  let A := 3 * Q + (X * (16 * (1 + P)) + J * N) * r₀ ^ 3 + 1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, fun ε g hp H slow comp x hx => ?_⟩
  let a := alphaExp ε
  let L := siteNorm x
  let G := runningCoupling ε g (criticalMass ε g)
  let E := (L / r₀) ^ (-(1 / 4 : ℝ))
  let Z := L ^ (a - 3) * (G L + E)
  have hr₀0 := one_pos.trans_le hr₀
  have hL := hr₀0.trans_le hx
  have hg (r : ℝ) (hr : r₀ ≤ r) : 0 < G r := (runningEquations ε g (criticalMass ε g) r hp (hr₀0.trans_le hr) (H r hr).1).1.coupling_pos
  have hGL := hg L hx
  have ha := alphaExp_bounds hp
  have hZ : 0 ≤ Z := by dsimp [Z, E]; positivity
  obtain ⟨hshort, hlong⟩ := hMarginal ε g (criticalMass ε g) r₀ hp hr₀ H slow x hx
  have hK (r : ℝ) (hr : r₀ ≤ r) (v : Site) : smoothingKernel r v ≤ D * r ^ (-3 : ℝ) := by
    have hrp := hr₀0.trans_le hr
    rw [Real.rpow_neg hrp.le, show r ^ (3 : ℝ) = r ^ (3 : ℕ) from Real.rpow_natCast r 3, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hrp _), mul_comm]
    exact hker r (hr₀.trans hr) v
  have hdiff (r : ℝ) (hr : r₀ ≤ r) : ∃ d, HasDerivAt (difference ε g x) (r⁻¹ * d) r ∧
      |d| ≤ J * C * (r ^ (a - 3) * (G r + (r / r₀) ^ (-(1 / 4 : ℝ))) * (1 + L / r) ^ (-(4 : ℝ))) +
        J * D * (r ^ (-a) * r ^ (-3 : ℝ) * psi ε g (criticalMass ε g) x r) := by
    have hrp := hr₀0.trans_le hr
    obtain ⟨hm1, hm2⟩ := hmass ε hp.1 hp.2.1 r hrp
    obtain ⟨d, hd, hb⟩ := cutDeriv_bound hp hrp (H r hr).1 x (hK r hr) (comp r hr x)
    refine ⟨d, hd, hb.trans ?_⟩
    have hP' : 0 ≤ C * (G r + (r / r₀) ^ (-(1 / 4 : ℝ))) * r ^ (-3 : ℝ) * (1 + L / r) ^ (-(4 : ℝ)) := by
      have hg0 := (hg r hr).le
      positivity
    have hD' : 0 ≤ D * r ^ (-3 : ℝ) * psi ε g (criticalMass ε g) x r := mul_nonneg (by positivity) (psi_nonneg x)
    calc
      _ ≤ (J * r ^ a) * (C * (G r + (r / r₀) ^ (-(1 / 4 : ℝ))) * r ^ (-3 : ℝ) * (1 + L / r) ^ (-(4 : ℝ))) +
          (J * r ^ (-a)) * (D * r ^ (-3 : ℝ) * psi ε g (criticalMass ε g) x r) := by
        rw [mul_assoc (alphaExp ε * cutMass ε r / 2)]
        exact add_le_add (mul_le_mul_of_nonneg_right hm1 hP') (mul_le_mul_of_nonneg_right hm2 hD')
      _ = _ := by
        rw [show a - 3 = a + (-3 : ℝ) by ring, Real.rpow_add hrp]
        ring
  have hcontact (r p q : ℝ) (hr : r₀ ≤ r) (hpq : (r / L) ^ (a - 3 + p) ≤ (r / L) ^ q)
      (hb : psi ε g (criticalMass ε g) x r ≤ (B * r₀ ^ 3 + B) * G L * r ^ (2 * a) * (r / L) ^ p) :
      r ^ (-a) * r ^ (-3 : ℝ) * psi ε g (criticalMass ε g) x r ≤ (B * r₀ ^ 3 + B) * Z * (r / L) ^ q := by
    have hrp := hr₀0.trans_le hr
    calc _ ≤ r ^ (-a) * r ^ (-3 : ℝ) * ((B * r₀ ^ 3 + B) * G L * r ^ (2 * a) * (r / L) ^ p) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (B * r₀ ^ 3 + B) * G L * (r ^ (-a) * r ^ (-3 : ℝ) * (r ^ (2 * a) * (r / L) ^ p)) := by ring
      _ ≤ (B * r₀ ^ 3 + B) * G L * (L ^ (a - 3) * (r / L) ^ q) := mul_le_mul_of_nonneg_left (contact_power hrp hL hpq) (by positivity)
      _ = (B * r₀ ^ 3 + B) * (L ^ (a - 3) * G L * (r / L) ^ q) := by ring
      _ ≤ _ := by
        rw [mul_assoc (B * r₀ ^ 3 + B) Z]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hL.le hr₀0.le) _)) (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg (div_nonneg hrp.le hL.le) _)) (by positivity)
  have h1 (r : ℝ) (hr : r ∈ Icc r₀ L) : ∃ d, HasDerivAt (difference ε g x) (r⁻¹ * d) r ∧ |d| ≤ Q * Z * (r / L) := by
    obtain ⟨d, hd, hb⟩ := hdiff r hr.1
    have hrp := hr₀0.trans_le hr.1
    have hF := first_short hr₀0 hr.1 hr.2 ha.1 hGL.le (slow r L hr.1 hr.2).1 (hg r hr.1).le
    have hpow : (r / L) ^ (a - 3 + 3) ≤ (r / L) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (div_pos hrp hL) ((div_le_one hL).2 hr.2) (by linarith [ha.1])
    have hpsi : psi ε g (criticalMass ε g) x r ≤ (B * r₀ ^ 3 + B) * G L * r ^ (2 * a) * (r / L) ^ (3 : ℝ) :=
      (hshort r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hGL.le) (Real.rpow_nonneg hrp.le _)) (Real.rpow_nonneg (by positivity) _))
    have hT := hcontact r 3 1 hr.1 hpow hpsi
    rw [Real.rpow_one] at hT
    refine ⟨d, hd, hb.trans ?_⟩
    calc _ ≤ J * C * (Z * (r / L)) + J * D * ((B * r₀ ^ 3 + B) * Z * (r / L)) := add_le_add (mul_le_mul_of_nonneg_left hF (by positivity)) (mul_le_mul_of_nonneg_left hT (by positivity))
      _ = _ := by dsimp [Q]; ring
  have h2 (r : ℝ) (hr : L ≤ r) : ∃ d, HasDerivAt (difference ε g x) (r⁻¹ * d) r ∧ |d| ≤ Q * Z * (r / L) ^ (-(1 / 2 : ℝ)) := by
    obtain ⟨d, hd, hb⟩ := hdiff r (hx.trans hr)
    have hrp := hL.trans_le hr
    have hF := first_long hr₀0 hx hr ha.2 hGL.le (slow L r hx hr).2 (hg r (hx.trans hr)).le
    have hpow : (r / L) ^ (a - 3 + 3 / 4) ≤ (r / L) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ((one_le_div hL).2 hr) (by linarith [ha.2])
    have hT := hcontact r (3 / 4) (-(1 / 2)) (hx.trans hr) hpow (hlong r hr)
    refine ⟨d, hd, hb.trans ?_⟩
    calc _ ≤ J * C * (Z * (r / L) ^ (-(1 / 2 : ℝ))) + J * D * ((B * r₀ ^ 3 + B) * Z * (r / L) ^ (-(1 / 2 : ℝ))) := add_le_add (mul_le_mul_of_nonneg_left hF (by positivity)) (mul_le_mul_of_nonneg_left hT (by positivity))
      _ = _ := by dsimp [Q]; ring
  have hinc := increment_to_limit (mul_nonneg hQ hZ) hr₀0 hx (difference_limit hp x) h1 h2
  have hJ' : (cutMass ε r₀)⁻¹ ≤ J * r₀ ^ a := by
    have hm := (hmass ε hp.1 hp.2.1 r₀ hr₀0).1
    have hmass' := Cutoff.cutMass_pos hp.1 (hp.2.1.trans (by norm_num)) hr₀0
    calc _ ≤ alphaExp ε * (cutMass ε r₀)⁻¹ := le_mul_of_one_le_left (inv_nonneg.2 hmass'.le) (by linarith [ha.1])
      _ ≤ _ := hm
  have hinit := initial_bound hp hr₀ (H r₀ le_rfl).1 hP hN (H r₀ le_rfl).2.1 (H r₀ le_rfl).2.2.2.1 (hfree ε hp.1 (hp.2.1.trans (by norm_num)) r₀ hr₀) hJ' x hx
  let v := twoPoint (criticalLaw ε g) x - greenKernel ε x
  have hsum : |v| ≤ |v - difference ε g x r₀| + |difference ε g x r₀| := by
    simpa only [sub_add_cancel] using abs_add_le (v - difference ε g x r₀) (difference ε g x r₀)
  have he : L ^ (3 - a) * Z = G L + E := by
    dsimp [Z]
    rw [← mul_assoc, ← Real.rpow_add hL, show 3 - a + (a - 3) = 0 by ring, Real.rpow_zero, one_mul]
  calc _ ≤ L ^ (3 - a) * (|v - difference ε g x r₀| + |difference ε g x r₀|) := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hL.le _)
    _ ≤ L ^ (3 - a) * (3 * (Q * Z)) + (X * (16 * (1 + P)) + J * N) * r₀ ^ 3 * E := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg hL.le _)) hinit
    _ = 3 * Q * (G L + E) + (X * (16 * (1 + P)) + J * N) * r₀ ^ 3 * E := by rw [← he]; ring
    _ ≤ _ := by dsimp [A]; nlinarith [mul_nonneg (show 0 ≤ (X * (16 * (1 + P)) + J * N) * r₀ ^ 3 by positivity) hGL.le, show 0 ≤ E by positivity]

end Phi44Eps.Proofs.TheoremB
