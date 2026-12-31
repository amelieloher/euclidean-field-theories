module

public import Phi44Eps.Proofs.Main.TheoremB.Marginal
import Phi44Eps.Proofs.Main.TheoremB.PowerBounds
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S8.Profile.Kernel

/-! Bounds on the marginal at short and long lengths (paper, lines 2655–2658). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.TheoremB

open Present Comparison

variable {ε : ℝ} {g : ℝ≥0∞} {lam r₀ : ℝ}

/-- Write a power at the length `r` in terms of the observation length `L`. -/
theorem rpow_scale {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (p : ℝ) :
    r ^ p = L ^ p * (r / L) ^ p := by
  rw [← Real.mul_rpow hL.le (div_nonneg hr.le hL.le)]
  congr 1
  field_simp

private theorem weight_inv_short {r : ℝ} (hr : 0 < r) (x : Site) (hx : 0 < siteNorm x) :
    (wt r 4 x)⁻¹ ≤ (r / siteNorm x) ^ (4 : ℝ) := by
  have h : (siteNorm x / r) ^ 4 ≤ wt r 4 x := by
    apply pow_le_pow_left₀ (div_nonneg hx.le hr.le)
    linarith
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have he : (r / siteNorm x) ^ 4 = ((siteNorm x / r) ^ 4)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [he]
  exact inv_anti₀ (pow_pos (div_pos hx hr) _) h

private theorem weight_inv_long {r : ℝ} (hr : 0 < r) (x : Site) : (wt r 4 x)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_wt hr 4 x)

/-- A uniform derivative bound for the marginal, in the unscaled units of line 2651. -/
theorem exists_marginal_bound {P M X : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) :
    ∃ B > (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam r₀ : ℝ), IsFlowParam ε g lam → 1 ≤ r₀ →
    (∀ r ≥ r₀, cutSusceptibility ε g lam r < ⊤ ∧ scaledChi ε g lam r ≤ X ∧
      alphaExp ε * runningMass ε g lam r ≤ 7 / 4 ∧
      (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂runningProfile ε g lam r ≤ ENNReal.ofReal P) ∧
      (∫⁻ z, ENNReal.ofReal (1 + pairDistSum 4 z) ∂runningShape ε g lam r 2 ≤ ENNReal.ofReal (M * runningCoupling ε g lam r))) →
    (∀ r R : ℝ, r₀ ≤ r → r ≤ R → runningCoupling ε g lam r ≤ (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g lam R ∧
      runningCoupling ε g lam R ≤ (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g lam r) →
    ∀ x : Site, r₀ ≤ siteNorm x →
    (∀ r ∈ Icc r₀ (siteNorm x), psi ε g lam x r ≤ B * r₀ ^ 3 * runningCoupling ε g lam (siteNorm x) * r ^ (2 * alphaExp ε) * (r / siteNorm x) ^ (3 : ℝ)) ∧
    (∀ r ≥ siteNorm x, psi ε g lam x r ≤ (B * r₀ ^ 3 + B) * runningCoupling ε g lam (siteNorm x) * r ^ (2 * alphaExp ε) * (r / siteNorm x) ^ (3 / 4 : ℝ)) := by
  obtain ⟨D, hD, hDker⟩ := exists_kernel_decay 4
  let E := 16 * M * X ^ 4
  let F := D * (16 * (1 + P))
  let B := E + 16 * F * E + 1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun ε g lam r₀ hp hr₀ H slow x hx => ?_⟩
  let L := siteNorm x
  let α := alphaExp ε
  let G := runningCoupling ε g lam
  have hr₀0 : 0 < r₀ := one_pos.trans_le hr₀
  have hL : 0 < L := hr₀0.trans_le hx
  have hG (r : ℝ) (hr : r₀ ≤ r) : 0 < G r := (runningEquations ε g lam r hp (hr₀0.trans_le hr) (H r hr).1).1.coupling_pos
  have hGL := hG L hx
  have hα := alphaExp_bounds hp
  have hR3 : 1 ≤ r₀ ^ 3 := one_le_pow₀ hr₀
  have heps : 6 + ε = 2 * α + 3 := by dsimp [α, alphaExp]; ring
  have hmass (r : ℝ) (hr : r₀ ≤ r) := weighted_mass hp (hr₀0.trans_le hr) (H r hr).1 (H r hr).2.1 (H r hr).2.2.2.2
  have hdiff (r : ℝ) (hr : r₀ ≤ r) : ∃ d, HasDerivAt (psi ε g lam x) (r⁻¹ * d) r ∧
      d ≤ (7 / 2) * psi ε g lam x r + (7 / 2) * F * E * G r * r ^ (2 * α) / wt r 4 x := by
    have hrp := hr₀0.trans_le hr
    obtain ⟨hχ, hX, hrate, hP', hM'⟩ := H r hr
    have h1 : 0 ≤ F / r ^ 3 := div_nonneg hF (pow_nonneg hrp.le _)
    have h2 : 0 ≤ E * G r * r ^ (6 + ε) := mul_nonneg (mul_nonneg hE (hG r hr).le) (Real.rpow_nonneg hrp.le _)
    obtain ⟨d, hd, hle⟩ := psi_deriv hp hrp hχ h1 h2 (jump_decay hp hrp hχ hP hD hP' (hDker r (hr₀.trans hr))) (hmass r hr) x
    refine ⟨d, hd, hle.trans ?_⟩
    have h3 := psi_nonneg (ε := ε) (g := g) (lam := lam) (r := r) x
    have h4 : 0 ≤ 2 * psi ε g lam x r + 2 * (F / r ^ 3 / wt r 4 x * (E * G r * r ^ (6 + ε))) := by
      exact add_nonneg (mul_nonneg (by norm_num) h3) (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg h1 (wt_pos hrp 4 x).le) h2))
    refine (mul_le_mul_of_nonneg_right hrate h4).trans_eq ?_
    rw [heps, Real.rpow_add hrp] 
    rw [show r ^ (3 : ℝ) = r ^ (3 : ℕ) from Real.rpow_natCast r 3]
    field_simp
    ring
  have hshort (r : ℝ) (hr : r ∈ Icc r₀ L) : G r * (wt r 4 x)⁻¹ ≤ G L * (r / L) ^ (3 : ℝ) := by
    have hrp := hr₀0.trans_le hr.1
    have ht : 0 < r / L := div_pos hrp hL
    have ht1 : r / L ≤ 1 := (div_le_one hL).2 hr.2
    have hg := (slow r L hr.1 hr.2).1
    have he : (L / r) ^ (1 / 8 : ℝ) = (r / L) ^ (-(1 / 8 : ℝ)) := by
      rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le, inv_div]
    rw [he] at hg
    calc G r * (wt r 4 x)⁻¹ ≤ ((r / L) ^ (-(1 / 8 : ℝ)) * G L) * (r / L) ^ (4 : ℝ) :=
          mul_le_mul hg (weight_inv_short hrp x hL) (inv_nonneg.2 (wt_pos hrp 4 x).le) (by positivity)
      _ = G L * (r / L) ^ (31 / 8 : ℝ) := by
        rw [mul_comm ((r / L) ^ (-(1 / 8 : ℝ))) (G L), mul_assoc, ← Real.rpow_add ht]
        congr 2
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)) hGL.le
  have hlong (r : ℝ) (hr : L ≤ r) : G r * (wt r 4 x)⁻¹ ≤ G L * (r / L) ^ (3 / 4 : ℝ) := by
    have hrp := hL.trans_le hr
    calc _ ≤ ((r / L) ^ (1 / 8 : ℝ) * G L) * 1 :=
      mul_le_mul (slow L r hx hr).2 (weight_inv_long hrp x) (inv_nonneg.2 (wt_pos hrp 4 x).le) (by positivity)
      _ ≤ _ := by rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div hL).2 hr) (by norm_num)) hGL.le
  let A := B * r₀ ^ 3 * G L * L ^ (2 * α)
  let A' := (B * r₀ ^ 3 + B) * G L * L ^ (2 * α)
  let S := (7 / 2) * F * E * G L * L ^ (2 * α)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hS : 4 * S < A := by
    have hb : 4 * ((7 / 2) * F * E) < B := by dsimp [B]; nlinarith [mul_nonneg hF hE]
    have hb' : B ≤ B * r₀ ^ 3 := le_mul_of_one_le_right hB.le hR3
    dsimp [S, A]
    nlinarith [mul_lt_mul_of_pos_right (hb.trans_le hb') (mul_pos hGL (Real.rpow_pos_of_pos hL (2 * α)))]
  have hA_le : A ≤ A' := by dsimp [A, A']; gcongr; linarith
  have hinit : psi ε g lam x r₀ ≤ A * (r₀ / L) ^ (2 * α + 3) := by
    have h0 := psi_le_weighted hr₀0 (mul_nonneg (mul_nonneg hE (hG r₀ le_rfl).le) (Real.rpow_nonneg hr₀0.le _)) (hmass r₀ le_rfl) x
    rw [heps, Real.rpow_add hr₀0, show r₀ ^ (3 : ℝ) = r₀ ^ (3 : ℕ) from Real.rpow_natCast r₀ 3] at h0
    calc _ ≤ E * r₀ ^ 3 * r₀ ^ (2 * α) * (G r₀ * (wt r₀ 4 x)⁻¹) := by linarith only [h0, show E * G r₀ * (r₀ ^ (2 * α) * r₀ ^ 3) / wt r₀ 4 x = E * r₀ ^ 3 * r₀ ^ (2 * α) * (G r₀ * (wt r₀ 4 x)⁻¹) by ring]
      _ ≤ B * r₀ ^ 3 * r₀ ^ (2 * α) * (G L * (r₀ / L) ^ (3 : ℝ)) := by
        have hEB : E ≤ B := by dsimp [B]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hF) hE]
        have h0' : 0 ≤ G r₀ * (wt r₀ 4 x)⁻¹ := mul_nonneg (hG r₀ le_rfl).le (inv_nonneg.2 (wt_pos hr₀0 4 x).le)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEB (pow_nonneg hr₀0.le _)) (Real.rpow_nonneg hr₀0.le _))
          (hshort r₀ ⟨le_rfl, hx⟩) h0' (by positivity)
      _ = _ := by
        rw [rpow_scale hr₀0 hL (2 * α), Real.rpow_add (div_pos hr₀0 hL)]
        dsimp [A]
        ring
  have hstep (p : ℝ) (r : ℝ) (hr : r₀ ≤ r) (hgr : G r * (wt r 4 x)⁻¹ ≤ G L * (r / L) ^ p) :
      ∃ d, HasDerivAt (psi ε g lam x) (r⁻¹ * d) r ∧ d ≤ (7 / 2) * psi ε g lam x r + S * (r / L) ^ (2 * α + p) := by
    obtain ⟨d, hd, hb⟩ := hdiff r hr
    refine ⟨d, hd, hb.trans ?_⟩
    have hrp := hr₀0.trans_le hr
    rw [Real.rpow_add (div_pos hrp hL)]
    calc _ = (7 / 2) * psi ε g lam x r + ((7 / 2) * F * E * r ^ (2 * α)) * (G r * (wt r 4 x)⁻¹) := by ring
      _ ≤ (7 / 2) * psi ε g lam x r + ((7 / 2) * F * E * r ^ (2 * α)) * (G L * (r / L) ^ p) := by gcongr
      _ = _ := by rw [rpow_scale hrp hL (2 * α)]; dsimp [S]; ring
  have hfirst (r : ℝ) (hr : r ∈ Icc r₀ L) : psi ε g lam x r ≤ A * (r / L) ^ (2 * α + 3) :=
    power_barrier hL hr₀0 hA hS (by linarith [hα.1]) hinit (fun t ht => hstep 3 t ht.1 (hshort t ⟨ht.1, ht.2.trans hr.2⟩)) hr.1
  have hsecond (r : ℝ) (hr : L ≤ r) : psi ε g lam x r ≤ A' * (r / L) ^ (2 * α + 3 / 4) := by
    have hL' := hfirst L ⟨hx, le_rfl⟩
    rw [div_self hL.ne', Real.one_rpow, mul_one] at hL'
    -- Apply the comparison from L, where the ratio equals one.
    exact power_barrier hL hL hA' (hS.trans_le hA_le) (by linarith [hα.1]) (by simpa [div_self hL.ne'] using hL'.trans hA_le)
      (fun t ht => hstep (3 / 4) t (hx.trans ht.1) (hlong t ht.1)) hr
  constructor
  · intro r hr
    refine (hfirst r hr).trans_eq ?_
    rw [Real.rpow_add (div_pos (hr₀0.trans_le hr.1) hL)]
    change A * ((r / L) ^ (2 * α) * (r / L) ^ (3 : ℝ)) = B * r₀ ^ 3 * G L * r ^ (2 * α) * (r / L) ^ (3 : ℝ)
    dsimp [A]
    rw [rpow_scale (hr₀0.trans_le hr.1) hL (2 * α)]
    ring
  · intro r hr
    refine (hsecond r hr).trans_eq ?_
    rw [Real.rpow_add (div_pos (hL.trans_le hr) hL)]
    change A' * ((r / L) ^ (2 * α) * (r / L) ^ (3 / 4 : ℝ)) = (B * r₀ ^ 3 + B) * G L * r ^ (2 * α) * (r / L) ^ (3 / 4 : ℝ)
    dsimp [A']
    rw [rpow_scale (hL.trans_le hr) hL (2 * α)]
    ring

end Phi44Eps.Proofs.TheoremB
