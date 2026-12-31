module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S7.Coupling.Probability
import Phi44Eps.Proofs.S7.Coupling.Tests
import Phi44Eps.Proofs.S7.Loops.Proof

/-!
# Uniform estimates in the weak region

Proposition 7.7, paper lines 2024–2032 and 2044–2048. The length threshold
depends on the weak-region moment constant, as specified at line 2247.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs

open Coupling

private theorem scaled_chi_strip {ε : ℝ} {g : ℝ≥0∞} {lam R m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hΓ : ∀ s ∈ Set.Icc (1 / 5 : ℝ) 1, m ≤ Real.Gamma s ∧ Real.Gamma s ≤ M)
    (hp : IsFlowParam ε g lam) (hy : |runningMass ε g lam R - 1| ≤ 1 / 10) :
    m / 2 ≤ scaledChi ε g lam R ∧ scaledChi ε g lam R ≤ 2 * M := by
  have hy₀ : 1 / 2 ≤ runningMass ε g lam R := by linarith only [(abs_le.mp hy).1]
  have hy₁ : runningMass ε g lam R ≤ 2 := by linarith only [(abs_le.mp hy).2]
  have hypos : 0 ≤ runningMass ε g lam R := by linarith only [hy₀]
  have harg : 1 - alphaExp ε / 2 ∈ Set.Icc (1 / 5 : ℝ) 1 := by
    constructor <;> unfold alphaExp <;> linarith only [hp.1, hp.2.1]
  obtain ⟨hl, hu⟩ := hΓ _ harg
  have hG := hm.trans_le hl
  have he : scaledChi ε g lam R = Real.Gamma (1 - alphaExp ε / 2) * runningMass ε g lam R := by
    rw [runningMass_eq_mul_scaledChi, cutMass, Real.one_rpow, one_div, ← mul_assoc,
      mul_inv_cancel₀ hG.ne', one_mul]
  rw [he]
  refine ⟨?_, ?_⟩
  · simpa only [div_eq_mul_inv, one_div, one_mul] using
      mul_le_mul hl hy₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hG.le
  · simpa only [mul_comm M (2 : ℝ)] using mul_le_mul hu hy₁ hypos hM.le

private theorem sextic_mass_le {ε : ℝ} {g : ℝ≥0∞} {lam R W : ℝ}
    (hR : 0 < R) (h : ShapeSeriesConverge ε g lam R) (hW : 0 ≤ W)
    (hw : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum 2 z) ∂runningShape ε g lam R 3 ≤
      ENNReal.ofReal (W * runningCoupling ε g lam R ^ 2)) :
    shapeMass (shapeWeight ε g lam R : (Fin 6 → Site) → ℝ) ≤ W * runningCoupling ε g lam R ^ 2 := by
  let w (x : PinnedFamily Site 6) := shapeWeight ε g lam R x.1
  have hw₀ (x : PinnedFamily Site 6) : 0 ≤ w x := by
    change 0 ≤ shapeWeight ε g lam R x.1
    rw [shapeWeight_fin 3]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg h.chi_pos.le _)) ((h.shape 3 (by decide)).1 _)
  rw [lintegral_runningShape] at hw
  have hs : (∑' x, ENNReal.ofReal (w x)) ≤ ENNReal.ofReal (W * runningCoupling ε g lam R ^ 2) := by
    refine (ENNReal.tsum_le_tsum fun x => ?_).trans hw
    have hdist : 0 ≤ pairDistSum 2 (fun i : Fin 6 => scaledSite R (x.1 i)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + pairDistSum 2 (fun i : Fin 6 => scaledSite R (x.1 i))) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hdist)
    exact (mul_one (ENNReal.ofReal (w x))).symm.trans_le (mul_le_mul' le_rfl ht)
  exact (sum_ofReal_le hw₀ (mul_nonneg hW (sq_nonneg _)) hs).2

/-- Proposition 7.7, the uniform weak-region bounds for the loops and the coupling error. -/
theorem couplingEquationBounds : Phi44Eps.CouplingEquation.partBounds.Stmt := by
  intro Cw
  let W := max Cw 1
  have hW : 1 ≤ W := le_max_right _ _
  have hW0 := zero_le_one.trans hW
  have hCw : Cw ≤ W := le_max_left _ _
  obtain ⟨r, hr, d, hd, hlower⟩ := exists_scaledKernel_lower (6 * W) (by linarith only [hW])
  obtain ⟨D, hD, htest⟩ := exists_scaledKernel_test
  have hD0 : 0 ≤ (D : ℝ) := hD.le
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  obtain ⟨L, hL⟩ := loopBounds
  let B := max (2 * M) 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  let L' := max L 0
  have hL0 : 0 ≤ L' := le_max_right _ _
  let Cβ := 72 * B ^ 2 * (D : ℝ)
  let Cloop := L' * W
  let Cerror := (8 * B ^ 2 + 4 * B) * ((D : ℝ) * W)
  let C := max Cβ (max Cloop Cerror)
  have hcβ : Cβ ≤ C := le_max_left _ _
  have hcloop : Cloop ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcerror : Cerror ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r, hr, (18 * 1 * (1 / 2) * (m / 2) ^ 2) * (d / 8), by positivity, C, ?_⟩
  intro K hK _ hδ _ ε g lam R hp hR hw
  have hR1 := hr.trans hR
  have hR0 := zero_lt_one.trans_le hR1
  have hy := hw.mass.trans hδ
  obtain ⟨h, hρ0, hρ, hσ0, hσ⟩ := hL ε g lam R hp hR1 hw.chi_lt_top hy
  obtain ⟨f, hf, hfB, hfEq⟩ := htest R hR1
  have hk (x : Site) : |scaledKernel R x| ≤ (D : ℝ) := hfEq x ▸ hfB (scaledSite R x)
  obtain ⟨hlχ, huχ⟩ := scaled_chi_strip hm hM hΓ hp hy
  let X := scaledChi ε g lam R
  let y := runningMass ε g lam R
  let α := alphaExp ε
  let u := runningCoupling ε g lam R
  have hu : 0 < u := h.coupling_pos
  have hX0 : 0 ≤ X := (by positivity : 0 ≤ m / 2).trans hlχ
  have hXB : X ≤ B := huχ.trans (le_max_left _ _)
  have hα : 1 ≤ α := by dsimp [α, alphaExp]; linarith only [hp.1]
  have hα2 : α ≤ 2 := by dsimp [α, alphaExp]; linarith only [hp.2.1]
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hy₀ : 1 / 2 ≤ y := by dsimp only [y]; linarith only [(abs_le.mp hy).1]
  have hy₂ : y ≤ 2 := by dsimp only [y]; linarith only [(abs_le.mp hy).2]
  have hy0 : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hy₀
  have hwp := hw.bounds.profile
  rw [hK] at hwp
  obtain ⟨ha₀, ha₁⟩ := heat_pairing_bounds h hR0 hW hd (hlower R hR) hk
    (hwp.trans (ENNReal.ofReal_le_ofReal hCw))
  have hβ := (couplingEquationIdentity ε g lam R hp hR0 hw.chi_lt_top).2.2.1
  change runningBeta ε g lam R = 18 * α * y * X ^ 2 *
    ∑' x : Site, scaledKernel R x *
      siteConv (siteConv (profileWeight ε g lam R) (profileWeight ε g lam R)) (profileWeight ε g lam R) x at hβ
  have hβlo : (18 * 1 * (1 / 2) * (m / 2) ^ 2) * (d / 8) ≤ runningBeta ε g lam R := by
    rw [hβ]
    refine mul_le_mul ?_ ha₀ (by positivity) (by positivity)
    have hxy := mul_le_mul (mul_le_mul_of_nonneg_left hα (by norm_num : (0 : ℝ) ≤ 18)) hy₀
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : 0 ≤ 18 * α)
    exact mul_le_mul hxy (pow_le_pow_left₀ (by positivity) hlχ 2) (sq_nonneg _) (by positivity)
  have hXsq : X ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hX0 hXB 2
  have hβhi : runningBeta ε g lam R ≤ Cβ := by
    have hxy := mul_le_mul (mul_le_mul_of_nonneg_left hα2 (by norm_num : (0 : ℝ) ≤ 18)) hy₂
      hy0 (by norm_num : (0 : ℝ) ≤ 18 * 2)
    rw [hβ]
    refine (mul_le_mul (mul_le_mul hxy hXsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 18 * 2 * 2)) ha₁
      ((by positivity : 0 ≤ d / 8).trans ha₀) (by positivity)).trans_eq ?_
    dsimp only [Cβ]
    ring
  have hmass₃ := hw.bounds.sextic
  rw [hK] at hmass₃
  have hM₃ := sextic_mass_le hR0 h hW0 (hmass₃.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCw (sq_nonneg u))))
  have hM₃0 : 0 ≤ shapeMass (shapeWeight ε g lam R : (Fin 6 → Site) → ℝ) := by
    unfold shapeMass
    exact tsum_nonneg fun x => by
      rw [shapeWeight_fin 3]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg hR0.le _) (pow_nonneg h.chi_pos.le _))
        ((h.shape 3 (by decide)).1 _)
  have hρ' : massLoop ε g lam R ≤ Cloop * u := by
    refine (hρ.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) hu.le)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL0 hW) hu.le
  have hσ' : couplingLoop ε g lam R ≤ Cloop * u := by
    apply hσ.trans
    apply (div_le_div_of_nonneg_right (mul_le_mul (le_max_left L 0) hM₃ hM₃0 hL0) hu.le).trans_eq
    change L' * (W * u ^ 2) / u = (L' * W) * u
    field_simp [hu.ne']
  have hn₄ := hw.bounds.quarticShape
  have hn₆ := hw.bounds.sexticShape
  rw [hK] at hn₄ hn₆
  have hE₄ := abs_contact_le hD hf hfB hfEq (quarticRemainder ε g lam R) (2 : Fin 4) 3 (by decide)
    (mul_nonneg hW0 (sq_nonneg u)) (Or.inl (hn₄.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCw (sq_nonneg u)))))
  have hE₆ := abs_contact_le hD hf hfB hfEq (sexticRemainder ε g lam R) (4 : Fin 6) 5 (by decide)
    (mul_nonneg hW0 (pow_nonneg hu.le _)) (Or.inr (hn₆.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCw (pow_nonneg hu.le 3)))))
  let I₄ := ∑' x : PinnedFamily Site 4, scaledKernel R (x.1 2 - x.1 3) * quarticRemainder ε g lam R x.1
  let I₆ := ∑' x : PinnedFamily Site 6, scaledKernel R (x.1 4 - x.1 5) * sexticRemainder ε g lam R x.1
  have hE : |couplingError ε g lam R| ≤ Cerror * u ^ 3 := by
    change |(2 * α * y * X ^ 2 * u) * I₄ - (α * y * X / 12) * I₆| ≤ _
    have hcoef₄ : 2 * α * y * X ^ 2 * u ≤ 8 * B ^ 2 * u := by
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hα2 (by norm_num : (0 : ℝ) ≤ 2)) hy₂
        hy0 (by norm_num : (0 : ℝ) ≤ 2 * 2)
      norm_num at hh
      exact mul_le_mul_of_nonneg_right (mul_le_mul hh hXsq (sq_nonneg _) (by norm_num)) hu.le
    have hcoef₆ : α * y * X / 12 ≤ 4 * B := by
      have hh := mul_le_mul (mul_le_mul hα2 hy₂ hy0 (by norm_num : (0 : ℝ) ≤ 2)) hXB
        hX0 (by norm_num : (0 : ℝ) ≤ 2 * 2)
      norm_num at hh
      exact (div_le_self (by positivity : 0 ≤ α * y * X) (by norm_num)).trans hh
    calc
      _ ≤ |(2 * α * y * X ^ 2 * u) * I₄| + |(α * y * X / 12) * I₆| := abs_sub _ _
      _ ≤ (8 * B ^ 2 * u) * ((D : ℝ) * (W * u ^ 2)) + (4 * B) * ((D : ℝ) * (W * u ^ 3)) := by
        rw [abs_mul (2 * α * y * X ^ 2 * u) I₄, abs_mul (α * y * X / 12) I₆,
          abs_of_nonneg (by positivity : 0 ≤ 2 * α * y * X ^ 2 * u),
          abs_of_nonneg (by positivity : 0 ≤ α * y * X / 12)]
        exact add_le_add (mul_le_mul hcoef₄ hE₄ (abs_nonneg _) (by positivity))
          (mul_le_mul hcoef₆ hE₆ (abs_nonneg _) (by positivity))
      _ = _ := by dsimp only [Cerror]; ring
  exact ⟨hu, hβlo, hβhi.trans hcβ, hρ0, hρ'.trans (mul_le_mul_of_nonneg_right hcloop hu.le),
    hσ0, hσ'.trans (mul_le_mul_of_nonneg_right hcloop hu.le),
    hE.trans (mul_le_mul_of_nonneg_right hcerror (pow_nonneg hu.le _))⟩

end Phi44Eps.Proofs
