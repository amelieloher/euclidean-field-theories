module

public import SigmaModel.Proofs.Step.OrbitDomination.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! MovedIntegrandDomination (L1818–L1823, with L1074–L1078).
The compact chart representation and affine Gaussian field give local domination
at any load. The only scale requirement is the small angle cutoff. -/

public section

namespace SigmaModel

open Filter
open scoped Topology

private theorem small_u (P Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ b ≥ H₀,
      0 < Real.log b ^ P / Real.sqrt b ∧
        3 * Kc * (Real.log b ^ P / Real.sqrt b) ≤ 1 / 8 := by
  have hK : 0 < 24 * Kc := by linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero P (1 / 2)
    (by norm_num)).comp Real.tendsto_log_atTop
  obtain ⟨a, ha⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds (inv_pos.mpr hK)))
  refine ⟨max 2 a, by linarith [le_max_left (2 : ℝ) a], fun b hb => ?_⟩
  have hb₁ : 1 < b := by linarith [(le_max_left (2 : ℝ) a).trans hb]
  have hb₀ : 0 < b := by linarith
  have he : Real.exp (-(1 / 2 : ℝ) * Real.log b) = (Real.sqrt b)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb₀, ← Real.exp_neg]
    congr 1
    ring
  have h := ha b ((le_max_right _ _).trans hb)
  change Real.log b ^ P * Real.exp (-(1 / 2 : ℝ) * Real.log b) < (24 * Kc)⁻¹ at h
  rw [he, ← div_eq_mul_inv] at h
  refine ⟨div_pos (Real.rpow_pos_of_pos (Real.log_pos hb₁) _) (Real.sqrt_pos.2 hb₀), ?_⟩
  rw [← one_div] at h
  have hh := (lt_div_iff₀ hK).mp h
  nlinarith

theorem MovedIntegrandDomination.proof : MovedIntegrandDomination.Stmt := by
  intro n Cl hn _
  refine ⟨0, 2, 0, fun L hL σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P _ => ?_⟩⟩⟩⟩
  obtain ⟨H₀, hH₀, hsmall⟩ := small_u P Kc hKc
  refine ⟨H₀, fun H hH k _ X₀ hX₀ => ?_⟩
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  have hsteps : H₀ ≤ stepH n L H k := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) k)]
  have hs := hsmall _ hsteps
  have hu : 0 < X₀.u := hX₀.scaleU.1.symm ▸ hs.1
  have hcap : 3 * X₀.Kc * X₀.u ≤ 1 / 8 := by
    rw [hX₀.scaleK, hX₀.scaleU.1]
    exact hs.2
  have hK : 0 < X₀.Kc * X₀.u := by
    rw [hX₀.scaleK]
    positivity
  intro 𝕜 _ G G' _ _ X r δ κ hX hreg x Q E f N hf V _ μ m A
  subst X₀
  obtain ⟨ε, ζ, C, _, hg, _⟩ := hX₀.kernels
  exact OrbitDomination.moved_domination X x Q hg.grid hreg.coarse hu hK hcap E f N hf V m A

end SigmaModel
