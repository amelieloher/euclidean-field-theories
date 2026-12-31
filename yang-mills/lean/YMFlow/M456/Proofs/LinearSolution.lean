module

public import YMFlow.M456.Statements.Local
public import YMFlow.M2.Statements.Linear
import YMFlow.M456.Proofs.LinearSolution.Consts
import YMFlow.M456.Proofs.LinearSolution.Tail
import YMFlow.Lib.Misc.PF1
import YMFlow.Lib.Resolvent.PF2
import YMFlow.Lib.Torus.PF1
import YMFlow.Lib.Torus.PF2

/-!
# Proof of x.linearsolution (13:180-193)

`j₀` is the one of x.filters. The Lie fields reduce to the real fields `F = curl* 1_p` (`resid_reduce`,
`transfer_reduce`). With `G = ψ_j(K_m)F`, `G̃` its restriction to `Y_r` and `T = G - G̃`, Fourier transforms
turn the two quantities into integrals over `[-π,π]⁴` (`Resid`): pointwise, with `M = K̂_m`, `C = C_m` and
`x = F̂ ⊥ h`, the residual is `⟨χ(M)x + MT̂, C(χ(M)x + MT̂)⟩` and the transfer `-x'*Cχ(M)x - x'*T̂`; l.km gives
`|C| ≤ C(1 + |h|⁻²)`, `|M| ≤ C`, `M ≥ c|h|²` on `h^⊥`, the definition of `λ_*` gives `M ≤ λ_*` a.e., so
(e.filterdecay) gives `|χ(M)x| ≤ C(1 + cj²|h|²)⁻³|x|`, `|x| ≤ |h|`, and `∫(1 + cj²|h|²)⁻³ ≤ Cj⁻⁴`. The tail
bound of x.filters gives `Σ|T| ≤ Ce^{-cr}` (`Tail`). Finally `j ≥ r/(2j₀)` and `e^{-cr} ≤ 24(cr)⁻⁴`.
-/

public section

noncomputable section

open Polynomial

namespace YMFlow.M456.Proofs.LinearSolution

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M456.Filters.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
      _root_.YMFlow.M456.LinearSolution.Stmt N ε K := by
  intro N ε K hF hKm
  obtain ⟨hlam, hlpos, ⟨CP, hPC⟩, ν', cf, j₀, -, hcf, hj₀, hB⟩ := hF
  obtain ⟨CF, hCF⟩ := hB 4 (by norm_num)
  obtain ⟨-, -, c, ν, CK, hc, -, hν, hCK, hall, -⟩ := hKm
  have hCP : 0 ≤ CP := (Lib.Resolvent.chi_of_poly hPC hlpos.le (le_refl 2)).1
  have hCF0 : 0 ≤ max CF 0 := le_max_right _ _
  refine ⟨j₀, ((2 * Real.pi) ^ 4)⁻¹ * (512 * (16 * CK + 1) * CP ^ 2 + 256 * (16 * CK + 1) * CP) *
      (8 * Lib.Misc.I0 * (2 * (j₀ : ℝ)) ^ 4 / (c * (4 / Real.pi ^ 2)) ^ 2) +
      (32 * CK * max CF 0 + 8) * (24 * max CF 0 / cf ^ 4), hj₀, fun m r hr q hq a => ?_⟩
  obtain ⟨hj2, hjr⟩ := nat_div_bound hj₀ hr
  have hr0 : 0 < r := by omega
  have hJ : (0 : ℝ) < ((r / j₀ : ℕ) : ℝ) ^ 2 := pow_pos (by exact_mod_cast (by omega : 0 < r / j₀)) 2
  obtain ⟨hop, hople⟩ := Lib.Torus.op_toReal_le K.params hlam m
  have KD := Lib.Torus.kdata_of_body hc hν hCK (hall m 0).1 hop
  obtain ⟨-, hpol, hχ⟩ := Lib.Resolvent.chi_of_poly hPC hlpos.le hj2
  have hχ' : ∀ μ : ℝ, 0 ≤ μ → μ ≤ (Kseq K.params m).opNormL2.toReal →
      |(chiPoly (lamStarE K.params).toReal (r / j₀)).eval μ| ≤
        CP * ((1 + ((r / j₀ : ℕ) : ℝ) ^ 2 * μ) ^ 3)⁻¹ := fun μ h1 h2 => hχ μ h1 (h2.trans hople)
  have hξ : ‖lieBasis N a‖ = 1 := (lieBasis N).orthonormal.1 a
  have hz : InCube 0 (r / 2) q.1 := by simpa [Plaq.links] using (hq 0).1
  have htail := ((hCF m (r / j₀) hj2 q.1).1 (testField q (lieBasis N a))
    (isLocalField_testField q hξ.le)).2.2.2 r rfl
  rw [(YMFlow.M456.Proofs.LinearSolution.KData.polyKern_eq KD)] at htail
  obtain ⟨hT, hτ⟩ := tail_L1 hξ hz (mul_nonneg hCF0 (Real.exp_pos _).le) (htail.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left CF 0) (Real.exp_pos _).le)))
  have hτr := tail_rate hCF0 hcf hr0
  have hexp : Real.exp (-(cf * r)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ cf * r := by positivity
                              linarith)
  have hτ0 : 0 ≤ max CF 0 * Real.exp (-(cf * r)) := mul_nonneg hCF0 (Real.exp_pos _).le
  have hτ2 : (max CF 0 * Real.exp (-(cf * r))) ^ 2 ≤
      max CF 0 * (24 * max CF 0 / cf ^ 4 * (r : ℝ) ^ (-4 : ℤ)) := by
    have h1 : max CF 0 * Real.exp (-(cf * r)) ≤ max CF 0 := by nlinarith
    rw [sq]
    exact (mul_le_mul_of_nonneg_right h1 hτ0).trans (mul_le_mul_of_nonneg_left hτr hCF0)
  have hX := box_rate hjr hr0 (A := 8 * Lib.Misc.I0) (by have := I0_nonneg; positivity) hc
    (by positivity : (0 : ℝ) < 4 / Real.pi ^ 2)
  have hfin := final_le (P := ((2 * Real.pi) ^ 4)⁻¹) (B1 := 512 * (16 * CK + 1) * CP ^ 2)
    (B3 := 256 * (16 * CK + 1) * CP) (by positivity) (by positivity) (by positivity)
    (by have := I0_nonneg; positivity) (by positivity) (by positivity) hCK.le hCF0 hX hτr hτ2
  constructor
  · unfold YMFlow.M456.LinearSolution.ftilde Cm
    rw [resid_reduce KD _ q hξ r]
    exact (resid_le KD hpol hCP hJ hχ' q r hT hτ).trans hfin.1
  · intro q' a'
    unfold YMFlow.M456.LinearSolution.ftilde Cm
    rw [transfer_reduce KD _ q q' (lieBasis N a) (lieBasis N a') r, abs_mul]
    have hin : |inner ℝ (lieBasis N a') (lieBasis N a)| ≤ 1 := by
      have := abs_real_inner_le_norm (lieBasis N a') (lieBasis N a)
      rwa [hξ, (lieBasis N).orthonormal.1 a', one_mul] at this
    refine (mul_le_mul_of_nonneg_left hin (abs_nonneg _)).trans ?_
    rw [mul_one]
    exact (transfer_le KD hpol hCP hJ hχ' q q' r hT hτ).trans hfin.2

end YMFlow.M456.Proofs.LinearSolution
