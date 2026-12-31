module

public import YMFlow.M2.Proofs.CovOps.SymK
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc22
import YMFlow.Lib.SUChart.PJ1
import YMFlow.Lib.SUChart.PJ2
import YMFlow.Lib.SUChart.PJ3
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Torus.RL1

/-!
# x.covops

The operators of the one-loop computation are covariant `t`-kernels (11:171-173, 11:291-297). The constant
`c₀` is the smaller of the constant of l.km (ii) and of the inverse of the upper bound of `Γ_∞` in l.fluctuation
(i). The parts are in the helper files: covariance of `𝒦̃`, `𝒦` (`HessK`), of `Q'` (`QCov`), of the gradients
(`Grad`, `Sym`), the identities (e.threeids) (`Ids`), the values at `t = 0` (`Zero`, `Cop`) and the symbols
(`SymC`, `SymK`).
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace YMFlow.M2.Proofs.CovOps

open YMFlow YMFlow.LocalTerms

/-- The constants of l.km and l.fluctuation for the kernel `K_∞`. -/
theorem kinf_bounds {N : ℕ} {ε : ℝ} (K : Construction N ε) (hKm : M2.KmAll.Stmt N ε K)
    (hF : Fluctuation.Stmt N ε K) : ∃ c₁ c₂ C₂ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∃ Kinf, IsKinf K.params Kinf ∧ (∀ k, (c₁ : ℂ) • symbolK0 k ≤ Kinf.symbolK k) ∧
        Fluctuation.PartI K.params c₂ C₂ Kinf := by
  obtain ⟨-, -, c, ν, C, hc, hc1, hν, -, -, ⟨Kinf, hKi⟩, ⟨G, hG⟩, hB⟩ := hKm
  obtain ⟨c₂, C₂, hc₂, hf⟩ := hF c ν hc hc1 hν
  have hb := (hB Kinf G hKi hG).1
  have hI := (hf Kinf hb.2.1).1
  refine ⟨c, c₂, max C₂ 1, hc, hc1, hc₂, lt_max_of_lt_right one_pos, Kinf, hKi, fun k => (hb.2.2.2.1 k).1, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  have hm : C₂ ≤ max C₂ 1 := le_max_left _ _
  refine ⟨h1, h2, fun g hg => ⟨(h3 g hg).1, (h3 g hg).2.trans ?_⟩, fun e e' => (h4 e e').trans ?_,
    fun e f => (h5 e f).trans ?_, h6.trans (ENNReal.ofReal_le_ofReal hm)⟩
  · exact mul_le_mul_of_nonneg_right hm (tsum_nonneg fun _ => sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le

/-- `𝒞⁻¹` is covariant. -/
theorem isCov_CinvOp {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (hC : M2.Covariant.Stmt)
    (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N) (hX : ‖X‖ = 1) :
    M2.IsCov (M2.adFree X K.b) (M2.adFree X K.b) (CinvOp K W0 X) ∧
      M2.IsCov (M2.adFree X K.b) (M2.adCell X 1) ((injIstar K.b N).mul (qPrime K X).adj) := by
  have P1 := hC.2.1
  have tC := Lib.Taylor.adCell_transpose X K.b
  have t1 := Lib.Taylor.adCell_transpose X 1
  have tF := Lib.Taylor.adFree_transpose X K.b
  obtain ⟨Iz, hIz, -⟩ := constCov_injI X K.b
  obtain ⟨Jz, hJz, -⟩ := constCov_injIstar X K.b
  obtain ⟨Qz, hQz⟩ := Lib.SUChart.isCov_qPrime K hI X hX
  obtain ⟨Az, hAz⟩ := (P1 _ _ _ _ _ _ t1 tC tF _ _ _ _ hQz hIz).2.1
  have hQQ := (P1 _ _ _ _ _ _ tC t1 tC _ _ _ _ hAz hQz).1
  obtain ⟨Sz, hSz⟩ := Lib.Misc.isCov_add (Lib.SUChart.isCov_Ktilde K.b (Lib.Misc.K_b_pos K) W0 X) hQQ
  obtain ⟨Rz, hRz⟩ := (P1 _ _ _ _ _ _ tC tC tF _ _ _ _ hSz hIz).1
  exact ⟨(P1 _ _ _ _ _ _ tF tC tF _ _ _ _ hJz hRz).1, (P1 _ _ _ _ _ _ tF tC t1 _ _ _ _ hJz hAz).1⟩

/-- **x.covops.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Covariant.Stmt) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Image.Stmt N ε K) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.M2.CovOps.Stmt N ε K := by
  intro N ε K hC hKm hI hFS hF q hq Fd
  obtain ⟨c₁, c₂, C₂, hc₁, hc₁1, hc₂, hC₂, Kinf, hKi, hL, hP⟩ := kinf_bounds K hKm hF
  have hb := Lib.Misc.K_b_pos K
  have hK := ((hFS q hq Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit).2.1 Kinf hKi
  set c₀ := min c₁ C₂⁻¹
  have h0 : 0 < c₀ := lt_min hc₁ (inv_pos.2 hC₂)
  refine ⟨c₀, h0, fun X hX => ?_⟩
  set W0 := Fd.Winf 0
  have hM : ∀ (s : Finset (Link ℤ)) (A : Field ℤ ℝ), (∀ e ∉ s, A e = 0) → (∀ e, inTree K.b e → A e = 0) →
      c₀ * ∑ e ∈ s, A e ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, A e * Mker K.params Kinf e e' * A e' := fun s A h1 h2 =>
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (mker_coercive K.params hb Kinf hc₂ hC₂ hP.2.1.2.2.1 hP.2.2.1 s A h1 h2)
  have hS := CinvOp_symbol K hI W0 X hX Kinf hK hM
  obtain ⟨hcI, hcQ⟩ := isCov_CinvOp K hC hI W0 X hX
  obtain ⟨Oz, hOz⟩ := hcI
  obtain ⟨⟨Iz, hIz⟩, hinv, -⟩ := hC.2.2.2.1.2.1 _ _ (Lib.Taylor.adFree_transpose X K.b) _ Oz hOz fun k =>
    Lib.Torus.isUnit_of_lower _ h0 (hS Oz hOz k)
  have hk := (hC.1.2 _ _ _ _ _ _ hOz).1
  have hk' : ∀ n, (Cop K W0 X n).IsKernel := (hC.1.2 _ _ _ _ _ _ hIz).1
  obtain ⟨Rz, hRz⟩ := hcQ
  have hCop := Cop_zero hC K hI W0 X hX Kinf hK hc₂ hP.1 hP.2.2.2.1 hk hk' hinv
  have hgg := gradgrad hC W0 X Kinf hK (min_le_left c₁ C₂⁻¹) hc₁1 hL
  have hgs := Lib.Taylor.gradSq hC X
  refine ⟨⟨Lib.SUChart.isCov_Ktilde K.b hb W0 X, Lib.SUChart.isCov_Kcoarse W0 X, Lib.SUChart.isCov_qPrime K hI X hX, Lib.Taylor.isCov_gradTilde K.b hb X,
      Lib.Taylor.gradCoarse_cov X, ⟨Oz, hOz⟩, hgg.1, hgs.1⟩,
    ⟨constCov_injI X K.b, constCov_injIstar X K.b, constCov_injInt X K.b, constCov_barExt X K.b,
      constCov_restrB X K.b hb, constCov_chiMap X K.b⟩,
    ⟨Lib.SUChart.Ktilde_adj K.b W0 X, Kcoarse_adj W0 X, CinvOp_adj K W0 X⟩, hS,
    ⟨Lib.SUChart.qPrime_mul_grad K hI X hX, Lib.SUChart.Ktilde_mul_grad K hI W0 X hX, Kcoarse_mul_grad K hI W0 X hX⟩,
    hgg.2, hgs.2, fun Pz hPz k => Lib.Taylor.tSymbol_gradCoarse X hPz k, fun Kinf' hKi' y y' => ?_⟩
  have e : Kinf' = Kinf := by
    funext f f'
    exact tendsto_nhds_unique (hKi' f f') (hKi f f')
  subst e
  refine ⟨Ktilde_zero K.b W0 X _ hK y y', Kcoarse_zero W0 X _ hK y y', fun a a' => ?_,
    Jop_zero hC K hI W0 X hX _ hP.1 hk' (hC.1.2 _ _ _ _ _ _ hRz).1 hCop y y'⟩
  rw [hCop]
  simp [gK, Gammainf]

end YMFlow.M2.Proofs.CovOps
