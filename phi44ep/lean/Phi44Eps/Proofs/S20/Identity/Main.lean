module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Given
import Phi44Eps.Proofs.S20.Identity.Grad
import Phi44Eps.Proofs.S20.Identity.Next
import Phi44Eps.Proofs.S20.Identity.Orth
import Phi44Eps.Proofs.S20.Weights.Means

/-!
# The function `F⁺` and its gradient

Paper `paper/phi44eps.tex`, e.lower.w, e.lower.Fplus, e.lower.identity, lines 8714–8736. The target is `blockIdentity`. The claims for `w` and `w̄` are `condExp_fine`, the claim for `ψ̄` is `condExp_psi`, `F⁺` is the mean over the path by `next_eq_mean`
and it is smooth by `isTame_next`, its gradient is `condExp_termW`, and the orthogonality of `ℛ` is `integral_termR`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

open LowerIdentity in
/-- **The function `F⁺` and its gradient** (`Phi44Eps.BlockIdentity.Stmt`). -/
theorem blockIdentity : Phi44Eps.BlockIdentity.Stmt := by
  intro B hε hε1 hg hr F hF Ω _ P φ H hch
  have hP := hch.isProbabilityMeasure
  have h01 : (-1 : ℝ) ≤ 0 := by norm_num
  have hF' := isTame_of_isTrialFunction hF
  obtain ⟨L, V, hd⟩ := exists_pathData hε hε1 hg hr hch
  have h1 (x : TorusSite B.N) : P[fun ω => B.tilde (-1) F (B.path H ω (-1)) x | MeasurableSpace.comap (obsPath H (Ioc 0 (B.len 0))) inferInstance] =ᵐ[P] fun ω => B.w F (B.path H ω 0) x := by
    obtain ⟨_, _, -, hb⟩ := tilde_growth hF' (-1) x
    have hm := MovingWeights.measurable_tilde hF (-1) x
    exact condExp_fine hε hε1 hg hr hch h01 hm (integrable_obs hε hε1 hg hr hch (-1) hm hb)
  have h2 (x : TorusSite B.N) : P[fun ω => bump (B.ρ (-1) (B.path H ω (-1)) x / B.Ξ) * B.tilde (-1) F (B.path H ω (-1)) x | MeasurableSpace.comap (obsPath H (Ioc 0 (B.len 0))) inferInstance] =ᵐ[P]
      fun ω => B.wbar F (B.path H ω 0) x := by
    obtain ⟨_, _, -, hb⟩ := tilde_growth hF' (-1) x
    have hm := measurable_cut hF x
    exact condExp_fine hε hε1 hg hr hch h01 hm (integrable_obs hε hε1 hg hr hch (-1) hm fun k => (abs_cut_le F x k).trans (hb k))
  obtain ⟨C, m, hT⟩ := exists_polyLip_total hε hε1 hr hF hg
  have hTm := hT.locallyLipschitz.continuous.measurable
  have hTi := hd.integrable hTm hT.growth
  obtain ⟨_, _, hF1⟩ := id hF'
  have hFi : Integrable (fun ω => F (H (B.len (-1)) ω)) P := integrable_obs hε hε1 hg hr hch (-1) hF'.continuous.measurable hF1.growth
  have he : (fun ω => total B F (L (H (B.len B.last) ω) + V ω)) =ᵐ[P] fun ω => F (B.path H ω (-1)) + B.added F (B.path H ω) := by
    filter_upwards [hd.path] with ω hω
    exact total_of_path hε F hω
  have h3 : Integrable (fun ω => B.added F (B.path H ω)) P := ((hTi.congr he).sub hFi).congr (.of_forall fun ω => add_sub_cancel_left (F (H (B.len (-1)) ω)) _)
  have h4 := (condExp_congr_ae he.symm).trans ((hd.condExp_eq hTm hTi).trans (.of_forall fun ω => (next_eq_mean hε hε1 hg hr hch hd hF (H (B.len B.last) ω)).symm))
  exact ⟨h1, h2, condExp_psi hε hε1 hg hr hch, ⟨hFi, h3, h4⟩, (isTame_next hε hε1 hg hr hch hd hF).isTrialFunction, condExp_termW hε hε1 hg hr hch hF, fun v hv => integral_termR hε hε1 hg hr hch hF hv⟩

end Phi44Eps.Proofs
