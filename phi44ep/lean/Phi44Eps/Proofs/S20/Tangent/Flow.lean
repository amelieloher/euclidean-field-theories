module

public import Phi44Eps.Statements.S20.ChainStatements
public import Phi44Eps.Proofs.S20.Tangent.Linear
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S9.ChainEquation.Drift
import Phi44Eps.Proofs.S9.ChainEquation.Time
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Phi44Eps.Proofs.S9.Tangent.Flow
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The tangent flow of a block

Paper `paper/phi44eps.tex`, e.lower.tangent (line 8908). The target is `tangentFlow`. Along a continuous path the equation is linear with continuous coefficients. The derivative `𝒥` of the chain (Lemma 9.8)
solves the equation without the term `-α 𝒰`, and `d_t/d_s = e^{α(t-s)}`, so `𝒰_{s,t} = e^{-α(t-s)} 𝒥`. For every path the entries of `𝒰_{s,t}` lie between `0` and those of `e^{-α(t-s)} Π_{r_t,r_s}`
(`flow_bounds`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerTangent

variable {B : LowerBlock}

/-- The coefficient `α d_t e^{r_t²Δ} G_t(h_t)` along a path. -/
@[expose] noncomputable def coeff (B : LowerBlock) (p : ℝ → B.Fld) (t : ℝ) : B.Mat := chainResponse B.N B.ε B.g B.lam (B.len t) (p t)

theorem isTangentFlow_iff {p : ℝ → B.Fld} {s : ℝ} {U : ℝ → B.Mat} : B.IsTangentFlow p s U ↔ Solves (coeff B p) s (-B.α) U :=
  ⟨fun h => ⟨h.continuousOn, h.eq⟩, fun h => ⟨h.continuousOn, h.eq⟩⟩

theorem d_div_d (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (s t : ℝ) : B.d t / B.d s = Real.exp (B.α * (t - s)) := by
  have h := FreeField.cutMass_pos (ε := B.ε) (by linarith) (B.len_pos hr s)
  rw [LowerKernel.d_eq_mul hr t s, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (show B.d s ≠ 0 from h.ne')]
  congr 1
  ring

theorem len_mem (hr : 0 < B.r₀) {s t : ℝ} (h : s ≤ t) : B.len t ∈ Ioc 0 (B.len s) := ⟨B.len_pos hr t, LowerKernel.len_anti hr h⟩

theorem continuousOn_coeff (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {p : ℝ → B.Fld} {S : Set ℝ} (hp : ContinuousOn p S) :
    ContinuousOn (coeff B p) S := by
  have h1 := SourceTangent.continuous_response (N := B.N) (ε := B.ε) (g := B.g) (lam := B.lam) (R := B.r₀) hε hε1 hg hr
  have h2 : ContinuousOn (fun t => (t, p t)) S := continuousOn_id.prodMk hp
  refine (h1.comp_continuousOn h2).congr fun t _ => ?_
  simp only [coeff, Function.comp_apply, LowerBlock.len]

private theorem log_len (hr : 0 < B.r₀) (s t : ℝ) : Real.log (B.len s / B.len t) = t - s := by
  rw [LowerKernel.len_eq_mul B s t, mul_div_cancel_left₀ _ (B.len_pos hr t).ne', Real.log_exp]

/-- The change of the variable `u = r_τ`. -/
private theorem integral_len (hr : 0 < B.r₀) {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (B.len t) (B.len s))) :
    ∫ u in B.len t..B.len s, f u / u = ∫ τ in s..t, f (B.len τ) := by
  rw [ChainEquation.integral_changeTime (B.len_pos hr t) (len_mem hr hst).2 hf, log_len hr]
  simp only [← LowerBlock.len_add]
  rw [intervalIntegral.integral_comp_add_left (fun τ => f (B.len τ)) s, add_zero, add_sub_cancel]

/-- The entries of `𝒰_{s,t}` lie between `0` and those of `e^{-α(t-s)} Π_{r_t,r_s}`, for every path. -/
theorem flow_bounds (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {s : ℝ} {p : ℝ → B.Fld} (hp : ContinuousOn p (Ici s)) {U : ℝ → B.Mat}
    (hU : B.IsTangentFlow p s U) {t : ℝ} (ht : s ≤ t) (x y : TorusSite B.N) :
    0 ≤ U t x y ∧ U t x y ≤ Real.exp (-B.α * (t - s)) * chainPropagator B.N B.ε B.g B.lam (B.len t) (B.len s) x y := by
  have h0 := continuousOn_coeff (p := fun _ => 0) (S := univ) hε hε1 hg hr continuousOn_const
  have h := (isTangentFlow_iff.1 hU).bounds (continuousOn_coeff hε hε1 hg hr hp) (Mbar := coeff B fun _ => 0) (h0.mono (subset_univ _))
    (fun t a x y => SourceTangent.response_translate _ a x y) (fun t x y => SourceTangent.response_nonneg hε hε1 hg (B.len_pos hr t) _ x y)
    (fun t x y => SourceTangent.response_le hε hε1 hg (B.len_pos hr t) _ x y) ht x y
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1
  refine congrArg (fun A : B.Mat => NormedSpace.exp A x y) ?_
  ext x y
  have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := t - s) (fun τ => coeff B (fun _ => 0) τ x y) s
  rw [add_zero, add_sub_cancel] at h2
  have h3 := (SourceTangent.continuousOn_response (N := B.N) (V := fun _ => 0) hε hε1 hg (B.len_pos hr s) continuousOn_const).mono
    fun u (hu : u ∈ Icc (B.len t) (B.len s)) => (⟨(B.len_pos hr t).trans_le hu.1, hu.2⟩ : u ∈ Ioc 0 (B.len s))
  exact h2.trans (integral_len hr ht (f := fun u => chainResponse B.N B.ε B.g B.lam u 0 x y) (continuousOn_entry h3 x y)).symm

/-- `𝒰_{s,t}` along the path of a solution of the equation of the chain is the derivative in the value at `s`, times `d_s/d_t`. -/
theorem flow_hasFDerivAt (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {s : ℝ} {w : TorusSite B.N → ℝ≥0 → ℝ} (hw : ∀ x, Continuous (w x))
    {V : B.Fld → ℝ → B.Fld} (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len s) w k (V k)) {h : B.Fld} {U : ℝ → B.Mat} (hU : B.IsTangentFlow (fun t => V h (B.len t)) s U)
    {t : ℝ} (ht : s ≤ t) : HasFDerivAt (fun k => V k (B.len t)) (Matrix.toLin' ((B.d t / B.d s) • U t)).toContinuousLinearMap h := by
  have hs := B.len_pos hr s
  obtain ⟨J, hJd, hJc, -, hJe, -⟩ := chainTangentBound B.N B.ε B.g B.lam (B.len s) hε hε1 hg hs w hw V hV h
  have hlen : ContinuousOn B.len (Ici s) := fun t _ => (LowerKernel.hasDerivAt_len B t).continuousAt.continuousWithinAt
  have hmem : MapsTo B.len (Ici s) (Ioc 0 (B.len s)) := fun t ht => len_mem hr ht
  have hVc : ContinuousOn (V h) (Ioc 0 (B.len s)) := continuousOn_pi.2 (hV h).continuousOn
  have hp : ContinuousOn (fun t => V h (B.len t)) (Ici s) := hVc.comp hlen hmem
  have hM := continuousOn_coeff hε hε1 hg hr hp
  have hJ' : ContinuousOn J (Ioc 0 (B.len s)) := continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => hJc x y
  have hR := SourceTangent.continuousOn_response hε hε1 hg hs hVc
  have hW : Solves (coeff B fun t => V h (B.len t)) s 0 fun t => J (B.len t) := by
    refine ⟨fun x y => (hJc x y).comp hlen hmem, fun t ht x y => ?_⟩
    rw [hJe _ (len_mem hr ht) x y, integral_len hr ht (f := fun u => (chainResponse B.N B.ε B.g B.lam u (V h u) * J u) x y)
      ((continuousOn_entry (hR.mul hJ') x y).mono fun u hu => ⟨(B.len_pos hr t).trans_le hu.1, hu.2⟩)]
    simp only [zero_smul, zero_add]
    rfl
  have hU' := (isTangentFlow_iff.1 hU).gauge hM B.α
  rw [neg_add_cancel] at hU'
  rw [d_div_d hε1 hr, hU'.unique hM hW ht]
  exact hJd _ (len_mem hr ht)

end LowerTangent

open LowerTangent

/-- **The tangent flow** (`Phi44Eps.TangentFlow.Stmt`, e.lower.tangent, line 8906). -/
theorem tangentFlow : Phi44Eps.TangentFlow.Stmt := by
  intro B hε hε1 hg hr s
  refine ⟨fun p hp => ?_, fun w hw V hV h U hU t ht => flow_hasFDerivAt hε hε1 hg hr hw hV hU ht⟩
  have hM := continuousOn_coeff hε hε1 hg hr hp
  obtain ⟨U, hU⟩ := exists_solves hM (-B.α)
  exact ⟨U, isTangentFlow_iff.2 hU, fun U' hU' t ht => (isTangentFlow_iff.1 hU').unique hM hU ht⟩

end Phi44Eps.Proofs
