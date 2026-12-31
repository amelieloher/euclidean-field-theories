module

public import SigmaModel.Proofs.Exp.ResidualTerms.StateEstimate
public import SigmaModel.Proofs.Exp.ResidualTerms.Rescale
import SigmaModel.Proofs.Exp.CentreMean.Jets

/-!
# Smoothness of the residual for arbitrary rotation families (L1336, L1625)

The finite list of endpoint factors is smooth at the expansion point. A common
small rescaling reduces their jets to the same absolute walk budget.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical Filter Bg ObsJets NormedSpace
open scoped Matrix Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} (s : StepState n G G') (m : ℕ) (K : ℝ)
  (h : Inputs X m K) (hc : X.T.IsCoarse X.g X.T') (P : Finset G')

theorem rotate_zero {G : Type} {j : ℕ} (A : Fin j → G → Skew n) (V : Config G n) :
    rotateSpins A 0 V = V := by
  funext x
  apply Subtype.ext
  exact ExpCentreMean.rotatedSpin_zero A V x

theorem state_smooth (q : ℝ) (hq : 1 ≤ q) (hK : 1 ≤ K) (hbig : 1 ≤ X.big)
    (hu : 0 < X.u) (hsmallU : 162 * X.u ≤ 1) (hsmallμ : K * X.big ^ m * X.u ≤ 1)
    (hreg : wide X.g X.T' X.M 1 P ⊆ s.B) (hgood : X.IsGood s (wide X.g X.T' X.M 1 P))
    (r j : ℕ) (hr : r ≤ 8) (A : Fin j → G' → Skew n)
    (he' : q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) < 1)
    (hres : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      e * B / (1 - e) ≤ B)
    (hsmall : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      B * (650 * B * X.big ^ m * X.u + 16 * (e * B / (1 - e))) ≤ 1 / 8)
    (i : X.freeIn s P) (R : Finset P) :
    ContDiffAt ℝ r (fun z => fullResidual X s h.grid hc P (rotateSpins A z s.V) R i) 0 := by
  let J := X.freeIn s P
  let V z := rotateSpins A z s.V
  let T (z : Fin j → ℝ) (x : J) := X.parent (V z) x
  let ξ (z : Fin j → ℝ) (x : J) := X.coord (V z) s.q x
  let μ (z : Fin j → ℝ) (x : J) := X.mu {s with V := V z} x
  have hT (x : J) : ContDiffAt ℝ r (fun z => (T z x : Amb n)) 0 :=
    (spin_smooth A s.V (X.T.blockOf X.g X.T' x) r).contDiffAt
  have hξ (x : J) : ContDiffAt ℝ r (fun z => ξ z x) 0 := by
    unfold ξ StepOn.coord tang
    exact contDiffAt_const.sub ((ContDiffAt.inner ℝ (hT x) contDiffAt_const).smul (hT x))
  have hμtest (x : J) : JetAt 8 X.u' (fun V => X.mu {s with V := V} x) s.V
      (K * X.big ^ m * X.u) := by
    have hx := (mem_freeIn_iff X s h.grid hc P x).mp x.property
    have hsub : wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ wide X.g X.T' X.M 1 P :=
      wide_mono le_rfl (Finset.singleton_subset_iff.mpr hx.2)
    exact h.mean s _ (hsub.trans hreg) (good_mono X hsub hgood) _ hx.1 rfl
  have hμ (x : J) : ContDiffAt ℝ r (fun z => μ z x) 0 :=
    ((hμtest x).1 j A).of_le (by exact_mod_cast hr)
  have hTd₀ (x : J) : ‖(T 0 x : Amb n) - X.walkT s P x‖ < 162 * X.u := by
    simp [T, V, rotate_zero, StepOn.walkT, hu]
  have hT₀ (x : J) : ‖(T 0 x : Amb n)‖ < 2 := by simp
  have hξ₀ (x : J) : ‖ξ 0 x‖ < 5 := by
    unfold ξ StepOn.coord tang
    have h₁ := norm_sub_le (s.q x : Amb n)
      (inner ℝ (X.parent (V 0) x : Amb n) (s.q x : Amb n) • (X.parent (V 0) x : Amb n))
    have h₂ := abs_real_inner_le_norm (X.parent (V 0) x : Amb n) (s.q x : Amb n)
    simp [norm_smul, Real.norm_eq_abs] at h₁ h₂
    linarith
  have hμ₀ (x : J) : ‖μ 0 x‖ < 5 := by
    let A₀ : Fin 0 → G' → Skew n := fun i => Fin.elim0 i
    have hh := (hμtest x).2 0 (by norm_num) A₀ (fun i => Fin.elim0 i)
    have hval : ‖X.mu s x‖ ≤ K * X.big ^ m * X.u := by
      rw [iteratedFDeriv_zero_apply] at hh
      change ‖X.mu {s with V := rotateSpins A₀ 0 s.V} x‖ ≤ _ at hh
      simpa only [rotate_zero] using hh
    have hz : μ 0 x = X.mu s x := by simp [μ, V, rotate_zero]
    rw [hz]
    linarith
  have hloc : ∀ᶠ a : ℝ in 𝓝 0, ∀ x : J,
      Bg.jetNorm r (fun v => (T (a • v) x : Amb n) - X.walkT s P x) 0 ≤ 162 * X.u ∧
      Bg.jetNorm r (fun v => (T (a • v) x : Amb n)) 0 ≤ 2 ∧
      Bg.jetNorm r (fun v => ξ (a • v) x) 0 ≤ 5 ∧
      Bg.jetNorm r (fun v => μ (a • v) x) 0 ≤ 5 := by
    rw [eventually_all]
    intro x
    filter_upwards [jetNorm_rescale_eventually r _ _ ((hT x).sub contDiffAt_const) (hTd₀ x),
      jetNorm_rescale_eventually r _ _ (hT x) (hT₀ x),
      jetNorm_rescale_eventually r _ _ (hξ x) (hξ₀ x),
      jetNorm_rescale_eventually r _ _ (hμ x) (hμ₀ x)] with a h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let a := δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have han : a ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha]
    dsimp [a]; linarith
  have hh := hball han
  obtain ⟨hS, _, _⟩ := state_estimate_factors s m K h hc P q hq hK hbig hu hsmallU hreg hgood
    r j (fun v => T (a • v)) (fun v => ξ (a • v)) (fun v => μ (a • v))
    (fun x => smooth_rescale r _ a (hT x)) (fun x => (hh x).1)
    (fun x => (hh x).2.1) (fun x => smooth_rescale r _ a (hξ x)) (fun x => (hh x).2.2.1)
    (fun x => smooth_rescale r _ a (hμ x)) (fun x => (hh x).2.2.2) he' hres hsmall i
  apply smooth_unscale r _ a ha.ne'
  exact hS R

end SigmaModel.ResidualWalks

