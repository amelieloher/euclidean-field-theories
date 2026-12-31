module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Defs.Exp.Step

/-! Second-order normal component of the graph chart (L1831–L1835). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter
open scoped Topology

/-- On a half-sized tangent ball the graph chart differs from its linearization at the
moving pole by a quadratic jet budget. No derivatives of the pole are lost. -/
theorem graph_linearization (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {n : ℕ} (e : D → Sph n) (v : D → Amb n) (x : D) (A B : ℝ), A ≤ 1 / 2 →
      JetAt r (fun z => (e z : Amb n)) x B → JetAt r v x A →
      (∀ z, inner ℝ (e z : Amb n) (v z) = 0) →
      JetAt r (fun z => (chartSpin (e z) (v z) : Amb n) - e z - v z) x
        (C * B * A ^ 2) := by
  let g : ℝ → ℝ := fun t => (1 + √(1 - t))⁻¹
  have hg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 4)) : ContDiffAt ℝ r g t := by
    have hpos : 0 < 1 - t := by linarith [ht.2]
    exact (contDiffAt_const.add ((contDiffAt_const.sub contDiffAt_id).sqrt hpos.ne')).inv
      (by dsimp [g]; positivity)
  obtain ⟨C, hC, h⟩ := Tools.jetAt_comp_compact r isCompact_Icc hg
  let J : ℝ := 2 ^ r
  have hJ : 1 ≤ J := one_le_pow₀ (by norm_num)
  refine ⟨J ^ (r + 3) * C, by positivity, ?_⟩
  intro D _ _ n e v x A B hA he hv ht
  let f := fun z => ‖v z‖ ^ 2
  have hf : JetAt r f x (J * A * A) := by
    simpa only [f, real_inner_self_eq_norm_sq, J] using hv.inner hv
  have hfx : f x ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    have hvx : ‖v x‖ ≤ A := by
      simpa [norm_iteratedFDeriv_zero] using hv.norm_le 0 (Nat.zero_le r)
    exact ⟨sq_nonneg _, by dsimp [f]; nlinarith [norm_nonneg (v x), hv.nonneg]⟩
  have hA0 := hv.nonneg
  have hJ0 := zero_le_one.trans hJ
  have hbound : max 1 (J * A * A) ≤ J := max_le hJ (by
    have hA₁ : A ≤ 1 := by linarith
    exact (mul_le_of_le_one_right (mul_nonneg hJ0 hA0) hA₁).trans
      (mul_le_of_le_one_right hJ0 hA₁))
  have hcomp := (h hf hfx).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound _) (by linarith))
  have hproduct := (hf.mul hcomp).smul (-1)
  have hnormal := hproduct.smul_fun he
  have heq : (fun z => (chartSpin (e z) (v z) : Amb n) - e z - v z) =ᶠ[𝓝 x]
      fun z => ((-1 : ℝ) • (f z * (g ∘ f) z)) • (e z : Amb n) := by
    have hvx : ‖v x‖ ≤ A :=
      by simpa [norm_iteratedFDeriv_zero] using hv.norm_le 0 (Nat.zero_le r)
    filter_upwards [hv.smooth.continuousAt.norm.eventually_lt continuousAt_const
      (show ‖v x‖ < 1 by linarith)] with z hz
    have ht' : tang (e z : Amb n) (v z) = v z := by simp [tang, ht]
    rw [chartSpin, dite_eq_left (by simpa only [ht'] using hz.le)]
    simp only [ht', f, g, Function.comp_apply, neg_one_smul]
    have hpos : 0 < 1 - ‖v z‖ ^ 2 := by nlinarith [norm_nonneg (v z)]
    have hs : √(1 - ‖v z‖ ^ 2) - 1 = -(‖v z‖ ^ 2 * (1 + √(1 - ‖v z‖ ^ 2))⁻¹) := by
      have hd : 1 + √(1 - ‖v z‖ ^ 2) ≠ 0 := by positivity
      field_simp
      nlinarith [Real.sq_sqrt hpos.le]
    rw [← hs]
    module
  refine (hnormal.congr heq).mono ?_
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul]
  dsimp [J]
  rw [pow_add]
  exact le_of_eq (by ring)

end SigmaModel.Orbit
