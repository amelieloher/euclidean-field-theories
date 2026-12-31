module

public import Phi44.Proofs.S1314.InfVol.Transforms

/-!
# Limits of the torus dynamical symbol

The kernel mass bound controls the Laplace integrals in time. The
upper bound in (e.Abounds) keeps the limiting integral away from zero.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44.Proofs.InfVol

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ → Ω → Field}

/-- The symbol bound supplied by (e.Abounds) at the torus momenta. -/
theorem latticeSymbol_le_sixteen (p : Fin 4 → ℝ) : latticeSymbol p ≤ 16 := by
  unfold latticeSymbol
  calc
    _ ≤ 2 * ∑ _ : Fin 4, (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => by linarith [Real.neg_one_le_cos (p k)]) (by norm_num)
    _ = _ := by norm_num

theorem tendsto_torus_laplace {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    {Ωs : ℕ → Type} [∀ M, MeasurableSpace (Ωs M)]
    {Ps : ∀ M, Measure (Ωs M)} [∀ M, IsProbabilityMeasure (Ps M)]
    {ξs : ∀ M, (ℝ × TorusSite (D.side M) → ℝ) → Ωs M → ℝ}
    {φs : ∀ M, ℝ → Ωs M → TorusField (D.side M)}
    (hsol : ∀ M, 1 ≤ M → IsTorusLangevinSolution (D.side M) (T.lam M) g (T.gibbs M) (ξs M) (φs M) (Ps M))
    (h₁ : KernelTorus.Stmt) (hg : 0 < g) (hL : Tendsto D.side atTop atTop)
    {B : ℝ} (hB : ∀ᶠ M in atTop, |T.lam M| ≤ B)
    (hK : ∀ t : ℝ, 0 ≤ t → ∀ x : Site,
        Tendsto (fun M => ⨆ u ∈ Icc 0 t, ENNReal.ofReal
          |torusDynKernel (φs M) (Ps M) u (toTorusSite (D.side M) x) - dynKernel φ P u x|) atTop (𝓝 0))
    {ks : ∀ M, TorusSite (D.side M)} {p : Fin 4 → ℝ}
    (hp : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun M => laplace (torusTime (φs M) (Ps M) (ks M)) s) atTop (𝓝 (laplace (latticeTime φ P p) s)) ∧
    Tendsto (fun M => laplaceDerivative (torusTime (φs M) (Ps M) (ks M)) s) atTop
      (𝓝 (laplaceDerivative (latticeTime φ P p) s)) := by
  have hk M hM := (h₁ (D.side M) (T.lam M) g hg (Ωs M) (Ps M) (ξs M) (φs M) (hsol M hM)).2.2.2.1
  apply tendsto_laplace_pair hs
  · exact Eventually.of_forall fun M => aestronglyMeasurable_torusTime _ _ _
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht
    obtain ⟨hb, hsum⟩ := hk M hM t (show 0 < t from ht).le
    exact torusFourier_bound (fun x => (hb x).1) hsum _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 ≤ t := (show 0 < t from ht).le
    apply tendsto_torusFourier hL ht' hp
    · exact fun x => tendsto_kernel_of_tunedLimit ht' x (hK t ht' x)
    · filter_upwards [eventually_ge_atTop (1 : ℕ), hB] with M hM hmass x
      obtain ⟨hpos, _, htail⟩ := (hk M hM t ht').1 x
      refine ⟨hpos, htail.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmass ht')
      · exact tsum_nonneg fun k => by split_ifs <;> positivity

/-- Reality of the limit and positivity of its real part follow by bounding
the reciprocal of the positive real torus symbols on both sides. -/
theorem laplace_real_pos_of_symbol_bounds {a v : ℕ → ℂ} {b : ℂ} {lower upper : ℝ}
    (hlower : 0 < lower) (hupper : 0 < upper)
    (ha : ∀ᶠ M in atTop, (a M).im = 0 ∧ lower ≤ (a M).re ∧ (a M).re ≤ upper ∧ a M = (v M)⁻¹)
    (hv : Tendsto v atTop (𝓝 b)) :
    b.im = 0 ∧ 0 < b.re := by
  have hvr : ∀ᶠ M in atTop, (v M).im = 0 ∧ upper⁻¹ ≤ (v M).re := by
    filter_upwards [ha] with M hM
    have hre : ((a M).re : ℂ) = a M := Complex.ext rfl (by simpa using hM.1.symm)
    have he : v M = (((a M).re)⁻¹ : ℝ) := by
      rw [Complex.ofReal_inv, hre, hM.2.2.2, inv_inv]
    rw [he, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, inv_anti₀ (hlower.trans_le hM.2.1) hM.2.2.1⟩
  have him := (Complex.continuous_im.continuousAt.tendsto.comp hv).congr' (hvr.mono fun _ h => h.1)
  exact ⟨tendsto_nhds_unique him tendsto_const_nhds, (inv_pos.mpr hupper).trans_le
    (ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hv) (hvr.mono fun _ h => h.2))⟩

end Phi44.Proofs.InfVol
