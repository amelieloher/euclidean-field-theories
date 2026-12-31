module

public import SigmaModel.Proofs.Del.RefinedLaws.Levels
public import SigmaModel.Proofs.Del.DiskChange.Recovery
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# DelRefinedLaws: one reverse step on a law of pairs
A Markov kernel with the properties of the paired reverse draw, applied to a law of coarse pairs:
the two marginals and the loss in the pair cost. P2:L4521-4528.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelRefinedLaws

/-- The properties of the paired reverse kernel of one level. `k` is the single reverse kernel,
`S` the minimum, `F'` and `F` the tests of the two levels and `B` the bias density. -/
structure StepKernel {g : Grid}
    (κ : Kernel (Config g.Y 3 × Config g.Y 3) (Config g.X 3 × Config g.X 3))
    (k : Kernel (Config g.Y 3) (Config g.X 3)) (t : Tests) (A W : Finset g.Y) (w : ℕ)
    (acc C e : ℝ) (S : Config g.Y 3 → Config g.X 3) (F' : Config g.Y 3 → ℂ)
    (F : Config g.X 3 → ℂ) (B : Config g.Y 3 → ℝ) : Prop where
  markov : IsMarkovKernel κ
  near : ∀ V V', Ecut t.rate V < 8*t.T → Ecut t.rate V' < 8*t.T → (∀ y ∉ A, V y = V' y) →
    ∀ᵐ z ∂κ (V,V'), (∀ x, g.index x ∉ neighbourhood A w → z.1 x = z.2 x) ∧
      ∀ x, g.index x ∈ W → dist (z.1 x) (S V x) ≤ acc ∧ dist (z.2 x) (S V' x) ≤ acc
  first : ∀ V V', Ecut t.rate V < 8*t.T → Ecut t.rate V' < 8*t.T → (∀ y ∉ A, V y = V' y) →
    (κ (V,V')).map Prod.fst ≤ ENNReal.ofReal (1+C) • k V
  second : ∀ V V', Ecut t.rate V < 8*t.T → Ecut t.rate V' < 8*t.T → (∀ y ∉ A, V y = V' y) →
    (κ (V,V')).map Prod.snd ≤ ENNReal.ofReal e • k V'
  cost : ∀ V V', Ecut t.rate V < 8*t.T → Ecut t.rate V' < 8*t.T → (∀ y ∉ A, V y = V' y) →
    ENNReal.ofReal (‖F' V-F' V'‖^2) ≤
      2*(∫⁻ z, ENNReal.ofReal (‖F z.1-F z.2‖^2) ∂κ (V,V'))+
        ENNReal.ofReal (2*C*e)*(ENNReal.ofReal (B V)+ENNReal.ofReal (B V'))

/-- The elementary inequality behind the cost of one step: Jensen for the mean difference and
twice the bias. P2:L4526-4528. -/
theorem cost_of_bias {Z : Type*} [MeasurableSpace Z] (κ : Measure (Z × Z))
    [IsProbabilityMeasure κ] {F : Z → ℂ} (hF : Measurable F) {a b : ℂ} {C e x y : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ‖a-b-∫ z, (F z.1-F z.2) ∂κ‖^2 ≤ C*e*(x+y)) :
    ENNReal.ofReal (‖a-b‖^2) ≤ 2*(∫⁻ z, ENNReal.ofReal (‖F z.1-F z.2‖^2) ∂κ)+
      ENNReal.ofReal (2*C*e)*(ENNReal.ofReal x+ENNReal.ofReal y) := by
  set I := ∫ z, (F z.1-F z.2) ∂κ with hI
  have hJ : ENNReal.ofReal (‖I‖^2) ≤ ∫⁻ z, ENNReal.ofReal (‖F z.1-F z.2‖^2) ∂κ :=
    DelDiskChange.jensen_sq κ ((hF.comp measurable_fst).sub (hF.comp measurable_snd))
  have h1 : ‖a-b‖^2 ≤ 2*‖I‖^2+2*‖a-b-I‖^2 := by
    have h2 : ‖a-b‖ ≤ ‖I‖+‖a-b-I‖ := by
      have := norm_add_le I (a-b-I)
      rwa [add_sub_cancel] at this
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖I‖-‖a-b-I‖)]
  have h4 : ‖a-b‖^2 ≤ 2*‖I‖^2+2*C*e*(x+y) := by nlinarith
  have h5 : 0 ≤ 2*C*e := by positivity
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg h5 (add_nonneg hx hy)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul h5,
    ENNReal.ofReal_add hx hy, ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul_right hJ _) le_rfl

/-- One of the marginals after a step: the single reverse kernel applied to the marginal
before it. -/
theorem marginal_le {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (lam : Measure Ω) (κ : Kernel Ω X) (k : Kernel Y X) {π : Ω → Y} (hπ : Measurable π)
    {ν : Measure Y} {μ : Measure X} {c M : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ z ∂lam, κ z ≤ ENNReal.ofReal c • k (π z))
    (hν : lam.map π ≤ ENNReal.ofReal M • ν) (hk : ν.bind k ≤ μ) :
    lam.bind κ ≤ ENNReal.ofReal (c*M) • μ := by
  refine Measure.le_intro fun s hs _ => ?_
  have hks : Measurable fun y => k y s := k.measurable_coe hs
  have hks' : Measurable fun z => k (π z) s := hks.comp hπ
  rw [Measure.bind_apply hs κ.measurable.aemeasurable, Measure.smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul hc, mul_assoc]
  calc ∫⁻ z, κ z s ∂lam ≤ ∫⁻ z, ENNReal.ofReal c*k (π z) s ∂lam := by
        refine lintegral_mono_ae (h.mono fun z hz => ?_)
        exact hz s
    _ = ENNReal.ofReal c*∫⁻ y, k y s ∂lam.map π := by
        rw [lintegral_const_mul _ hks', lintegral_map hks hπ]
    _ ≤ ENNReal.ofReal c*(ENNReal.ofReal M*∫⁻ y, k y s ∂ν) := by
        refine mul_le_mul_right ?_ _
        rw [← smul_eq_mul (a := ENNReal.ofReal M), ← lintegral_smul_measure]
        exact lintegral_mono' hν le_rfl
    _ ≤ ENNReal.ofReal c*(ENNReal.ofReal M*μ s) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        rw [← Measure.bind_apply hs k.measurable.aemeasurable]
        exact hk s

/-- A nonnegative function integrated against a marginal. -/
theorem lintegral_marginal_le {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (lam : Measure Ω) {π : Ω → Y} (hπ : Measurable π) {ν : Measure Y} {M : ℝ≥0∞}
    (hν : lam.map π ≤ M • ν) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ z, f (π z) ∂lam ≤ M*∫⁻ y, f y ∂ν := by
  have hac : lam.map π ≪ ν :=
    (Measure.absolutelyContinuous_of_le hν).trans Measure.smul_absolutelyContinuous
  rw [← lintegral_map' (hf.mono_ac hac) hπ.aemeasurable, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' hν le_rfl

/-- **One step on a law of pairs**, P2:L4521-4528. -/
theorem step_pair {g : Grid}
    {κ : Kernel (Config g.Y 3 × Config g.Y 3) (Config g.X 3 × Config g.X 3)}
    {k : Kernel (Config g.Y 3) (Config g.X 3)} {t : Tests} {A W : Finset g.Y} {w : ℕ}
    {acc C e : ℝ} {S : Config g.Y 3 → Config g.X 3} {F' : Config g.Y 3 → ℂ}
    {F : Config g.X 3 → ℂ} {B : Config g.Y 3 → ℝ}
    (hκ : StepKernel κ k t A W w acc C e S F' F B) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hF : Measurable F) (lam : Measure (Config g.Y 3 × Config g.Y 3))
    (hlam : ∀ᵐ z ∂lam, Ecut t.rate z.1 < 8*t.T ∧ Ecut t.rate z.2 < 8*t.T ∧
      ∀ y ∉ A, z.1 y = z.2 y)
    {ν₁ ν₂ : Measure (Config g.Y 3)} {μ : Measure (Config g.X 3)} {M : ℝ}
    (h1 : lam.map Prod.fst ≤ ENNReal.ofReal M • ν₁)
    (h2 : lam.map Prod.snd ≤ ENNReal.ofReal M • ν₂)
    (hk1 : ν₁.bind k ≤ μ) (hk2 : ν₂.bind k ≤ μ)
    (hB1 : AEMeasurable B ν₁) (hB2 : AEMeasurable B ν₂) :
    (lam.bind κ).map Prod.fst ≤ ENNReal.ofReal ((1+C)*M) • μ ∧
    (lam.bind κ).map Prod.snd ≤ ENNReal.ofReal (e*M) • μ ∧
    ∫⁻ z, ENNReal.ofReal (‖F' z.1-F' z.2‖^2) ∂lam ≤
      2*(∫⁻ z, ENNReal.ofReal (‖F z.1-F z.2‖^2) ∂lam.bind κ)+
        ENNReal.ofReal (2*C*e*M)*
          ((∫⁻ V, ENNReal.ofReal (B V) ∂ν₁)+∫⁻ V, ENNReal.ofReal (B V) ∂ν₂) := by
  refine ⟨?_,?_,?_⟩
  · have hm : (lam.bind κ).map Prod.fst = lam.bind (κ.map Prod.fst) :=
      Measure.map_comp lam κ measurable_fst
    rw [hm]
    refine marginal_le lam _ k measurable_fst (by positivity) ?_ h1 hk1
    filter_upwards [hlam] with z hz
    rw [Kernel.map_apply _ measurable_fst]
    exact hκ.first z.1 z.2 hz.1 hz.2.1 hz.2.2
  · have hm : (lam.bind κ).map Prod.snd = lam.bind (κ.map Prod.snd) :=
      Measure.map_comp lam κ measurable_snd
    rw [hm]
    refine marginal_le lam _ k measurable_snd he ?_ h2 hk2
    filter_upwards [hlam] with z hz
    rw [Kernel.map_apply _ measurable_snd]
    exact hκ.second z.1 z.2 hz.1 hz.2.1 hz.2.2
  · have hG : Measurable fun z : Config g.X 3 × Config g.X 3 =>
        ENNReal.ofReal (‖F z.1-F z.2‖^2) :=
      (((hF.comp measurable_fst).sub (hF.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
    have hI : Measurable fun z => ∫⁻ y, ENNReal.ofReal (‖F y.1-F y.2‖^2) ∂κ z :=
      hG.lintegral_kernel
    have hB : ∀ {ν : Measure (Config g.Y 3)} {π : Config g.Y 3 × Config g.Y 3 → Config g.Y 3},
        Measurable π → lam.map π ≤ ENNReal.ofReal M • ν → AEMeasurable B ν →
        AEMeasurable (fun z => ENNReal.ofReal (B (π z))) lam := by
      intro ν π hπ h hBν
      have hac : lam.map π ≪ ν :=
        (Measure.absolutelyContinuous_of_le h).trans Measure.smul_absolutelyContinuous
      exact (hBν.mono_ac hac).ennreal_ofReal.comp_measurable hπ
    have hB1' := hB measurable_fst h1 hB1
    have hB2' := hB measurable_snd h2 hB2
    have hsum : ∫⁻ z, (ENNReal.ofReal (B z.1)+ENNReal.ofReal (B z.2)) ∂lam ≤
        ENNReal.ofReal M*((∫⁻ V, ENNReal.ofReal (B V) ∂ν₁)+
          ∫⁻ V, ENNReal.ofReal (B V) ∂ν₂) := by
      rw [lintegral_add_left' hB1', mul_add]
      exact add_le_add
        (lintegral_marginal_le lam measurable_fst h1 (f := fun V => ENNReal.ofReal (B V))
          hB1.ennreal_ofReal)
        (lintegral_marginal_le lam measurable_snd h2 (f := fun V => ENNReal.ofReal (B V))
          hB2.ennreal_ofReal)
    calc ∫⁻ z, ENNReal.ofReal (‖F' z.1-F' z.2‖^2) ∂lam
        ≤ ∫⁻ z, (2*(∫⁻ y, ENNReal.ofReal (‖F y.1-F y.2‖^2) ∂κ z)+
            ENNReal.ofReal (2*C*e)*(ENNReal.ofReal (B z.1)+ENNReal.ofReal (B z.2))) ∂lam := by
          refine lintegral_mono_ae (hlam.mono fun z hz => ?_)
          exact hκ.cost z.1 z.2 hz.1 hz.2.1 hz.2.2
      _ = 2*(∫⁻ z, ENNReal.ofReal (‖F z.1-F z.2‖^2) ∂lam.bind κ)+
            ENNReal.ofReal (2*C*e)*
              ∫⁻ z, (ENNReal.ofReal (B z.1)+ENNReal.ofReal (B z.2)) ∂lam := by
          rw [lintegral_add_left (hI.const_mul _), lintegral_const_mul _ hI,
            Measure.lintegral_bind κ.measurable.aemeasurable hG.aemeasurable,
            lintegral_const_mul'' _ (hB1'.fun_add hB2')]
      _ ≤ _ := by
          refine add_le_add le_rfl ((mul_le_mul_right hsum _).trans_eq ?_)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2*C*e)]

end SigmaModel.DelRefinedLaws
