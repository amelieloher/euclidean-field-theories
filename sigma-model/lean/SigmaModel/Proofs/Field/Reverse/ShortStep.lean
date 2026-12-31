module

public import SigmaModel.Proofs.Field.Reverse.WindowLaws
public import SigmaModel.Proofs.Field.Reverse.Generator
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import all SigmaModel.Proofs.Bg.Process.Gibbs.SpinGibbsHeat
import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives
import SigmaModel.Proofs.Bg.Lp.Step.OneStep

/-!
# Short-step moments for `FieldReverse`

The generator chain rule identifies the derivative required by `Bg.OneStep`,
in the microscopic time units used at L8087–L8091.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace

namespace SigmaModel.FieldReverse

open Bg

noncomputable section

variable {R n : ℕ} [NeZero R] {β : ℝ}
variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)}
variable {K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)}
variable [∀ t, IsMarkovKernel (K t)]

local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "π" => torusLaw β R R n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

private theorem orbit_derivative (hcl : Spectrum.IsClosedGraph (gradGraph π))
    {f b : FunL2 π}
    (h : HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ) f b)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => heat π u.toNNReal f)
      (heat π t.toNNReal b) (Set.Ici 0) t := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    have hzero := (ModelHeatSemigroup.proof π hcl).2.1
    rw [Real.toNNReal_zero, NNReal.coe_zero, hzero]
    exact h
  · obtain ⟨hC0, -⟩ := TorusProcessExists.closedHeat_semigroup π hcl
    have hright := SpinGibbsHeat.c0_deriv hC0 h ht
    obtain ⟨S, hS, -, hheat⟩ := ModelHeatCalculus.proof π hcl
    obtain ⟨a, -, -, -, -, hd⟩ :=
      SpectrumSmoothing.proof _ _ _ S hS t f hp
    have hd' := (hd.hasDerivWithinAt (s := Set.Ici 0)).congr
      (f₁ := fun u => heat π u.toNNReal f)
      (fun u hu => by rw [Real.coe_toNNReal u hu, hheat])
      (by rw [Real.coe_toNNReal t ht, hheat])
    have hsub : Set.Ici t ⊆ Set.Ici (0 : ℝ) := fun _ hu => ht.trans hu
    have huniq := uniqueDiffOn_Ici t t le_rfl
    have he := ((hd'.mono hsub).derivWithin huniq).symm.trans (hright.derivWithin huniq)
    rwa [he] at hd'

private theorem integrable_product (u : State → ℝ) (hu : Measurable u)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) (f : C(State, ℝ)) (t : ℝ≥0) :
    Integrable (fun z : State × State => u z.1 * f z.2) (π ⊗ₘ K t) := by
  refine Integrable.of_bound ((hu.comp measurable_fst).mul
    (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable (M * ‖f‖) ?_
  refine .of_forall fun z => ?_
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hM z.1) (f.norm_coe_le_norm z.2) (norm_nonneg _)
    ((abs_nonneg (u z.1)).trans (hM z.1))

private theorem integrated_transition
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (u : State → ℝ) (hu : Measurable u) {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    (f : C(State, ℝ)) (t : ℝ≥0) :
    ∫ z : State × State, u z.1 * f z.2 ∂(π ⊗ₘ K t) = ∫ x, u x * Q t f x ∂π := by
  rw [Measure.integral_compProd (integrable_product (β := β) u hu hM f t)]
  exact integral_congr_ae (.of_forall fun x => by
    change (∫ y, u x * f y ∂K t x) = u x * Q t f x
    rw [integral_const_mul, hK]
  )

private theorem test_derivative (hcl : Spectrum.IsClosedGraph (gradGraph π))
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (f b : C(State, ℝ))
    (hb : HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
      (continuousToL2 π f) (continuousToL2 π b))
    (w : State → ℝ) (hw : Measurable w) {M : ℝ} (hM : ∀ x, |w x| ≤ M)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∫ z : State × State, w z.1 * f z.2 ∂(π ⊗ₘ K u.toNNReal))
      (∫ z : State × State, w z.1 * b z.2 ∂(π ⊗ₘ K t.toNNReal)) (Set.Ici 0) t := by
  have hwL : MemLp (fun x => (w x : ℂ)) 2 π :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hw).aestronglyMeasurable M
      (.of_forall fun x => by simpa using hM x)
  let L : FunL2 π →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (hwL.toLp _)).restrictScalars ℝ)
  have hL (v : C(State, ℝ)) : L (continuousToL2 π v) = ∫ x, w x * v x ∂π := by
    change (inner ℂ (hwL.toLp _) (continuousToL2 π v)).re = _
    rw [L2.inner_def]
    have he : (∫ x, inner ℂ (hwL.toLp _ x) (continuousToL2 π v x) ∂π) =
        ∫ x, ((w x * v x : ℝ) : ℂ) ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [hwL.coeFn_toLp, continuousToL2_coe (β := β) v] with x hx hy
      rw [hx, hy]
      simp [RCLike.inner_apply, mul_comm]
    rw [he, integral_complex_ofReal, Complex.ofReal_re]
  have hEq (v : C(State, ℝ)) (u : ℝ) :
      L (heat π u.toNNReal (continuousToL2 π v)) =
        ∫ z : State × State, w z.1 * v z.2 ∂(π ⊗ₘ K u.toNNReal) := by
    rw [hQ, hL, integrated_transition hK w hw hM]
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (orbit_derivative hcl hb t ht)
  rw [hEq b t] at hd
  exact hd.congr (fun u _ => (hEq f u).symm) (hEq f t).symm

private theorem pairing_powers (hcl : Spectrum.IsClosedGraph (gradGraph π))
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    {V F : Ambient → ℝ} (hV : Smooth V) (hF : Smooth F)
    (hgen : ∀ (H : Ambient → ℝ) (hH : Smooth H) (b : C(State, ℝ)),
      (∀ x, b x = spinDiffusionGen V H (ambientConfig x)) →
      HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
        (continuousToL2 π (onSpins H hH.continuous)) (continuousToL2 π b))
    (N : ℕ) :
    OneStep.GeneratorPowers (fun t : ℝ => π ⊗ₘ K t.toNNReal)
      (onSpins F hF.continuous)
      (fun x => rotationEnergy F (ambientConfig x))
      (fun x => spinDiffusionGen V F (ambientConfig x)) N := by
  intro k _ _ w hw hw1 t ht
  let G := onSpins F hF.continuous
  let H (j : ℕ) (v : Ambient) := F v ^ j
  have hH (j : ℕ) : Smooth (H j) := hF.pow j
  let f (j : ℕ) := onSpins (H j) (hH j).continuous
  let b (j : ℕ) :=
    onSpins (spinDiffusionGen V (H j)) (generator_smooth hV (hH j)).continuous
  let c (j : ℕ) (x : State) := (-G x) ^ (k - j) * (k.choose j : ℝ)
  have hcoeff (j : ℕ) : Continuous (c j) := (G.continuous.neg.pow _).mul continuous_const
  have hbounded (j : ℕ) : ∃ M : ℝ, ∀ x, |w x * c j x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcoeff j).continuousOn
    refine ⟨M, fun x => ?_⟩
    rw [abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hw1 x) (abs_nonneg _)).trans (by simpa using hM x trivial)
  let l := Finset.range (k + 1)
  have hd : HasDerivWithinAt
      (fun u => ∑ j ∈ l, ∫ z : State × State, (w z.1 * c j z.1) * f j z.2 ∂(π ⊗ₘ K u.toNNReal))
      (∑ j ∈ l, ∫ z : State × State, (w z.1 * c j z.1) * b j z.2 ∂(π ⊗ₘ K t.toNNReal))
      (Set.Ici 0) t := by
    apply HasDerivWithinAt.fun_sum
    intro j _
    obtain ⟨M, hM⟩ := hbounded j
    exact test_derivative hcl hQ hK (f j) (b j) (hgen (H j) (hH j) (b j) fun _ => rfl)
      _ (hw.mul (hcoeff j).measurable) hM t ht
  have hsum (a : ℕ → C(State, ℝ)) (u : ℝ≥0) :
      (∑ j ∈ l, ∫ z : State × State, (w z.1 * c j z.1) * a j z.2 ∂(π ⊗ₘ K u)) =
        ∫ z : State × State, w z.1 * (∑ j ∈ l, c j z.1 * a j z.2) ∂(π ⊗ₘ K u) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    symm
    apply integral_finsetSum
    intro j _
    obtain ⟨M, hM⟩ := hbounded j
    exact integrable_product (β := β) _ (hw.mul (hcoeff j).measurable) hM (a j) u
  have hexp (x : State) (v : Ambient) :
      (F v - G x) ^ k = ∑ j ∈ l, c j x * H j v := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ => by dsimp [c, H]; ring
  have hfun (x : State) : (fun v => (F v - G x) ^ k) =
      fun v => ∑ j ∈ l, c j x * H j v := funext (hexp x)
  have hfe (z : State × State) :
      (∑ j ∈ l, c j z.1 * f j z.2) = (G z.2 - G z.1) ^ k := by
    exact (hexp z.1 (ambientConfig z.2)).symm
  have hbe (z : State × State) :
      (∑ j ∈ l, c j z.1 * b j z.2) =
        (k : ℝ) * (G z.2 - G z.1) ^ (k - 1) * spinDiffusionGen V F (ambientConfig z.2) +
          (k : ℝ) * (k - 1 : ℝ) * (G z.2 - G z.1) ^ (k - 2) *
            rotationEnergy F (ambientConfig z.2) := by
    change (∑ j ∈ l, c j z.1 * spinDiffusionGen V (H j) (ambientConfig z.2)) = _
    rw [← generator_sum l H (fun j _ => hH j), ← hfun]
    exact generator_power hF (ambientConfig z.2) (G z.1) k
  simp only [hsum, hbe] at hd
  simpa only [hfe] using hd

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

private theorem stationary_two_time (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x) (h0 : K 0 = Kernel.id) :
    OneStep.TwoTimeLaw π (fun t : ℝ => π ⊗ₘ K t.toNNReal) := by
  refine ⟨fun h _ => Measure.fst_compProd _ _, fun h _ => ?_, ?_⟩
  · rw [← pair_map hn hR hβ hq hF hQ hK 0 h.toNNReal, Measure.map_map measurable_snd
      ((hq.measurable 0).prodMk (hq.measurable (0 + h.toNNReal)))]
    exact time_map hn hR hβ hq hF hQ hK _
  · rw [Real.toNNReal_zero, h0, Measure.compProd_id]
    rfl

variable [IsProbabilityMeasure (torusLaw β R R n)]

/-- The one-step bound on raw real increments, with an explicit drift remainder. -/
theorem short_step_moment (C : ℝ) (m : ℕ)
    (hstep : ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
      (νs : ℝ → Measure (X × X)) (G a b : X → ℝ) (B D : ℝ),
      OneStep.TwoTimeLaw ν νs → Measurable G → Measurable a → Measurable b →
      (∀ x, |G x| ≤ B ∧ 0 ≤ a x ∧ a x ≤ B ∧ |b x| ≤ D) → 0 ≤ D →
      OneStep.GeneratorPowers νs G a b (2 * m) →
      ∀ h, 0 ≤ h →
        (∫ z, (G z.2 - G z.1) ^ (2 * m) ∂νs h) ≤
          C * h ^ m * (∫ x, a x ^ m ∂ν) + C * h ^ (2 * m) * D ^ (2 * m))
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) (hq : IsLangevin β R P q)
    (hFeller : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x) (h0 : K 0 = Kernel.id)
    {V F : Ambient → ℝ} (hV : Smooth V) (hF : Smooth F)
    (hgen : ∀ (H : Ambient → ℝ) (hH : Smooth H) (b : C(State, ℝ)),
      (∀ x, b x = spinDiffusionGen V H (ambientConfig x)) →
      HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
        (continuousToL2 π (onSpins H hH.continuous)) (continuousToL2 π b)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s h : ℝ≥0,
      (∫ o, (F (ambientConfig (q (s + h) o)) - F (ambientConfig (q s o))) ^ (2 * m) ∂P) ≤
        C * (h : ℝ) ^ m * (∫ x : State, rotationEnergy F (ambientConfig x) ^ m ∂π) +
          C * (h : ℝ) ^ (2 * m) * D ^ (2 * m) := by
  let G := onSpins F hF.continuous
  let a := onSpins (rotationEnergy F) (rotationEnergy_smooth hF).continuous
  let b := onSpins (spinDiffusionGen V F) (generator_smooth hV hF).continuous
  have ha0 (x : State) : 0 ≤ a x := by
    change 0 ≤ rotationEnergy F (ambientConfig x)
    unfold rotationEnergy
    positivity
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  have hderiv := pairing_powers hcl hQ hK hV hF hgen (2 * m)
  have hstat := stationary_two_time hn hR hβ hq hFeller hQ hK h0
  refine ⟨‖b‖, norm_nonneg _, fun s h => ?_⟩
  have hm := hstep State π _ G a b (max ‖G‖ ‖a‖) ‖b‖ hstat
    G.continuous.measurable a.continuous.measurable b.continuous.measurable
    (fun x => ⟨(G.norm_coe_le_norm x).trans (le_max_left _ _), ha0 x,
      (le_abs_self _).trans ((a.norm_coe_le_norm x).trans (le_max_right _ _)),
      b.norm_coe_le_norm x⟩) (norm_nonneg _) hderiv h h.2
  rw [Real.toNNReal_coe, ← pair_map hn hR hβ hq hFeller hQ hK s h] at hm
  have hc : Continuous (fun z : State × State => (G z.2 - G z.1) ^ (2 * m)) := by fun_prop
  rw [integral_map ((hq.measurable s).prodMk (hq.measurable (s + h))).aemeasurable
    hc.measurable.aestronglyMeasurable] at hm
  exact hm

end

end SigmaModel.FieldReverse
