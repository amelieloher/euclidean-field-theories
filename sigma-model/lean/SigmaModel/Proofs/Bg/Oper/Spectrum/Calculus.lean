module

public import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent
public import SigmaModel.Proofs.Bg.Oper.Spectrum.BorelOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The bounded Borel calculus of the closed form

`SpectrumCalculus` for the form and shifted inverse at L219–L241 and L8155–L8163.
The positive interval coordinate is (x=(1+r)^{-1}).
-/

public section

noncomputable section

namespace SigmaModel.Bg

open Filter MeasureTheory Spectrum
open scoped InnerProductSpace NNReal Topology

local notation "I" => ResolventInterval

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private def energy (x : I) : ℝ≥0 := Real.toNNReal (x.val⁻¹ - 1)

private theorem measurable_energy : Measurable energy := by
  unfold energy
  fun_prop

private theorem lift_symbol {m : ℝ≥0 → ℂ} (hm : IsSymbol m) : IsIntervalSymbol (m ∘ energy) :=
  ⟨hm.1.comp measurable_energy, let ⟨C, hC⟩ := hm.2; ⟨C, fun x => hC (energy x)⟩⟩

private def formOperator (S : CompactSpectrum E) (m : ℝ≥0 → ℂ) : E →L[ℂ] E := by
  classical
  exact if hm : IsSymbol m then S.borelOperator (lift_symbol hm) else 0

private theorem formOperator_symbol (S : CompactSpectrum E) {m : ℝ≥0 → ℂ} (hm : IsSymbol m) :
    formOperator S m = S.borelOperator (lift_symbol hm) := by
  classical
  exact dite_eq_left hm

private theorem formOperator_calculus (S : CompactSpectrum E) : IsCalculus (formOperator S) := by
  constructor
  · have h : IsSymbol (fun _ => 1) := ⟨measurable_const, 1, by simp⟩
    rw [formOperator_symbol S h]
    exact (S.borelOperator_continuousCalc 1).trans (map_one _)
  · intro m n hm hn
    have h : IsSymbol (fun x => m x + n x) := by
      obtain ⟨C, hC⟩ := hm.2
      obtain ⟨D, hD⟩ := hn.2
      exact ⟨hm.1.add hn.1, C + D, fun x => (norm_add_le ..).trans (add_le_add (hC x) (hD x))⟩
    simp only [formOperator_symbol S h, formOperator_symbol S hm, formOperator_symbol S hn]
    exact S.borelOperator_add (lift_symbol hm) (lift_symbol hn)
  · intro c m hm
    have h : IsSymbol (fun x => c * m x) := by
      obtain ⟨C, hC⟩ := hm.2
      exact ⟨measurable_const.mul hm.1, ‖c‖ * C, fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩
    simp only [formOperator_symbol S h, formOperator_symbol S hm]
    exact S.borelOperator_smul (lift_symbol hm) c
  · intro m n hm hn
    have h : IsSymbol (fun x => m x * n x) := by
      obtain ⟨C, hC⟩ := hm.2
      obtain ⟨D, hD⟩ := hn.2
      exact ⟨hm.1.mul hn.1, C * D, fun x => by
        rw [norm_mul]
        exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩
    simp only [formOperator_symbol S h, formOperator_symbol S hm, formOperator_symbol S hn]
    exact S.borelOperator_mul (lift_symbol hm) (lift_symbol hn)
  · intro m hm
    have h : IsSymbol (fun x => star (m x)) := by
      obtain ⟨C, hC⟩ := hm.2
      exact ⟨continuous_star.measurable.comp hm.1, C, by simpa only [norm_star] using hC⟩
    simp only [formOperator_symbol S h, formOperator_symbol S hm]
    exact S.borelOperator_star (lift_symbol hm)
  · intro m hm hp
    rw [formOperator_symbol S hm]
    exact S.borelOperator_positive (lift_symbol hm) fun x => hp (energy x)
  · intro m hm C hC hb
    rw [formOperator_symbol S hm]
    exact S.borelOperator_norm_le (lift_symbol hm) hC fun x => hb (energy x)
  · intro m a C hm ha hb ht f
    simp only [formOperator_symbol S (hm _), formOperator_symbol S ha]
    exact S.borelOperator_strong_limit C (fun j => lift_symbol (hm j)) (lift_symbol ha)
      (fun j x => hb j (energy x)) (fun x => ht (energy x)) f

private def denominator (s : ℝ) : C(I, ℂ) :=
  (s : ℂ) • 1 + (1 - (s : ℂ)) • intervalCoordinate

private theorem denominator_apply (s : ℝ) (x : I) :
    denominator s x = ((s + (1 - s) * x.val : ℝ) : ℂ) := by
  change (s : ℂ) * 1 + (1 - (s : ℂ)) * (x.val : ℂ) = _
  push_cast
  ring

private theorem real_denominator_pos {s : ℝ} (hs : 0 < s) (x : I) :
    0 < s + (1 - s) * x.val := by
  rcases x.property.2.eq_or_lt with hx | hx
  · rw [hx]
    linarith
  · nlinarith only [mul_pos hs (sub_pos.mpr hx), x.property.1]

private theorem denominator_ne_zero {s : ℝ} (hs : 0 < s) (x : I) : denominator s x ≠ 0 := by
  rw [denominator_apply, Ne, Complex.ofReal_eq_zero]
  exact (real_denominator_pos hs x).ne'

private def invDenominator (s : ℝ) (hs : 0 < s) : C(I, ℂ) :=
  ⟨fun x => (denominator s x)⁻¹, (denominator s).continuous.inv₀ (denominator_ne_zero hs)⟩

private theorem eval_denominator (S : CompactSpectrum E) (s : ℝ) :
    S.continuousCalc (denominator s) = (s : ℂ) • 1 + (1 - (s : ℂ)) • S.resolvent := by
  rw [denominator, map_add, map_smul, map_smul, map_one, S.continuousCalc_coordinate]

private theorem shifted_symbol {s : ℝ} (hs : 0 < s) : IsSymbol (resolventSymbol s) := by
  refine ⟨by unfold resolventSymbol; fun_prop, 1, fun r => ?_⟩
  have h : 1 ≤ 1 + s * (r : ℝ) := le_add_of_nonneg_right (mul_nonneg hs.le r.property)
  have hp : 0 < 1 + s * (r : ℝ) := zero_lt_one.trans_le h
  have he : resolventSymbol s r = (((1 + s * (r : ℝ))⁻¹ : ℝ) : ℂ) := by
    unfold resolventSymbol
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact inv_le_one_of_one_le₀ h

private theorem energy_resolvent {s : ℝ} (hs : 0 < s) {x : I} (hx : x ≠ intervalZero) :
    resolventSymbol s (energy x) = (intervalCoordinate * invDenominator s hs) x := by
  have hx0 : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have hxpos := lt_of_le_of_ne x.property.1 hx0.symm
  have he : 0 ≤ x.val⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hxpos).2 x.property.2)
  have hp : 0 < 1 + s * (x.val⁻¹ - 1) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.le he)
  have hreal : (1 + s * (x.val⁻¹ - 1))⁻¹ = x.val * (s + (1 - s) * x.val)⁻¹ := by
    field_simp [hx0, hp.ne', (real_denominator_pos hs x).ne']
    ring
  change ((1 : ℂ) + (s : ℂ) * (((energy x : ℝ) : ℂ)))⁻¹ =
    (x.val : ℂ) * (denominator s x)⁻¹
  rw [energy, Real.coe_toNNReal _ he, denominator_apply]
  simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
    using congrArg Complex.ofReal hreal

private theorem eval_shifted (S : CompactSpectrum E) (hinj : Function.Injective S.resolvent)
    {s : ℝ} (hs : 0 < s) :
    formOperator S (resolventSymbol s) =
      S.resolvent * S.continuousCalc (invDenominator s hs) := by
  rw [formOperator_symbol S (shifted_symbol hs), ← S.continuousCalc_coordinate, ← map_mul,
    ← S.borelOperator_continuousCalc]
  refine S.borelOperator_congr_ae _ _ fun f => ?_
  have hnull : ∀ᵐ x ∂S.measure f, x ∉ ({intervalZero} : Set I) :=
    ae_iff.mpr (by simpa using S.measure_zero_atom hinj f)
  exact hnull.mono fun x hx => energy_resolvent hs hx

private theorem denominator_solve (S : CompactSpectrum E) {s : ℝ} (hs : 0 < s) (f : E) :
    let g := S.continuousCalc (invDenominator s hs) f
    (s : ℂ) • g + (1 - (s : ℂ)) • S.resolvent g = f := by
  dsimp only
  have he : denominator s * invDenominator s hs = 1 := by
    ext x
    exact mul_inv_cancel₀ (denominator_ne_zero hs x)
  have h := congrArg (fun a : C(I, ℂ) => S.continuousCalc a f) he
  have h' : S.continuousCalc (denominator s * invDenominator s hs) f = f := by
    simpa only [map_one, one_apply_eq_self] using h
  simpa only [map_mul, mul_apply_eq_comp, eval_denominator, add_apply,
    smul_apply, one_apply_eq_self] using h'

omit [CompleteSpace E] [CompleteSpace F] in
private theorem shift_weak_equation {G : Submodule ℂ (WithLp 2 (E × F))}
    {s : ℝ} {f g : E} {u : WithLp 2 (E × F)} (hu : SolvesGraphForm G 1 g u)
    (hf : (s : ℂ) • g + (1 - (s : ℂ)) • u.fst = f) :
    SolvesGraphForm G s f u := by
  refine ⟨hu.1, fun v hv => ?_⟩
  have he := hu.2 v hv
  change ⟪u.fst, v.fst⟫_ℂ + (1 : ℂ) * ⟪u.snd, v.snd⟫_ℂ = ⟪g, v.fst⟫_ℂ at he
  have hc : (starRingEnd ℂ) (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  simp only [← hf, inner_add_left, inner_smul_left, map_sub, map_one, hc]
  linear_combination (s : ℂ) * he

omit [CompleteSpace F] in
private theorem formOperator_resolvent (S : CompactSpectrum E)
    (hinj : Function.Injective S.resolvent) {G : Submodule ℂ (WithLp 2 (E × F))}
    (hunit : ∀ g : E, ∃! u : WithLp 2 (E × F), SolvesGraphForm G 1 g u ∧ u.fst = S.resolvent g)
    (s : ℝ) (hs : 0 < s) (f : E) :
    ∃! u : WithLp 2 (E × F), SolvesGraphForm G s f u ∧
      u.fst = formOperator S (resolventSymbol s) f := by
  let g := S.continuousCalc (invDenominator s hs) f
  obtain ⟨u, ⟨hu, hfst⟩, _⟩ := hunit g
  have hf : (s : ℂ) • g + (1 - (s : ℂ)) • S.resolvent g = f := denominator_solve S hs f
  rw [← hfst] at hf
  have hweak := shift_weak_equation hu hf
  refine ⟨u, ⟨hweak, ?_⟩, fun v hv => solvesGraphForm_unique hs hv.1 hweak⟩
  rw [eval_shifted S hinj hs, mul_apply_eq_comp]
  exact hfst

/-- The bounded Borel calculus normalized by every positive form resolvent. -/
theorem SpectrumCalculus.proof : SpectrumCalculus.Stmt := by
  intro E _ _ _ F _ _ _ G hG
  obtain ⟨R, hR, hn, hinj, hunit⟩ := SpectrumGraphResolvent.proof E F G hG
  let S := CompactSpectrum.ofResolvent hR hn
  exact ⟨formOperator S, hG, formOperator_calculus S, formOperator_resolvent S hinj hunit⟩

end SigmaModel.Bg

