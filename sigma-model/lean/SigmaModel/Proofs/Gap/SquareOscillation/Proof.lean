module

public import SigmaModel.Statements.Gap.SeamParts
import SigmaModel.Proofs.Cal.ForwardCompose.Product
import SigmaModel.Proofs.Gap.DirectInfluence.Influence
import Mathlib.Tactic.Linarith

/-!
# `GapSquareOscillation`

P2:L5826–5831: two finite vertex laws with the same base, on different periods, and a square in
each with common local labels. The conditional density of the square given the rest is
`exp (-E z)` divided by the integral of `exp (-E)` over the values on the square. Changing the
places of the square one at a time shows that the difference of the two energy changes is at most
the sum of the one-place mismatches `e`, uniformly in the new values. The two integrals are taken
over the same product of copies of the base, so the logarithm of the ratio is at most `∑ i, e i`.

Only the one-site bound of `increments` is used, for integrability; the constants may have any
sign.
-/

public section

open MeasureTheory

namespace SigmaModel.GapSquareOscillation

open Gap

/-- The place of the square at `o` with the local label `i`. -/
private def place {w h : ℕ} (o : Site w w) (i : Fin h × Fin h) : Site w w :=
  o + ((i.1.val : ZMod w), (i.2.val : ZMod w))

private theorem injective_place {w h : ℕ} [NeZero w] (hh : h ≤ w) (o : Site w w) :
    Function.Injective (place (h := h) o) := by
  have key : ∀ a b : Fin h, (a.val : ZMod w) = (b.val : ZMod w) → a = b := fun a b hab => by
    have h2 := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (a.isLt.trans_le hh),
      ZMod.val_natCast_of_lt (b.isLt.trans_le hh)] at h2
    exact Fin.ext h2
  intro i j hij
  have h1 := add_left_cancel hij
  rw [Prod.mk.injEq] at h1
  exact Prod.ext (key _ _ h1.1) (key _ _ h1.2)

private theorem mem_square_iff {w h : ℕ} (o x : Site w w) :
    x ∈ square o h ↔ ∃ i : Fin h × Fin h, place o i = x := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨(⟨k.1, h1⟩, ⟨k.2, h2⟩), rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(i.1.val, i.2.val), ⟨i.1.isLt, i.2.isLt⟩, rfl⟩

section

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X) {h : ℕ} (o : Site v.w v.w)

/-- The array with the values `a` on the square and the values of `z` elsewhere. -/
private noncomputable def paste (z : v.Array) (a : Fin h × Fin h → X) : v.Array :=
  Function.extend (place o) a z

variable (hh : h ≤ v.w)

include hh

private theorem squareRead_paste (z : v.Array) (a : Fin h × Fin h → X) :
    squareRead (h := h) o (paste v o z a) = a := by
  funext i
  exact (injective_place hh o).extend_apply a z i

private theorem paste_update (z : v.Array) (a : Fin h × Fin h → X) (i : Fin h × Fin h) (u : X) :
    paste v o z (Function.update a i u) =
      Function.update (paste v o z a) (place o i) u := by
  funext x
  by_cases hx : ∃ j : Fin h × Fin h, place o j = x
  · obtain ⟨j, rfl⟩ := hx
    have hj := injective_place (h := h) hh o
    by_cases hji : j = i
    · subst hji
      simp [paste, hj.extend_apply]
    · rw [Function.update_of_ne (hj.ne hji)]
      simp [paste, hj.extend_apply, Function.update_of_ne hji]
  · have hxi : x ≠ place o i := fun e => hx ⟨i, e.symm⟩
    rw [Function.update_of_ne hxi]
    simp [paste, Function.extend_apply' _ _ _ hx]

omit hh in
private theorem paste_squareRead (z : v.Array) :
    paste v o z (squareRead (h := h) o z) = z := by
  funext x
  by_cases hx : ∃ j, place (h := h) o j = x
  · rw [paste, Function.extend_def, dite_eq_left hx]
    exact congrArg z hx.choose_spec
  · exact Function.extend_apply' _ _ _ hx

/-- The conditional density of the square given the rest, as one integral over the values on
the square. -/
private theorem conditionalDensity_square (z : v.Array) :
    v.conditionalDensity (square o h) (Finset.univ \ square o h) z =
      Real.exp (-v.energy z) /
        ∫ a, Real.exp (-v.energy (paste v o z a))
          ∂Measure.pi (fun _ : Fin h × Fin h => v.base) := by
  have hnum : v.mass (square o h ∪ Finset.univ \ square o h) z = Real.exp (-v.energy z) := by
    have h1 : ∀ y : v.Array, probPatch Finset.univ z y = z := fun y => by
      funext x
      simp [probPatch]
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    simp [VertexLaw.mass, h1]
  have hden : v.mass (Finset.univ \ square o h) z =
      ∫ a, Real.exp (-v.energy (paste v o z a))
        ∂Measure.pi (fun _ : Fin h × Fin h => v.base) := by
    have hmp := CalForwardCompose.measurePreserving_pi_comp_injective v.base (place (h := h) o)
      (injective_place hh o)
    have hpaste : Measurable fun a : Fin h × Fin h → X => paste v o z a := by
      refine Measurable.of_eval fun x => ?_
      by_cases hx : ∃ j, place (h := h) o j = x
      · obtain ⟨j, rfl⟩ := hx
        simp only [paste, (injective_place hh o).extend_apply]
        exact measurable_pi_apply j
      · simp only [paste, Function.extend_apply' _ _ _ hx]
        exact measurable_const
    have hf : Measurable fun a => Real.exp (-v.energy (paste v o z a)) :=
      Real.measurable_exp.comp (v.measurable_energy.comp hpaste).neg
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable,
      VertexLaw.mass]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h1 : probPatch (Finset.univ \ square o h) z y =
        paste v o z (fun i : Fin h × Fin h => y (place o i)) := by
      funext x
      by_cases hx : ∃ j, place (h := h) o j = x
      · obtain ⟨j, rfl⟩ := hx
        have hj : place o j ∈ square o h := (mem_square_iff o _).mpr ⟨j, rfl⟩
        simp [probPatch, hj, paste, (injective_place hh o).extend_apply]
      · have hj : x ∉ square o h := fun c => hx ((mem_square_iff o _).mp c)
        simp [probPatch, hj, paste, Function.extend_apply' _ _ _ hx]
    simp only [h1]
  rw [VertexLaw.conditionalDensity, hnum, hden]

/-- The integrand over the square is integrable with a positive integral. -/
private theorem integrable_paste {C : ℝ}
    (hC : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C) (z : v.Array) :
    Integrable (fun a => Real.exp (-v.energy (paste v o z a)))
        (Measure.pi fun _ : Fin h × Fin h => v.base) ∧
      0 < ∫ a, Real.exp (-v.energy (paste v o z a))
        ∂Measure.pi (fun _ : Fin h × Fin h => v.base) := by
  have hpaste : Measurable fun a : Fin h × Fin h → X => paste v o z a := by
    refine Measurable.of_eval fun x => ?_
    by_cases hx : ∃ j, place (h := h) o j = x
    · obtain ⟨j, rfl⟩ := hx
      simp only [paste, (injective_place hh o).extend_apply]
      exact measurable_pi_apply j
    · simp only [paste, Function.extend_apply' _ _ _ hx]
      exact measurable_const
  have hint : Integrable (fun a => Real.exp (-v.energy (paste v o z a)))
      (Measure.pi fun _ : Fin h × Fin h => v.base) := by
    refine Integrable.of_bound
      (Real.measurable_exp.comp (v.measurable_energy.comp hpaste).neg).aestronglyMeasurable
      (Real.exp (C * (Finset.univ : v.Sites).card - v.energy z))
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have h1 := GapDirectInfluence.abs_piecewise_sub_le v.energy C hC Finset.univ
      (paste v o z a) z
    rw [Finset.piecewise_univ, abs_le] at h1
    linarith [h1.1]
  exact ⟨hint, integral_exp_pos hint⟩

end

/-- One-place mismatches add up to the mismatch of the whole square. -/
private theorem abs_paste_sub_le {X : Type*} [MeasurableSpace X] (v v' : VertexLaw X) {h : ℕ}
    (o : Site v.w v.w) (o' : Site v'.w v'.w) (hh : h ≤ v.w) (hh' : h ≤ v'.w)
    (e : Fin h × Fin h → ℝ)
    (he : ∀ (i : Fin h × Fin h) (z : v.Array) (z' : v'.Array) (u : X),
      squareRead (h := h) o z = squareRead (h := h) o' z' →
      |(v.energy (Function.update z (place o i) u) - v.energy z) -
        (v'.energy (Function.update z' (place o' i) u) - v'.energy z')| ≤ e i)
    (z : v.Array) (z' : v'.Array) (hz : squareRead (h := h) o z = squareRead (h := h) o' z')
    (a : Fin h × Fin h → X) :
    |(v.energy (paste v o z a) - v.energy z) -
      (v'.energy (paste v' o' z' a) - v'.energy z')| ≤ ∑ i, e i := by
  classical
  set b := squareRead (h := h) o z with hb
  have key : ∀ T : Finset (Fin h × Fin h),
      |(v.energy (paste v o z (T.piecewise a b)) - v.energy z) -
        (v'.energy (paste v' o' z' (T.piecewise a b)) - v'.energy z')| ≤ ∑ i ∈ T, e i := by
    intro T
    induction T using Finset.induction with
    | empty =>
      have h0 : paste v o z b = z := paste_squareRead v o z
      have h0' : paste v' o' z' b = z' := by rw [hz]; exact paste_squareRead v' o' z'
      simp [h0, h0']
    | insert i T hi ih =>
      have hstep := he i (paste v o z (T.piecewise a b)) (paste v' o' z' (T.piecewise a b)) (a i)
        (by rw [squareRead_paste v o hh, squareRead_paste v' o' hh'])
      rw [← paste_update v o hh, ← paste_update v' o' hh', ← Finset.piecewise_insert] at hstep
      rw [Finset.sum_insert hi]
      rw [abs_le] at hstep ih ⊢
      constructor <;> linarith [hstep.1, hstep.2, ih.1, ih.2]
  simpa using key Finset.univ

/-- Comparison of the two normalised Boltzmann factors when the energy changes are within `M`. -/
private theorem abs_log_ratio_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (x y M : ℝ)
    (hf : Integrable (fun a => Real.exp (-f a)) μ) (hg : Integrable (fun a => Real.exp (-g a)) μ)
    (hfp : 0 < ∫ a, Real.exp (-f a) ∂μ) (hgp : 0 < ∫ a, Real.exp (-g a) ∂μ)
    (h : ∀ a, |(f a - x) - (g a - y)| ≤ M) :
    |Real.log ((Real.exp (-x) / ∫ a, Real.exp (-f a) ∂μ) /
      (Real.exp (-y) / ∫ a, Real.exp (-g a) ∂μ))| ≤ M := by
  set I := ∫ a, Real.exp (-f a) ∂μ with hI
  set J := ∫ a, Real.exp (-g a) ∂μ with hJ
  have h1 : J ≤ Real.exp (M + x - y) * I := by
    rw [hI, hJ, ← integral_const_mul]
    refine integral_mono hg (hf.const_mul _) fun a => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (h a)).2]
  have h2 : I ≤ Real.exp (M + y - x) * J := by
    rw [hI, hJ, ← integral_const_mul]
    refine integral_mono hf (hg.const_mul _) fun a => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (h a)).1]
  have l1 := Real.log_le_log hgp h1
  have l2 := Real.log_le_log hfp h2
  rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' hgp.ne', Real.log_exp] at l2
  rw [Real.log_div (div_pos (Real.exp_pos _) hfp).ne' (div_pos (Real.exp_pos _) hgp).ne',
    Real.log_div (Real.exp_pos _).ne' hfp.ne', Real.log_div (Real.exp_pos _).ne' hgp.ne',
    Real.log_exp, Real.log_exp, abs_le]
  constructor <;> linarith

end SigmaModel.GapSquareOscillation

namespace SigmaModel

open Gap GapSquareOscillation

theorem GapSquareOscillation.proof : GapSquareOscillation.Stmt := by
  intro X _ v v' hbase C c hinc hinc' o o' h _ hh hh' e he z z' hz
  have hf := integrable_paste v o hh hinc.1 z
  have hg := integrable_paste v' o' hh' hinc'.1 z'
  rw [conditionalDensity_square v o hh, conditionalDensity_square v' o' hh']
  rw [← hbase] at hg ⊢
  exact abs_log_ratio_le _ _ _ _ _ _ hf.1 hg.1 hf.2 hg.2
    fun a => abs_paste_sub_le v v' o o' hh hh' e he z z' hz a

end SigmaModel
