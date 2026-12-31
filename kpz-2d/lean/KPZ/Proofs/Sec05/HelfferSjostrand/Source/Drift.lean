module

public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Closed.FoundationsValueDrift
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Trial.Recursion
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec05.Trial.Spatial
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The one-position drift in (2.6)

The free transfer evolves the test backward in time. Lemma 5.2 then gives the integrated
drift contributed by the normalization of the maximiser.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace KPZ.HelfferSjostrand.Source

private theorem integral_one_position (m : Measure Plane) [SigmaFinite m]
    (f : (Fin 1 → Plane) → ℝ) :
    (∫ X, f X ∂Measure.pi (fun _ : Fin 1 => m)) = ∫ y, f (fun _ => y) ∂m := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Plane)
  have he := (measurePreserving_piUnique (fun _ : Fin 1 => m)).integral_comp'
    (fun y => f (e.symm y))
  have hsymm (y : Plane) : e.symm y = fun _ => y := by
    funext i
    rw [Subsingleton.elim i (default : Fin 1)]
    exact e.apply_symm_apply y
  change (∫ X, f (e.symm (e X)) ∂Measure.pi (fun _ : Fin 1 => m)) =
    ∫ y, f (e.symm y) ∂m at he
  rw [show (fun X => f (e.symm (e X))) = f from
    funext fun X => congrArg f (e.symm_apply_apply X)] at he
  simpa only [hsymm] using he

private local instance (s : ℝ) (h : Plane → ℝ) (x : Plane) :
    SigmaFinite (maximiser s h x) := by
  unfold maximiser
  infer_instance

/-- The expected time integral in Lemma 5.2 for one position (`n = 1`, `𝖟 = 0` in (5.4)). -/
public theorem one_position_drift
    (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsRegularWhiteNoise l ξ P)
    (h : Height) (hh : IsPeriodic l h) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (a : Plane → ℝ) (ha : Measurable a) (hap : IsPeriodic l a)
    {C : ℝ} (hC : ∀ x, |a x| ≤ C) :
    let S := s + T
    let m t ω := maximiser (S - t) (flow η d v ξ 0 t h ω) 0
    let g t y := freeTransfer l s (S - t) (fun X : Fin 1 → Plane => a (X 0)) (fun _ => y)
    let D t ω := ∫ y, (pairing η d v l (m t ω) (m t ω) -
      (∫ z, torusPotential η d v l (y - z) ∂m t ω)) * g t y ∂m t ω
    Integrable (fun ω => ∫ y, a y ∂maximiser s (flow η d v ξ 0 T h ω) 0) P ∧
    Integrable (fun p : ℝ × Ω => D p.1 p.2) ((volume.restrict (Icc 0 T)).prod P) ∧
    (∫ ω, ∫ y, a y ∂maximiser s (flow η d v ξ 0 T h ω) 0 ∂P) =
      (∫ y, g 0 y ∂maximiser S h 0) + ∫ t in (0 : ℝ)..T, ∫ ω, D t ω ∂P := by
  let S := s + T
  let f (X : Fin 1 → Plane) := a (X 0)
  let g (t : ℝ) := freeTransfer l s (S - t) f
  have hf : Measurable f := ha.comp (measurable_pi_apply 0)
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hST : S - T = s := add_sub_cancel_right s T
  have hgT : g T = f := by
    funext X
    simp only [g, hST, freeTransfer, lt_irrefl, ite_false]
  have hgm : Measurable (Function.uncurry g) := by
    exact (Trial.measurable_freeTransfer_param (l)
      (r := fun _ : ℝ => s) (t := fun t : ℝ => S - t) measurable_const
      (measurable_const.sub measurable_id) (f := fun _ => f) (hf.comp measurable_snd))
  have hgb (t : ℝ) (X : Fin 1 → Plane) : |g t X| ≤ C :=
    Trial.transfer_sup hl hlt hs hf (fun Y => hC (Y 0)) X
  have hb (r t : ℝ) (X : Fin 1 → Plane) :
      freeTransfer l r t (fun _ => 0) X = 0 := by
    by_cases hrt : r < t <;> simp only [freeTransfer, hrt, ite_true, ite_false, mul_zero,
      integral_zero]
  have H := Foundations.valueDrift η d v l hd hv hdl hlt Ω P ξ hξ h hh 1 S T 0 hT
    (by dsimp only [S]; linarith only [hs]) g (fun _ _ => 0) hgm measurable_const
    ⟨C, fun t _ X => ⟨hgb t X, by simpa only [abs_zero] using (abs_nonneg _).trans (hC 0)⟩⟩
    (fun _ _ => ⟨Trial.transfer_periodic (fun β hβ X => hap (β 0) (hβ 0) (X 0)),
      fun _ _ _ => rfl⟩)
    (fun t _ X => by simp only [hgT, hST, hb, intervalIntegral.integral_zero, add_zero]; rfl)
    (fun _ => 1) contDiff_const
    ⟨1, 0, fun j _ y => by
      rw [iteratedDeriv_const]
      split_ifs <;> simp⟩
  have hx (X : Fin 1 → Plane) : (fun _ : Fin 1 => X 0) = X :=
    funext fun i => congrArg X (Subsingleton.elim 0 i)
  have hEmpty : Finset.Ioi (0 : Fin 1) = ∅ := by
    ext j
    rw [Subsingleton.elim j 0]
    simp
  have hcoef : (-((2 * 1 + 1) * 0) + (1 + 1) * 1) / 2 = (1 : ℝ) := by norm_num
  dsimp only at H
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, hgT, hST, deriv_const,
    iteratedDeriv_const, OfNat.ofNat_ne_zero, ite_false, Nat.cast_one, Fin.sum_univ_one,
    hEmpty, Finset.sum_empty, zero_add, sub_zero, zero_sub, hcoef, neg_mul] at H
  have combine (A B G : ℝ) : -(A * G) + B * G = (B - A) * G := by ring
  simp only [combine, f, integral_one_position] at H
  exact H

end KPZ.HelfferSjostrand.Source
