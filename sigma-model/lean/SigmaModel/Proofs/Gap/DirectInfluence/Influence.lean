module

public import SigmaModel.Statements.Gap.Density
public import SigmaModel.Proofs.Gap.DirectInfluence.Telescope
import SigmaModel.Proofs.Gap.DirectInfluence.LogIntegral
import Mathlib.Tactic.Linarith

/-!
# `GapDirectInfluence` (`u.gap.direct`)

P2:L5780–5781: at fixed remaining sites, changing the prescriptions on `T` alters the
conditional log density on a projection `S` of the free set `A` by at most `I(A, T)`.
The oscillation of the difference of the two log weights is bounded by telescoping the mixed
increments; both conditional masses are then compared with the same two constants.
-/

public section

open MeasureTheory

namespace SigmaModel.GapDirectInfluence

open SigmaModel.Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

/-- The weight with prescriptions is integrable and has a positive integral. -/
theorem integrable_and_mass_pos (C : ℝ)
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C)
    (S : v.Sites) (q : v.Array) :
    Integrable (fun z => Real.exp (-v.energy (probPatch S q z)))
        (Measure.pi fun _ => v.base) ∧ 0 < v.mass S q := by
  have hm : Measurable (fun z : v.Array => probPatch S q z) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ S
    · simp only [probPatch, ite_eq_left hi]
      exact measurable_const
    · simp only [probPatch, ite_eq_right hi]
      exact measurable_pi_apply i
  have hint : Integrable (fun z => Real.exp (-v.energy (probPatch S q z)))
      (Measure.pi fun _ => v.base) := by
    refine Integrable.of_bound
      (Real.measurable_exp.comp (v.measurable_energy.comp hm).neg).aestronglyMeasurable
      (Real.exp (C * (Finset.univ : v.Sites).card - v.energy q))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have h1 := abs_piecewise_sub_le v.energy C h Finset.univ (probPatch S q z) q
    rw [Finset.piecewise_univ, abs_le] at h1
    linarith [h1.1]
  exact ⟨hint, integral_exp_pos hint⟩

/-- The difference of the log weights with prescriptions `q` and `q'` outside `A` has
oscillation at most `I(A, T)`. -/
theorem oscillation_le (C c : ℝ)
    (h : ∀ q x y u z, x ≠ y →
      |v.energy (Function.update (Function.update q x u) y z) -
        v.energy (Function.update q x u) - v.energy (Function.update q y z) +
        v.energy q| ≤ C * Real.exp (-c * siteDist x y))
    (A T : v.Sites) (hAT : Disjoint A T) (q q' : v.Array) (hq : ∀ x ∉ T, q x = q' x)
    (w w' : v.Array) :
    (v.energy (probPatch (Finset.univ \ A) q w) -
        v.energy (probPatch (Finset.univ \ A) q' w)) -
      (v.energy (probPatch (Finset.univ \ A) q w') -
        v.energy (probPatch (Finset.univ \ A) q' w')) ≤ interaction C c A T := by
  set r := probPatch (Finset.univ \ A) q' w' with hr
  have hTA : ∀ i ∈ T, i ∉ A := fun i hi ha => Finset.disjoint_left.1 hAT ha hi
  have e1 : A.piecewise w r = probPatch (Finset.univ \ A) q' w := by
    funext i
    by_cases hi : i ∈ A <;> simp [hr, probPatch, hi]
  have e2 : T.piecewise q r = probPatch (Finset.univ \ A) q w' := by
    funext i
    by_cases hi : i ∈ T
    · simp [probPatch, hi, hTA i hi]
    · by_cases ha : i ∈ A <;> simp [hr, probPatch, hi, ha, hq i hi]
  have e3 : T.piecewise q (probPatch (Finset.univ \ A) q' w) =
      probPatch (Finset.univ \ A) q w := by
    funext i
    by_cases hi : i ∈ T
    · simp [probPatch, hi, hTA i hi]
    · by_cases ha : i ∈ A <;> simp [probPatch, hi, ha, hq i hi]
  have hm := abs_mixed_piecewise_le v.energy
    (fun x y => C * Real.exp (-c * siteDist x y)) h A T hAT w q r
  rw [e1, e2, e3] at hm
  have hi : ∑ x ∈ A, ∑ y ∈ T, C * Real.exp (-c * siteDist x y) = interaction C c A T := by
    simp only [interaction, Finset.mul_sum]
  rw [hi] at hm
  have := (abs_le.1 hm).2
  linarith

end SigmaModel.GapDirectInfluence

namespace SigmaModel

open Gap GapDirectInfluence

/-- `u.gap.direct`, P2:L5780–5781. -/
theorem GapDirectInfluence.proof : GapDirectInfluence.Stmt := by
  intro X _ v C c _ _ hinc A T S hAT hSA q q' hq
  obtain ⟨h1, h2⟩ := hinc
  set P : v.Sites := Finset.univ \ A with hP
  set H : v.Array → ℝ := fun w =>
    v.energy (probPatch P q w) - v.energy (probPatch P q' w) with hH
  have hosc : ∀ w w', H w - H w' ≤ interaction C c A T := fun w w' =>
    oscillation_le v C c h2 A T hAT q q' hq w w'
  have : Nonempty v.Array := ⟨q⟩
  have hbdd : BddBelow (Set.range H) := by
    refine ⟨H q - interaction C c A T, ?_⟩
    rintro _ ⟨w, rfl⟩
    linarith [hosc q w]
  set m := ⨅ w, H w with hm
  have hlow : ∀ w, m ≤ H w := fun w => ciInf_le hbdd w
  have hhigh : ∀ w, H w ≤ m + interaction C c A T := fun w => by
    have : H w - interaction C c A T ≤ m := le_ciInf fun w' => by linarith [hosc w w']
    linarith
  have key : ∀ U : v.Sites, P ⊆ U → (∀ i ∈ U, i ∉ P → q i = q' i) →
      -(m + interaction C c A T) ≤ Real.log (v.mass U q) - Real.log (v.mass U q') ∧
        Real.log (v.mass U q) - Real.log (v.mass U q') ≤ -m := by
    intro U hPU hU
    obtain ⟨hi, hp⟩ := integrable_and_mass_pos v C h1 U q
    obtain ⟨hi', hp'⟩ := integrable_and_mass_pos v C h1 U q'
    have hsplit : ∀ z, Real.exp (-v.energy (probPatch U q z)) =
        Real.exp (-H (probPatch U q z)) * Real.exp (-v.energy (probPatch U q' z)) := by
      intro z
      have e1 : probPatch P q (probPatch U q z) = probPatch U q z := by
        funext i
        by_cases hi : i ∈ P
        · simp [probPatch, hi, hPU hi]
        · simp [probPatch, hi]
      have e2 : probPatch P q' (probPatch U q z) = probPatch U q' z := by
        funext i
        by_cases hi : i ∈ P
        · simp [probPatch, hi, hPU hi]
        · by_cases hiU : i ∈ U
          · simp [probPatch, hi, hiU, hU i hiU hi]
          · simp [probPatch, hi, hiU]
      rw [← Real.exp_add]
      simp only [hH, e1, e2]
      ring_nf
    refine log_integral_sub_mem hi hi' hp hp' _ _ (fun z => ?_) (fun z => ?_)
    · rw [hsplit z]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      exact neg_le_neg (hhigh _)
    · rw [hsplit z]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      exact neg_le_neg (hlow _)
  have hSP := key (S ∪ P) Finset.subset_union_right fun i hi hiP => by
    have hiS : i ∈ S := (Finset.mem_union.1 hi).resolve_right hiP
    exact hq i fun hiT => Finset.disjoint_left.1 hAT (hSA hiS) hiT
  have hPP := key P subset_rfl fun i hi hiP => absurd hi hiP
  have hpos : ∀ (U : v.Sites) (p : v.Array), 0 < v.mass U p := fun U p =>
    (integrable_and_mass_pos v C h1 U p).2
  have hcd : ∀ p : v.Array, 0 < v.conditionalDensity S P p := fun p =>
    div_pos (hpos _ _) (hpos _ _)
  rw [Real.log_div (hcd q).ne' (hcd q').ne']
  unfold VertexLaw.conditionalDensity
  rw [Real.log_div (hpos _ _).ne' (hpos _ _).ne',
    Real.log_div (hpos _ _).ne' (hpos _ _).ne', abs_le]
  constructor <;> linarith [hSP.1, hSP.2, hPP.1, hPP.2]

end SigmaModel
