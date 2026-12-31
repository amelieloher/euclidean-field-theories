module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.Decoupled
import Phi44Eps.Proofs.S5.Comparison.Interaction
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Sources.Finite
import Mathlib.Probability.Independence.Integration

/-!
# A part of the sites with its own law, independent of the rest

Paper `paper/phi44eps.tex`, line 1007: "On a torus we compare `E_R` with the ferromagnet in which `Λ` has the free law and is independent of the rest." This is Lemma 5.2 for an injection `f` of a finite set
`X` into a finite set `Y`, and couplings on `X` that are at most those on `Y` between the images.

* `pairMoment_le_part`: the inequality (e.ferro.cut) in this form.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FiniteSet

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- At zero field the spins have mean zero. -/
private theorem integral_spin_eq_zero {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix Y Y ℝ) (x : Y) : ∫ φ, φ x ∂ferroLaw g b J 0 = 0 := by
  have h1 : ∫ φ, φ x ∂ferroLaw g b J 0 = ∫ φ, -φ x ∂ferroLaw g b J 0 := by
    have h2 := Sources.ferroLaw_map_neg hg b J (0 : Y → ℝ)
    rw [neg_zero] at h2
    conv_lhs => rw [← h2]
    exact integral_map measurable_neg.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
  rw [integral_neg] at h1
  linarith

/-- The couplings `J` on the image of `X`, carried to `Y`: `∑_{v'} 1_{f(v') = v} J(u,v')`. -/
@[expose] noncomputable def partCoupling (f : X → Y) (J : Matrix X X ℝ) (u : X) (v : Y) : ℝ := open Classical in ∑ v', if f v' = v then J u v' else 0

omit [Fintype Y] in
private theorem partCoupling_apply {f : X → Y} (hf : Function.Injective f) (J : Matrix X X ℝ) (u v : X) : partCoupling f J u (f v) = J u v := by
  classical
  simp only [partCoupling, hf.eq_iff, sum_ite_eq', mem_univ, ite_true]

omit [Fintype Y] in
private theorem partCoupling_of_notMem {f : X → Y} (J : Matrix X X ℝ) (u : X) {v : Y} (hv : v ∉ Set.range f) : partCoupling f J u v = 0 := by
  classical
  exact sum_eq_zero fun v' _ => ite_eq_right fun h => hv ⟨v', h⟩

/-- The ferromagnet on `Y` in which the image of `X` has the law of `X` and is independent of the rest. -/
private theorem exists_part {f : X → Y} (hf : Function.Injective f) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} {J' : Matrix Y Y ℝ}
    (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hle : ∀ u v, J u v ≤ J' (f u) (f v)) :
    ∃ K : Matrix Y Y ℝ, IsFerromagnetic K ∧ (∀ y z, K y z ≤ J' y z) ∧ (∀ u v, K (f u) v = partCoupling f J u v) ∧
      (∀ u v, pairMoment (ferroLaw g b K 0) (f u) (f v) = pairMoment (ferroLaw g b J 0) u v) ∧
      ∀ u, ∀ y ∉ Set.range f, pairMoment (ferroLaw g b K 0) (f u) y = 0 := by
  classical
  let p : Y → Prop := fun y => y ∈ Set.range f
  let instFintypeFiniteSetRange : Fintype {y // p y} := Subtype.fintype p
  let e : X ≃ {y // p y} := Equiv.ofInjective f hf
  let K : Matrix Y Y ℝ := fun y z => if hy : p y then (if hz : p z then J (e.symm ⟨y, hy⟩) (e.symm ⟨z, hz⟩) else 0) else (if p z then 0 else J' y z)
  have hp (u : X) : p (f u) := ⟨u, rfl⟩
  have hKf (u v : X) : K (f u) (f v) = J u v := by
    have he (u : X) : e.symm ⟨f u, hp u⟩ = u := e.symm_apply_apply u
    simp only [K, hp, dite_true, he]
  have hdec := ferroLawDecoupled Y p g b K 0 hg fun y z hy hz => by simp only [K, hy, hz, dite_true, dite_false, ite_true, and_self]
  refine ⟨K, ⟨Matrix.IsSymm.ext fun y z => ?_, fun y z hyz => ?_⟩, fun y z => ?_, fun u v => ?_, fun u v => ?_, fun u y hy => ?_⟩
  · by_cases hy : p y <;> by_cases hz : p z <;> simp only [K, hy, hz, dite_true, dite_false, ite_true, ite_false]
    · exact hJ.1.apply _ _
    · exact hJ'.1.apply _ _
  · by_cases hy : p y <;> by_cases hz : p z <;> simp only [K, hy, hz, dite_true, dite_false, ite_true, ite_false, le_refl]
    · exact hJ.2 _ _ fun h => hyz (congrArg Subtype.val (e.symm.injective h))
    · exact hJ'.2 _ _ hyz
  · by_cases hy : p y <;> by_cases hz : p z
    · obtain ⟨u, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := hz
      rw [hKf]
      exact hle u v
    · simp only [K, hy, hz, dite_true, dite_false]
      exact hJ'.2 _ _ fun h => hz (h ▸ hy)
    · simp only [K, hy, hz, dite_false, ite_true]
      exact hJ'.2 _ _ fun h => hy (h ▸ hz)
    · simp only [K, hy, hz, dite_false, ite_false, le_refl]
  · by_cases hv : p v
    · obtain ⟨v, rfl⟩ := hv
      rw [hKf, partCoupling_apply hf]
    · rw [partCoupling_of_notMem J u hv]
      simp only [K, hp, hv, dite_true, dite_false]
  · have h2 := FreeInequalities.ferroLaw_map_equiv e g b (K.submatrix Subtype.val Subtype.val) fun _ => 0
    have h3 : (K.submatrix Subtype.val Subtype.val).submatrix e e = J := by
      ext u v
      exact hKf u v
    rw [h3] at h2
    have h4 : (ferroLaw g b K 0).map (fun φ (y : {y // p y}) => φ y) = ferroLaw g b (K.submatrix Subtype.val Subtype.val) fun _ => 0 := hdec.1
    rw [← h4, Measure.map_map (by fun_prop) (by fun_prop)] at h2
    have h5 : ferroLaw g b J 0 = (ferroLaw g b K 0).map fun φ u => φ (f u) := h2.symm
    rw [h5]
    exact (integral_map (by fun_prop : Measurable fun (φ : Y → ℝ) u => φ (f u)).aemeasurable
      (by fun_prop : Measurable fun φ : X → ℝ => φ u * φ v).aestronglyMeasurable).symm
  · have m1 : Measurable fun φ : {y // p y} → ℝ => φ ⟨f u, hp u⟩ := measurable_pi_apply _
    have m2 : Measurable fun φ : {y // ¬p y} → ℝ => φ ⟨y, hy⟩ := measurable_pi_apply _
    have h2 := (hdec.2.comp m1 m2).integral_fun_mul_eq_mul_integral (measurable_pi_apply (f u)).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable
    exact h2.trans (mul_eq_zero_of_left (integral_spin_eq_zero hg b _ _) _)

/-- **The inequality (e.ferro.cut)** for a part of a finite set of sites with smaller couplings. -/
theorem pairMoment_le_part {f : X → Y} (hf : Function.Injective f) {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} {J' : Matrix Y Y ℝ}
    (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hle : ∀ u v, J u v ≤ J' (f u) (f v)) (a : X) (y : Y) :
    (∀ u v, 0 ≤ J' (f u) v - partCoupling f J u v) ∧
    pairMoment (ferroLaw g b J' 0) (f a) y ≤ (open Classical in ∑ u, if f u = y then pairMoment (ferroLaw g b J 0) a u else 0) +
      ∑ u, ∑ v, pairMoment (ferroLaw g b J 0) a u * (J' (f u) v - partCoupling f J u v) * pairMoment (ferroLaw g b J' 0) v y := by
  classical
  obtain ⟨K, hK, hKle, hKf, hin, hout⟩ := exists_part hf hgb.1 b hJ hJ' hle
  refine ⟨fun u v => sub_nonneg.2 (by rw [← hKf]; exact hKle _ _), ?_⟩
  have key := ((interactionComparison Y g b J' K hgb hJ' hK hKle).2.2 (f a) y).2
  have h1 : pairMoment (ferroLaw g b K 0) (f a) y = ∑ u, if f u = y then pairMoment (ferroLaw g b J 0) a u else 0 := by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨v, rfl⟩ := hy
      simp only [hin, hf.eq_iff, sum_ite_eq', mem_univ, ite_true]
    · rw [hout a y hy]
      exact (sum_eq_zero fun u _ => ite_eq_right fun h => hy ⟨u, h⟩).symm
  have h2 : ∑ u, ∑ v, pairMoment (ferroLaw g b K 0) (f a) u * (J' u v - K u v) * pairMoment (ferroLaw g b J' 0) v y =
      ∑ u, ∑ v, pairMoment (ferroLaw g b J 0) a u * (J' (f u) v - partCoupling f J u v) * pairMoment (ferroLaw g b J' 0) v y := by
    refine (Fintype.sum_of_injective f hf _ _ (fun u hu => ?_) fun u => ?_).symm
    · exact sum_eq_zero fun v _ => by rw [hout a u hu, zero_mul, zero_mul]
    · exact sum_congr rfl fun v _ => by rw [hin, hKf]
  rw [h1, h2] at key
  linarith

end Phi44Eps.Proofs.FiniteSet
