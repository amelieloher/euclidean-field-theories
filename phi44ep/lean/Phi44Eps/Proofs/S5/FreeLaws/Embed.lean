module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.OneSite.Decoupled
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Griffiths.Moments

/-!
# A ferromagnet on a part of the sites has a weaker interaction

Paper `paper/phi44eps.tex`, lines 981–983. Let `f` be an injection of a finite set `X` into a finite set `Y`, and let the couplings on `X` be at most those on `Y` between the images. Remove on `Y` the
couplings between `f(X)` and its complement, and lower those in `f(X)` to the ones on `X`. The law on `X` is a marginal of this law, and by Lemma 5.1 and Theorem 5.4 the moments and the signed cumulants
increase when the couplings are raised to those on `Y`. This covers finite sets `Λ ⊆ Λ'`, a finite set in a torus, and one isolated spin.

* `spinMoment_map`, `signedCumulant_map`: moments and cumulants of a marginal.
* `spinMoment_embed`, `signedCumulant_embed`: the comparison.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FreeLaws

theorem spinMoment_map {X Y ι : Type*} (μ : Measure (Y → ℝ)) (f : X → Y) (s : Finset ι) (x : ι → X) :
    spinMoment (μ.map fun φ u => φ (f u)) s x = spinMoment μ s (f ∘ x) :=
  integral_map (by fun_prop : Measurable fun (φ : Y → ℝ) u => φ (f u)).aemeasurable
    (by fun_prop : Measurable fun φ : X → ℝ => ∏ i ∈ s, φ (x i)).aestronglyMeasurable

theorem signedCumulant_map {X Y ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (Y → ℝ)) (f : X → Y) (x : ι → X) :
    signedCumulant (μ.map fun φ u => φ (f u)) x = signedCumulant μ (f ∘ x) := by
  unfold signedCumulant jointCumulant
  exact congrArg _ (sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => spinMoment_map μ f Q x))

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The law on `X` is a marginal of a ferromagnet on `Y` with couplings at most `J'`. -/
private theorem exists_decoupled {f : X → Y} (hf : Function.Injective f) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Matrix X X ℝ} {J' : Matrix Y Y ℝ}
    (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hle : ∀ u v, J u v ≤ J' (f u) (f v)) :
    ∃ K : Matrix Y Y ℝ, IsFerromagnetic K ∧ (∀ y z, K y z ≤ J' y z) ∧ (ferroLaw g b K 0).map (fun φ u => φ (f u)) = ferroLaw g b J 0 := by
  classical
  let p : Y → Prop := fun y => y ∈ Set.range f
  let instFintypeEmbedRange : Fintype {y // p y} := Subtype.fintype p
  let e : X ≃ {y // p y} := Equiv.ofInjective f hf
  let K : Matrix Y Y ℝ := fun y z => if hy : p y then (if hz : p z then J (e.symm ⟨y, hy⟩) (e.symm ⟨z, hz⟩) else 0) else (if p z then 0 else J' y z)
  have hKf (u v : X) : K (f u) (f v) = J u v := by
    have hp (u : X) : p (f u) := ⟨u, rfl⟩
    have he (u : X) : e.symm ⟨f u, hp u⟩ = u := e.symm_apply_apply u
    simp only [K, hp, dite_true, he]
  refine ⟨K, ⟨Matrix.IsSymm.ext fun y z => ?_, fun y z hyz => ?_⟩, fun y z => ?_, ?_⟩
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
  · have h1 := (ferroLawDecoupled Y p g b K 0 hg fun y z hy hz => by simp only [K, hy, hz, dite_true, dite_false, ite_true, and_self]).1
    have h2 := FreeInequalities.ferroLaw_map_equiv e g b (K.submatrix Subtype.val Subtype.val) fun _ => 0
    have h3 : (K.submatrix Subtype.val Subtype.val).submatrix e e = J := by
      ext u v
      exact hKf u v
    rw [h3] at h2
    refine Eq.trans ?_ h2
    have h4 : (ferroLaw g b K 0).map (fun φ (y : {y // p y}) => φ y) = ferroLaw g b (K.submatrix Subtype.val Subtype.val) fun _ => 0 := h1
    rw [← h4, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

variable {f : X → Y} {g : ℝ≥0∞} {b b' : ℝ} {J : Matrix X X ℝ} {J' : Matrix Y Y ℝ}

/-- The moments on `X` are at most those on `Y` at the images of the sites. -/
theorem spinMoment_embed (hf : Function.Injective f) (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hb : b ≤ b')
    (hle : ∀ u v, J u v ≤ J' (f u) (f v)) {m : ℕ} (x : Fin m → X) :
    spinMoment (ferroLaw g b J 0) univ x ≤ spinMoment (ferroLaw g b' J' 0) univ (f ∘ x) := by
  obtain ⟨K, hK, hKle, hm⟩ := exists_decoupled hf hgb.1 b hJ hJ' hle
  rw [← hm, spinMoment_map]
  exact (correlationInequalitiesGriffiths Y g).2 m (f ∘ x) b b' K J' hgb hK hJ' hb hKle

/-- The signed cumulants on `X` are at most those on `Y` at the images of the sites. -/
theorem signedCumulant_embed (hf : Function.Injective f) (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hb : b ≤ b')
    (hle : ∀ u v, J u v ≤ J' (f u) (f v)) {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → X) :
    signedCumulant (ferroLaw g b J 0) x ≤ signedCumulant (ferroLaw g b' J' 0) (f ∘ x) := by
  obtain ⟨K, hK, hKle, hm⟩ := exists_decoupled hf hgb.1 b hJ hJ' hle
  rw [← hm, signedCumulant_map]
  exact (cumulantSigns Y g (Fin (2 * n)) (f ∘ x) (by simp) (by simp; omega)).2 b b' K J' hgb hK hJ' hb hKle

end Phi44Eps.Proofs.FreeLaws
