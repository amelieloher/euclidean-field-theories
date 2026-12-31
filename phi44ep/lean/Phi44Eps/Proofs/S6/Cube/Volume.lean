module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Defs.S6.Signs
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.Decoupled
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Sources.Finite
import Mathlib.Probability.Independence.Integration

/-!
# Two-point functions of finite ferromagnets on subsets

For the proof of Lemma 6.9 (paper `paper/phi44eps.tex`, lines 1606 and 1618).

* `pairMoment_decoupled`: if no coupling joins the part `p` to the rest, the two-point function is that of the ferromagnet on `p`, and zero between the two parts.
* `pairMoment_embedding_le`: the two-point function increases with the couplings and with the set of sites.
* `ferroTwoPointOn_le`: the same for `ferroTwoPointOn`, which is zero off the set.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CubeSet

variable {g : ℝ≥0∞} {b : ℝ}

theorem pairMoment_nonneg {X : Type} [Fintype X] {J : Matrix X X ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (u v : X) :
    0 ≤ pairMoment (ferroLaw g b J 0) u v := by
  have h := (((correlationInequalitiesGriffiths X g).1 b J hgb hJ).2 2 0 ![u, v] ![]).1
  rwa [spinMoment_pair] at h

theorem pairMoment_mono {X : Type} [Fintype X] {J K : Matrix X X ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (hK : IsFerromagnetic K)
    (h : ∀ x y, J x y ≤ K x y) (u v : X) : pairMoment (ferroLaw g b J 0) u v ≤ pairMoment (ferroLaw g b K 0) u v := by
  have h := (correlationInequalitiesGriffiths X g).2 2 ![u, v] b b J K hgb hJ hK le_rfl h
  beta_reduce at h
  rwa [spinMoment_pair, spinMoment_pair] at h

/-- Parts without couplings. -/
theorem pairMoment_decoupled {X : Type} [Fintype X] {J : Matrix X X ℝ} (hg : 0 < g) (p : X → Prop) [DecidablePred p] (hp : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0) :
    (∀ (x y : X) (hx : p x) (hy : p y),
      pairMoment (ferroLaw g b J 0) x y = pairMoment (ferroLaw g b (fun u v : {x // p x} => J u v) 0) ⟨x, hx⟩ ⟨y, hy⟩) ∧
    ∀ x y, p x → ¬p y → pairMoment (ferroLaw g b J 0) x y = 0 := by
  obtain ⟨h1, h2⟩ := ferroLawDecoupled X p g b J 0 hg hp
  have hm : Measurable fun (φ : X → ℝ) (x : {x // p x}) => φ x := by fun_prop
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · have h3 : (ferroLaw g b J 0).map (fun φ (x : {x // p x}) => φ x) = ferroLaw g b (fun u v : {x // p x} => J u v) 0 := h1
    rw [← h3, pairMoment, pairMoment, integral_map hm.aemeasurable (by fun_prop : Measurable fun φ : {x // p x} → ℝ => φ ⟨x, hx⟩ * φ ⟨y, hy⟩).aestronglyMeasurable]
  · have h3 : IndepFun (fun φ : X → ℝ => φ x) (fun φ => φ y) (ferroLaw g b J 0) :=
      h2.comp (measurable_pi_apply (⟨x, hx⟩ : {x // p x})) (measurable_pi_apply (⟨y, hy⟩ : {x // ¬p x}))
    have h4 : ∫ φ, φ x ∂ferroLaw g b J 0 = 0 := by
      have h5 := Sources.ferroLaw_map_neg hg b J 0
      rw [neg_zero] at h5
      have h6 : ∫ φ, φ x ∂ferroLaw g b J 0 = ∫ φ, -φ x ∂ferroLaw g b J 0 := by
        conv_lhs => rw [← h5]
        exact integral_map (by fun_prop : Measurable fun φ : X → ℝ => -φ).aemeasurable (measurable_pi_apply x).aestronglyMeasurable
      rw [integral_neg] at h6
      linarith
    exact (h3.integral_fun_mul_eq_mul_integral (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable).trans (by rw [h4, zero_mul])

/-- The two-point function increases with the couplings and the set of sites. -/
theorem pairMoment_embedding_le {X Y : Type} [Fintype X] [Fintype Y] {J : Matrix Y Y ℝ} {K : Matrix X X ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J)
    (hK : IsFerromagnetic K) {e : Y → X} (he : Function.Injective e) (hle : ∀ y y', J y y' ≤ K (e y) (e y')) (y y' : Y) :
    pairMoment (ferroLaw g b J 0) y y' ≤ pairMoment (ferroLaw g b K 0) (e y) (e y') := by
  classical
  obtain ⟨p, hpe⟩ : ∃ p : X → Prop, ∀ x, p x ↔ ∃ y, e y = x := ⟨_, fun _ => Iff.rfl⟩
  let K' : Matrix X X ℝ := fun x x' => if (p x ↔ p x') then K x x' else 0
  have hp (y : Y) : p (e y) := (hpe _).2 ⟨y, rfl⟩
  have hK' : IsFerromagnetic K' := by
    refine ⟨Matrix.IsSymm.ext fun x x' => ?_, fun x x' h => ?_⟩
    · simp only [K', hK.1.apply x x', iff_comm (a := p x')]
    · simp only [K']
      split_ifs
      exacts [hK.2 x x' h, le_rfl]
  have hKle (x x' : X) : K' x x' ≤ K x x' := by
    simp only [K']
    split_ifs with h
    · exact le_rfl
    · exact hK.2 x x' fun e => h (by rw [e])
  let E : Y ≃ {x // p x} := Equiv.ofBijective (fun y => ⟨e y, hp y⟩)
    ⟨fun y y' h => he (congrArg Subtype.val h), fun x => ((hpe x).1 x.2).imp fun _ h => Subtype.ext h⟩
  have h1 : pairMoment (ferroLaw g b K' 0) (e y) (e y') = pairMoment (ferroLaw g b (fun u v => K' (e u) (e v)) 0) y y' := by
    have hd : ∀ x x', p x → ¬p x' → K' x x' = 0 ∧ K' x' x = 0 := fun x x' hx hx' => ⟨ite_eq_right fun h => hx' (h.1 hx), ite_eq_right fun h => hx' (h.2 hx)⟩
    rw [(pairMoment_decoupled hgb.1 p hd).1 _ _ (hp y) (hp y')]
    have h2 := FreeInequalities.ferroLaw_map_equiv E g b (fun u v : {x // p x} => K' u v) 0
    have h3 : ferroLaw g b (fun u v => K' (e u) (e v)) 0 = (ferroLaw g b (fun u v : {x // p x} => K' u v) 0).map fun φ y => φ (E y) := h2.symm
    rw [h3, pairMoment, pairMoment, integral_map (by fun_prop : Measurable fun (φ : {x // p x} → ℝ) y => φ (E y)).aemeasurable
      (by fun_prop : Measurable fun φ : Y → ℝ => φ y * φ y').aestronglyMeasurable]
    rfl
  refine le_trans ?_ (pairMoment_mono hgb hK' hK hKle _ _)
  rw [h1]
  refine pairMoment_mono hgb hJ ⟨Matrix.IsSymm.ext fun u v => hK'.1.apply _ _, fun u v h => hK'.2 _ _ (he.ne h)⟩ (fun u v => ?_) _ _
  simpa only [K', hp, ite_true] using hle u v

section On

variable {X Y : Type}

theorem ferroTwoPointOn_nonneg (hgb : IsFerroParam g b) {J : Matrix X X ℝ} {S : Finset X} (hJ : IsFerromagnetic fun u v : S => J u v) (x y : X) :
    0 ≤ ferroTwoPointOn g b J S x y := by
  unfold ferroTwoPointOn
  split_ifs
  exacts [pairMoment_nonneg hgb hJ _ _, le_rfl]

theorem ferroTwoPointOn_of_mem (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) {S : Finset X} {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ferroTwoPointOn g b J S x y = pairMoment (ferroLaw g b (fun u v : S => J u v) 0) ⟨x, hx⟩ ⟨y, hy⟩ :=
  dite_eq_left ⟨hx, hy⟩

theorem ferroTwoPointOn_of_not_mem (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) {S : Finset X} {x y : X} (h : ¬(x ∈ S ∧ y ∈ S)) :
    ferroTwoPointOn g b J S x y = 0 :=
  dite_eq_right h

/-- The two-point function on a subset increases with the couplings and the subset. -/
theorem ferroTwoPointOn_le (hgb : IsFerroParam g b) {J : Matrix Y Y ℝ} {K : Matrix X X ℝ} {S : Finset Y} {T : Finset X}
    (hJ : IsFerromagnetic fun u v : S => J u v) (hK : IsFerromagnetic fun u v : T => K u v) {f : Y → X} (hf : ∀ y ∈ S, f y ∈ T) (hinj : Set.InjOn f S)
    (hle : ∀ u ∈ S, ∀ v ∈ S, J u v ≤ K (f u) (f v)) (x y : Y) : ferroTwoPointOn g b J S x y ≤ ferroTwoPointOn g b K T (f x) (f y) := by
  by_cases h : x ∈ S ∧ y ∈ S
  · rw [ferroTwoPointOn_of_mem g b J h.1 h.2, ferroTwoPointOn_of_mem g b K (hf x h.1) (hf y h.2)]
    exact pairMoment_embedding_le hgb hJ hK (e := fun u : S => (⟨f u, hf u u.2⟩ : T)) (fun u v e => Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val e)))
      (fun u v => hle u u.2 v v.2) _ _
  · rw [ferroTwoPointOn_of_not_mem g b J h]
    exact ferroTwoPointOn_nonneg hgb hK _ _

end On

end Phi44Eps.Proofs.CubeSet
