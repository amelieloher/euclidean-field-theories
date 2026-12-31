module

public import SigmaModel.Defs.Tilt.Reference

/-!
# Combining uniform tilt statements, for `TiltSeparatedTrace` (P2:L5288–5298)

`Tilt.UniformTilts` is a statement for large sides, large `β` and small entropy rate. Such
statements hold simultaneously for finitely many properties, and pass to consequences. The
consequence may use that the side exceeds a fixed number and that the tilted law is absolutely
continuous.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltSeparatedTrace

open Tilt

variable {r : Cal.Rules} {H : ℝ} {j : ℕ}
  {P Q R : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
    Cal.Reference D true → j ≤ s.J → Measure (Cal.Run s true) →
    s.LevelSite true (Fin.last s.J) → ℕ → Prop}

/-- Passage to a consequence, for sides at least `h₁`. -/
theorem uniformTilts_mono (hp : UniformTilts r H j P) (h₁ : ℕ)
    (imp : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → ∀ hj : j ≤ s.J,
      ∀ E : Cal.Reference D true, E.Valid r →
      ∀ (o : s.LevelSite true (Fin.last s.J)) (h : ℕ), h₁ ≤ h → 2*h ≤ s.sideAt true s.J →
      ∀ (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T], T ≪ E.P →
        P s hs D E hj T o h → Q s hs D E hj T o h) :
    UniformTilts r H j Q := by
  obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, hp⟩ := hp
  refine ⟨max h₀ h₁, β₀, ε, lt_max_of_lt_left hh₀, hβ₀, hε, ?_⟩
  intro s hs D hH hβ hj E hE hsupp o h hh hside T hT hkl
  have hac : T ≪ E.P :=
    (klDiv_ne_top_iff.mp (hkl.trans_lt ENNReal.ofReal_lt_top).ne).1
  exact imp s hs D hH hj E hE o h ((le_max_right _ _).trans hh) hside T hac
    (hp s hs D hH hβ hj E hE hsupp o h ((le_max_left _ _).trans hh) hside T hkl)

theorem uniformTilts_and (hp : UniformTilts r H j P) (hq : UniformTilts r H j Q) :
    UniformTilts r H j fun s hs D E hj T o h =>
      P s hs D E hj T o h ∧ Q s hs D E hj T o h := by
  obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, hp⟩ := hp
  obtain ⟨h₁, β₁, ε₁, -, -, hε₁, hq⟩ := hq
  refine ⟨max h₀ h₁, max β₀ β₁, min ε ε₁, lt_max_of_lt_left hh₀, hβ₀.trans (le_max_left _ _),
    lt_min hε hε₁, ?_⟩
  intro s hs D hH hβ hj E hE hsupp o h hh hside T hT hkl
  refine ⟨hp s hs D hH ((le_max_left _ _).trans hβ) hj E hE hsupp o h
      ((le_max_left _ _).trans hh) hside T (hkl.trans (ENNReal.ofReal_le_ofReal ?_)),
    hq s hs D hH ((le_max_right _ _).trans hβ) hj E hE hsupp o h
      ((le_max_right _ _).trans hh) hside T (hkl.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)

/-- Finitely many uniform tilt statements hold simultaneously. -/
theorem uniformTilts_finset {ι : Type*} (I : Finset ι)
    {F : ι → ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      Cal.Reference D true → j ≤ s.J → Measure (Cal.Run s true) →
      s.LevelSite true (Fin.last s.J) → ℕ → Prop}
    (h : ∀ i ∈ I, UniformTilts r H j (F i)) :
    UniformTilts r H j fun s hs D E hj T o side => ∀ i ∈ I, F i s hs D E hj T o side := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨1, H, 1, one_pos, le_rfl, one_pos, by
      intros
      simp⟩
  | insert i I hi ih =>
    refine uniformTilts_mono (uniformTilts_and (h i (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))) 0 ?_
    intro s hs D _ hj E _ o side _ _ T _ _ hPQ k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hPQ.1
    · exact hPQ.2 k hk

end SigmaModel.TiltSeparatedTrace
