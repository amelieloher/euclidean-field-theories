module

public import KPZ.Proofs.Sec09a.Room.ProfileLaw
public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Sec09a.Room.ProfileBound
import KPZ.Proofs.Sec09a.Room.ProfileCompact
import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Sec09a.Room.ProfileLimit
import KPZ.Proofs.Sec09a.Room.Fields
import KPZ.Proofs.Foundations.TwoEnded

/-!
# The neighbour concentration and median comparison

The countable profiles implement the maxima of
Steps 1 and 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- Uniform concentration on the neighbour at any cut time and in either
direction, for a countable dense (or finite) sequence of tests. -/
public theorem level_neighbour_profile (hcap : LevelCap.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε₀ c' : ℝ, 0 < ε₀ ∧ 0 < c' ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ),
      IsLevelBase η Cw ε P ξ d v N s a b ℓ →
    ∀ (c₁ c₂ : Plane) (r₁ r₂ : ℝ),
      0 ≤ r₁ → r₁ ≤ Real.sqrt ((levelSbar s ℓ : ℝ) * b) →
      0 ≤ r₂ → r₂ ≤ Real.sqrt ((levelSbar s ℓ : ℝ) * b) →
    ∀ (x y : ℕ → Plane) (α : ℕ → ℝ),
      (∀ j, x j ∈ closedSquare c₁ r₁) → (∀ j, y j ∈ closedSquare c₂ r₂) →
      BddAbove (range α) → ∀ (u : ℝ) (rev : Bool),
      let t := (levelSbar s ℓ : ℝ)
      let S : Ω → ℝ := fun ω => ⨆ j,
        (if rev then twoEndedHeight η d v ξ u (u + t) (y j) (x j) ω
          else twoEndedHeight η d v ξ u (u + t) (x j) (y j) ω) + α j
      ∀ z : ℝ, 0 ≤ z →
        P.real {ω | z * b < |S ω - lowerMedian P S|} ≤
          2 * Real.exp (-(c' * ℓ * min (z ^ 2) z)) := by
  obtain ⟨ε₀, c', hε₀, hc', hf⟩ := finite_level_profile_bound hcap η Cw hCw
  refine ⟨ε₀, c', hε₀, hc', ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hbase c₁ c₂ r₁ r₂ hr₁ hr₁' hr₂ hr₂' x y α hx hy hα u rev
  dsimp only
  have hℓ : 0 ≤ ℓ := (one_div_nonneg.mpr hbase.1.le).trans hbase.2.2.2.2.2.2.2.1
  let t := (levelSbar s ℓ : ℝ)
  have ht₄ : (4 : ℝ) ≤ t := by
    have hs : 4 ≤ s := hbase.2.2.2.2.1
    have hh : 4 ≤ levelSbar s ℓ := hs.trans (neighbour_duration hs hℓ).1
    change (4 : ℝ) ≤ (levelSbar s ℓ : ℝ)
    exact_mod_cast hh
  have ht : 2 ≤ t := by linarith
  have hw := hbase.2.2.1
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  let F (i : ℕ) (ω : Ω) : ℝ := twoEndedHeight η d v ξ 0 t (x i) (y i) ω + α i
  let G (i : ℕ) (ω : Ω) : ℝ := (if rev then twoEndedHeight η d v ξ u (u + t) (y i) (x i) ω
    else twoEndedHeight η d v ξ u (u + t) (x i) (y i) ω) + α i
  have hFm (i : ℕ) : Measurable (F i) :=
    ((Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 t
      (by linarith)).2.1 (x i) (y i)).add_const _
  have hFbb := bounded_square_profile (η := η) hξ.toIsWhiteNoise hd hv
    (by linarith : 0 + 2 ≤ t) hx hy hα
  have hGm (i : ℕ) : Measurable (G i) := by
    have hc := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise u (u + t)
      (by linarith)).2.1
    cases rev
    · exact (hc (x i) (y i)).add_const _
    · exact (hc (y i) (x i)).add_const _
  have hGbb : ∀ ω, BddAbove (range fun i => G i ω) := by
    cases rev
    · exact bounded_square_profile (η := η) hξ.toIsWhiteNoise hd hv
        (by linarith : u + 2 ≤ u + t) hx hy hα
    · exact bounded_square_profile (η := η) hξ.toIsWhiteNoise hd hv
        (by linarith : u + 2 ≤ u + t) hy hx hα
  have hid : IdentDistrib (fun ω => ⨆ j, G j ω) (fun ω => ⨆ j, F j ω) P P := by
    apply iSup_identDistrib_of_finite hGm hFm hGbb hFbb
    intro n
    cases rev
    · have h := height_family_shear (η := η) hξ.toIsWhiteNoise hd hv ht u 0
        (fun j : Fin (n + 1) => x j) (fun j : Fin (n + 1) => y j)
      simpa only [add_zero, G, F, Bool.false_eq_true, ite_false] using
        finite_profile_identDistrib h (fun j => α j)
    · have h := height_family_reverse_shear (η := η) hξ.toIsWhiteNoise hd hv ht u 0
        (fun j : Fin (n + 1) => x j) (fun j : Fin (n + 1) => y j)
      simpa only [add_zero, G, F, ite_true] using finite_profile_identDistrib h (fun j => α j)
  let Y : Ω → ℝ := fun ω => ⨆ i, F i ω
  intro z hz
  have heq : P.real {ω | z * b < |(⨆ i, G i ω) - lowerMedian P (fun ω => ⨆ i, G i ω)|} =
      P.real {ω | z * b < |Y ω - lowerMedian P Y|} := by
    rw [lowerMedian_eq_of_identDistrib hid]
    exact congrArg ENNReal.toReal (hid.measure_mem_eq
      (s := {v | z * b < |v - lowerMedian P Y|}) (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_id : Measurable (id : ℝ → ℝ)).sub_const (lowerMedian P Y)))))
  change P.real {ω | z * b < |(⨆ i, G i ω) - lowerMedian P (fun ω => ⨆ i, G i ω)|} ≤ _
  rw [heq]
  obtain ⟨hV, hVb, hVe⟩ := finite_profile_exhaustion hFbb
  have htail := profile_tail_iSup P
    (fun n => (Measurable.iSup fun j : Fin (n + 1) => hFm j))
    hV hVb (by positivity : 0 ≤ 2 * Real.exp (-(c' * ℓ * min (z ^ 2) z)))
    (fun n => hf Ω P ξ hξ ε hε d v N s a b ℓ hbase c₁ c₂ r₁ r₂ hr₁ hr₁' hr₂ hr₂' (n + 1)
      (by omega) (fun j => x j) (fun j => y j) (fun j => α j) (fun j => hx j) (fun j => hy j) z hz)
  have he : (fun ω => ⨆ n, (⨆ j : Fin (n + 1), F j ω)) = Y := funext hVe
  change P.real {ω | z * b < |(⨆ n, (⨆ j : Fin (n + 1), F j ω)) -
    lowerMedian P (fun ω => ⨆ n, (⨆ j : Fin (n + 1), F j ω))|} ≤ _ at htail
  have hpoint (ω : Ω) : (⨆ n, (⨆ j : Fin (n + 1), F j ω)) = Y ω := congrFun he ω
  simpa only [hpoint, he] using htail

end KPZ.Room
