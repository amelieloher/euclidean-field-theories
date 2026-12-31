module

public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Statements.Cal.Assembly

/-!
# u.cal.exterior in two pieces, P2:L4672–4691
The effect of one fixed spin, and the sum of the decay over all fixed sites. The assembly
changes the fixed assignment one site at a time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

/-- Changing the assignment at one fixed site z: the covariance bound of the disk
interpolation, with decay from the tested blocks to the block of z. P2:L4672–4691. -/
def CalPinnedOneSite.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ i : Fin s.J, let g := s.grid hs true i
    ∀ V ∈ levelSupport D r.t true i.succ,
    ∀ (A B : Finset g.Y), A.Nonempty → A ⊆ B →
    ∀ (a a' : Config (fixedSites g B) s.n),
      pinnedAdmissible B r.t ((D.laws true).centres i) V a →
      pinnedAdmissible B r.t ((D.laws true).centres i) V a' →
    ∀ z : fixedSites g B, (∀ w, w ≠ z → a w = a' w) →
    let read := fun q : Level s true i.castSucc => fun x : freeSites g A => q x.val
    (Bg.tv ((pinned D r i B V a).map read) ((pinned D r i B V a').map read)).toReal ≤
      C*D.b i.val*∑ y ∈ A, Real.exp (-c*siteDist y (g.index z.val))

/-- The decay summed over the fixed sites outside a neighbourhood of A. A block has at most
(L+1)² sites and the lattice sum of the exponential is bounded uniformly in the side. -/
def CalPinnedBoundarySum.Stmt : Prop :=
  ∀ (L : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, 0 < K ∧
    ∀ g : Grid, g.Legal → g.L = L →
    ∀ (A B : Finset g.Y) (radius : ℕ), Compact.neighbourhood A radius ⊆ B →
      ∑ z ∈ fixedSites g B, ∑ y ∈ A, Real.exp (-c*siteDist y (g.index z)) ≤
        K*A.card*Real.exp (-(c/2)*radius)

private theorem tv_triangle {X : Type*} [MeasurableSpace X] (μ ν ρ : Measure X) :
    Bg.tv μ ρ ≤ Bg.tv μ ν + Bg.tv ν ρ := by
  refine iSup₂_le fun A hA => ?_
  have h1 : (μ A - ν A) + (ν A - μ A) ≤ Bg.tv μ ν :=
    le_iSup₂_of_le (f := fun A _ => (μ A - ν A) + (ν A - μ A)) A hA le_rfl
  have h2 : (ν A - ρ A) + (ρ A - ν A) ≤ Bg.tv ν ρ :=
    le_iSup₂_of_le (f := fun A _ => (ν A - ρ A) + (ρ A - ν A)) A hA le_rfl
  have h3 : μ A - ρ A ≤ (μ A - ν A) + (ν A - ρ A) := tsub_le_tsub_add_tsub
  have h4 : ρ A - μ A ≤ (ρ A - ν A) + (ν A - μ A) := tsub_le_tsub_add_tsub
  calc (μ A - ρ A) + (ρ A - μ A)
      ≤ ((μ A - ν A) + (ν A - ρ A)) + ((ρ A - ν A) + (ν A - μ A)) := add_le_add h3 h4
    _ = ((μ A - ν A) + (ν A - μ A)) + ((ν A - ρ A) + (ρ A - ν A)) := by
        ac_rfl
    _ ≤ _ := add_le_add h1 h2

private theorem tv_ne_top {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Bg.tv μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ Set.univ, measure_ne_top ν Set.univ⟩)
    (iSup₂_le fun A _ => ?_)
  exact add_le_add (tsub_le_self.trans (measure_mono (Set.subset_univ A)))
    (tsub_le_self.trans (measure_mono (Set.subset_univ A)))

private theorem isFinite_normalize {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    IsFiniteMeasure (normalize ν) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

theorem calPinnedExterior_of (one : CalPinnedOneSite.Stmt)
    (sum : CalPinnedBoundarySum.Stmt) : CalPinnedExterior.Stmt := by
  unfold CalPinnedOneSite.Stmt at one
  unfold CalPinnedExterior.Stmt
  apply Cal.forLargeRules_mono _ one
  intro r _ ⟨C, c, hC, hc, H₀, hH₀, one⟩
  obtain ⟨K, hK, sum⟩ := sum r.L c hc
  refine ⟨C*K, c/2, by positivity, by positivity, H₀, hH₀, ?_⟩
  intro s hs D hH hD i g V hV A B radius hA hAB a a' ha ha' read
  have hAB' : A ⊆ B := fun y hy => hAB (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, y, hy, by simp [siteDist]⟩)
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hD.2.2.2.2.2.2.2.2.2.1
  have hb : 0 ≤ D.b i.val :=
    (zero_le_one.trans hH₀).trans (hH.trans (hclock.2.2.1 i.val (by omega)))
  have hfin : ∀ a, IsFiniteMeasure ((pinned D r i B V a).map read) := by
    intro a
    have : IsFiniteMeasure (pinned D r i B V a) := by
      unfold pinned pinnedLaw
      have := isFinite_normalize ((productUnif (freeSites g B) s.n).withDensity fun u =>
        ENNReal.ofReal (pinnedWeight B r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
          ((D.laws true).centres i) ((D.laws true).Zstep i) V a u))
      exact Measure.isFiniteMeasure_map _ _
    exact Measure.isFiniteMeasure_map _ _
  classical
  let mix : Finset (fixedSites g B) → Config (fixedSites g B) s.n :=
    fun T w => if w ∈ T then a' w else a w
  have hadm : ∀ T, pinnedAdmissible B r.t ((D.laws true).centres i) V (mix T) := by
    intro T w
    simp only [mix]
    split
    · exact ha' w
    · exact ha w
  let f : fixedSites g B → ℝ := fun z =>
    C*D.b i.val*∑ y ∈ A, Real.exp (-c*siteDist y (g.index z.val))
  have step : ∀ T : Finset (fixedSites g B),
      (Bg.tv ((pinned D r i B V a).map read) ((pinned D r i B V (mix T)).map read)).toReal ≤
        ∑ z ∈ T, f z := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : mix ∅ = a := by funext w; simp [mix]
      rw [h0, Finset.sum_empty]
      have : Bg.tv ((pinned D r i B V a).map read) ((pinned D r i B V a).map read) = 0 := by
        simp [Bg.tv]
      rw [this, ENNReal.toReal_zero]
    | insert z T hz ih =>
      have h1 := one s hs D hH hD i V hV A B hA hAB' (mix T) (mix (insert z T)) (hadm _)
        (hadm _) z (fun w hw => by simp [mix, hw])
      have := hfin a
      have := hfin (mix T)
      have := hfin (mix (insert z T))
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨tv_ne_top _ _, tv_ne_top _ _⟩)
        (tv_triangle ((pinned D r i B V a).map read) ((pinned D r i B V (mix T)).map read)
          ((pinned D r i B V (mix (insert z T))).map read))
      rw [ENNReal.toReal_add (tv_ne_top _ _) (tv_ne_top _ _)] at h2
      rw [Finset.sum_insert hz, add_comm]
      exact h2.trans (add_le_add ih h1)
  have hall : mix Finset.univ = a' := by funext w; simp [mix]
  have h := step Finset.univ
  rw [hall] at h
  refine h.trans ?_
  have hgl : g.Legal := (hD.2.2.2.2.2.2.2.2.1 true i).1
  have hsum := sum g hgl hD.2.1 A B radius hAB
  have hsub : ∑ z : fixedSites g B, f z =
      C*D.b i.val*∑ z ∈ fixedSites g B, ∑ y ∈ A,
        Real.exp (-c*siteDist y (g.index z)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_coe_sort (fixedSites g B) (fun z =>
      C*D.b i.val*∑ y ∈ A, Real.exp (-c*siteDist y (g.index z)))
  rw [hsub]
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC.le hb)).trans_eq ?_
  ring

end SigmaModel
