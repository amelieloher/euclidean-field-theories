module

public import SigmaModel.Statements.Gap.Actual
public import SigmaModel.Statements.Gap.Resample
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Cal.Assembly

/-!
# `GapActualResample.Stmt` on the actual grids
P2:L6102–6115. Parallel separation, the averaged local law and the increment bounds feed the
abstract resampling theorem.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap

/-- P2:L6102–6115: `GapActualResample` from parallel separation, the average, the increments and the
abstract resampling theorem. The index set is a set of pairs (β, vertex law), hence a `Type`. -/
theorem GapActualResample.proof_of (parallel : GapParallel.Stmt) (average : GapAverage.Stmt)
    (incr : CalSamplingIncrements.Stmt) (resample : GapResample.Stmt) : GapActualResample.Stmt := by
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and parallel average)
  rintro r hv ⟨⟨H₁,hH₁,hP⟩,H₂,hH₂,hA⟩
  obtain ⟨H₃,hH₃,hI⟩ := incr r hv
  refine ⟨max H₁ (max H₂ H₃),hH₁.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨g1,g2,g3⟩ : H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H := by simpa only [ge_iff_le,max_le_iff] using hH
  obtain ⟨C₁,c₁,β₁,hC₁,hc₁,hβ₁,hP⟩ := hP H g1
  have hA := hA H g2
  obtain ⟨C₂,c₂,hC₂,hc₂,hI⟩ := hI H g3 0
  let good : ℝ × VertexLaw (Cal.Vertex r.n) → Prop := fun p =>
    ∃ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Cal.Reference D false)
      (E' : Cal.Reference D true) (_ : NeZero (s.sideAt false (Fin.last s.J)/s.mesh))
      (hm : Measurable (Cal.energy (K := s.mesh) E.samplers
          (E.W r.t (Fin.last s.J)) r.a₂ r.cut)),
      s.H = H ∧ s.β = p.1 ∧ s.n = r.n ∧ β₁ ≤ s.β ∧ E.Valid r ∧
        E'.Valid r ∧ E.samplers = E'.samplers ∧
      D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ ∧
      HEq p.2 (referenceVertex E r hm)
  have key := resample (Cal.Vertex r.n) {p // good p} (fun p => p.val.2) (fun p => p.val.1)
    (max C₁ C₂) (min c₁ c₂) (hC₁.trans_le (le_max_left _ _)) (lt_min hc₁ hc₂) ?_ ?_
  · obtain ⟨C,β₀,hC,hβ₀,key⟩ := key
    refine ⟨C,max H (max β₀ β₁),hC,le_max_left _ _,?_⟩
    intro s hs D hsH hsβ E E' hE hE' hS hmat inst hm
    have hn' : s.n = r.n := hE.1.1
    obtain ⟨-,b1,b2⟩ : H ≤ s.β ∧ β₀ ≤ s.β ∧ β₁ ≤ s.β := by
      simpa only [max_le_iff] using hsβ
    obtain ⟨n',L',H',β',D₀',R',mesh'⟩ := s
    dsimp only at hn'
    subst hn'
    exact key ⟨(β',referenceVertex E r hm),
        ⟨_,hs,D,E,E',inst,hm,hsH,rfl,rfl,b2,hE,hE',hS,hmat,HEq.rfl⟩⟩ b1
  · rintro ⟨⟨β,v⟩,⟨s,hs,D,E,E',inst,hm,hsH,hsβ,hn',b1,hE,hE',hS,hmat,hv⟩⟩
    obtain ⟨n',L',H',β',D₀',R',mesh'⟩ := s
    dsimp only at hn'
    subst hn'
    obtain rfl := eq_of_heq hv
    dsimp only
    have hw : 3 ≤ (referenceVertex E r hm).w := by
      have h1 := hE.1.2.2.2.2.2.1 false (Compact.Schedule.J ⟨r.n,L',H',β',D₀',R',mesh'⟩) le_rfl
      rw [← hE.1.2.2.1] at h1
      exact h1
    have hin := (hI _ hs D hsH false E hE (Fin.last _) (by simp [Cal.depth])).2
    have hpp := hP _ hs D hsH b1 E hE hm
    refine ⟨hw,⟨?_,?_⟩,?_⟩
    · intro q x u
      have hx : ∃ y : Site (referenceVertex E r hm).w (referenceVertex E r hm).w, x ≠ y := by
        have : Fact (1 < (referenceVertex E r hm).w) := ⟨by omega⟩
        exact ⟨x+(1,0),fun h => by
          have := congrArg Prod.fst h
          simp at this⟩
      obtain ⟨y,hy⟩ := hx
      have h1 := hin q x y u u hy
      dsimp only at h1
      have h2 := mul_nonneg (Real.exp_pos (c₂*siteDist x y)).le (abs_nonneg
        ((referenceVertex E r hm).energy (Function.update (Function.update q x u) y u) -
        (referenceVertex E r hm).energy (Function.update q y u) -
        (referenceVertex E r hm).energy (Function.update q x u) +
            (referenceVertex E r hm).energy q))
      exact ((le_add_of_nonneg_right h2).trans h1).trans (le_max_right _ _)
    · intro q x y u z hxy
      have h1 := hin q x y u z hxy
      dsimp only at h1
      have h2 : Real.exp (c₂*siteDist x y)*|(referenceVertex E r hm).energy
          (Function.update (Function.update q x u) y z) -
          (referenceVertex E r hm).energy (Function.update q x u) -
          (referenceVertex E r hm).energy (Function.update q y z) +
          (referenceVertex E r hm).energy q| ≤ C₂ := by
        rw [sub_right_comm]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans h1
      have hexp := Real.exp_pos (c₂*siteDist x y)
      have h3 := (le_div_iff₀' hexp).2 h2
      rw [div_eq_mul_inv,← Real.exp_neg] at h3
      refine h3.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (hC₁.le.trans (le_max_left _ _)))
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    · intro S T hST o l t hl hlw ht hsub hsep
      refine (hpp S T hST o l t hl hlw ht hsub hsep).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)
  · intro u ε hε
    obtain ⟨h₀,β₀,hβ₀,hA⟩ := hA u ε hε
    refine ⟨h₀,β₀,?_⟩
    rintro ⟨⟨β,v⟩,⟨s,hs,D,E,E',inst,hm,hsH,hsβ,hn',b1,hE,hE',hS,hmat,hv⟩⟩ h hh h1 hβ hhw o q
    obtain ⟨n',L',H',β',D₀',R',mesh'⟩ := s
    dsimp only at hn'
    subst hn'
    obtain rfl := eq_of_heq hv
    dsimp only at hsβ hβ
    subst hsβ
    exact hA _ hs D hsH hβ E E' hE hE' hS hmat hm h hh h1 hhw o q

end SigmaModel
