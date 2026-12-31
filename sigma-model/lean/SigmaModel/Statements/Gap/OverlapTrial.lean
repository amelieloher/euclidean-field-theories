module

public import SigmaModel.Statements.Gap.OverlapParts

/-!
# u.gap.overlap-strip and u.gap.overlap-extension, P2:L6070–6094
One trial: the tapered strip, the extension to logarithmic width, and the geometry of both.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- The intervals of the tapered strip along a transverse side of length h, in the order in which
they are matched, P2:L6074–6081. Interval i is [a i, a i + n i) with half-width U i. Either it is
short and has half-width zero, or its enlargement by r i lies in the side and misses all earlier
intervals. -/
def GapTaperPieces.Stmt : Prop :=
  ∀ d : ℝ, 0 < d → ∀ rmin : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
    ∃ (m : ℕ) (a n U r : ℕ → ℕ), (m:ℝ) ≤ C*Real.sqrt (Real.log (2+h)) ∧
      (∀ i < m, 1 ≤ n i ∧ a i+n i ≤ h ∧ (U i:ℝ) ≤ C*Real.log (2+h) ∧
        ((U i = 0 ∧ (n i:ℝ) ≤ C) ∨
          (rmin ≤ r i ∧ 1 ≤ r i ∧ (r i:ℝ) ≤ (h:ℝ)^(1/16:ℝ) ∧ r i ≤ a i ∧ a i+n i+r i ≤ h ∧
            n i+4*r i ≤ h ∧ (n i:ℝ) ≤ C*(r i:ℝ)^16 ∧ 2*U i+1 ≤ n i ∧
            ∀ i' < i, a i'+n i'+r i ≤ a i ∨ a i+n i+r i ≤ a i'))) ∧
      (∀ y < h, ∃! i, i < m ∧ a i ≤ y ∧ y < a i+n i) ∧
      (∑ i ∈ Finset.range m, (n i:ℝ)*Real.exp (-d*U i)) ≤ C*Real.sqrt (Real.log (2+h))

/-- Matching of the tapered strip, P2:L6072–6083. This replaces GapOverlapTaper: only the
variation is asked, for each pair of assignments, and no measurable kernel. -/
def GapOverlapStrip.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → ∀ d : ℝ, 0 < d →
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ,
      ∀ j, let v := F j
      ∀ (D : Rectangle v.w) (axis : Bool) (k k' : ℕ), N₀ ≤ D.longest →
      let B := ⌈(D.longest:ℝ)^(1/4:ℝ)⌉₊
      let h := D.axisLength (!axis)
      D.trialLegal axis k k' (2*B+1) →
      ∀ orientation : Bool,
      let ends := D.trialEnds axis k k' (2*B+1)
      let P := if orientation then ends.1 else ends.2
      let E := Finset.univ \ D.sites
      ∃ u : ℕ → ℕ, (∀ y < h, u y ≤ B ∧ (u y:ℝ) ≤ C*Real.log (2+h)) ∧
        (∑ y ∈ Finset.range h, Real.exp (-d*u y)) ≤ C*Real.sqrt (Real.log (2+h)) ∧
        ∀ q q' : v.Array, (∀ x ∈ E, q x = q' x) →
          Bg.tv (marginal (v.given (E ∪ P) q) (D.tapered axis k k' B u))
            (marginal (v.given (E ∪ P) q') (D.tapered axis k k' B u)) ≤
              ENNReal.ofReal (1-Real.exp (-C*Real.sqrt (Real.log (2+h))))

/-- Geometry of one trial and the two exponential sums, P2:L6084–6094. T₁ is the tapered strip
and T₂ extends it to logarithmic width; A₁, B₁ are the sites ahead of and behind the strip and B₂
the sites behind both. The rate d is fixed before the size C₁ of the strip. -/
def GapOverlapTails.Stmt : Prop :=
  ∀ C c : ℝ, 0 < C → 0 < c → ∃ d : ℝ, 0 < d ∧ ∀ C₁ : ℝ, 0 < C₁ →
  ∃ (C₂ : ℝ) (N₀ : ℕ), 0 < C₂ ∧ 1 ≤ N₀ ∧
    ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ (D : Rectangle w) (axis fwd : Bool) (k b t : ℕ),
      N₀ ≤ D.longest → D.legalSplit axis k b → D.longest ≤ b*b → (b-1)*(b-1) < D.longest →
      let B := ⌈(D.longest:ℝ)^(1/4:ℝ)⌉₊
      let h := D.axisLength (!axis)
      let E := Finset.univ \ D.sites
      let S := fun t => Finset.univ \ (D.ahead axis fwd k b t).sites
      t+4*B ≤ b →
      ∃ (κ κ' : ℕ) (orientation : Bool) (t' : ℕ), D.trialLegal axis κ κ' (2*B+1) ∧
        (let ends := D.trialEnds axis κ κ' (2*B+1)
         S t = E ∪ (if orientation then ends.1 else ends.2)) ∧
        t' ≤ t+4*B ∧ S t ⊆ S t' ∧ D.endAt axis (!fwd) k b ⊆ (D.ahead axis fwd k b t').sites ∧
        ∀ u : ℕ → ℕ, (∀ y < h, u y ≤ B ∧ (u y:ℝ) ≤ C₁*Real.log (2+h)) →
          (∑ y ∈ Finset.range h, Real.exp (-d*u y)) ≤ C₁*Real.sqrt (Real.log (2+h)) →
          let T₁ := D.tapered axis κ κ' B u
          ∃ T₂ A₁ B₁ B₂ : Finset (Site w w),
            (Disjoint (S t) T₁ ∧ Disjoint (S t) T₂ ∧ Disjoint T₁ T₂ ∧ T₁ ⊆ S t' ∧ T₂ ⊆ S t') ∧
            (Disjoint A₁ B₁ ∧ Disjoint A₁ (S t ∪ T₁) ∧ A₁ ∪ B₁ ∪ (S t ∪ T₁) = Finset.univ ∧
              T₂ ⊆ A₁ ∧ (∀ x ∈ S t ∪ T₁, x ∉ B₁ → x ∈ E ∨ x ∈ T₁) ∧
              interaction C c A₁ B₁ ≤ C₂*Real.sqrt (Real.log (2+h))) ∧
            Disjoint (D.ahead axis fwd k b t').sites B₂ ∧
            (∀ x ∈ S t', x ∉ B₂ → x ∈ E ∨ x ∈ T₁ ∨ x ∈ T₂) ∧
            interaction C c (D.ahead axis fwd k b t').sites B₂ ≤ (D.longest:ℝ)^(-11:ℝ)

/-- A power of N absorbs exp(C√log N). -/
theorem gapLogScalar (C : ℝ) (hC : 0 < C) : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N h : ℕ, N₀ ≤ N → h ≤ N →
    (N:ℝ)^(-(1/8):ℝ) ≤ Real.exp (-(C*Real.sqrt (Real.log (2+h)))) := by
  refine ⟨max 2 ⌈Real.exp (128*C^2)⌉₊,le_max_left _ _,fun N h hN hh => ?_⟩
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hN0 : (0:ℝ) < N := by linarith
  have hlog : 128*C^2 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hh' : (h:ℝ) ≤ N := by exact_mod_cast hh
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have h1 : Real.log (2+h) ≤ 2*Real.log N := by
    rw [← Real.log_rpow hN0]
    refine Real.log_le_log (by linarith) ?_
    norm_num; nlinarith
  have hL : 0 ≤ Real.log N := by positivity
  rw [Real.rpow_def_of_pos hN0]
  refine Real.exp_le_exp.mpr ?_
  have h2 : C*Real.sqrt (Real.log (2+h)) ≤ Real.log N/8 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hC.le) ?_
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.log N/8),← Real.sqrt_sq hC.le,
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  linarith

/-- One trial from the strip and the extension, P2:L6072–6095. -/
theorem gapOverlapTrial_of (strip : GapOverlapStrip.Stmt) (tails : GapOverlapTails.Stmt)
    (prod : GapMatchProduct.Stmt) (infl : GapMixedInfluence.Stmt) : GapOverlapTrial.Stmt := by
  intro X _ _ F hF hsel
  have hreg := hF
  obtain ⟨Ci,ci,hCi,hci,hreg⟩ := hreg
  obtain ⟨d,hd,tails⟩ := tails Ci ci hCi hci
  obtain ⟨C₁,hC₁,N₁,strip⟩ := strip X F hF hsel d hd
  obtain ⟨C₂,N₂,hC₂,-,tails⟩ := tails C₁ hC₁
  obtain ⟨N₃,hN₃,scalar⟩ := gapLogScalar (C₁+C₂) (by linarith)
  refine ⟨max N₁ (max N₂ N₃),?_,?_⟩
  · exact le_trans (by omega) ((le_max_right _ _).trans (le_max_right _ _))
  intro j v D axis fwd k b t hN hleg hb1 hb2 B ht S
  have hN1 : N₁ ≤ D.longest := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ D.longest := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : N₃ ≤ D.longest := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hinc := (hreg j).2.1
  obtain ⟨κ,κ',o,t',hlegal,hS,ht',hSS,hend,tails⟩ :=
    tails v.w (hreg j).1 D axis fwd k b t hN2 hleg hb1 hb2 ht
  obtain ⟨u,hu1,hu2,strip⟩ := strip j D axis κ κ' hN1 hlegal o
  obtain ⟨T₂,A₁,B₁,B₂,⟨s1,s2,s3,s4,s5⟩,⟨a1,a2,a3,a4,a5,a6⟩,b1,b2,b3⟩ := tails u hu1 hu2
  set T₁ := D.tapered axis κ κ' B u with hT₁
  have hES : Finset.univ \ D.sites ⊆ S t := by
    have : S t = _ := hS
    rw [this]; exact Finset.subset_union_left
  refine ⟨hES,fun q q' hq => ⟨t',T₁ ∪ T₂,ht',hSS,Finset.union_subset s4 s5,?_,?_⟩⟩
  · -- the two matches
    let s := Real.sqrt (Real.log (2+(D.axisLength (!axis):ℝ)))
    let T : ℕ → v.Sites := fun i => if i = 0 then T₁ else T₂
    let a : ℕ → ℝ := fun i => if i = 0 then Real.exp (-C₁*s) else Real.exp (-(C₂*s))
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hT : (Finset.range 2).biUnion T = T₁ ∪ T₂ := by
      ext x; simp only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_union]
      constructor
      · rintro ⟨i,hi,hx⟩
        interval_cases i
        · exact .inl hx
        · exact .inr hx
      · rintro (hx | hx)
        · exact ⟨0,by norm_num,hx⟩
        · exact ⟨1,by norm_num,hx⟩
    have hT0 : (Finset.range 0).biUnion T = ∅ := by simp
    have hT1 : (Finset.range 1).biUnion T = T₁ := by simp [T]
    have h := prod X v Ci ci hCi hci hinc 2 (S t) T a
      (fun i hi => by
        interval_cases i
        · exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by nlinarith),s1⟩
        · exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by nlinarith),s2⟩)
      (fun i hi i' hi' hne => by
        interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hne | skip
        · exact s3
        · exact s3.symm)
      q q'
      (fun i hi z z' hz hz' hzz => by
        interval_cases i
        · rw [hT0,Finset.union_empty]
          have h1 := strip z z' (fun x hx => by
            rw [hz x (hES hx),hz' x (hES hx)]; exact hq x hx)
          change Bg.tv (marginal (v.given (S t) z) T₁) (marginal (v.given (S t) z') T₁) ≤ _
          have : S t = _ := hS
          rw [this]; exact h1
        · rw [hT1]
          have hz1 : ∀ x ∈ T₁, z x = z' x := hzz 0 (by norm_num)
          have h1 := infl X v Ci ci hCi hci hinc A₁ B₁ (S t ∪ T₁) T₂ a1 a2 a3 a4 z z'
            (fun x hx hxB => by
              rcases a5 x hx hxB with h | h
              · rw [hz x (hES h),hz' x (hES h)]; exact hq x h
              · exact hz1 x h)
          refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
          have : Real.exp (-(C₂*s)) ≤ Real.exp (-interaction Ci ci A₁ B₁) :=
            Real.exp_le_exp.mpr (neg_le_neg a6)
          change _ ≤ 1-Real.exp (-(C₂*s))
          linarith)
    rw [hT] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := scalar D.longest (D.axisLength (!axis)) hN3 (by
      cases axis
      · exact le_max_left _ _
      · exact le_max_right _ _)
    have h2 : ∏ i ∈ Finset.range 2, a i = Real.exp (-((C₁+C₂)*s)) := by
      rw [Finset.prod_range_succ,Finset.prod_range_one]
      simp only [a,ite_true,one_ne_zero,ite_false]
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]; linarith
  · intro z z' hz hz' hzz
    have h1 := infl X v Ci ci hCi hci hinc (D.ahead axis fwd k b t').sites B₂ (S t')
      (D.endAt axis (!fwd) k b) b1 (Finset.disjoint_sdiff)
      (by
        ext x; simp only [S,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
        tauto) hend z z'
      (fun x hx hxB => by
        rcases b2 x hx hxB with h | h
        · rw [hz x (hES h),hz' x (hES h)]; exact hq x h
        · exact hzz x (Finset.mem_union.mpr h))
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have := Real.add_one_le_exp (-interaction Ci ci (D.ahead axis fwd k b t').sites B₂)
    linarith

end SigmaModel
