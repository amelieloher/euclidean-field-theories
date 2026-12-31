module

public import SigmaModel.Statements.Gap.Trials

/-!
# u.gap.bisect, the placements and the step, P2:L6117–6162
The recurrence is run on one split at a time with the factor
exp(-A/√(width) - A/√(height)), so that no induction over scales is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- Many legal splits of one rectangle with disjoint overlaps, P2:L6155–6157. Each of the two
free parts is an allowed rectangle, shorter by the factor 4/5 along the split. -/
def GapPlacements.Stmt : Prop :=
  ∃ N₀ M₀ : ℕ, 1 ≤ N₀ ∧ 1 ≤ M₀ ∧ ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ (D : Rectangle w) (axis : Bool),
    D.allowed → D.axisLength axis = D.longest → N₀ ≤ D.longest →
    ∃ (b m : ℕ) (k : ℕ → ℕ), D.longest ≤ b*b ∧ (b-1)*(b-1) < D.longest ∧
      1 ≤ m ∧ D.longest ≤ M₀*(m*m) ∧
      (∀ i < m, D.legalSplit axis (k i) b ∧
        (let P := (D.ends axis (k i) b).1
         let Q := (D.ends axis (k i) b).2
         P ⊆ D.sites ∧ Q ⊆ D.sites ∧ Disjoint P Q ∧
         ∀ S, S = P ∨ S = Q → ∃ D' : Rectangle w, D'.allowed ∧ D'.sites = D.sites \ S ∧
           5*D'.axisLength axis ≤ 4*D.longest ∧
           D'.axisLength (!axis) = D.axisLength (!axis))) ∧
      ∀ i < m, ∀ i' < m, i ≠ i' →
        Disjoint (D.sites \ ((D.ends axis (k i) b).1 ∪ (D.ends axis (k i) b).2))
          (D.sites \ ((D.ends axis (k i') b).1 ∪ (D.ends axis (k i') b).2))

/-- One step of the bisection, P2:L6151–6160: a bound for all allowed rectangles with the same
other side and at most 4/5 of the longest side gives a bound with a factor 1+O(N^(-1/2)). -/
def GapBisectStep.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 1 ≤ N₀ ∧
    ∀ j, let v := F j
    ∀ (D : Rectangle v.w) (axis : Bool), D.allowed → D.axisLength axis = D.longest →
      N₀ ≤ D.longest → ∀ K : ℝ, 0 ≤ K →
      (∀ D' : Rectangle v.w, D'.allowed → 5*D'.axisLength axis ≤ 4*D.longest →
        D'.axisLength (!axis) = D.axisLength (!axis) → v.freeVariance D'.sites K) →
      v.freeVariance D.sites (Real.exp (C/Real.sqrt D.longest)*K)

/-- The step from the overlap estimate, the splits and the tower. -/
theorem gapBisectStep_of (overlap : GapOverlap.Stmt) (split : GapSplitVariance.Stmt)
    (tower : GapSiteTower.Stmt) (place : GapPlacements.Stmt) : GapBisectStep.Stmt := by
  intro X _ _ F hF hsel
  obtain ⟨C₁,hC₁,overlap⟩ := overlap X F hF hsel
  obtain ⟨Ci,ci,hCi,hci,hreg⟩ := hF
  obtain ⟨N₀,M₀,hN₀,hM₀,place⟩ := place
  -- beyond N₁ the influence ε is at most 1/4
  let N₁ := max N₀ (max 1 ⌈4*C₁⌉₊)
  refine ⟨Real.sqrt M₀+4*C₁,N₁,by positivity,hN₀.trans (le_max_left _ _),?_⟩
  intro j v D axis hD hax hN K hK hsub q f hf
  obtain ⟨h3,hinc,-⟩ := hreg j
  have hN' : N₀ ≤ D.longest := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ D.longest := hN₀.trans hN'
  obtain ⟨b,m,k,hb1,hb2,hm,hmN,hk,hdis⟩ := place v.w h3 D axis hD hax hN'
  let E := Finset.univ \ D.sites
  let μ := v.given E q
  let V := fun z => v.siteVariance μ f z
  let ε : ℝ := C₁*(D.longest:ℝ)^(-10:ℝ)
  have hNr : (1:ℝ) ≤ D.longest := by exact_mod_cast hN1
  have hsq : (1:ℝ) ≤ Real.sqrt D.longest := Real.one_le_sqrt.mpr hNr
  have hNpos : (0:ℝ) < D.longest := by linarith
  have hεs : ε ≤ C₁/Real.sqrt D.longest := by
    have h : (D.longest:ℝ)^(-10:ℝ) ≤ (D.longest:ℝ)^(-(1/2):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
    rw [Real.rpow_neg hNpos.le (1/2),← Real.sqrt_eq_rpow] at h
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h hC₁.le
  have hε0 : 0 ≤ ε := by positivity
  have hε4 : ε ≤ 1/4 := by
    have h : (D.longest:ℝ)^(-10:ℝ) ≤ (D.longest:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
    have h4 : 4*C₁ ≤ D.longest := by
      have : ⌈4*C₁⌉₊ ≤ D.longest := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    rw [Real.rpow_neg_one] at h
    calc ε ≤ C₁*(D.longest:ℝ)⁻¹ := mul_le_mul_of_nonneg_left h hC₁.le
      _ ≤ 1/4 := by rw [← div_eq_mul_inv,div_le_iff₀ hNpos]; linarith
  have hV0 : ∀ z, 0 ≤ V z := fun z => by
    refine integral_nonneg_of_ae ?_
    exact condExp_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hset : ∀ S : v.Sites, S ⊆ D.sites → Finset.univ \ (D.sites \ S) = E ∪ S := by
    intro S hS; ext x; simp only [E,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · intro h; by_cases hx : x ∈ D.sites
      · right; by_contra hxS; exact h ⟨hx,hxS⟩
      · exact .inl hx
    · rintro (h|h) ⟨h1,h2⟩
      · exact h h1
      · exact h2 h
  -- one split
  have one : ∀ i < m, (1-2*ε)*variance f μ ≤ K*(∑ z ∈ D.sites, V z +
      ∑ z ∈ D.sites \ ((D.ends axis (k i) b).1 ∪ (D.ends axis (k i) b).2), V z) := by
    intro i hi
    obtain ⟨hleg,hP,hQ,hPQ,hrect⟩ := hk i hi
    set P := (D.ends axis (k i) b).1
    set Q := (D.ends axis (k i) b).2
    have ho := overlap j D axis (k i) b hleg hb1 hb2
    have hs := split X v Ci ci hCi hci hinc D.sites P Q hP hQ hPQ q ε hε0
      (fun z z' hz => by
        have hz' : ∀ x ∈ E, z x = z' x := fun x hx => hz x (by simpa [E] using hx)
        exact ⟨(ho z z').1 hz',(ho z z').2 hz'⟩) f hf
    refine hs.trans ?_
    have part : ∀ S, S = P ∨ S = Q → S ⊆ D.sites →
        Integrable (fun y => variance f (v.given (Finset.univ \ (D.sites \ S)) y)) μ ∧
        ∫ y, variance f (v.given (Finset.univ \ (D.sites \ S)) y) ∂μ ≤
          K*∑ z ∈ D.sites \ S, V z := by
      intro S hS hSD
      obtain ⟨D',hD',hsites,hlen,hother⟩ := hrect S hS
      obtain ⟨t1,t2,t3⟩ := tower X v Ci ci hCi hci hinc D.sites (D.sites \ S)
        Finset.sdiff_subset q f hf
      refine ⟨t2,?_⟩
      have hfree := hsub D' hD' hlen hother
      rw [hsites] at hfree
      calc ∫ y, variance f (v.given (Finset.univ \ (D.sites \ S)) y) ∂μ
          ≤ ∫ y, K*∑ z ∈ D.sites \ S,
              v.siteVariance (v.given (Finset.univ \ (D.sites \ S)) y) f z ∂μ := by
            refine integral_mono_ae t2 ((integrable_finsetSum _ fun z hz =>
              (t3 z hz).1).const_mul K) ?_
            filter_upwards [t1] with y hy using hfree y f hy
        _ = K*∑ z ∈ D.sites \ S, V z := by
            rw [integral_const_mul,integral_finsetSum _ fun z hz => (t3 z hz).1]
            congr 1; exact Finset.sum_congr rfl fun z hz => (t3 z hz).2
    obtain ⟨p1,p2⟩ := part P (.inl rfl) hP
    obtain ⟨q1,q2⟩ := part Q (.inr rfl) hQ
    rw [integral_add p1 q1]
    refine (add_le_add p2 q2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hK
    have e1 : D.sites \ P = Q ∪ (D.sites \ (P ∪ Q)) := by
      ext x; simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · rintro ⟨h1,h2⟩; by_cases hx : x ∈ Q
        · exact .inl hx
        · exact .inr ⟨h1,by tauto⟩
      · rintro (h|h)
        · exact ⟨hQ h,fun h' => Finset.disjoint_left.mp hPQ h' h⟩
        · exact ⟨h.1,by tauto⟩
    have e2 : Disjoint Q (D.sites \ (P ∪ Q)) := Finset.disjoint_left.mpr fun x hx h => by
      simp only [Finset.mem_sdiff,Finset.mem_union] at h; exact h.2 (.inr hx)
    rw [e1,Finset.sum_union e2]
    have := Finset.sum_sdiff (f := V) hQ
    linarith
  -- average over the placements
  have total : (m:ℝ)*((1-2*ε)*variance f μ) ≤ K*((m+1)*∑ z ∈ D.sites, V z) := by
    calc (m:ℝ)*((1-2*ε)*variance f μ) = ∑ i ∈ Finset.range m, (1-2*ε)*variance f μ := by simp
      _ ≤ ∑ i ∈ Finset.range m, K*(∑ z ∈ D.sites, V z +
          ∑ z ∈ D.sites \ ((D.ends axis (k i) b).1 ∪ (D.ends axis (k i) b).2), V z) :=
        Finset.sum_le_sum fun i hi => one i (Finset.mem_range.mp hi)
      _ = K*(m*∑ z ∈ D.sites, V z + ∑ i ∈ Finset.range m,
          ∑ z ∈ D.sites \ ((D.ends axis (k i) b).1 ∪ (D.ends axis (k i) b).2), V z) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]; simp
      _ ≤ K*((m+1)*∑ z ∈ D.sites, V z) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [add_mul,one_mul]
        refine add_le_add le_rfl ?_
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hV0 z
          intro x hx
          obtain ⟨i,-,hx⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_sdiff.mp hx).1
        · intro i hi i' hi' hne
          exact hdis i (Finset.mem_range.mp hi) i' (Finset.mem_range.mp hi') hne
  -- the scalar factor
  have hS0 : 0 ≤ ∑ z ∈ D.sites, V z := Finset.sum_nonneg fun z _ => hV0 z
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hsM : Real.sqrt D.longest ≤ Real.sqrt M₀*m := by
    rw [show Real.sqrt M₀*m = Real.sqrt (M₀*(m*m)) by
      rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul_self hmpos.le]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hmN)
  have hspos : 0 < Real.sqrt D.longest := by linarith
  have h1m : 1/(m:ℝ) ≤ Real.sqrt M₀/Real.sqrt D.longest := by
    rw [div_le_div_iff₀ hmpos hspos]; linarith
  have hexp1 : 1+1/(m:ℝ) ≤ Real.exp (Real.sqrt M₀/Real.sqrt D.longest) := by
    have := Real.add_one_le_exp (Real.sqrt M₀/Real.sqrt D.longest); linarith
  have hexp2 : 1 ≤ (1-2*ε)*Real.exp (4*C₁/Real.sqrt D.longest) := by
    have h1 : 4*ε ≤ 4*C₁/Real.sqrt D.longest := by rw [mul_div_assoc]; linarith
    have h2 := Real.add_one_le_exp (4*C₁/Real.sqrt D.longest)
    have h3 : 1 ≤ (1-2*ε)*(1+4*ε) := by nlinarith
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hvar : variance f μ ≤ K*((1+1/(m:ℝ))*∑ z ∈ D.sites, V z)*
      Real.exp (4*C₁/Real.sqrt D.longest) := by
    have h1 : (1-2*ε)*variance f μ ≤ K*((1+1/(m:ℝ))*∑ z ∈ D.sites, V z) := by
      have h : (1-2*ε)*variance f μ ≤ (K*((m+1)*∑ z ∈ D.sites, V z))/m := by
        rw [le_div_iff₀ hmpos]; linarith
      refine h.trans (le_of_eq ?_)
      field_simp
    have hv0 : 0 ≤ variance f μ := variance_nonneg _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (4*C₁/Real.sqrt D.longest))
    refine le_trans ?_ h2
    nlinarith
  change variance f μ ≤ Real.exp ((Real.sqrt M₀+4*C₁)/Real.sqrt D.longest)*K*∑ z ∈ D.sites, V z
  refine hvar.trans ?_
  rw [add_div,Real.exp_add]
  have hKS : 0 ≤ K*∑ z ∈ D.sites, V z := mul_nonneg hK hS0
  have := mul_le_mul_of_nonneg_right hexp1
    (mul_nonneg hKS (Real.exp_nonneg (4*C₁/Real.sqrt D.longest)))
  linarith

end SigmaModel
