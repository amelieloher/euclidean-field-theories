module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Statements.Gap.Cuts

/-!
# u.gap.annulus-coupling in parts, P2:L5910–5951
The walls W and the core are prescribed. A trial advances the prescribed rows of all four
openings together. The four boxes of a trial have height 3g, a common cut depth in the middle
third, and the logarithmic extension directly behind the cut.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- The prescribed law reads the assignment on the prescribed set only. -/
theorem Gap.VertexLaw.given_congr {X : Type*} [MeasurableSpace X] (v : VertexLaw X)
    {S : v.Sites} {q q' : v.Array} (h : ∀ x ∈ S, q x = q' x) : v.given S q = v.given S q' := by
  have hp : probPatch S q = probPatch S q' := by
    funext y x; by_cases hx : x ∈ S
    · simp [probPatch,hx,h x hx]
    · simp [probPatch,hx]
  simp only [VertexLaw.given,probPrescribedLaw,hp]

/-- The walls, the core and the first t rows of the openings. -/
def Gap.openingFront {w : ℕ} (D : Rectangle w) (u z g t : ℕ) : Finset (Site w w) :=
  openingWalls D u z g ∪ (D.expandAxes (u+g) (u+t)).sites

/-- Separation of D from the walls by three uses of l.gap.parallel, P2:L5912–5921. The width
factor A₁ is fixed here. -/
def GapWallSeparation.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X), F.regular →
    ∀ A α M : ℝ, 1 ≤ A → 1 ≤ α → 1 ≤ M →
      ∃ A₁ C : ℝ, 0 < A₁ ∧ 0 < C ∧ ∃ r₀ : ℕ, 4 ≤ r₀ ∧
        ∀ j r, r₀ ≤ r → ∀ D : Rectangle (F j).w, D.valid →
          D.longest+4*r ≤ (F j).w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
          jointTV (F j).law D.sites (openingWalls D (r/4) (3*r/4) ⌈A₁*Real.log r⌉₊) ≤
            ENNReal.ofReal (C*(r:ℝ)^(-M))

/-- Geometry of one trial from t revealed rows, with the two interaction sums, P2:L5922–5945.
R are the four boxes ahead, T₂ the rows after the cut; A₁, B₁ are the sites ahead of and behind
the cut and B₂ the sites behind both. The width b of the cut is fixed before the radius. -/
def GapOpeningTails.Stmt : Prop :=
  ∀ C c A α M A₁ : ℝ, 0 < C → 0 < c → 1 ≤ A → 1 ≤ α → 1 ≤ M → 0 < A₁ →
    ∃ b C₂ r₀ : ℕ, 1 ≤ b ∧ 1 ≤ C₂ ∧ 4 ≤ r₀ ∧
      ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ r, r₀ ≤ r → ∀ D : Rectangle w, D.valid →
        D.longest+4*r ≤ w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
        let u := r/4
        let z := 3*r/4
        let g := ⌈A₁*Real.log r⌉₊
        let step := C₂*⌈Real.log r⌉₊
        let S := openingFront D u z g
        let Q := Finset.univ \ (D.expand z).sites
        b ≤ g ∧ g ≤ z-u ∧ S 0 = openingWalls D u z g ∪ openingCore D u g ∧
        ∀ t : ℕ, t+step ≤ z-u →
          ∃ (R : Fin 4 → Rectangle w) (axis : Fin 4 → Bool), cutGeometry R axis g ∧
            (∀ i, Disjoint (S t) (R i).sites) ∧
          ∀ k : ℕ, g ≤ k → k+b ≤ 2*g →
            let T₁ := cutSet R axis k b
            ∃ (t' : ℕ) (T₂ A₂ B₁ B₂ : Finset (Site w w)), t' ≤ t+step ∧ S t ⊆ S t' ∧
              (Disjoint (S t) T₁ ∧ Disjoint (S t) T₂ ∧ Disjoint T₁ T₂ ∧ T₁ ⊆ S t' ∧ T₂ ⊆ S t') ∧
              (Disjoint A₂ B₁ ∧ Disjoint A₂ (S t ∪ T₁) ∧ A₂ ∪ B₁ ∪ (S t ∪ T₁) = Finset.univ ∧
                T₂ ⊆ A₂ ∧ (∀ x ∈ S t ∪ T₁, x ∉ B₁ → x ∈ openingWalls D u z g ∨ x ∈ T₁) ∧
                interaction C c A₂ B₁ ≤ Real.log r/4) ∧
              Q ⊆ Finset.univ \ S t' ∧ Disjoint (Finset.univ \ S t') B₂ ∧
              (∀ x ∈ S t', x ∉ B₂ → x ∈ openingWalls D u z g ∨ x ∈ T₁ ∨ x ∈ T₂) ∧
              interaction C c (Finset.univ \ S t') B₂ ≤ (r:ℝ)^(-M)

/-- The scalar estimate of all trials together, P2:L5945–5948. -/
def GapOpeningScalar.Stmt : Prop :=
  ∀ (M : ℝ) (C₂ : ℕ), 1 ≤ M → 1 ≤ C₂ → ∃ (C : ℝ) (r₀ : ℕ), 0 < C ∧ 4 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
    (1-(r:ℝ)^(-(1/2):ℝ))^((3*r/4-r/4)/(C₂*⌈Real.log r⌉₊)) ≤ C*(r:ℝ)^(-M)

/-- The coupling through the four openings, P2:L5931–5949. The entropy of the cut is at most
(log r)/8, so each trial succeeds with probability at least r^(-1/2). -/
theorem assembleGapOpeningCoupling (walls : GapWallSeparation.Stmt)
    (tails : GapOpeningTails.Stmt) (scalar : GapOpeningScalar.Stmt) (cut : GapCutEntropy.Stmt)
    (mass : GapEntropyMatch.Stmt) (prod : GapMatchProduct.Stmt) (infl : GapMixedInfluence.Stmt)
    (recur : GapTrialRecursion.Stmt) : GapOpeningCoupling.Stmt := by
  intro X _ _ F hF hsel A α M hA hα hM
  have hreg := hF
  obtain ⟨Ci,ci,hCi,hci,hreg⟩ := hreg
  obtain ⟨A₁,C₀,hA₁,hC₀,r₁,-,walls⟩ := walls X F hF A α M hA hα hM
  obtain ⟨b,C₂,r₂,hb,hC₂,-,tails⟩ := tails Ci ci A α M A₁ hCi hci hA hα hM hA₁
  obtain ⟨C₃,r₃,hC₃,hr₃,scalar⟩ := scalar M C₂ hM hC₂
  obtain ⟨g₀,cut⟩ := cut X F hF hsel b hb (1/(16*A₁)) (by positivity)
  -- g₀ ≤ g, and all logarithms are at least 8 (1+log 2)
  let r₀ := max (max r₁ r₂) (max r₃ (max ⌈Real.exp (g₀/A₁)⌉₊ (max ⌈Real.exp (1/A₁)⌉₊ ⌈Real.exp 8⌉₊)))
  refine ⟨A₁,C₀+C₃+1,hA₁,by positivity,r₀,?_,?_⟩
  · exact hr₃.trans ((le_max_left _ _).trans (le_max_right _ _))
  intro j r hr D hD hw hl u z g W P Q
  have hr1 : r₁ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hr2 : r₂ ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hr3 : r₃ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr4 : ⌈Real.exp (g₀/A₁)⌉₊ ≤ r :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hr
  have hr5 : ⌈Real.exp (1/A₁)⌉₊ ≤ r := ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hr
  have hr6 : ⌈Real.exp 8⌉₊ ≤ r := ((((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hr
  have hr0 : 1 ≤ r := by omega
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr0
  have hrpos : (0:ℝ) < r := by linarith
  have loge : ∀ x : ℝ, ⌈Real.exp x⌉₊ ≤ r → x ≤ Real.log r := fun x hx => by
    rw [Real.le_log_iff_exp_le hrpos]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hx)
  have hlog8 := loge 8 hr6
  have hinc := (hreg j).2.1
  obtain ⟨t1,t2,t3,tails⟩ := tails (F j).w (hreg j).1 r hr2 D hD hw hl
  have hMpos : 0 < (r:ℝ)^(-M) := by positivity
  refine ⟨t2,(walls j r hr1 D hD hw hl).trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · nlinarith
  intro q q' hq
  let S := openingFront D u z g
  let step := C₂*⌈Real.log r⌉₊
  let m := (z-u)/step
  let p := (r:ℝ)^(-(1/2):ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hrr (by norm_num)
  have hg1 : (g:ℝ) ≤ 2*A₁*Real.log r := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ A₁*Real.log r by positivity)
    have h2 := loge _ hr5
    rw [div_le_iff₀ hA₁] at h2
    change (g:ℝ) ≤ _
    have h3 : (g:ℝ) < A₁*Real.log r+1 := h1
    linarith
  have hg0 : g₀ ≤ g := by
    have h2 := loge _ hr4
    rw [div_le_iff₀ hA₁] at h2
    have h3 := Nat.le_ceil (A₁*Real.log r)
    have h4 : (g₀:ℝ) ≤ g := by change (g₀:ℝ) ≤ (⌈A₁*Real.log r⌉₊:ℝ); linarith
    exact_mod_cast h4
  have h := recur X (F j) Ci ci hCi hci hinc m (fun i S' => ∃ t, t ≤ i*step ∧ S' = S t) W Q p
    ((r:ℝ)^(-M)) hp0 hp1 hMpos.le
    (by
      intro i hi S' hS'
      obtain ⟨t,ht,rfl⟩ := hS'
      have hWS : ∀ t, W ⊆ S t := fun t => Finset.subset_union_left
      refine ⟨hWS t,fun q q' hq => ?_⟩
      have hts : t+step ≤ z-u := by
        have h1 : (i+1)*step ≤ z-u := (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _)
        nlinarith
      obtain ⟨R,axis,hR,hSR,tails⟩ := tails t hts
      obtain ⟨k,hk1,hk2,hent⟩ := cut j g hg0 t1 R axis hR (S t) (S t)
        (by rw [Finset.union_self]; exact hSR) q q'
      obtain ⟨t',T₂,A₂,B₁,B₂,ht',hSS,⟨s1,s2,s3,s4,s5⟩,⟨a1,a2,a3,a4,a5,a6⟩,hQ,b1,b2,b3⟩ :=
        tails k hk1 hk2
      set T₁ := cutSet R axis k b with hT₁
      refine ⟨S t',T₁ ∪ T₂,⟨t',(ht'.trans (Nat.add_le_add_right ht _)).trans (le_of_eq (Nat.succ_mul i step).symm),rfl⟩,
        hSS,Finset.union_subset s4 s5,?_,?_⟩
      · let T : ℕ → (F j).Sites := fun i => if i = 0 then T₁ else T₂
        let e := 1/(16*A₁)*(g:ℝ)
        let a : ℕ → ℝ := fun i => if i = 0 then Real.exp (-e)/2 else Real.exp (-(Real.log r/4))
        have he0 : 0 ≤ e := by positivity
        have he1 : e ≤ Real.log r/8 := by
          have : e ≤ 1/(16*A₁)*(2*A₁*Real.log r) := mul_le_mul_of_nonneg_left hg1 (by positivity)
          refine this.trans (le_of_eq ?_); field_simp; norm_num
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
        have h := prod X (F j) Ci ci hCi hci hinc 2 (S t) T a
          (fun i hi => by
            interval_cases i
            · have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he0)
              exact ⟨by positivity,by change Real.exp (-e)/2 ≤ 1; linarith,s1⟩
            · exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by linarith),s2⟩)
          (fun i hi i' hi' hne => by
            interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hne | skip
            · exact s3
            · exact s3.symm)
          q q'
          (fun i hi y y' hy hy' hyy => by
            interval_cases i
            · rw [hT0,Finset.union_empty]
              rw [(F j).given_congr hy,(F j).given_congr hy']
              exact mass X (F j) Ci ci hCi hci hinc (S t) (S t) T₁ s1 s1 q q' e he0 hent
            · rw [hT1]
              have hz1 : ∀ x ∈ T₁, y x = y' x := hyy 0 (by norm_num)
              have h1 := infl X (F j) Ci ci hCi hci hinc A₂ B₁ (S t ∪ T₁) T₂ a1 a2 a3 a4 y y'
                (fun x hx hxB => by
                  rcases a5 x hx hxB with h | h
                  · rw [hy x (hWS t h),hy' x (hWS t h)]; exact hq x h
                  · exact hz1 x h)
              refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
              have : Real.exp (-(Real.log r/4)) ≤ Real.exp (-interaction Ci ci A₂ B₁) :=
                Real.exp_le_exp.mpr (neg_le_neg a6)
              change _ ≤ 1-Real.exp (-(Real.log r/4))
              linarith)
        rw [hT] at h
        refine h.trans (ENNReal.ofReal_le_ofReal ?_)
        have h2 : ∏ i ∈ Finset.range 2, a i = Real.exp (-e)/2*Real.exp (-(Real.log r/4)) := by
          rw [Finset.prod_range_succ,Finset.prod_range_one]
          simp only [a,ite_true,one_ne_zero,ite_false]
        have h3 : p ≤ Real.exp (-e)/2*Real.exp (-(Real.log r/4)) := by
          have h4 : Real.exp (-1) ≤ (1:ℝ)/2 := by
            rw [Real.exp_neg,← one_div]
            exact one_div_le_one_div_of_le (by norm_num) (by
              have := Real.add_one_le_exp (1:ℝ); linarith)
          calc p = Real.exp (-(Real.log r/2)) := by
                change (r:ℝ)^(-(1/2):ℝ) = _
                rw [Real.rpow_def_of_pos hrpos]; congr 1; ring
            _ ≤ Real.exp (-1)*Real.exp (-e)*Real.exp (-(Real.log r/4)) := by
                rw [← Real.exp_add,← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
            _ ≤ 1/2*Real.exp (-e)*Real.exp (-(Real.log r/4)) := by gcongr
            _ = _ := by ring
        rw [h2]; linarith
      · intro y y' hy hy' hyy
        have h1 := infl X (F j) Ci ci hCi hci hinc (Finset.univ \ S t') B₂ (S t') Q b1
          Finset.sdiff_disjoint
          (by
            ext x; simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
            tauto) hQ y y'
          (fun x hx hxB => by
            rcases b2 x hx hxB with h | h
            · rw [hy x (hWS t h),hy' x (hWS t h)]; exact hq x h
            · exact hyy x (Finset.mem_union.mpr h))
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have := Real.add_one_le_exp (-interaction Ci ci (Finset.univ \ S t') B₂)
        linarith)
    (S 0) ⟨0,Nat.zero_le _,rfl⟩ q q' hq
  simp only [S] at h
  rw [t3] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := scalar r hr3
  calc _ ≤ C₃*(r:ℝ)^(-M)+(r:ℝ)^(-M) := add_le_add h1 le_rfl
    _ ≤ _ := by nlinarith

end SigmaModel
