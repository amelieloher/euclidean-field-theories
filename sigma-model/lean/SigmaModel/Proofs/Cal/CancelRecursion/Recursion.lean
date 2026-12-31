module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Proofs.Cal.CancelRecursion.Chain
public import SigmaModel.Proofs.Cal.CancelRecursion.Laws
public import SigmaModel.Proofs.Cal.CancelRecursion.Weights
import SigmaModel.Proofs.Cal.ConstantSupport

/-!
# The smoothing recursion on the reference chain, for `CalCancelRecursion`
P2:L4889–4902: the pinned residual average of the retracted first test, then unpinned residual
averages of the cutoff remainder, under explicit conditions on the patch and the accuracy.
-/

public section

open MeasureTheory Set

namespace SigmaModel.CalCancelRecursion

open Compact Stiff Cal HistoryRegularIntegral

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- Fields with small chords lie in the support of a level, P2:L4891. -/
theorem support_of_chords {r : Rules} (hr : r.Valid) (hC : r.ChainInput D) (k : Fin (s.J+1))
    (q : Level s true k) {ε : ℝ} (hq : ∀ e, chord q e ≤ ε) (hε : ε ≤ 2 * r.a₂ / s.mesh) :
    q ∈ levelSupport D r.t true k := by
  have := s.levelNeZero hs true k
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hguard, -⟩ := hC'
  obtain ⟨hguards, -, hsmall⟩ := hguard true k
  obtain ⟨hE, hchart⟩ := hsmall q fun e => (hq e).trans hε
  have ht := hguards.1
  unfold Tests.Valid at ht
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hT : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  refine CalConstantSupport.proof s hs D r hr hC true k q
    (fun e => (hchart e).trans_le (by linarith)) fun x => ?_
  have h1 := (hguards.2.2 q x).1
  have h2 : weightedEnergy r.t.rate q x ≤ Ecut r.t.rate q :=
    le_ciSup (Finite.bddAbove_range _) x
  unfold Tests.χ
  refine r.t.cut.one _ ?_
  rw [div_le_one hT]
  linarith

/-- The hypotheses of the recursion: what the choice of thresholds has to provide. -/
structure Setting (D : Chain s hs) (r : Rules) (m : ℕ) (ε B : ℝ) (i₀ i₁ : Fin (s.J+1)) where
  A : ∀ i : Fin s.J, RegularData (s.grid hs true i) s.n
  good : ∀ i, Good (A i)
  eqs : ∀ i, (A i).φ = r.φ ∧ (A i).t = r.t ∧ (A i).b = D.b i.val ∧
    (A i).U = (D.laws true).U i.castSucc ∧ (A i).S = (D.laws true).centres i ∧
    (A i).Z = (D.laws true).Zstep i
  valid : r.Valid
  input : r.ChainInput D
  twenty : 20 ≤ m
  three : ∀ k : Fin (s.J+1), 3 ≤ s.sideAt true k
  fit : ∀ k, i₀ ≤ k → k ≤ i₁ → 4 * m ≤ s.sideAt true k
  eps_pos : 0 < ε
  eps_chart : 4 * ε < 2 * r.t.τ
  eps_mesh : ε ≤ 2 * r.a₂ / s.mesh
  bound : 0 ≤ B

variable {r : Rules} {m l : ℕ} {ε B : ℝ} {i₀ i₁ : Fin (s.J+1)}

/-- A unit vector, at which the alignment coefficients are read off. -/
@[expose] noncomputable def pole (hs : s.Valid) : Sph s.n :=
  ⟨EuclideanSpace.single ⟨0, by have := hs.1; omega⟩ 1, by simp⟩

/-- The test averaged by the step `i`, given the smoothed family of the level below. -/
@[expose] noncomputable def testAt (hs : s.Valid) (χ : PassProfile 1 2) (m : ℕ) (ε : ℝ)
    (i₀ : Fin (s.J+1)) (F : TensorTests s l) (i : Fin s.J)
    (prev : s.LevelSite true i.castSucc → Level s true i.castSucc → Tensor s.n l) :
    s.LevelSite true i.castSucc → Level s true i.castSucc → Tensor s.n l :=
  letI := s.levelNeZero hs true i.castSucc
  if i.castSucc = i₀ then first m (3 * (ε/3)) (F i.castSucc)
  else cut χ m ε (pole hs) prev

/-- The blocks left free by the law of the step `i`. -/
@[expose] noncomputable def freeAt (hs : s.Valid) (m : ℕ) (i₀ : Fin (s.J+1)) (i : Fin s.J)
    (y : (s.grid hs true i).Y) : Finset (s.grid hs true i).Y :=
  haveI := (s.grid hs true i).coarse_pos
  if i.castSucc = i₀ then Compact.ball y (m/2) else Finset.univ

variable (S : Setting D r m ε B i₀ i₁) (χ : PassProfile 1 2) (mode : Option Bool)
  (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
  (F : TensorTests s l)

/-- The smoothed tests of all levels. -/
@[expose] noncomputable def family (k : Fin (s.J+1)) :
    s.LevelSite true k → Level s true k → Tensor s.n l :=
  Fin.induction (motive := fun k => s.LevelSite true k → Level s true k → Tensor s.n l)
    (F 0)
    (fun i prev => step (S.A i) m ε (weight s hs r.φ mode child i) (freeAt hs m i₀ i)
      (testAt hs χ m ε i₀ F i prev)) k

theorem family_succ (i : Fin s.J) :
    family S χ mode child F i.succ =
      step (S.A i) m ε (weight s hs r.φ mode child i) (freeAt hs m i₀ i)
        (testAt hs χ m ε i₀ F i (family S χ mode child F i.castSucc)) := by
  unfold family
  rfl

/-- The witnesses of the statement. -/
@[expose] noncomputable def smooth : SmoothTests s l where
  retraction _ x z := ret m x z
  f := family S χ mode child F
  coeff k x := coeffOf (pole hs) (family S χ mode child F k x)

variable {S χ mode child F} {E : Reference D true}

theorem test_first_at (hprop : TestPropagation r E mode child l i₀ i₁ F) {C c : ℝ} {P : ℕ}
    (hbounds : TestBounds D r l i₀ i₁ B C c P F) (h01 : i₀ < i₁) (S : Setting D r m ε B i₀ i₁)
    (k : Fin (s.J+1)) (hk : k = i₀) [NeZero (s.sideAt true k)] :
    Test m B mode.isSome (first m (3 * (ε/3)) (F k)) := by
  subst hk
  have hb := hbounds k le_rfl h01.le
  refine test_first (S.three k) (S.fit k le_rfl h01.le) S.bound (levelSupport D r.t true k)
    (fun x q hq => ?_) (fun x => (hb x).1) (fun x => (hb x).2.1)
    fun hτ x a V hV => hprop.2.1 hτ k le_rfl h01.le x a V hV
  refine support_of_chords S.valid S.input k _ (ε := ε) (fun e => ?_) S.eps_mesh
  rcases chord_ret (S.three k) (S.fit k le_rfl h01.le) x q e with h0 | ⟨e', h1, h2, h3⟩
  · rw [h0]
    exact S.eps_pos.le
  · rw [h3]
    have := hq e' h1 h2
    linarith

theorem sizes_at (S : Setting D r m ε B i₀ i₁) (i : Fin s.J) (h0 : i₀ ≤ i.succ)
    (h1 : i.succ ≤ i₁) : Sizes (S.A i) m ε where
  good := S.good i
  eps := by
    rw [(S.good i).radius, (S.eqs i).2.1]
    exact S.eps_chart
  eps_pos := S.eps_pos
  three := S.three i.succ
  fit := S.fit i.succ h0 h1

theorem blocks_at (hprop : TestPropagation r E mode child l i₀ i₁ F)
    (S : Setting D r m ε B i₀ i₁) (i : Fin s.J) :
    Blocks (s.grid hs true i) m mode.isSome (weight s hs r.φ mode child i)
      (freeAt hs m i₀ i) := by
  have hg := S.good i
  have hbump : IsBump r.φ := (S.eqs i).1 ▸ hg.bump
  refine weight_blocks i hbump hg.legal hg.regular hg.ten hprop.1 S.twenty _ ?_
  by_cases h : i.castSucc = i₀
  · right
    funext y
    exact ite_eq_left h
  · left
    funext y
    exact ite_eq_right h

/-- The test of the step and the smoothness of the level above it, P2:L4891–4902. -/
theorem nice_family (hprop : TestPropagation r E mode child l i₀ i₁ F) {C c : ℝ} {P : ℕ}
    (hbounds : TestBounds D r l i₀ i₁ B C c P F) (h01 : i₀ < i₁) (k : Fin (s.J+1)) :
    letI := s.levelNeZero hs true k
    i₀ < k → k ≤ i₁ → Nice m ε B mode.isSome (family S χ mode child F k) ∧
      ∀ i : Fin s.J, i.succ = k →
        letI := s.levelNeZero hs true i.castSucc
        Test m B mode.isSome
          (testAt hs χ m ε i₀ F i (family S χ mode child F i.castSucc)) := by
  induction k using Fin.induction with
  | zero => exact fun h => absurd h (Fin.not_lt_zero _)
  | succ i ih =>
    intro h0 h1
    have := s.levelNeZero hs true i.castSucc
    have hn : 2 ≤ s.n := by
      have := hs.1
      omega
    have h0' : i₀ ≤ i.castSucc := Fin.le_castSucc_iff.2 h0
    have htest : Test m B mode.isSome
        (testAt hs χ m ε i₀ F i (family S χ mode child F i.castSucc)) := by
      unfold testAt
      split
      · rename_i h
        exact test_first_at hprop hbounds h01 S _ h
      · rename_i h
        have hlt : i₀ < i.castSucc := lt_of_le_of_ne h0' (Ne.symm h)
        exact (ih hlt (i.castSucc_lt_succ.le.trans h1)).1.toTest.cut χ m ε hn (pole hs)
    refine ⟨?_, fun j hj => ?_⟩
    · have := s.levelNeZero hs true i.succ
      exact (congrArg (Nice (R := s.sideAt true i.succ) m ε B mode.isSome)
        (family_succ S χ mode child F i)).mpr
        (nice_step (sizes_at S i h0.le h1) S.bound htest (blocks_at hprop S i))
    · obtain rfl := Fin.succ_injective _ hj
      exact htest

theorem smooth_geometry : (smooth S χ mode child F).Geometry i₀ i₁ m := by
  intro k h0 h1 x z
  have := s.levelNeZero hs true k
  exact ⟨ret_mem (S.three k) (S.fit k h0 h1) x z, ret_fix (S.three k) (S.fit k h0 h1),
    ret_lip (S.three k) (S.fit k h0 h1) x z⟩

theorem smooth_regular (hprop : TestPropagation r E mode child l i₀ i₁ F) {C c : ℝ} {P : ℕ}
    (hbounds : TestBounds D r l i₀ i₁ B C c P F) (h01 : i₀ < i₁) :
    (smooth S χ mode child F).Regular hs mode i₀ i₁ m ε B := by
  intro k h0 h1
  have := s.levelNeZero hs true k
  intro x
  have h := (nice_family (S := S) (χ := χ) hprop hbounds h01 k h0 h1).1
  have hn : 2 ≤ s.n := by
    have := hs.1
    omega
  refine ⟨h.meas x, h.bound x, h.loc x, fun e => h.const hn (pole hs) e x, fun hτ y => ?_,
    fun V _ u => h.rot x V u,
    ambientChart (Near m (4 * ε) x), CompactMinimumTools.isOpen_ambientChart
      (isOpen_near _ _ _), fun V hV => ?_, h.smooth x⟩
  · have h2 := h.coeff_trans hτ (pole hs) x (y - x)
    rw [add_sub_cancel] at h2
    exact h2.symm
  · refine CompactMinimumTools.chart_ambient_coe _ fun e h1 h2 => ?_
    have h3 := hV e h1 h2
    linarith [S.eps_pos]

theorem smooth_recursive (hprop : TestPropagation r E mode child l i₀ i₁ F) {C c : ℝ} {P : ℕ}
    (hbounds : TestBounds D r l i₀ i₁ B C c P F) (h01 : i₀ < i₁) :
    (smooth S χ mode child F).Recursive D r χ mode child i₀ i₁ m ε F := by
  classical
  intro i h0 h1 y V hV V' Bk μ f
  have := s.levelNeZero hs true i.castSucc
  have := s.levelNeZero hs true i.succ
  have h0s : i₀ < i.succ := h0.trans_lt i.castSucc_lt_succ
  have hsz := sizes_at S i h0s.le h1
  have hnear : V ∈ Near m (4 * ε) y := fun e he1 he2 => by
    have h3 := hV e he1 he2
    linarith [S.eps_pos]
  have htest := (nice_family (S := S) (χ := χ) hprop hbounds h01 i.succ h0s h1).2 i rfl
  have hV' : V' ∈ chart (S.A i).ρ := retracted_mem hsz hnear
  set G := testAt hs χ m ε i₀ F i (family S χ mode child F i.castSucc) with hG
  have hf : ∀ x : (s.grid hs true i).X,
      f x = avg (S.A i) (freeAt hs m i₀ i y) V' (G x) := by
    intro x
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := S.eqs i
    by_cases h : i.castSucc = i₀
    · have hμ : μ = pinnedLaw (freeAt hs m i₀ i y) (S.A i).φ (S.A i).t (S.A i).b (S.A i).U
          (S.A i).S (S.A i).Z V' (fun z => (S.A i).S V' z.val) := by
        have hfree : freeAt hs m i₀ i y = Bk := ite_eq_left h
        rw [hfree, e1, e2, e3, e4, e5, e6]
        exact ite_eq_left h
      have hint : (fun q : Config (s.grid hs true i).X s.n =>
          if i.castSucc = i₀ then
            if cancelGood i.castSucc x m (ε/3) q then
              F i.castSucc x (q ∘ (smooth S χ mode child F).retraction i.castSucc x)
            else 0
          else (smooth S χ mode child F).cutoff hs χ i.castSucc x m ε q) = G x := by
        funext q
        rw [ite_eq_left h, hG]
        unfold testAt
        rw [ite_eq_left h]
        unfold first
        rfl
      change ∫ q, _ ∂μ = _
      rw [hμ]
      refine (congrArg (fun H => ∫ q, H q ∂_) hint).trans ?_
      exact integral_pinned (S.good i) _ hV' (htest.meas x).stronglyMeasurable
    · have hμ : μ = (s.grid hs true i).conditionalFine (S.A i).φ (S.A i).t (S.A i).b (S.A i).U
          (S.A i).S (S.A i).Z V' := by
        rw [e1, e2, e3, e4, e5, e6]
        exact ite_eq_right h
      have hfree : freeAt hs m i₀ i y = Finset.univ := ite_eq_right h
      have hint : (fun q : Config (s.grid hs true i).X s.n =>
          if i.castSucc = i₀ then
            if cancelGood i.castSucc x m (ε/3) q then
              F i.castSucc x (q ∘ (smooth S χ mode child F).retraction i.castSucc x)
            else 0
          else (smooth S χ mode child F).cutoff hs χ i.castSucc x m ε q) = G x := by
        funext q
        rw [ite_eq_right h, hG]
        unfold testAt
        rw [ite_eq_right h]
        rfl
      change ∫ q, _ ∂μ = _
      rw [hμ, hfree]
      refine (congrArg (fun H => ∫ q, H q ∂_) hint).trans ?_
      exact integral_residual (S.good i) hV' _
  refine (congrFun (congrFun (family_succ S χ mode child F i) y) V).trans ?_
  refine (step_of_mem hnear).trans ?_
  refine Eq.trans ?_ (weight_sum_smul (φ := r.φ) (mode := mode) (child := child) i y f)
  exact Finset.sum_congr rfl fun x _ => congrArg _ (hf x).symm

end SigmaModel.CalCancelRecursion
