module

public import SigmaModel.Proofs.Del.RefinedLaws.Kernels
public import SigmaModel.Proofs.Del.RefinedLaws.Geometry
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import SigmaModel.Proofs.Del.ChildFaces.Faces

/-!
# DelRefinedLaws: the iteration on towers of fields
The paired reverse draws on the levels `i-1, …, i-m` are composed into one law on pairs of
towers. P2:L4400-4411, L4521-4530.
-/

@[expose] public noncomputable section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelRefinedLaws

-- The schedule of the rules has three spin components by definition.
attribute [local implicit_reducible] Rules.schedule Schedule.grid

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- The fixed data of one refinement: the top level, the sites, the numbers of P2:L4402-4405 and
the measurable minima of the levels. -/
structure Plan (r : Rules 3 L) (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid) where
  i : Fin ((r.schedule H β R).J+1)
  o : SiteTower (r.schedule H β R)
  b₁ : ℕ
  η : ℝ
  C₀ : ℝ
  C_radius : ℝ
  t₀ : ℝ
  window : ℝ
  S : ∀ l : Fin (r.schedule H β R).J,
    Config ((r.schedule H β R).LevelSite false l.succ) 3 →
      Config ((r.schedule H β R).LevelSite false l.castSucc) 3

namespace Plan

variable (P : Plan r H β R hs)

/-- The radius of the change square after `n` steps. -/
noncomputable def a (n : ℕ) : ℕ := siteRadius L P.η P.C_radius P.b₁ n

/-- The depth of the step from level `l+1` to level `l`. -/
def depth (l : Fin (r.schedule H β R).J) : ℕ := P.i.val-l.val

noncomputable def eps (l : Fin (r.schedule H β R).J) : ℝ := reverseTolerance P.η (P.depth l)

noncomputable def acc (l : Fin (r.schedule H β R).J) : ℝ :=
  reverseAccuracy L r.τzero P.t₀ (P.depth l)

def A (l : Fin (r.schedule H β R).J) : Finset ((r.schedule H β R).LevelSite false l.succ) :=
  letI := (r.schedule H β R).levelNeZero hs false l.succ
  Compact.ball (P.o l.succ) (P.a (P.depth l-1))

def W (l : Fin (r.schedule H β R).J) : Finset ((r.schedule H β R).LevelSite false l.succ) :=
  letI := (r.schedule H β R).levelNeZero hs false l.succ
  Compact.ball (P.o l.succ) (Nat.ceil (P.window*(L : ℝ)^(P.depth l-1)))

noncomputable def width (l : Fin (r.schedule H β R).J) : ℕ :=
  reverseWidth P.C₀ (P.eps l) (P.acc l) (P.A l)

/-- The conclusions of one reverse draw, on a pair of towers. -/
def Near (l : Fin (r.schedule H β R).J)
    (z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R)) : Prop :=
  letI := (r.schedule H β R).levelNeZero hs false l.succ
  let g := (r.schedule H β R).grid hs false l
  (∀ x : g.X, g.index x ∉ Compact.neighbourhood (P.A l) (P.width l) →
      z.1 l.castSucc x = z.2 l.castSucc x) ∧
    ∀ x : g.X, g.index x ∈ P.W l →
      dist (z.1 l.castSucc x) (P.S l (z.1 l.succ) x) ≤ P.acc l ∧
      dist (z.2 l.castSucc x) (P.S l (z.2 l.succ) x) ≤ P.acc l

/-- The change sets and the draws after `n` steps. -/
def Core (n : ℕ) (z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R)) : Prop :=
  (letI := (r.schedule H β R).levelNeZero hs false P.i
   agreesOff (Compact.neighbourhood {P.o P.i} P.b₁) (z.1 P.i) (z.2 P.i)) ∧
  (∀ j : Fin ((r.schedule H β R).J+1), j.val = P.i.val-n →
    letI := (r.schedule H β R).levelNeZero hs false j
    agreesOff (Compact.ball (P.o j) (P.a n)) (z.1 j) (z.2 j)) ∧
  ∀ l : Fin (r.schedule H β R).J, P.i.val-n ≤ l.val → l.val < P.i.val → P.Near l z

/-- Both towers are below the cutoff on the levels reached after `n` steps. -/
def Low (n : ℕ) (z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R)) : Prop :=
  ∀ j : Fin ((r.schedule H β R).J+1), P.i.val-n ≤ j.val → j.val ≤ P.i.val →
    letI := (r.schedule H β R).levelNeZero hs false j
    Ecut r.t.rate (z.1 j) < 8*r.t.T ∧ Ecut r.t.rate (z.2 j) < 8*r.t.T

theorem measurable_first (j : Fin ((r.schedule H β R).J+1)) :
    Measurable fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) => z.1 j :=
  (measurable_pi_apply j).comp measurable_fst

theorem measurable_second (j : Fin ((r.schedule H β R).J+1)) :
    Measurable fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) => z.2 j :=
  (measurable_pi_apply j).comp measurable_snd

theorem measurableSet_forall {α ι : Type*} [MeasurableSpace α] [Countable ι] {p : ι → α → Prop}
    (h : ∀ i, MeasurableSet {a | p i a}) : MeasurableSet {a | ∀ i, p i a} :=
  measurableSet_setOfPred.2 (Measurable.forall fun i => measurableSet_setOfPred.1 (h i))

theorem measurableSet_imp {α : Type*} [MeasurableSpace α] {c : Prop} {p : α → Prop}
    (h : c → MeasurableSet {a | p a}) : MeasurableSet {a | c → p a} := by
  by_cases hc : c
  · simpa only [hc,forall_const] using h hc
  · simp [hc]

theorem measurableSet_agree (j : Fin ((r.schedule H β R).J+1))
    (E : Finset ((r.schedule H β R).LevelSite false j)) :
    MeasurableSet {z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) |
      ∀ x ∉ E, z.1 j x = z.2 j x} :=
  measurableSet_forall fun x => measurableSet_imp fun _ =>
    measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_first j))
      ((measurable_pi_apply x).comp (measurable_second j))

theorem measurableSet_Near (l : Fin (r.schedule H β R).J) (hS : Measurable (P.S l)) :
    MeasurableSet {z | P.Near l z} := by
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  unfold Near
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_forall fun x => measurableSet_imp fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_first l.castSucc))
        ((measurable_pi_apply x).comp (measurable_second l.castSucc))
  · refine measurableSet_forall fun x => ?_
    by_cases hx : ((r.schedule H β R).grid hs false l).index x ∈ P.W l
    · have h1 : Measurable fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) =>
          dist (z.1 l.castSucc x) (P.S l (z.1 l.succ) x) :=
        ((measurable_pi_apply x).comp ((measurable_pi_apply l.castSucc).comp measurable_fst)).dist
          ((measurable_pi_apply x).comp
            (hS.comp ((measurable_pi_apply l.succ).comp measurable_fst)))
      have h2 : Measurable fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) =>
          dist (z.2 l.castSucc x) (P.S l (z.2 l.succ) x) :=
        ((measurable_pi_apply x).comp ((measurable_pi_apply l.castSucc).comp measurable_snd)).dist
          ((measurable_pi_apply x).comp
            (hS.comp ((measurable_pi_apply l.succ).comp measurable_snd)))
      exact measurableSet_imp fun _ => (measurableSet_le h1 measurable_const).inter
        (measurableSet_le h2 measurable_const)
    · exact measurableSet_imp fun h => absurd h hx

theorem measurableSet_Core (n : ℕ)
    (hS : ∀ l : Fin (r.schedule H β R).J, P.i.val-n ≤ l.val → l.val < P.i.val →
      Measurable (P.S l)) : MeasurableSet {z | P.Core n z} := by
  unfold Core
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_agree _ _
  · exact measurableSet_forall fun j => measurableSet_imp fun _ => measurableSet_agree _ _
  · exact measurableSet_forall fun l => measurableSet_imp fun h1 => measurableSet_imp fun h2 =>
      P.measurableSet_Near l (hS l h1 h2)

end Plan

/-- What the step from level `l+1` to level `l` needs. -/
structure LevelInput (P : Plan r H β R hs) (D : Chain (r.schedule H β R) hs)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (F : ∀ j : Fin ((r.schedule H β R).J+1),
      Config ((r.schedule H β R).LevelSite false j) 3 → ℂ)
    (Cf : ℝ) (bias : Fin (r.schedule H β R).J → ℝ≥0∞)
    (l : Fin (r.schedule H β R).J) : Prop where
  S_meas : Measurable (P.S l)
  omission : ∀ E : Finset ((r.schedule H β R).LevelSite false l.succ),
    (levelOmission (D.laws false) r.t D.b l.succ E).bind (K.steps l) ≤
      (D.laws false).LevelLaw r.t D.b l.castSucc
  kernel : ∃ (B : Config ((r.schedule H β R).grid hs false l).Y 3 → ℝ),
    (∀ E : Finset ((r.schedule H β R).LevelSite false l.succ),
      AEMeasurable B (levelOmission (D.laws false) r.t D.b l.succ E) ∧
      ∫⁻ V, ENNReal.ofReal (B V) ∂levelOmission (D.laws false) r.t D.b l.succ E ≤ bias l) ∧
    ∃ (κ : Kernel
        (Config ((r.schedule H β R).grid hs false l).Y 3 ×
          Config ((r.schedule H β R).grid hs false l).Y 3)
        (Config ((r.schedule H β R).grid hs false l).X 3 ×
          Config ((r.schedule H β R).grid hs false l).X 3)) (C : ℝ),
      0 ≤ C ∧ C ≤ Cf ∧
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      StepKernel (g := (r.schedule H β R).grid hs false l) κ (K.steps l) r.t (P.A l) (P.W l)
        (P.width l) (P.acc l) C (Real.exp (P.eps l*D.b l.val)) (P.S l) (F l.succ)
        (F l.castSucc) B

/-- The domination constant after `n` steps. -/
noncomputable def domination (P : Plan r H β R hs) (D : Chain (r.schedule H β R) hs) (Cf : ℝ)
    (n : ℕ) : ℝ :=
  (1+Cf)^n*Real.exp (∑ p ∈ Finset.range n,
    reverseTolerance P.η (p+1)*D.b (P.i.val-(p+1) : ℕ))

/-- The statement after `n` steps. -/
structure Stage (P : Plan r H β R hs) (D : Chain (r.schedule H β R) hs)
    (F : ∀ j : Fin ((r.schedule H β R).J+1),
      Config ((r.schedule H β R).LevelSite false j) 3 → ℂ)
    (Cf : ℝ) (bias : Fin (r.schedule H β R).J → ℝ≥0∞) (total : ℝ≥0∞) (n : ℕ)
    (Λ : Measure (SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R))) : Prop where
  finite : IsFiniteMeasure Λ
  low : ∀ᵐ z ∂Λ, P.Low n z
  core : ∀ᵐ z ∂Λ, P.Core n z
  marg : ∀ j : Fin ((r.schedule H β R).J+1), j.val = P.i.val-n →
    ∃ E₁ E₂ : Finset ((r.schedule H β R).LevelSite false j),
      Λ.map (fun z => z.1 j) ≤ ENNReal.ofReal (domination P D Cf n) •
        levelOmission (D.laws false) r.t D.b j E₁ ∧
      Λ.map (fun z => z.2 j) ≤ ENNReal.ofReal (domination P D Cf n) •
        levelOmission (D.laws false) r.t D.b j E₂ ∧
      (0 < n → E₁ = ∅ ∧ E₂ = ∅)
  cost : ∀ j : Fin ((r.schedule H β R).J+1), j.val = P.i.val-n →
    total ≤ ENNReal.ofReal (2^n)*(∫⁻ z, ENNReal.ofReal (‖F j (z.1 j)-F j (z.2 j)‖^2) ∂Λ)+
      ENNReal.ofReal (2^(n+1)*domination P D Cf n)*
        ∑ l ∈ Finset.univ.filter (fun l : Fin (r.schedule H β R).J =>
          P.i.val-n ≤ l.val ∧ l.val < P.i.val), bias l

variable {P : Plan r H β R hs} {D : Chain (r.schedule H β R) hs}
  {K : ReverseKernels (r.schedule H β R) hs false}
  {F : ∀ j : Fin ((r.schedule H β R).J+1),
    Config ((r.schedule H β R).LevelSite false j) 3 → ℂ}
  {Cf : ℝ} {bias : Fin (r.schedule H β R).J → ℝ≥0∞}

/-- The first stage: the pair itself, on the top level. -/
theorem stage_zero (hr : r.Valid) (hD : r.ChainValid D)
    (hF : ∀ j, Measurable (F j))
    (pair : Measure (Config ((r.schedule H β R).LevelSite false P.i) 3 ×
      Config ((r.schedule H β R).LevelSite false P.i) 3))
    (hpair : letI := (r.schedule H β R).levelNeZero hs false P.i
      (∀ᵐ z ∂pair, agreesOff (Compact.neighbourhood {P.o P.i} P.b₁) z.1 z.2) ∧
      ∃ D₁ D₂, pair.map Prod.fst ≤ levelOmission (D.laws false) r.t D.b P.i D₁ ∧
        pair.map Prod.snd ≤ levelOmission (D.laws false) r.t D.b P.i D₂) :
    ∃ Λ, Stage P D F Cf bias
      (∫⁻ z, ENNReal.ofReal (‖F P.i z.1-F P.i z.2‖^2) ∂pair) 0 Λ := by
  let _ := (r.schedule H β R).levelNeZero hs false P.i
  obtain ⟨hagree,D₁,D₂,h1,h2⟩ := hpair
  have hfin1 := levelOmission_finite hD P.i D₁
  have hfin : IsFiniteMeasure pair := by
    have : IsFiniteMeasure (pair.map Prod.fst) := isFiniteMeasure_of_le _ h1
    exact Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  have hne : Nonempty (Sph 3) := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
  let u₀ : SpinTower (r.schedule H β R) := fun _ _ => Classical.choice hne
  let emb : Config ((r.schedule H β R).LevelSite false P.i) 3 → SpinTower (r.schedule H β R) :=
    fun V => Function.update u₀ P.i V
  have hemb : Measurable emb := measurable_update u₀
  have hself : ∀ V, emb V P.i = V := fun V => Function.update_self _ _ _
  set Φ : Config ((r.schedule H β R).LevelSite false P.i) 3 ×
      Config ((r.schedule H β R).LevelSite false P.i) 3 →
      SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) :=
    fun z => (emb z.1,emb z.2) with hΦ
  have hΦm : Measurable Φ := (hemb.comp measurable_fst).prodMk (hemb.comp measurable_snd)
  have hE1 : ∀ᵐ z ∂pair, Ecut r.t.rate z.1 < 8*r.t.T := by
    have h := ae_mono h1 (ae_levelOmission hr hD P.i D₁)
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun z hz => hz.2
  have hE2 : ∀ᵐ z ∂pair, Ecut r.t.rate z.2 < 8*r.t.T := by
    have h := ae_mono h2 (ae_levelOmission hr hD P.i D₂)
    exact (ae_of_ae_map measurable_snd.aemeasurable h).mono fun z hz => hz.2
  have hcore : MeasurableSet {z | P.Core 0 z} :=
    P.measurableSet_Core 0 fun l h1 h2 => by omega
  have hdom : domination P D Cf 0 = 1 := by simp [domination]
  have htop : ∀ j : Fin ((r.schedule H β R).J+1), j.val = P.i.val-0 → j = P.i :=
    fun j hj => Fin.ext hj
  have hlow : ∀ᵐ z ∂pair, P.Low 0 (Φ z) := by
    filter_upwards [hE1,hE2] with z a b
    intro j hj hj'
    obtain rfl : j = P.i := Fin.ext (by omega)
    simp only [hΦ,hself]
    exact ⟨a,b⟩
  refine ⟨pair.map Φ,⟨inferInstance,?_,?_,?_,?_⟩⟩
  · have hmeas : MeasurableSet {z | P.Low 0 z} := by
      unfold Plan.Low
      refine Plan.measurableSet_forall fun j => Plan.measurableSet_imp fun _ =>
        Plan.measurableSet_imp fun _ => ?_
      let _ := (r.schedule H β R).levelNeZero hs false j
      have hm : MeasurableSet {q : Spins ((r.schedule H β R).sideAt false j) 3 |
          Ecut r.t.rate q < 8*r.t.T} := DelInsertion.measurableSet_Ecut _ _
      exact (hm.preimage (Plan.measurable_first j)).inter
        (hm.preimage (Plan.measurable_second j))
    exact (ae_map_iff hΦm.aemeasurable hmeas).2 hlow
  · refine (ae_map_iff hΦm.aemeasurable hcore).2 (hagree.mono fun z hz => ?_)
    refine ⟨?_,?_,fun l h1 h2 => by omega⟩
    · simp only [hΦ,hself]
      exact hz
    · intro j hj
      obtain rfl := htop j hj
      simp only [hΦ,hself]
      intro x hx
      refine hz x fun h => hx ?_
      have hsub : ({P.o P.i} : Finset _) ⊆ Compact.ball (P.o P.i) 0 := by
        rw [Finset.singleton_subset_iff]
        exact DelInsertion.mem_ball_of_coord (by simp) (by simp)
      have := DelPairedReverse.nbhd_ball (s := P.b₁) hsub h
      simpa [Plan.a,siteRadius_zero] using this
  · intro j hj
    obtain rfl := htop j hj
    refine ⟨D₁,D₂,?_,?_,fun h => absurd h (lt_irrefl 0)⟩
    · rw [hdom,ENNReal.ofReal_one,one_smul,Measure.map_map (Plan.measurable_first P.i) hΦm]
      have : ((fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) => z.1 P.i) ∘ Φ)
          = Prod.fst := funext fun z => hself z.1
      rw [this]
      exact h1
    · rw [hdom,ENNReal.ofReal_one,one_smul,Measure.map_map (Plan.measurable_second P.i) hΦm]
      have : ((fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) => z.2 P.i) ∘ Φ)
          = Prod.snd := funext fun z => hself z.2
      rw [this]
      exact h2
  · intro j hj
    obtain rfl := htop j hj
    have hm : Measurable fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) =>
        ENNReal.ofReal (‖F P.i (z.1 P.i)-F P.i (z.2 P.i)‖^2) :=
      ((((hF P.i).comp ((measurable_pi_apply P.i).comp measurable_fst)).sub
        ((hF P.i).comp ((measurable_pi_apply P.i).comp measurable_snd))).norm.pow_const
          2).ennreal_ofReal
    rw [pow_zero,ENNReal.ofReal_one,one_mul,lintegral_map hm hΦm]
    simp only [hΦ,hself]
    exact le_self_add

/-- One step: the reverse draw on the next lower level. -/
theorem stage_succ (hr : r.Valid) (hD : r.ChainValid D) (hCf : 0 ≤ Cf)
    (hF : ∀ j, Measurable (F j)) (hη : 0 < P.η)
    (ho : ∀ l : Fin (r.schedule H β R).J, l.val < P.i.val →
      P.o l.castSucc = refineCorner ((r.schedule H β R).grid hs false l) (P.o l.succ))
    (hrad : ∀ n N : ℕ, N ≤ (2*P.a n+1)^2 →
      L*(P.a n+Nat.ceil (P.C₀*(1+Real.log ((2+(N : ℝ))/
        (reverseTolerance P.η (n+1)*reverseAccuracy L r.τzero P.t₀ (n+1))))))+3*L ≤ P.a (n+1))
    {m n : ℕ} (hm : m ≤ P.i.val) (hn : n < m)
    (hlev : ∀ l : Fin (r.schedule H β R).J, P.i.val-m ≤ l.val → l.val < P.i.val →
      LevelInput P D K F Cf bias l)
    {total : ℝ≥0∞} {Λ : Measure (SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R))}
    (h : Stage P D F Cf bias total n Λ) :
    ∃ Λ', Stage P D F Cf bias total (n+1) Λ' := by
  have hiJ : P.i.val ≤ (r.schedule H β R).J := Nat.le_of_lt_succ P.i.isLt
  obtain ⟨l,hl⟩ : ∃ l : Fin (r.schedule H β R).J, l.val = P.i.val-(n+1) :=
    ⟨⟨P.i.val-(n+1),by omega⟩,rfl⟩
  have hli : l.val < P.i.val := by omega
  have hsucc : l.succ.val = P.i.val-n := by simp only [Fin.val_succ]; omega
  have hdepth : P.depth l = n+1 := by unfold Plan.depth; omega
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  have hin := hlev l (by omega) hli
  have := h.finite
  obtain ⟨E₁,E₂,m1,m2,-⟩ := h.marg l.succ hsucc
  set g := (r.schedule H β R).grid hs false l with hg
  obtain ⟨B,hB,κ,C,hC0,hCC,hκ⟩ := hin.kernel
  have := hκ.markov
  set G : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) →
      Config g.Y 3 × Config g.Y 3 := fun z => (z.1 l.succ,z.2 l.succ) with hG
  have hGm : Measurable G :=
    ((measurable_pi_apply l.succ).comp measurable_fst).prodMk
      ((measurable_pi_apply l.succ).comp measurable_snd)
  set lam := Λ.map G with hlam
  -- the pair on the level above
  have hlamS : MeasurableSet {z : Config g.Y 3 × Config g.Y 3 |
      Ecut r.t.rate z.1 < 8*r.t.T ∧ Ecut r.t.rate z.2 < 8*r.t.T ∧
        ∀ y ∉ P.A l, z.1 y = z.2 y} := by
    have hm : MeasurableSet {q : Config g.Y 3 | Ecut r.t.rate q < 8*r.t.T} :=
      DelInsertion.measurableSet_Ecut (R := g.coarse) _ _
    refine (hm.preimage measurable_fst).inter ((hm.preimage measurable_snd).inter ?_)
    exact Plan.measurableSet_forall fun y => Plan.measurableSet_imp fun _ =>
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have habove : ∀ᵐ z ∂Λ, Ecut r.t.rate (G z).1 < 8*r.t.T ∧ Ecut r.t.rate (G z).2 < 8*r.t.T ∧
      ∀ y ∉ P.A l, (G z).1 y = (G z).2 y := by
    filter_upwards [h.low,h.core] with z hlow hcore
    have h1 := hlow l.succ (by omega) (by omega)
    have h2 := hcore.2.1 l.succ hsucc
    refine ⟨h1.1,h1.2,?_⟩
    have hA : P.A l = Compact.ball (P.o l.succ) (P.a n) := by
      unfold Plan.A
      rw [hdepth,Nat.add_sub_cancel]
    rw [hA]
    exact h2
  have hlamae : ∀ᵐ z ∂lam, Ecut r.t.rate z.1 < 8*r.t.T ∧ Ecut r.t.rate z.2 < 8*r.t.T ∧
      ∀ y ∉ P.A l, z.1 y = z.2 y := (ae_map_iff hGm.aemeasurable hlamS).2 habove
  have f1 : lam.map Prod.fst = Λ.map (fun z => z.1 l.succ) := by
    rw [hlam,Measure.map_map measurable_fst hGm]; rfl
  have f2 : lam.map Prod.snd = Λ.map (fun z => z.2 l.succ) := by
    rw [hlam,Measure.map_map measurable_snd hGm]; rfl
  have hstep := step_pair (g := g) hκ hC0 (Real.exp_pos _).le (hF l.castSucc) lam
    hlamae (ν₁ := levelOmission (D.laws false) r.t D.b l.succ E₁)
    (ν₂ := levelOmission (D.laws false) r.t D.b l.succ E₂)
    (μ := (D.laws false).LevelLaw r.t D.b l.castSucc) (M := domination P D Cf n)
    (f1.le.trans m1) (f2.le.trans m2) (hin.omission E₁) (hin.omission E₂) (hB E₁).1 (hB E₂).1
  obtain ⟨s1,s2,s3⟩ := hstep
  -- the new law
  set κ' := κ.comap G hGm with hκ'
  set Φ : (SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R)) ×
      (Config g.X 3 × Config g.X 3) →
      SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) :=
    fun p => (Function.update p.1.1 l.castSucc p.2.1,Function.update p.1.2 l.castSucc p.2.2)
    with hΦ
  have hΦm : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_update' (a := l.castSucc)).comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    · exact (measurable_update' (a := l.castSucc)).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  set Λ' := (Λ ⊗ₘ κ').map Φ with hΛ'
  have hsnd : (Λ ⊗ₘ κ').map Prod.snd = lam.bind κ := by
    change (Λ ⊗ₘ κ').snd = _
    rw [Measure.snd_compProd]
    ext s hs'
    rw [Measure.bind_apply hs' κ'.measurable.aemeasurable,
      Measure.bind_apply hs' κ.measurable.aemeasurable, hlam,
      lintegral_map (κ.measurable_coe hs') hGm]
    rfl
  have hnew1 : Λ'.map (fun z => z.1 l.castSucc) = (lam.bind κ).map Prod.fst := by
    rw [← hsnd,hΛ',Measure.map_map (Plan.measurable_first l.castSucc) hΦm,
      Measure.map_map measurable_fst measurable_snd]
    congr 1
    funext p
    exact Function.update_self _ _ _
  have hnew2 : Λ'.map (fun z => z.2 l.castSucc) = (lam.bind κ).map Prod.snd := by
    rw [← hsnd,hΛ',Measure.map_map (Plan.measurable_second l.castSucc) hΦm,
      Measure.map_map measurable_snd measurable_snd]
    congr 1
    funext p
    exact Function.update_self _ _ _
  -- the constants
  have hb : 0 ≤ D.b l.val := by
    have h1 := hD.2.2.2.1.2.2.1 l.val l.isLt.le
    have h2 : (1:ℝ) ≤ (r.schedule H β R).H := hs.2.2.2.2.1
    linarith
  have heps : 0 ≤ P.eps l := by unfold Plan.eps reverseTolerance; positivity
  set e := Real.exp (P.eps l*D.b l.val) with he
  have he1 : 1 ≤ e := Real.one_le_exp (mul_nonneg heps hb)
  set M := domination P D Cf n with hM
  have hM0 : 0 ≤ M := by rw [hM]; unfold domination; positivity
  have hMs : domination P D Cf (n+1) = (1+Cf)*e*M := by
    rw [hM,he]
    unfold domination Plan.eps
    rw [Finset.sum_range_succ,Real.exp_add,pow_succ,hdepth,hl]
    ring
  have hle1 : (1+C)*M ≤ domination P D Cf (n+1) := by
    rw [hMs]
    refine mul_le_mul_of_nonneg_right ?_ hM0
    calc 1+C ≤ (1+Cf)*1 := by linarith
      _ ≤ (1+Cf)*e := mul_le_mul_of_nonneg_left he1 (by linarith)
  have hle2 : e*M ≤ domination P D Cf (n+1) := by
    rw [hMs]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)) hM0
  have hsmul : ∀ {x y : ℝ}, x ≤ y → ∀ ν : Measure (Config g.X 3),
      ENNReal.ofReal x • ν ≤ ENNReal.ofReal y • ν := fun hxy ν =>
    Measure.le_intro fun s _ _ => by
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hxy) _
  have hzero : levelOmission (D.laws false) r.t D.b l.castSucc ∅ =
      (D.laws false).LevelLaw r.t D.b l.castSucc := by
    unfold levelOmission; simp
  have n1 : Λ'.map (fun z => z.1 l.castSucc) ≤
      ENNReal.ofReal (domination P D Cf (n+1)) •
        levelOmission (D.laws false) r.t D.b l.castSucc ∅ := by
    rw [hnew1,hzero]
    exact s1.trans (hsmul hle1 _)
  have n2 : Λ'.map (fun z => z.2 l.castSucc) ≤
      ENNReal.ofReal (domination P D Cf (n+1)) •
        levelOmission (D.laws false) r.t D.b l.castSucc ∅ := by
    rw [hnew2,hzero]
    exact s2.trans (hsmul hle2 _)
  have hfin' : IsFiniteMeasure Λ' := by rw [hΛ']; infer_instance
  have hnext : ∀ j : Fin ((r.schedule H β R).J+1), j.val = P.i.val-(n+1) → j = l.castSucc :=
    fun j hj => Fin.ext (by rw [Fin.val_castSucc]; omega)
  have hkeep : ∀ (p : (SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R)) ×
      (Config g.X 3 × Config g.X 3)) (j : Fin ((r.schedule H β R).J+1)), l.val < j.val →
      (Φ p).1 j = p.1.1 j ∧ (Φ p).2 j = p.1.2 j := by
    intro p j hj
    have hne : j ≠ l.castSucc := fun h => by
      rw [h,Fin.val_castSucc] at hj
      exact lt_irrefl _ hj
    exact ⟨Function.update_of_ne hne _ _,Function.update_of_ne hne _ _⟩
  -- the cutoff energies
  have hlow : ∀ᵐ z ∂Λ', P.Low (n+1) z := by
    have a1 := ae_of_ae_map (Plan.measurable_first (r := r) l.castSucc).aemeasurable
      (ae_mono n1 (Measure.ae_smul_measure (ae_levelOmission hr hD l.castSucc ∅) _))
    have a2 := ae_of_ae_map (Plan.measurable_second (r := r) l.castSucc).aemeasurable
      (ae_mono n2 (Measure.ae_smul_measure (ae_levelOmission hr hD l.castSucc ∅) _))
    have hold : ∀ᵐ z ∂Λ', ∀ j : Fin ((r.schedule H β R).J+1), l.val < j.val →
        j.val ≤ P.i.val →
        letI := (r.schedule H β R).levelNeZero hs false j
        Ecut r.t.rate (z.1 j) < 8*r.t.T ∧ Ecut r.t.rate (z.2 j) < 8*r.t.T := by
      have hmeas : MeasurableSet {z : SpinTower (r.schedule H β R) ×
          SpinTower (r.schedule H β R) | ∀ j : Fin ((r.schedule H β R).J+1), l.val < j.val →
            j.val ≤ P.i.val →
            letI := (r.schedule H β R).levelNeZero hs false j
            Ecut r.t.rate (z.1 j) < 8*r.t.T ∧ Ecut r.t.rate (z.2 j) < 8*r.t.T} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun j => ?_
        let _ := (r.schedule H β R).levelNeZero hs false j
        have hm : MeasurableSet {q : Spins ((r.schedule H β R).sideAt false j) 3 |
            Ecut r.t.rate q < 8*r.t.T} := DelInsertion.measurableSet_Ecut _ _
        by_cases h1 : l.val < j.val
        · by_cases h2 : j.val ≤ P.i.val
          · simp only [h1,h2,forall_const]
            exact (hm.preimage ((measurable_pi_apply j).comp measurable_fst)).inter
              (hm.preimage ((measurable_pi_apply j).comp measurable_snd))
          · simp [h2]
        · simp [h1]
      rw [hΛ']
      refine (ae_map_iff hΦm.aemeasurable hmeas).2 ?_
      refine (Measure.ae_compProd_iff (hmeas.preimage hΦm)).2 ?_
      filter_upwards [h.low] with z hz
      refine Filter.Eventually.of_forall fun w j hj hj' => ?_
      have hk := hkeep (z,w) j hj
      rw [hk.1,hk.2]
      exact hz j (by omega) hj'
    filter_upwards [a1,a2,hold] with z h1 h2 h3
    intro j hj hj'
    by_cases hjl : j = l.castSucc
    · subst hjl
      exact ⟨h1.2,h2.2⟩
    · have : j.val ≠ l.val := fun hv => hjl (Fin.ext (by rw [Fin.val_castSucc]; exact hv))
      exact h3 j (by omega) hj'
  have hcore : ∀ᵐ z ∂Λ', P.Core (n+1) z := by
    have hmeas : MeasurableSet {z | P.Core (n+1) z} :=
      P.measurableSet_Core (n+1) fun l' h1 h2 => (hlev l' (by omega) h2).S_meas
    rw [hΛ']
    refine (ae_map_iff hΦm.aemeasurable hmeas).2 ?_
    refine (Measure.ae_compProd_iff (hmeas.preimage hΦm)).2 ?_
    filter_upwards [habove,h.core] with z hz hcore
    have hnear := hκ.near (G z).1 (G z).2 hz.1 hz.2.1 hz.2.2
    rw [hκ',Kernel.comap_apply]
    refine hnear.mono fun w hw => ?_
    have hsucc' : ∀ (z' : SpinTower (r.schedule H β R)) (v : Config g.X 3),
        Function.update z' l.castSucc v l.succ = z' l.succ := fun z' v =>
      Function.update_of_ne (Fin.castSucc_lt_succ (i := l)).ne' _ _
    have hself : ∀ (z' : SpinTower (r.schedule H β R)) (v : Config g.X 3),
        Function.update z' l.castSucc v l.castSucc = v := fun z' v => Function.update_self _ _ _
    have hnl : P.Near l (Φ (z,w)) := by
      unfold Plan.Near
      simp only [hΦ,hself,hsucc']
      exact hw
    refine ⟨?_,?_,?_⟩
    · have hk := hkeep (z,w) P.i hli
      rw [hk.1,hk.2]
      exact hcore.1
    · intro j hj
      obtain rfl := hnext j hj
      simp only [hΦ,hself]
      intro x hx
      refine hw.1 x fun hmem => hx ?_
      have hA : P.A l = Compact.ball (P.o l.succ) (P.a n) := by
        unfold Plan.A
        rw [hdepth,Nat.add_sub_cancel]
      have hmem' : g.index x ∈ Compact.neighbourhood (Compact.ball (P.o l.succ) (P.a n))
          (P.width l) := by
        rw [← hA]
        exact hmem
      have hchild := child_ball DelChildFaces.proof (hD.2.2.1 false l).1 (P.o l.succ) (P.a n)
        (P.width l) x hmem'
      rw [ho l hli]
      refine DelPairedReverse.ball_mono ?_ hchild
      have hcard : (P.A l).card ≤ (2*P.a n+1)^2 := by
        rw [hA]
        exact DelPairedReverse.card_ball _ _
      have hr' := hrad n (P.A l).card hcard
      have hw' : P.width l = Nat.ceil (P.C₀*(1+Real.log ((2+((P.A l).card : ℝ))/
          (reverseTolerance P.η (n+1)*reverseAccuracy L r.τzero P.t₀ (n+1))))) := by
        unfold Plan.width reverseWidth Plan.eps Plan.acc
        rw [hdepth]
      rw [hw']
      exact hr'
    · intro l' h1 h2
      by_cases hll : l' = l
      · subst hll
        exact hnl
      · have hlt : l.val < l'.val := by
          have : l'.val ≠ l.val := fun hv => hll (Fin.ext hv)
          omega
        have k1 := hkeep (z,w) l'.castSucc (by rw [Fin.val_castSucc]; exact hlt)
        have k2 := hkeep (z,w) l'.succ (by rw [Fin.val_succ]; omega)
        have hold := hcore.2.2 l' (by omega) h2
        unfold Plan.Near at hold ⊢
        simp only [k1.1,k1.2,k2.1,k2.2]
        exact hold
  refine ⟨Λ',⟨hfin',hlow,hcore,?_,?_⟩⟩
  · intro j hj
    obtain rfl := hnext j hj
    exact ⟨∅,∅,n1,n2,fun _ => ⟨rfl,rfl⟩⟩
  · intro j hj
    obtain rfl := hnext j hj
    have hFm : ∀ j : Fin ((r.schedule H β R).J+1),
        Measurable fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) =>
          ENNReal.ofReal (‖F j (z.1 j)-F j (z.2 j)‖^2) := fun j =>
      ((((hF j).comp ((measurable_pi_apply j).comp measurable_fst)).sub
        ((hF j).comp ((measurable_pi_apply j).comp measurable_snd))).norm.pow_const
          2).ennreal_ofReal
    have hFc : ∀ j : Fin ((r.schedule H β R).J+1),
        Measurable fun w : Config ((r.schedule H β R).LevelSite false j) 3 ×
            Config ((r.schedule H β R).LevelSite false j) 3 =>
          ENNReal.ofReal (‖F j w.1-F j w.2‖^2) := fun j =>
      ((((hF j).comp measurable_fst).sub ((hF j).comp measurable_snd)).norm.pow_const
          2).ennreal_ofReal
    have eold : (∫⁻ z, ENNReal.ofReal (‖F l.succ (z.1 l.succ)-F l.succ (z.2 l.succ)‖^2) ∂Λ) =
        ∫⁻ w, ENNReal.ofReal (‖F l.succ w.1-F l.succ w.2‖^2) ∂lam := by
      rw [hlam]
      exact (lintegral_map (hFc l.succ) hGm).symm
    have enew : (∫⁻ z, ENNReal.ofReal (‖F l.castSucc (z.1 l.castSucc)-
          F l.castSucc (z.2 l.castSucc)‖^2) ∂Λ') =
        ∫⁻ w, ENNReal.ofReal (‖F l.castSucc w.1-F l.castSucc w.2‖^2) ∂lam.bind κ := by
      rw [← hsnd]
      refine Eq.trans ?_ (lintegral_map (hFc l.castSucc) measurable_snd).symm
      rw [hΛ']
      refine (lintegral_map (hFm l.castSucc) hΦm).trans (lintegral_congr fun p => ?_)
      simp only [hΦ,Function.update_self]
    have hbias : (∫⁻ V, ENNReal.ofReal (B V)
          ∂levelOmission (D.laws false) r.t D.b l.succ E₁)+
        (∫⁻ V, ENNReal.ofReal (B V) ∂levelOmission (D.laws false) r.t D.b l.succ E₂) ≤
          2*bias l := by
      rw [two_mul]
      exact add_le_add (hB E₁).2 (hB E₂).2
    have hsum : Finset.univ.filter (fun l' : Fin (r.schedule H β R).J =>
          P.i.val-(n+1) ≤ l'.val ∧ l'.val < P.i.val) =
        insert l (Finset.univ.filter (fun l' : Fin (r.schedule H β R).J =>
          P.i.val-n ≤ l'.val ∧ l'.val < P.i.val)) := by
      ext l'
      simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h'
        by_cases hll : l' = l
        · exact Or.inl hll
        · have : l'.val ≠ l.val := fun hv => hll (Fin.ext hv)
          exact Or.inr ⟨by omega,h'.2⟩
      · rintro (rfl | h')
        · exact ⟨by omega,hli⟩
        · exact ⟨by omega,h'.2⟩
    have hnot : l ∉ Finset.univ.filter (fun l' : Fin (r.schedule H β R).J =>
        P.i.val-n ≤ l'.val ∧ l'.val < P.i.val) := by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    rw [hsum,Finset.sum_insert hnot,enew]
    refine (h.cost l.succ hsucc).trans ?_
    rw [eold]
    set Q := ∫⁻ w, ENNReal.ofReal (‖F l.castSucc w.1-F l.castSucc w.2‖^2) ∂lam.bind κ
    set S0 := ∑ l' ∈ Finset.univ.filter (fun l' : Fin (r.schedule H β R).J =>
        P.i.val-n ≤ l'.val ∧ l'.val < P.i.val), bias l'
    have h3 : (∫⁻ w, ENNReal.ofReal (‖F l.succ w.1-F l.succ w.2‖^2) ∂lam) ≤
        2*Q+ENNReal.ofReal (4*C*e*M)*bias l := by
      refine s3.trans (add_le_add le_rfl ((mul_le_mul_right hbias _).trans_eq ?_))
      rw [← mul_assoc,show (4*C*e*M) = 2*C*e*M*2 by ring,
        ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2*C*e*M) (q := 2),ENNReal.ofReal_ofNat]
    have hM1 : 0 ≤ domination P D Cf (n+1) := by unfold domination; positivity
    have k1 : ENNReal.ofReal (2^n)*ENNReal.ofReal (4*C*e*M) ≤
        ENNReal.ofReal (2^(n+1+1)*domination P D Cf (n+1)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : C*e*M ≤ domination P D Cf (n+1) := by
        rw [hMs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hM0
      calc (2:ℝ)^n*(4*C*e*M) = 2^(n+1+1)*(C*e*M) := by rw [pow_succ,pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have k2 : ENNReal.ofReal (2^(n+1)*M) ≤
        ENNReal.ofReal (2^(n+1+1)*domination P D Cf (n+1)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) ?_ hM0 (by positivity)
      exact (le_mul_of_one_le_left hM0 he1).trans hle2
    have k3 : ENNReal.ofReal (2^n)*2 = ENNReal.ofReal (2^(n+1)) := by
      rw [pow_succ,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^n),ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal (2^n)*(∫⁻ w, ENNReal.ofReal (‖F l.succ w.1-F l.succ w.2‖^2) ∂lam)+
          ENNReal.ofReal (2^(n+1)*M)*S0
        ≤ ENNReal.ofReal (2^n)*(2*Q+ENNReal.ofReal (4*C*e*M)*bias l)+
            ENNReal.ofReal (2^(n+1)*M)*S0 :=
          add_le_add (mul_le_mul_right h3 _) le_rfl
      _ = ENNReal.ofReal (2^(n+1))*Q+((ENNReal.ofReal (2^n)*ENNReal.ofReal (4*C*e*M))*bias l+
            ENNReal.ofReal (2^(n+1)*M)*S0) := by rw [← k3]; ring
      _ ≤ _ := by
          rw [mul_add (ENNReal.ofReal (2^(n+1+1)*domination P D Cf (n+1)))]
          exact add_le_add le_rfl (add_le_add (mul_le_mul_left k1 _) (mul_le_mul_left k2 _))

end SigmaModel.DelRefinedLaws
