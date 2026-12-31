module

public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry
public import SigmaModel.Proofs.Cal.EntropyJoint.Markov
public import SigmaModel.Statements.Tilt.TerminalAssembly

/-!
# The induction over the visited levels, for CalEntropyJoint

For `CalEntropyJoint` (P2:L4815: "For joint windows we include the fields already visited in `A`
and keep their window values in the input coupling ... by induction up to `k`"). One application
of `CalEntropyTransfer` removes the newest level from a family of joint windows; the radius is
chosen from the bounds of the windows at hand, before the enlarged windows are treated.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt.TerminalAsm
open SigmaModel.Bg.PathGeometry

namespace SigmaModel.CalEntropyJoint

noncomputable section

/-- The joint values of a run in a family of windows. -/
def read {s : Schedule} (W : Windows s) (z : Run s true) :
    (l : Fin (s.J+1)) → Config (W l) s.n :=
  fun l => restrictField (W l) (z.v l)

theorem measurable_restrict {I : Type*} (A : Finset I) {X : Type*} [MeasurableSpace X] :
    Measurable (restrictField (X := X) A) :=
  Measurable.of_eval fun x => measurable_pi_apply x.val

theorem measurable_read {s : Schedule} (W : Windows s) : Measurable (read W) :=
  Measurable.of_eval fun l => (measurable_restrict (W l)).comp (measurable_level l)

/-- Total variation of an observation that factors through another one. -/
theorem tv_factor {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (T S : Measure Ω) [IsFiniteMeasure T] [IsFiniteMeasure S] {f : Ω → X} {g : X → Y}
    {h : Ω → Y} (hf : Measurable f) (hg : Measurable g) (e : h = g ∘ f) :
    (Bg.tv (T.map h) (S.map h)).toReal ≤ (Bg.tv (T.map f) (S.map f)).toReal := by
  refine ENNReal.toReal_mono (tv_ne_top _ _) ?_
  have := tv_map_le (T.map f) (S.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, ← e] at this

theorem tv_triangle {X : Type*} [MeasurableSpace X] (μ ν ρ : Measure X) :
    Bg.tv μ ρ ≤ Bg.tv μ ν + Bg.tv ν ρ := by
  refine iSup₂_le fun A hA => ?_
  refine le_trans ?_ (add_le_add
    (le_iSup₂ (f := fun B (_ : MeasurableSet B) => (μ B - ν B) + (ν B - μ B)) A hA)
    (le_iSup₂ (f := fun B (_ : MeasurableSet B) => (ν B - ρ B) + (ρ B - ν B)) A hA))
  calc (μ A - ρ A) + (ρ A - μ A)
      ≤ ((μ A - ν A) + (ν A - ρ A)) + ((ρ A - ν A) + (ν A - μ A)) :=
        add_le_add tsub_le_tsub_add_tsub tsub_le_tsub_add_tsub
    _ = _ := by ring

/-- The sum over the windows of the variations of the joint values. -/
def gap {s : Schedule} (T S : Measure (Run s true)) {m : ℕ} (W : Fin m → Windows s) : ℝ :=
  ∑ a, (Bg.tv (T.map (read (W a))) (S.map (read (W a)))).toReal

theorem gap_triangle {s : Schedule} (T U S : Measure (Run s true)) [IsProbabilityMeasure T]
    [IsProbabilityMeasure U] [IsProbabilityMeasure S] {m : ℕ} (W : Fin m → Windows s) :
    gap T S W ≤ gap T U W + gap U S W := by
  unfold gap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← ENNReal.toReal_add (tv_ne_top _ _) (tv_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨tv_ne_top _ _, tv_ne_top _ _⟩)
    (tv_triangle _ _ _)

/-- Windows on a single level with a common marginal there cost nothing. -/
theorem gap_single {s : Schedule} (T S : Measure (Run s true)) [IsProbabilityMeasure T]
    [IsProbabilityMeasure S] {m : ℕ} (W : Fin m → Windows s) (i : Fin (s.J+1))
    (hW : ∀ a l, l ≠ i → W a l = ∅) (hm : T.map (Run.v i) = S.map (Run.v i)) :
    gap T S W = 0 := by
  refine Finset.sum_eq_zero fun a _ => le_antisymm ?_ ENNReal.toReal_nonneg
  have hemp : ∀ l, l ≠ i → IsEmpty (W a l) := fun l hl => by
    rw [hW a l hl]
    infer_instance
  let g : Level s true i → (l : Fin (s.J+1)) → Config (W a l) s.n := fun u l =>
    if h : l = i then h ▸ restrictField (W a i) u
    else fun x => ((hemp l h).false x).elim
  have hg : Measurable g := by
    refine Measurable.of_eval fun l => ?_
    by_cases h : l = i
    · subst h
      simp only [g, dite_true]
      exact measurable_restrict _
    · have := hemp l h
      exact measurable_of_subsingleton_codomain _
  have he : read (W a) = g ∘ Run.v i := by
    funext z l
    by_cases h : l = i
    · subst h
      simp only [g, Function.comp_apply, dite_true]
      rfl
    · have := hemp l h
      exact Subsingleton.elim _ _
  refine (tv_factor T S (measurable_level i) hg he).trans (le_of_eq ?_)
  rw [hm]
  have h0 : Bg.tv (S.map (Run.v i)) (S.map (Run.v i)) = 0 := by simp [Bg.tv]
  rw [h0, ENNReal.toReal_zero]

/-- The conclusion of `CalEntropyTransfer` with its constants. -/
def Transfers (r : Cal.Rules) (H : ℝ) (k : ℕ) : Prop :=
  ∀ diam mult : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ rad : ℕ, 1 ≤ rad →
    ∃ Cs : ℝ, 0 < Cs ∧ FwdBound r H k diam mult rad C c Cs

/-- The law of the target level given the source level and the levels in `p` is that of the
reference kernel. -/
def MarkovAt {s : Schedule} {hs : s.Valid} {D : Chain s hs} (E : Reference D true)
    (tr : Transition s) (p : Fin (s.J+1) → Prop) : Prop :=
  E.P.map (fun z => ((z.v tr.source, fun j : {j // p j} => z.v j.val), z.v tr.target)) =
    (E.P.map fun z => (z.v tr.source, fun j : {j // p j} => z.v j.val)) ⊗ₘ
      ((tr.kernel E).comap Prod.fst measurable_fst)

/-- One transfer step removes the target level from the joint windows. -/
theorem transfer_step {r : Cal.Rules} {H C c Cs : ℝ} {k diam mult rad : ℕ}
    (hb : FwdBound r H k diam mult rad C c Cs)
    {s : Schedule} {hs : s.Valid} {D : Chain s hs} (hH : s.H = H)
    {E : Reference D true} (hE : E.Valid r)
    (tr : Transition s) (hds : depth tr.source ≤ k) (hdt : depth tr.target ≤ k)
    (hin : tr.input E = Run.v tr.source) (hres : tr.result E = Run.v tr.target)
    (p : Fin (s.J+1) → Prop) [DecidablePred p] (hsrc : p tr.source) (hmk : MarkovAt E tr p)
    (T S : Measure (Run s true)) [IsProbabilityMeasure T] [IsProbabilityMeasure S]
    (hT : T ≪ E.P) (hS : S ≪ E.P) (hTf : klDiv T E.P ≠ ∞) (hSf : klDiv S E.P ≠ ∞)
    {m : ℕ} (hm : 0 < m) (W : Fin m → Windows s)
    (hsupp : ∀ a l, ¬ p l → l ≠ tr.target → W a l = ∅) (hW : Good diam mult W) :
    ∃ W' : Fin m → Windows s, (∀ a l, ¬ p l → W' a l = ∅) ∧
      Good (diam + 2*(2*rad)) ((2*(2*rad)+1)^2 * mult) W' ∧
      gap T S W / m ≤ gap T S W' / m + C * Real.exp (-c*rad) +
        Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m) := by
  have : NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1))) :=
    s.levelNeZero hs true (Fin.last s.J)
  let A : Fin m → Finset (s.LevelSite true tr.target) := fun a => fill hs (W a) tr.target
  have hAne : ∀ a, (A a).Nonempty := fun a => fill_nonempty hs _ _ (hW.1 a).1
  have hA : tr.windowsValid true A diam mult :=
    fill_valid tr hW A hAne fun a x hx => top_fill hs _ _ x hx
  let B : Fin m → Finset (s.LevelSite true tr.source) := fun a =>
    tr.inputWindow hs true (A a) (2*rad)
  let W' : Fin m → Windows s := fun a =>
    Function.update (fun l => if p l then W a l else ∅) tr.source (W a tr.source ∪ B a)
  have hsrc' : ∀ a, W' a tr.source = W a tr.source ∪ B a := fun a => Function.update_self _ _ _
  have hoff : ∀ a l, l ≠ tr.source → W' a l = if p l then W a l else ∅ := fun a l hl =>
    Function.update_of_ne hl _ _
  have hkeepsub : ∀ a l, p l → W a l ⊆ W' a l := by
    intro a l hl x hx
    by_cases h : l = tr.source
    · subst h
      rw [hsrc']
      exact Finset.mem_union_left _ hx
    · rw [hoff a l h, ite_eq_left hl]
      exact hx
  have hBsub : ∀ a, B a ⊆ W' a tr.source := fun a x hx => by
    rw [hsrc']
    exact Finset.mem_union_right _ hx
  have hW' : Good (diam + 2*(2*rad)) ((2*(2*rad)+1)^2 * mult) W' := by
    refine good_enlarge hW (fun a => ?_) (fun a y hy => ?_)
    · obtain ⟨x, hx⟩ := inputWindow_nonempty hs tr (A a) (2*rad) (hAne a)
      exact ⟨_, mem_proj.mpr ⟨tr.source, x, hBsub a hx, rfl⟩⟩
    · obtain ⟨l, x, hx, rfl⟩ := mem_proj.mp hy
      have old : ∀ x' : s.LevelSite true l, x' ∈ W a l →
          ∃ z ∈ proj (W a), siteDist (top s l x') z ≤ 2*rad := by
        intro x' hx'
        refine ⟨_, mem_proj.mpr ⟨l, x', hx', rfl⟩, ?_⟩
        rw [(dist_zero_iff _ _).mpr rfl]
        exact Nat.zero_le _
      by_cases h : l = tr.source
      · subst h
        rw [hsrc'] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact old x hx
        · obtain ⟨v, hv, hd⟩ := top_inputWindow hs tr (A a) (2*rad) x hx
          exact ⟨_, top_fill hs _ _ v hv, hd⟩
      · rw [hoff a l h] at hx
        split_ifs at hx
        · exact old x hx
        · simp at hx
  refine ⟨W', fun a l hl => ?_, hW', ?_⟩
  · have h : l ≠ tr.source := fun h => hl (h ▸ hsrc)
    rw [hoff a l h, ite_eq_right hl]
  -- the transfer
  let aux : Run s true → ((j : {j // p j}) → Level s true j.val) := fun z j => z.v j.val
  have haux : Measurable aux := Measurable.of_eval fun j => measurable_level j.val
  let keep : (a : Fin m) → ((j : {j // p j}) → Level s true j.val) →
      ((j : {j // p j}) → Config (W a j.val) s.n) := fun a ζ j => restrictField (W a j.val) (ζ j)
  have hkeep : ∀ a, Measurable (keep a) := fun a =>
    Measurable.of_eval fun j => (measurable_restrict _).comp (measurable_pi_apply j)
  have hmarkov : E.P.map (fun z => ((tr.input E z, aux z), tr.result E z)) =
      (E.P.map fun z => (tr.input E z, aux z)) ⊗ₘ
        ((tr.kernel E).comap Prod.fst measurable_fst) := by
    rw [hin, hres]
    exact hmk
  have h := hb s hs D hH E hE tr hds hdt m hm A hA _ aux haux hmarkov _ keep hkeep T S
    inferInstance inferInstance hT hS hTf hSf
  simp only [hin, hres] at h
  have hout : gap T S W ≤ ∑ a, (Bg.tv
      (T.map fun z => (keep a (aux z), restrictField (A a) (z.v tr.target)))
      (S.map fun z => (keep a (aux z), restrictField (A a) (z.v tr.target)))).toReal := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hsub : W a tr.target ⊆ A a := subset_fill hs _ _
    have hemp : ∀ l, ¬ p l → l ≠ tr.target → IsEmpty (W a l) := fun l h1 h2 => by
      rw [hsupp a l h1 h2]
      infer_instance
    let g : ((j : {j // p j}) → Config (W a j.val) s.n) × Config (A a) s.n →
        (l : Fin (s.J+1)) → Config (W a l) s.n := fun q l =>
      if h : p l then q.1 ⟨l, h⟩
      else if h' : l = tr.target then
        h' ▸ (fun x => q.2 ⟨x.val, hsub x.2⟩ : Config (W a tr.target) s.n)
      else fun x => ((hemp l h h').false x).elim
    have hg : Measurable g := by
      refine Measurable.of_eval fun l => ?_
      by_cases h : p l
      · simp only [g, dite_eq_left h]
        exact (measurable_pi_apply (⟨l, h⟩ : {j // p j})).comp measurable_fst
      · by_cases h' : l = tr.target
        · subst h'
          simp only [g, dite_eq_right h, dite_true]
          exact Measurable.of_eval fun x => (measurable_pi_apply _).comp measurable_snd
        · have := hemp l h h'
          exact measurable_of_subsingleton_codomain _
    refine tv_factor T S (((hkeep a).comp haux).prodMk
      ((measurable_restrict _).comp (measurable_level _))) hg ?_
    funext z l
    by_cases h : p l
    · simp only [g, Function.comp_apply, dite_eq_left h]
      rfl
    · by_cases h' : l = tr.target
      · subst h'
        simp only [g, Function.comp_apply, dite_eq_right h, dite_true]
        rfl
      · have := hemp l h h'
        exact Subsingleton.elim _ _
  have hinp : (∑ a, (Bg.tv
      (T.map fun z => (keep a (aux z), restrictField (B a) (z.v tr.source)))
      (S.map fun z => (keep a (aux z), restrictField (B a) (z.v tr.source)))).toReal) ≤
      gap T S W' := by
    refine Finset.sum_le_sum fun a _ => ?_
    let g : ((l : Fin (s.J+1)) → Config (W' a l) s.n) →
        ((j : {j // p j}) → Config (W a j.val) s.n) × Config (B a) s.n := fun ρ =>
      (fun j x => ρ j.val ⟨x.val, hkeepsub a j.val j.2 x.2⟩,
        fun x => ρ tr.source ⟨x.val, hBsub a x.2⟩)
    have hg : Measurable g :=
      (Measurable.of_eval fun j => Measurable.of_eval fun x =>
        (measurable_pi_apply _).comp (measurable_pi_apply j.val)).prodMk
      (Measurable.of_eval fun x => (measurable_pi_apply _).comp (measurable_pi_apply tr.source))
    exact tv_factor T S (measurable_read (W' a)) hg rfl
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine (div_le_div_of_nonneg_right hout hm').trans (h.trans ?_)
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right hinp hm') le_rfl) le_rfl

/-- Smallness of the joint windows on the levels `p` for the pairs of changes selected by `Q`. -/
def Small (r : Cal.Rules) (H : ℝ)
    (Q : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), Reference D true →
      Measure (Run s true) → Measure (Run s true) → Prop)
    (p : (s : Schedule) → Fin (s.J+1) → Prop) (diam mult : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ T S : Measure (Run s true), IsProbabilityMeasure T → IsProbabilityMeasure S →
      T ≪ E.P → S ≪ E.P → klDiv T E.P ≠ ∞ → klDiv S E.P ≠ ∞ → Q s hs D E T S →
    ∀ m : ℕ, 0 < m → (klDiv T E.P).toReal + (klDiv S E.P).toReal ≤ δ*m →
    ∀ W : Fin m → Windows s, (∀ a l, ¬ p s l → W a l = ∅) → Good diam mult W →
      gap T S W / m ≤ ε

/-- The induction over the number of visited levels. -/
theorem ladder {r : Cal.Rules} {H : ℝ} {k N : ℕ} (hT : Transfers r H k)
    (Q : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), Reference D true →
      Measure (Run s true) → Measure (Run s true) → Prop)
    (p : ℕ → (s : Schedule) → Fin (s.J+1) → Prop)
    (base : ∀ diam mult, Small r H Q (p 0) diam mult)
    (step : ∀ t < N, ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      ∀ E : Reference D true, E.Valid r → ∀ T S, Q s hs D E T S →
      ∃ tr : Transition s, depth tr.source ≤ k ∧ depth tr.target ≤ k ∧
        tr.input E = Run.v tr.source ∧ tr.result E = Run.v tr.target ∧ p t s tr.source ∧
        (∀ l, p (t+1) s l → p t s l ∨ l = tr.target) ∧ MarkovAt E tr (p t s)) :
    ∀ t ≤ N, ∀ diam mult, Small r H Q (p t) diam mult := by
  intro t
  induction t with
  | zero => exact fun _ => base
  | succ t ih =>
    intro ht diam mult ε hε
    obtain ⟨C, c, _, hc, hrad⟩ := hT diam mult
    have he : (0 : ℝ) < ε/3 := by positivity
    obtain ⟨rad, hrad1, herr⟩ := exists_radius C c (ε/3) hc he
    obtain ⟨Cs, hCs, hb⟩ := hrad rad hrad1
    obtain ⟨δ', hδ', hIH⟩ := ih (by omega) (diam + 2*(2*rad)) ((2*(2*rad)+1)^2 * mult)
      (ε/3) he
    obtain ⟨ε₁, hε₁, hsq⟩ := exists_entropy Cs (ε/3) hCs he
    refine ⟨min δ' ε₁, lt_min hδ' hε₁, ?_⟩
    intro s hs D hH E hE T S hTp hSp hTac hSac hTf hSf hQ m hm hent W hsupp hW
    classical
    obtain ⟨tr, hds, hdt, hin, hres, hsrc, hnew, hmk⟩ :=
      step t (by omega) s hs D E hE T S hQ
    obtain ⟨W', hsupp', hW', hle⟩ := transfer_step hb hH hE tr hds hdt hin hres (p t s) hsrc
      hmk T S hTac hSac hTf hSf hm W
      (fun a l h1 h2 => hsupp a l fun h => (hnew l h).elim h1 h2) hW
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hent' : (klDiv T E.P).toReal + (klDiv S E.P).toReal ≤ δ' * m :=
      hent.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm'.le)
    have h1 := hIH s hs D hH E hE T S hTp hSp hTac hSac hTf hSf hQ m hm hent' W' hsupp' hW'
    have h2 : Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m) ≤ ε/3 := by
      refine le_trans (Real.sqrt_le_sqrt ?_) hsq
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hm').mpr ?_) hCs.le
      exact hent.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm'.le)
    linarith

end

end SigmaModel.CalEntropyJoint
