module

public import SigmaModel.Proofs.Cal.ForwardCompose.Product
public import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# A Markov chain of levels built from independent seeds

For `CalForwardCompose` (P2:L4642–4649). Each level is a measurable function of the previous one
and of one seed per site; the terminal draws are one more such function. If every stage reproduces
the joint law of two consecutive levels and the levels form a Markov chain, the composition with
independent seeds reproduces the joint law of the input, all levels and the output.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalForwardCompose

/-- Overwriting a block of coordinates of a product law with fresh ones keeps the law. -/
theorem measurePreserving_pi_extend {κ B α : Type*} [Fintype κ] [Fintype B] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (e : B → κ) :
    MeasurePreserving (fun p : (κ → α) × (B → α) => Function.extend e p.2 p.1)
      ((Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : B => μ))
      (Measure.pi fun _ : κ => μ) := by
  classical
  let σ : κ → κ ⊕ B := fun c => if h : ∃ b, e b = c then Sum.inr h.choose else Sum.inl c
  have hσ : Function.Injective σ := by
    intro c c' h
    by_cases hc : ∃ b, e b = c <;> by_cases hc' : ∃ b, e b = c'
    · simp only [σ, dite_eq_left hc, dite_eq_left hc', Sum.inr.injEq] at h
      rw [← hc.choose_spec, ← hc'.choose_spec, h]
    · simp [σ, dite_eq_left hc, dite_eq_right hc'] at h
    · simp [σ, dite_eq_right hc, dite_eq_left hc'] at h
    · simpa [σ, dite_eq_right hc, dite_eq_right hc'] using h
  have h1 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : κ ⊕ B => α) (fun _ => μ)
  have h2 := measurePreserving_pi_comp_injective μ σ hσ
  have h := h2.comp h1
  convert h using 1
  funext p c
  change Function.extend e p.2 p.1 c = (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : κ ⊕ B => α)).symm p (σ c)
  by_cases hc : ∃ b, e b = c
  · rw [show σ c = Sum.inr hc.choose from dite_eq_left hc]
    rw [Function.extend_def, dite_eq_left hc]
    rfl
  · rw [show σ c = Sum.inl c from dite_eq_right hc, Function.extend_apply' _ _ _ hc]
    rfl

/-- Adding one Markov step which is a function of the current state and of a fresh seed. -/
theorem map_prod_eq_of_markov {Ω α β γ W : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace W]
    [MeasurableSpace.CountableOrCountablyGenerated β γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (A : Ω → α) (π : α → β) (C : Ω → γ) (hA : Measurable A) (hπ : Measurable π)
    (hC : Measurable C) (N : Kernel β γ) [IsMarkovKernel N]
    (hM : P.map (fun ω => (A ω, C ω)) = P.map A ⊗ₘ N.comap π hπ)
    (F : β × W → γ) (hF : Measurable F)
    (hstage : ((P.map fun ω => π (A ω)).prod ρ).map (fun p => (p.1, F p))
      = P.map (fun ω => (π (A ω), C ω))) :
    ((P.map A).prod ρ).map (fun p => (p.1, F (π p.1, p.2))) = P.map (fun ω => (A ω, C ω)) := by
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map fun ω => π (A ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hπ.comp hA).aemeasurable).mpr inferInstance
  let G : β → W → γ := fun b w => F (b, w)
  have hG : Measurable fun p : β × W => G p.1 p.2 := hF
  have := isMarkovKernel_noiseKernel ρ G hG
  have hB : (P.map A).map π = P.map fun ω => π (A ω) := Measure.map_map hπ hA
  have h1 : (P.map fun ω => π (A ω)) ⊗ₘ N = P.map (fun ω => (π (A ω), C ω)) := by
    have h : (P.map A ⊗ₘ N.comap π hπ).map (Prod.map π id) = (P.map A).map π ⊗ₘ N := by
      ext t ht
      rw [Measure.map_apply (hπ.prodMap measurable_id) ht,
        Measure.compProd_apply (hπ.prodMap measurable_id ht), Measure.compProd_apply ht,
        lintegral_map (Kernel.measurable_kernel_prodMk_left ht) hπ]
      rfl
    rw [← hB, ← h, ← hM, Measure.map_map (hπ.prodMap measurable_id) (hA.prodMk hC)]
    rfl
  have h2 : (P.map fun ω => π (A ω)) ⊗ₘ noiseKernel ρ G = P.map (fun ω => (π (A ω), C ω)) := by
    rw [compProd_noiseKernel ρ G hG]
    exact hstage
  have h3 : N =ᵐ[(P.map A).map π] noiseKernel ρ G := by
    rw [hB]
    exact Kernel.ae_eq_of_compProd_eq (h1.trans h2.symm)
  have h4 : N.comap π hπ =ᵐ[P.map A] (noiseKernel ρ G).comap π hπ :=
    ae_of_ae_map hπ.aemeasurable h3
  have hG' : Measurable fun p : α × W => G (π p.1) p.2 :=
    hF.comp ((hπ.comp measurable_fst).prodMk measurable_snd)
  have h5 : (noiseKernel ρ G).comap π hπ = noiseKernel ρ (fun a w => G (π a) w) := by
    ext1 a
    rw [Kernel.comap_apply, noiseKernel_apply ρ G hG, noiseKernel_apply ρ _ hG']
  rw [hM, Measure.compProd_congr h4, h5, compProd_noiseKernel ρ _ hG']

/-- The stages of a chain of levels, with one common type of seeds. -/
structure Stages (J : ℕ) (Q : Type) (X : Fin (J+1) → Type) (Z : Fin (J+1) → Type) (Y Θ : Type)
    [MeasurableSpace Q] [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    [MeasurableSpace Θ] where
  init : Q × (Z 0 → Θ) → X 0
  step : ∀ i : Fin J, X i.castSucc × (Z i.succ → Θ) → X i.succ
  term : X (Fin.last J) × (Z (Fin.last J) → Θ) → Y
  measurable_init : Measurable init
  measurable_step : ∀ i, Measurable (step i)
  measurable_term : Measurable term

/-- One seed for every stage and every site. -/
abbrev Coord {J : ℕ} (Z : Fin (J+1) → Type) := (Σ i, Z i) ⊕ Z (Fin.last J)

namespace Stages

variable {J : ℕ} {Q : Type} {X : Fin (J+1) → Type} {Z : Fin (J+1) → Type} {Y Θ : Type}
  [MeasurableSpace Q] [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] [MeasurableSpace Θ]
  (S : Stages J Q X Z Y Θ)

/-- The seeds of the level `i`. -/
@[expose] def block (i : Fin (J+1)) (w : Coord Z → Θ) : Z i → Θ := fun z => w (.inl ⟨i, z⟩)

/-- The seeds of the terminal draws. -/
@[expose] def blockT (w : Coord Z → Θ) : Z (Fin.last J) → Θ := fun z => w (.inr z)

/-- All levels. -/
@[expose] def chain (q : Q) (w : Coord Z → Θ) : ∀ i, X i :=
  fun i => Fin.induction (motive := X) (S.init (q, block 0 w))
    (fun i prev => S.step i (prev, block i.succ w)) i

/-- The terminal output. -/
@[expose] def out (q : Q) (w : Coord Z → Θ) : Y :=
  S.term (S.chain q w (Fin.last J), blockT w)

theorem chain_zero (q : Q) (w : Coord Z → Θ) : S.chain q w 0 = S.init (q, block 0 w) := rfl

theorem chain_succ (q : Q) (w : Coord Z → Θ) (i : Fin J) :
    S.chain q w i.succ = S.step i (S.chain q w i.castSucc, block i.succ w) := by
  unfold chain
  rw [Fin.induction_succ]

omit [MeasurableSpace Q] in
theorem measurable_block (i : Fin (J+1)) : Measurable (block (Z := Z) (Θ := Θ) i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [MeasurableSpace Q] in
theorem measurable_blockT : Measurable (blockT (J := J) (Z := Z) (Θ := Θ)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_chain (i : Fin (J+1)) :
    Measurable fun p : Q × (Coord Z → Θ) => S.chain p.1 p.2 i := by
  induction i using Fin.induction with
  | zero =>
    exact S.measurable_init.comp
      (measurable_fst.prodMk ((measurable_block 0).comp measurable_snd))
  | succ i ih =>
    simp only [chain_succ]
    exact (S.measurable_step i).comp (ih.prodMk ((measurable_block _).comp measurable_snd))

theorem measurable_out : Measurable fun p : Q × (Coord Z → Θ) => S.out p.1 p.2 :=
  S.measurable_term.comp
    ((S.measurable_chain _).prodMk (measurable_blockT.comp measurable_snd))

/-- A level reads only the seeds of the earlier levels. -/
theorem chain_congr (q : Q) {w w' : Coord Z → Θ} (i : Fin (J+1))
    (h : ∀ j ≤ i, block j w = block j w') : S.chain q w i = S.chain q w' i := by
  induction i using Fin.induction with
  | zero => rw [chain_zero, chain_zero, h 0 le_rfl]
  | succ i ih =>
    rw [chain_succ, chain_succ, h i.succ le_rfl,
      ih fun j hj => h j (hj.trans (Fin.castSucc_le_succ i))]

/-- The levels up to `i`. -/
abbrev Past (Q : Type) (X : Fin (J+1) → Type) (i : Fin (J+1)) :=
  Q × ((k : {k : Fin (J+1) // k ≤ i}) → X k.val)

omit [MeasurableSpace Q] [∀ i, MeasurableSpace (X i)] in
private theorem cast_family {a b : Fin (J+1)} (h : b = a) (f : ∀ k, X k) :
    cast (congrArg X h.symm) (f a) = f b := by
  subst h
  rfl

private theorem eq_succ {i : Fin J} {k : Fin (J+1)} (hk : k ≤ i.succ) (h : ¬ k ≤ i.castSucc) :
    k = i.succ :=
  le_antisymm hk (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp h))

private def glue {i : Fin J} (p : Past Q X i.castSucc × X i.succ) : Past Q X i.succ :=
  (p.1.1, fun k => if h : k.val ≤ i.castSucc then p.1.2 ⟨k.val, h⟩ else
    cast (congrArg X (eq_succ k.property h).symm) p.2)

private theorem measurable_glue (i : Fin J) : Measurable (glue (Q := Q) (X := X) (i := i)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun k => ?_)
  by_cases h : k.val ≤ i.castSucc
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  · simp only [dite_eq_right h]
    have e := eq_succ k.property h
    obtain ⟨k, hk⟩ := k
    subst e
    exact measurable_snd

omit [MeasurableSpace Q] [∀ i, MeasurableSpace (X i)] in
private theorem glue_eq (i : Fin J) (q : Q) (v : ∀ k, X k) :
    glue (i := i) ((q, fun k => v k.val), v i.succ)
      = ((q, fun k => v k.val) : Past Q X i.succ) := by
  refine Prod.ext rfl (funext fun k => ?_)
  by_cases h : k.val ≤ i.castSucc
  · exact dite_eq_left h
  · exact (dite_eq_right h).trans (cast_family (eq_succ k.property h) v)

section Law

variable [∀ i, Fintype (Z i)] (ν : Measure Θ) [IsProbabilityMeasure ν]

/-- The law of the seeds of the whole chain. -/
noncomputable abbrev seeds (Z : Fin (J+1) → Type) [∀ i, Fintype (Z i)] (ν : Measure Θ) :
    Measure (Coord Z → Θ) := Measure.pi fun _ => ν

omit [MeasurableSpace Q] [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] in
theorem measurePreserving_block (i : Fin (J+1)) :
    MeasurePreserving (block (Z := Z) (Θ := Θ) i) (seeds Z ν) (Measure.pi fun _ => ν) :=
  measurePreserving_pi_comp_injective ν (fun z : Z i => (.inl ⟨i, z⟩ : Coord Z))
    fun _ _ h => by simpa using h

/-- A block of seeds is independent of everything which does not read it. -/
theorem map_pair {A B : Type*} [Fintype B] [MeasurableSpace A] (μ : Measure Q)
    [IsProbabilityMeasure μ] (e : B → Coord Z) (he : Function.Injective e)
    (f : Q × (Coord Z → Θ) → A) (hf : Measurable f)
    (hfe : ∀ q w s, f (q, Function.extend e s w) = f (q, w)) :
    (μ.prod (seeds Z ν)).map (fun p => (f p, fun b => p.2 (e b)))
      = ((μ.prod (seeds Z ν)).map f).prod (Measure.pi fun _ : B => ν) := by
  set ρ : Measure (B → Θ) := Measure.pi fun _ => ν with hρ
  set g : Q × (Coord Z → Θ) → A × (B → Θ) := fun p => (f p, fun b => p.2 (e b)) with hg
  have hgm : Measurable g := hf.prodMk (Measurable.of_eval fun b =>
    (measurable_pi_apply (e b)).comp measurable_snd)
  have hext := measurePreserving_pi_extend ν e
  have h1 : MeasurePreserving (fun p : (Q × (Coord Z → Θ)) × (B → Θ) =>
      (p.1.1, Function.extend e p.2 p.1.2)) ((μ.prod (seeds Z ν)).prod ρ) (μ.prod (seeds Z ν)) :=
    ((MeasurePreserving.id μ).prod hext).comp (measurePreserving_prodAssoc μ (seeds Z ν) ρ)
  have h2 : (fun p : (Q × (Coord Z → Θ)) × (B → Θ) =>
      g (p.1.1, Function.extend e p.2 p.1.2)) = Prod.map f id := by
    funext p
    refine Prod.ext (hfe _ _ _) (funext fun b => ?_)
    change Function.extend e p.2 p.1.2 (e b) = p.2 b
    exact he.extend_apply _ _ _
  calc (μ.prod (seeds Z ν)).map g
      = (((μ.prod (seeds Z ν)).prod ρ).map _).map g := by rw [h1.map_eq]
    _ = ((μ.prod (seeds Z ν)).prod ρ).map (Prod.map f id) := by
        rw [Measure.map_map hgm h1.measurable, ← h2]
        rfl
    _ = ((μ.prod (seeds Z ν)).map f).prod (ρ.map id) :=
        (Measure.map_prod_map _ _ hf measurable_id).symm
    _ = _ := by rw [Measure.map_id]

/-- The input of a stage is independent of its seeds. -/
theorem map_chain_block (μ : Measure Q) [IsProbabilityMeasure μ] (i : Fin J) :
    (μ.prod (seeds Z ν)).map (fun p => (S.chain p.1 p.2 i.castSucc, block i.succ p.2))
      = ((μ.prod (seeds Z ν)).map (fun p => S.chain p.1 p.2 i.castSucc)).prod
        (Measure.pi fun _ => ν) := by
  refine map_pair ν μ (fun z : Z i.succ => (.inl ⟨i.succ, z⟩ : Coord Z))
    (fun _ _ h => by simpa using h) _ (S.measurable_chain _) fun x w s => ?_
  refine S.chain_congr x _ fun j hj => funext fun z => ?_
  refine Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => ?_
  have hj' : i.succ = j := congrArg Sigma.fst (Sum.inl.inj hb)
  exact absurd (hj' ▸ hj) (not_le.mpr Fin.castSucc_lt_succ)

/-- The input of the terminal draws is independent of their seeds. -/
theorem map_chain_blockT (μ : Measure Q) [IsProbabilityMeasure μ] :
    (μ.prod (seeds Z ν)).map (fun p => (S.chain p.1 p.2 (Fin.last J), blockT p.2))
      = ((μ.prod (seeds Z ν)).map (fun p => S.chain p.1 p.2 (Fin.last J))).prod
        (Measure.pi fun _ => ν) := by
  refine map_pair ν μ (fun z : Z (Fin.last J) => (.inr z : Coord Z))
    (fun _ _ h => Sum.inr.inj h) _ (S.measurable_chain _) fun x w s => ?_
  refine S.chain_congr x _ fun j _ => funext fun z => ?_
  exact Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => Sum.inr_ne_inl hb

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (q : Ω → Q) (v : ∀ i, Ω → X i) (o : Ω → Y)
  (hq : Measurable q) (hv : ∀ i, Measurable (v i)) (ho : Measurable o)
  [∀ i, StandardBorelSpace (X i)] [StandardBorelSpace Y]

include hq hv ho

/-- The composition of the stages reproduces the joint law of a Markov chain. -/
theorem law_chain
    (h0 : ((P.map q).prod (Measure.pi fun _ : Z 0 => ν)).map (fun p => (p.1, S.init p))
      = P.map (fun ω => (q ω, v 0 ω)))
    (hstep : ∀ i : Fin J, ((P.map (v i.castSucc)).prod (Measure.pi fun _ : Z i.succ => ν)).map
      (fun p => (p.1, S.step i p)) = P.map (fun ω => (v i.castSucc ω, v i.succ ω)))
    (hterm : ((P.map (v (Fin.last J))).prod (Measure.pi fun _ : Z (Fin.last J) => ν)).map
      (fun p => (p.1, S.term p)) = P.map (fun ω => (v (Fin.last J) ω, o ω)))
    (markov : ∀ i : Fin J, ∃ N : Kernel (X i.castSucc) (X i.succ), IsMarkovKernel N ∧
      P.map (fun ω => ((q ω, fun k : {k // k ≤ i.castSucc} => v k.val ω), v i.succ ω))
        = P.map (fun ω => (q ω, fun k : {k // k ≤ i.castSucc} => v k.val ω))
          ⊗ₘ N.comap (fun p : Past Q X i.castSucc => p.2 ⟨i.castSucc, le_rfl⟩)
            ((measurable_pi_apply _).comp measurable_snd))
    (markovT : ∃ N : Kernel (X (Fin.last J)) Y, IsMarkovKernel N ∧
      P.map (fun ω => ((q ω, fun k : {k // k ≤ Fin.last J} => v k.val ω), o ω))
        = P.map (fun ω => (q ω, fun k : {k // k ≤ Fin.last J} => v k.val ω))
          ⊗ₘ N.comap (fun p : Past Q X (Fin.last J) => p.2 ⟨Fin.last J, le_rfl⟩)
            ((measurable_pi_apply _).comp measurable_snd)) :
    ((P.map q).prod (seeds Z ν)).map (fun p => ((p.1, S.chain p.1 p.2), S.out p.1 p.2))
      = P.map (fun ω => ((q ω, fun i => v i ω), o ω)) := by
  have : IsProbabilityMeasure (P.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  set M : Measure (Q × (Coord Z → Θ)) := (P.map q).prod (seeds Z ν) with hM
  -- the past of the composed chain
  let past : (i : Fin (J+1)) → Q × (Coord Z → Θ) → Past Q X i :=
    fun i p => (p.1, fun k => S.chain p.1 p.2 k.val)
  have hpast : ∀ i, Measurable (past i) := fun i =>
    measurable_fst.prodMk (Measurable.of_eval fun k => S.measurable_chain k.val)
  let real : (i : Fin (J+1)) → Ω → Past Q X i := fun i ω => (q ω, fun k => v k.val ω)
  have hreal : ∀ i, Measurable (real i) := fun i =>
    hq.prodMk (Measurable.of_eval fun k => hv k.val)
  have hind (i : Fin (J+1)) (B : Type) [Fintype B] (e : B → Coord Z) (he : Function.Injective e)
      (hfe : ∀ (x : Q) (w : Coord Z → Θ) (s : B → Θ), ∀ j ≤ i,
        block j (Function.extend e s w) = block j w) :
      M.map (fun p => (past i p, fun b => p.2 (e b)))
        = (M.map (past i)).prod (Measure.pi fun _ : B => ν) := by
    refine map_pair ν (P.map q) e he (past i) (hpast i) fun x w s => ?_
    refine Prod.ext rfl (funext fun k => ?_)
    exact S.chain_congr x k.val fun j hj => hfe x w s j (hj.trans k.property)
  have hlaw : ∀ i, M.map (past i) = P.map (real i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have h00 : ∀ k : {k : Fin (J+1) // k ≤ 0}, k.val = 0 := fun k =>
        Fin.le_zero_iff.mp k.property
      let g : Q × X 0 → Past Q X 0 := fun p =>
        (p.1, fun k => cast (congrArg X (h00 k).symm) p.2)
      have hg : Measurable g := by
        refine measurable_fst.prodMk (Measurable.of_eval fun k => ?_)
        have e := h00 k
        obtain ⟨k, hk⟩ := k
        subst e
        exact measurable_snd
      have e1 : past 0 = fun p => g (p.1, S.init (p.1, block 0 p.2)) := by
        funext p
        refine Prod.ext rfl (funext fun k => ?_)
        exact (cast_family (h00 k) (S.chain p.1 p.2)).symm
      have e2 : real 0 = fun ω => g (q ω, v 0 ω) := by
        funext ω
        refine Prod.ext rfl (funext fun k => ?_)
        exact (cast_family (h00 k) (fun j => v j ω)).symm
      have hm : MeasurePreserving (Prod.map id (block (Z := Z) (Θ := Θ) 0)) M
          ((P.map q).prod (Measure.pi fun _ : Z 0 => ν)) :=
        (MeasurePreserving.id _).prod (measurePreserving_block ν 0)
      have hstage : Measurable fun p : Q × (Z 0 → Θ) => (p.1, S.init p) :=
        measurable_fst.prodMk S.measurable_init
      calc M.map (past 0)
          = ((M.map (Prod.map id (block 0))).map (fun p => (p.1, S.init p))).map g := by
            rw [e1, Measure.map_map hstage hm.measurable,
              Measure.map_map hg (hstage.comp hm.measurable)]
            rfl
        _ = (P.map (fun ω => (q ω, v 0 ω))).map g := by rw [hm.map_eq, h0]
        _ = P.map (real 0) := by rw [Measure.map_map hg (hq.prodMk (hv 0)), e2]; rfl
    | succ i ih =>
      obtain ⟨N, hN, hmar⟩ := markov i
      let π : Past Q X i.castSucc → X i.castSucc := fun p => p.2 ⟨i.castSucc, le_rfl⟩
      have hπ : Measurable π := (measurable_pi_apply _).comp measurable_snd
      have hind' := hind i.castSucc (Z i.succ) (fun z => .inl ⟨i.succ, z⟩)
        (fun _ _ h => by simpa using h) fun x w s j hj => by
          funext z
          refine Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => ?_
          have hj' : i.succ = j := congrArg Sigma.fst (Sum.inl.inj hb)
          exact absurd (hj' ▸ hj) (not_le.mpr Fin.castSucc_lt_succ)
      have key := map_prod_eq_of_markov P (Measure.pi fun _ : Z i.succ => ν) (real i.castSucc) π
        (v i.succ) (hreal _) hπ (hv _) N hmar (S.step i) (S.measurable_step i) (hstep i)
      have hG : Measurable fun p : Past Q X i.castSucc × (Z i.succ → Θ) =>
          (p.1, S.step i (π p.1, p.2)) :=
        measurable_fst.prodMk ((S.measurable_step i).comp
          ((hπ.comp measurable_fst).prodMk measurable_snd))
      have hpair : Measurable fun p : Q × (Coord Z → Θ) =>
          (past i.castSucc p, fun z : Z i.succ => p.2 (.inl ⟨i.succ, z⟩)) :=
        (hpast _).prodMk (Measurable.of_eval fun z =>
          (measurable_pi_apply _).comp measurable_snd)
      have e1 : past i.succ = fun p => glue (past i.castSucc p,
          S.step i (π (past i.castSucc p), fun z => p.2 (.inl ⟨i.succ, z⟩))) := by
        funext p
        change _ = glue (past i.castSucc p,
          S.step i (S.chain p.1 p.2 i.castSucc, block i.succ p.2))
        rw [← chain_succ]
        exact (glue_eq i p.1 (S.chain p.1 p.2)).symm
      calc M.map (past i.succ)
          = ((M.map fun p => (past i.castSucc p, fun z : Z i.succ => p.2 (.inl ⟨i.succ, z⟩))).map
              fun p => (p.1, S.step i (π p.1, p.2))).map glue := by
            rw [e1, Measure.map_map hG hpair,
              Measure.map_map (measurable_glue i) (hG.comp hpair)]
            rfl
        _ = (P.map fun ω => (real i.castSucc ω, v i.succ ω)).map glue := by
            rw [hind', ih, key]
        _ = P.map (real i.succ) := by
            rw [Measure.map_map (measurable_glue i) ((hreal _).prodMk (hv _))]
            congr 1
            funext ω
            exact glue_eq i (q ω) (fun k => v k ω)
  -- the terminal draws
  obtain ⟨N, hN, hmar⟩ := markovT
  let π : Past Q X (Fin.last J) → X (Fin.last J) := fun p => p.2 ⟨Fin.last J, le_rfl⟩
  have hπ : Measurable π := (measurable_pi_apply _).comp measurable_snd
  have hind' := hind (Fin.last J) (Z (Fin.last J)) (fun z => .inr z)
    (fun _ _ h => Sum.inr.inj h) fun x w s j _ => by
      funext z
      exact Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => Sum.inr_ne_inl hb
  have key := map_prod_eq_of_markov P (Measure.pi fun _ : Z (Fin.last J) => ν) (real _) π o
    (hreal _) hπ ho N hmar S.term S.measurable_term hterm
  have hG : Measurable fun p : Past Q X (Fin.last J) × (Z (Fin.last J) → Θ) =>
      (p.1, S.term (π p.1, p.2)) :=
    measurable_fst.prodMk (S.measurable_term.comp
      ((hπ.comp measurable_fst).prodMk measurable_snd))
  have hpair : Measurable fun p : Q × (Coord Z → Θ) =>
      (past (Fin.last J) p, fun z : Z (Fin.last J) => p.2 (.inr z)) :=
    (hpast _).prodMk (Measurable.of_eval fun z => (measurable_pi_apply _).comp measurable_snd)
  let g : Past Q X (Fin.last J) × Y → (Q × (∀ i, X i)) × Y :=
    fun p => ((p.1.1, fun i => p.1.2 ⟨i, Fin.le_last i⟩), p.2)
  have hg : Measurable g :=
    ((measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  calc M.map (fun p => ((p.1, S.chain p.1 p.2), S.out p.1 p.2))
      = ((M.map fun p => (past (Fin.last J) p, fun z : Z (Fin.last J) => p.2 (.inr z))).map
          fun p => (p.1, S.term (π p.1, p.2))).map g := by
        rw [Measure.map_map hG hpair, Measure.map_map hg (hG.comp hpair)]
        rfl
    _ = (P.map fun ω => (real (Fin.last J) ω, o ω)).map g := by rw [hind', hlaw, key]
    _ = _ := by
        rw [Measure.map_map hg ((hreal _).prodMk ho)]
        rfl

end Law

end Stages

end SigmaModel.CalForwardCompose
