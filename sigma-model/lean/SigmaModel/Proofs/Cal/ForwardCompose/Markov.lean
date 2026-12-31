module

public import SigmaModel.Proofs.Cal.ForwardCompose.Step
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The levels of the reference experiment form a Markov chain

For `CalForwardCompose` (P2:L4642–4649). The reference laws give, for each level, a
disintegration of the run over that level and a recursion of the law of the finer prefix along the
reverse kernels. Together with `level_bind` they give the forward Markov property of the levels;
the terminal draws depend only on the last level.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace SigmaModel.CalForwardCompose

open Compact Stiff Cal

/-- A forward Markov property from backward data. `pre` is the past, `π` reads its last state,
`g1` and `g2` disintegrate the run over two consecutive states and `K` is the backward kernel. -/
theorem markov_of_backward {Ω W V A : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace V] [MeasurableSpace A] [MeasurableSingletonClass W]
    [StandardBorelSpace V] [Nonempty V] (P : Measure Ω) [IsProbabilityMeasure P]
    (pre : Ω → A) (π : A → W) (v2 : Ω → V) (hpre : Measurable pre) (hπ : Measurable π)
    (hv2 : Measurable v2) (g1 : Kernel W Ω) (g2 : Kernel V Ω) (K : Kernel V W)
    [IsMarkovKernel g1] [IsMarkovKernel g2] [IsMarkovKernel K]
    (h1 : P.map (fun ω => (π (pre ω), ω)) = P.map (fun ω => π (pre ω)) ⊗ₘ g1)
    (h2 : P.map (fun ω => (v2 ω, ω)) = P.map v2 ⊗ₘ g2)
    (hfib : ∀ᵐ w ∂P.map (fun ω => π (pre ω)), ∀ᵐ ω ∂g1 w, π (pre ω) = w)
    (hrec : ∀ᵐ x ∂P.map v2, (g2 x).map pre = (g1.map pre) ∘ₘ K x)
    (hbind : K ∘ₘ (P.map v2) = P.map (fun ω => π (pre ω))) :
    ∃ N : Kernel W V, IsMarkovKernel N ∧
      P.map (fun ω => (pre ω, v2 ω)) = P.map pre ⊗ₘ N.comap π hπ := by
  have hv1 : Measurable fun ω => π (pre ω) := hπ.comp hpre
  set μ1 := P.map (fun ω => π (pre ω)) with hμ1
  set μ2 := P.map v2 with hμ2
  have : IsProbabilityMeasure μ1 :=
    (Measure.isProbabilityMeasure_map_iff hv1.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ2 :=
    (Measure.isProbabilityMeasure_map_iff hv2.aemeasurable).mpr inferInstance
  set joint : Measure (W × V) := (μ2 ⊗ₘ K).map Prod.swap with hjoint
  have : IsProbabilityMeasure joint :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hfst : joint.fst = μ1 := by
    rw [hjoint, Measure.fst_map_swap, Measure.snd_compProd, hbind]
  refine ⟨joint.condKernel, inferInstance, ?_⟩
  set N := joint.condKernel with hN
  have hdis : μ1 ⊗ₘ N = joint := by rw [← hfst]; exact joint.disintegrate N
  set Q : Kernel W A := g1.map pre with hQ
  have : IsMarkovKernel Q := Kernel.IsMarkovKernel.map g1 hpre
  have hQa (w : W) : Q w = (g1 w).map pre := Kernel.map_apply g1 hpre w
  have hpremap : P.map pre = Q ∘ₘ μ1 := by
    have e : P.map pre = (P.map (fun ω => (π (pre ω), ω))).map (fun p => pre p.2) :=
      (Measure.map_map (show Measurable fun p : W × Ω => pre p.2 from
        hpre.comp measurable_snd)
        (show Measurable fun ω => (π (pre ω), ω) from hv1.prodMk measurable_id)).symm
    have e2 : (μ1 ⊗ₘ g1).map (fun p => pre p.2) = ((μ1 ⊗ₘ g1).map Prod.snd).map pre :=
      (Measure.map_map hpre measurable_snd).symm
    have e3 : (μ1 ⊗ₘ g1).map Prod.snd = g1 ∘ₘ μ1 := Measure.snd_compProd μ1 g1
    rw [e, h1, e2, e3, Measure.map_comp _ _ hpre]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  -- the function read by the two consecutive states
  let H : W × V → ENNReal := fun p => ∫⁻ a, f (a, p.2) ∂Q p.1
  have hH : Measurable H := by
    have hf' : Measurable (Function.uncurry fun (p : W × V) (a : A) => f (a, p.2)) :=
      hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hf'.lintegral_kernel_prod_right (κ := Q.comap Prod.fst measurable_fst)
  have hfa (x : V) : Measurable fun a => f (a, x) := hf.comp measurable_prodMk_right
  have hfx (a : A) : Measurable fun x => f (a, x) := hf.comp measurable_prodMk_left
  let G : A → ENNReal := fun a => ∫⁻ x, f (a, x) ∂N (π a)
  have hG : Measurable G := hf.lintegral_kernel_prod_right' (κ := N.comap π hπ)
  have hF : Measurable fun p : V × Ω => f (pre p.2, p.1) :=
    hf.comp ((hpre.comp measurable_snd).prodMk measurable_fst)
  have left : ∫⁻ p, f p ∂P.map (fun ω => (pre ω, v2 ω)) = ∫⁻ p, H p ∂joint := by
    calc ∫⁻ p, f p ∂P.map (fun ω => (pre ω, v2 ω))
        = ∫⁻ ω, f (pre ω, v2 ω) ∂P := lintegral_map hf (hpre.prodMk hv2)
      _ = ∫⁻ p, f (pre p.2, p.1) ∂P.map (fun ω => (v2 ω, ω)) :=
          (lintegral_map hF (hv2.prodMk measurable_id)).symm
      _ = ∫⁻ x, ∫⁻ ω, f (pre ω, x) ∂g2 x ∂μ2 := by rw [h2, Measure.lintegral_compProd hF]
      _ = ∫⁻ x, ∫⁻ w, H (w, x) ∂K x ∂μ2 := by
          refine lintegral_congr_ae (hrec.mono fun x hx => ?_)
          change ∫⁻ ω, f (pre ω, x) ∂g2 x = ∫⁻ w, H (w, x) ∂K x
          rw [← lintegral_map (hfa x) hpre, hx,
            Measure.lintegral_bind Q.aemeasurable (hfa x).aemeasurable]
      _ = ∫⁻ p, H p.swap ∂(μ2 ⊗ₘ K) :=
          (Measure.lintegral_compProd (f := fun p => H p.swap) (hH.comp measurable_swap)).symm
      _ = ∫⁻ p, H p ∂joint := (lintegral_map hH measurable_swap).symm
  have right : ∫⁻ p, f p ∂(P.map pre ⊗ₘ N.comap π hπ) = ∫⁻ a, G a ∂(Q ∘ₘ μ1) := by
    rw [Measure.lintegral_compProd hf, hpremap]
    rfl
  rw [left, right, Measure.lintegral_bind Q.aemeasurable hG.aemeasurable, ← hdis,
    Measure.lintegral_compProd hH]
  refine lintegral_congr_ae (hfib.mono fun w hw => ?_)
  have hw' : ∀ᵐ a ∂Q w, π a = w := by
    rw [hQa]
    exact (ae_map_iff hpre.aemeasurable (hπ (measurableSet_singleton w))).mpr hw
  change ∫⁻ x, ∫⁻ a, f (a, x) ∂Q w ∂N w = ∫⁻ a, G a ∂Q w
  rw [lintegral_lintegral_swap (f := fun x a => f (a, x))
    (show Measurable fun p : V × A => f (p.2, p.1) from
      hf.comp measurable_swap).aemeasurable]
  refine lintegral_congr_ae (hw'.mono fun a ha => ?_)
  change ∫⁻ x, f (a, x) ∂N w = G a
  rw [← ha]

/-- A kernel which reads the past through `g` can be pushed along `g`. -/
theorem map_prodMap_compProd_comap {C A W V : Type*} [MeasurableSpace C] [MeasurableSpace A]
    [MeasurableSpace W] [MeasurableSpace V] (μ : Measure C) [SFinite μ] (g : C → A) (π : A → W)
    (hg : Measurable g) (hπ : Measurable π) (N : Kernel W V) [IsSFiniteKernel N] :
    (μ ⊗ₘ N.comap (fun c => π (g c)) (hπ.comp hg)).map (Prod.map g id)
      = μ.map g ⊗ₘ N.comap π hπ := by
  ext t ht
  rw [Measure.map_apply (hg.prodMap measurable_id) ht,
    Measure.compProd_apply (hg.prodMap measurable_id ht), Measure.compProd_apply ht,
    lintegral_map (Kernel.measurable_kernel_prodMk_left ht) hg]
  rfl

/-- A second conditionally independent draw, made from a uniform variable. -/
theorem map_compProd_prod_noise {C O D : Type*} [MeasurableSpace C] [MeasurableSpace O]
    [MeasurableSpace D] (μ : Measure C) [IsProbabilityMeasure μ] (N : Kernel C O)
    [IsMarkovKernel N] (M : Kernel C D) [IsMarkovKernel M] (app : C → I → D)
    (happ : Measurable (Function.uncurry app))
    (hM : ∀ c, (volume : Measure I).map (app c) = M c) :
    ((μ ⊗ₘ N).prod (volume : Measure I)).map (fun p => (p.1.1, (p.1.2, app p.1.1 p.2)))
      = μ ⊗ₘ (N ×ₖ M) := by
  have hm : Measurable fun p : (C × O) × I => (p.1.1, (p.1.2, app p.1.1 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (happ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun p : (C × O) × I => f (p.1.1, (p.1.2, app p.1.1 p.2)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_prod _ hf'.aemeasurable,
    Measure.lintegral_compProd hf'.lintegral_prod_right', Measure.lintegral_compProd hf]
  refine lintegral_congr fun c => ?_
  have hfc : Measurable fun p : O × D => f (c, p) := hf.comp measurable_prodMk_left
  rw [Kernel.prod_apply, lintegral_prod _ hfc.aemeasurable]
  refine lintegral_congr fun o => ?_
  have happc : Measurable (app c) := happ.comp measurable_prodMk_left
  change ∫⁻ u, f (c, (o, app c u)) = ∫⁻ d, f (c, (o, d)) ∂M c
  rw [← hM c, lintegral_map (show Measurable fun d => f (c, (o, d)) from
    hfc.comp measurable_prodMk_left) happc]

section Reference

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}

/-- The forward Markov property of the levels. -/
theorem level_markov (hr : r.Valid) (hC : r.ChainInput D) (E : Reference D ref)
    (hE : E.Valid r) (i : Fin s.J) :
    ∃ N : Kernel (Level s ref i.castSucc) (Level s ref i.succ), IsMarkovKernel N ∧
      E.P.map (fun z => (Run.prefix i.castSucc z, z.v i.succ))
        = E.P.map (Run.prefix i.castSucc) ⊗ₘ N.comap
          (fun p : Prefix s ref i.castSucc => p.2 ⟨i.castSucc, le_rfl⟩)
          ((measurable_pi_apply _).comp measurable_snd) := by
  obtain ⟨-, -, -, hM, hrev, hlaw, -, -, hsupp, -⟩ := hE
  have hlev := level_bind hr hC E hrev hlaw hsupp i
  obtain ⟨hP, -, -, hsteps, -, -, hgiven, -⟩ := hM
  obtain ⟨-, hlevel, hdis, hfib, -, hrec, -⟩ := hlaw
  let back : Kernel (Level s ref i.succ) (Level s ref i.castSucc) := E.reverse.steps i
  have : IsMarkovKernel back := hsteps i
  have := hgiven i.castSucc
  have := hgiven i.succ
  have : Nonempty (Run s ref) := nonempty_of_isProbabilityMeasure E.P
  have : Nonempty (Level s ref i.succ) := this.map (Run.v i.succ)
  have hv (j : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := ref) j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  have hpre : Measurable (Run.prefix (s := s) (ref := ref) i.castSucc) :=
    (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun k => hv k.val)
  have hae (j : Fin (s.J+1)) : ∀ᵐ V ∂E.P.map (Run.v j), V ∈ levelSupport D r.t ref j :=
    mem_ae_iff.mpr (hsupp j)
  refine markov_of_backward E.P (Run.prefix i.castSucc)
    (fun p : Prefix s ref i.castSucc => p.2 ⟨i.castSucc, le_rfl⟩) (Run.v i.succ) hpre
    ((measurable_pi_apply _).comp measurable_snd) (hv _) (E.givenV i.castSucc)
    (E.givenV i.succ) back (hdis i.castSucc) (hdis i.succ) ?_ ?_ ?_
  · exact (hae i.castSucc).mono fun w hw => (hfib i.castSucc w hw).mono fun z hz => hz.1
  · exact (hae i.succ).mono fun x hx => hrec i x hx
  · change E.reverse.steps i ∘ₘ E.P.map (Run.v i.succ) = E.P.map (Run.v i.castSucc)
    rw [hlevel, hlevel]
    exact hlev

/-- The core and the terminal draws. -/
theorem map_core_draws (E : Reference D ref) (hE : E.Valid r) :
    E.P.map (fun z => (z.1, z.ω))
      = E.P.map Prod.fst ⊗ₘ (E.observe (Fin.last s.J)).comap (fun c => c.2 (Fin.last s.J))
        ((measurable_pi_apply _).comp measurable_snd) := by
  obtain ⟨-, -, -, hM, -, hlaw, -⟩ := hE
  obtain ⟨hP, -, -, -, -, hobs, -, -, -, hjoint⟩ := hM
  obtain ⟨-, -, -, -, -, -, hjd, hfact⟩ := hlaw
  have := hobs (Fin.last s.J)
  have := hobs
  set μ := E.P.map Prod.fst with hμ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hlast : Measurable fun c : Core s ref => c.2 (Fin.last s.J) :=
    (measurable_pi_apply _).comp measurable_snd
  have e : (μ ⊗ₘ E.jointDraws).map (Prod.map id Prod.fst)
      = μ ⊗ₘ (E.observe (Fin.last s.J)).comap (fun c => c.2 (Fin.last s.J)) hlast := by
    rw [← Measure.compProd_map measurable_fst]
    congr 1
    ext1 c
    rw [Kernel.map_apply _ measurable_fst, Kernel.comap_apply, hjd, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [← e, ← hfact]
  rfl

/-- The arrays of vertex draws are standard Borel. -/
instance standardBorelSpace_vArray (i : Fin (s.J+1)) : StandardBorelSpace (VArray s ref i) := by
  have : StandardBorelSpace (Sph s.n) := inferInstance
  have : StandardBorelSpace (Vertex s.n) := StandardBorelSpace.prod
  exact StandardBorelSpace.pi_countable

/-- The whole run from its core, its terminal draws and one uniform variable. -/
theorem exists_run_noise (E : Reference D ref) (hE : E.Valid r) :
    ∃ app : Core s ref → I → ((i : Fin (s.J+1)) → VArray s ref i),
      Measurable (Function.uncurry app) ∧
      ((E.P.map (fun z => (z.1, z.ω))).prod (volume : Measure I)).map
        (fun p => (p.1.1, (p.1.2, app p.1.1 p.2))) = E.P := by
  have hcore := map_core_draws E hE
  obtain ⟨-, -, -, hM, -, hlaw, -⟩ := hE
  obtain ⟨hP, -, -, -, -, hobs, -, -, -, hjoint⟩ := hM
  obtain ⟨-, -, -, -, -, -, hjd, hfact⟩ := hlaw
  have := hobs (Fin.last s.J)
  have := hobs
  have : Nonempty (Run s ref) := nonempty_of_isProbabilityMeasure E.P
  have : Nonempty ((i : Fin (s.J+1)) → VArray s ref i) := this.map fun z => z.2.2
  set μ := E.P.map Prod.fst with hμ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hlast : Measurable fun c : Core s ref => c.2 (Fin.last s.J) :=
    (measurable_pi_apply _).comp measurable_snd
  obtain ⟨app, happ, happm⟩ := Kernel.exists_measurable_map_eq_unitInterval E.jointDraws.snd
  refine ⟨app, happ, ?_⟩
  have e : (E.observe (Fin.last s.J)).comap (fun c => c.2 (Fin.last s.J)) hlast
      ×ₖ E.jointDraws.snd = E.jointDraws := by
    ext1 c
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.snd_apply, hjd, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [hcore, map_compProd_prod_noise μ _ E.jointDraws.snd app happ happm, e, ← hfact]

/-- The terminal draws depend only on the last level. -/
theorem terminal_markov (E : Reference D ref) (hE : E.Valid r) :
    ∃ N : Kernel (Level s ref (Fin.last s.J)) (VArray s ref (Fin.last s.J)), IsMarkovKernel N ∧
      E.P.map (fun z => (Run.prefix (Fin.last s.J) z, z.ω))
        = E.P.map (Run.prefix (Fin.last s.J)) ⊗ₘ N.comap
          (fun p : Prefix s ref (Fin.last s.J) => p.2 ⟨Fin.last s.J, le_rfl⟩)
          ((measurable_pi_apply _).comp measurable_snd) := by
  have h1 := map_core_draws E hE
  obtain ⟨-, -, -, hM, -⟩ := hE
  obtain ⟨hP, -, -, -, -, hobs, -⟩ := hM
  have := hobs (Fin.last s.J)
  refine ⟨E.observe (Fin.last s.J), inferInstance, ?_⟩
  set μ := E.P.map Prod.fst with hμ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hg : Measurable fun c : Core s ref =>
      ((c.1, fun k => c.2 k.val) : Prefix s ref (Fin.last s.J)) :=
    measurable_fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply _).comp measurable_snd)
  have hω : Measurable fun z : Run s ref => (z.1, z.ω) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h2 := map_prodMap_compProd_comap μ
    (fun c : Core s ref => ((c.1, fun k => c.2 k.val) : Prefix s ref (Fin.last s.J)))
    (fun p : Prefix s ref (Fin.last s.J) => p.2 ⟨Fin.last s.J, le_rfl⟩) hg
    ((measurable_pi_apply _).comp measurable_snd) (E.observe (Fin.last s.J))
  have hpre : E.P.map (Run.prefix (Fin.last s.J))
      = μ.map (fun c => ((c.1, fun k => c.2 k.val) : Prefix s ref (Fin.last s.J))) := by
    rw [hμ, Measure.map_map hg measurable_fst]
    rfl
  rw [hpre, ← h2, ← h1, Measure.map_map (hg.prodMap measurable_id) hω]
  rfl

end Reference

end SigmaModel.CalForwardCompose
