module

public import SigmaModel.Proofs.Cal.RestrictedCoupling.WordKernel
public import SigmaModel.Proofs.Cal.RestrictedCoupling.ProductBlocks
public import SigmaModel.Proofs.Lift.ResampleCoupled.ProductKernel

/-!
# The coupling of one step for separated windows
For `CalRestrictedCoupling`, P2:L4780–4793. When the observations are independent over the sites
given the incoming field, and the windows with their selections lie in disjoint sets of sites, the
restricted run for the union of the selections splits into independent runs given the input.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

/-- The observations of a step are independent over the sites given the incoming field, on the
set `supp` of incoming fields, and each reads the field on its own block. -/
structure Noise (d : StepData X Y (Site R R) J n) (ν : Y → Kernel (Config X n) (Sph n))
    (supp : Set (Config X n)) : Prop where
  markov : ∀ y, IsMarkovKernel (ν y)
  local_block : ∀ y q q', (∀ x, d.block x = d.obsBlock y → q x = q' x) → ν y q = ν y q'
  law : ∀ q ∈ supp, Cal.noiseLaw d q = Measure.pi fun y => ν y q
  mem : ∀ q ∈ supp, ∀ᵐ V ∂Measure.pi (fun y => ν y q), (q, V) ∈ d.inputSupport
  disintegration : ∀ f : State X Y n → ℝ≥0∞, Measurable f →
    ∫⁻ r, f r ∂d.input =
      ∫⁻ q, ∫⁻ V, f (q, V) ∂Measure.pi (fun y => ν y q) ∂d.input.map Prod.fst

/-- Separated windows: each window and the patches of its selection lie in a set of sites, and
these sets are disjoint. -/
structure Separated (d : StepData X Y (Site R R) J n) {m : ℕ}
    (A W : Fin m → Finset (Site R R)) (S : Fin m → Finset J) : Prop where
  window : ∀ a, A a ⊆ W a
  patch : ∀ a, ∀ j ∈ S a, (d.rules j).patch ⊆ W a
  disjoint : ∀ a b, a ≠ b → Disjoint (W a) (W b)

variable {ν : Y → Kernel (Config X n) (Sph n)} {supp : Set (Config X n)}
  {out : State X Y n → Config (Site R R) n} {m : ℕ} {A W : Fin m → Finset (Site R R)}
  {S : Fin m → Finset J}

/-- The coupling of one step for separated windows. -/
theorem coupling (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) (hN : Noise d ν supp) (ho : Output d out)
    (hsep : Separated d A W S) {G : Cal.Simulator d} (hG : G.Valid d) (U : Finset J) {b : ℝ}
    (hae : ∀ a, ∀ᵐ z ∂d.input.prod (Cal.seedLaw d),
      d.Agree (A a) (Cal.simOutput d G U z.1 z.2) (Cal.simOutput d G (S a) z.1 z.2))
    (hbound : ∀ I : Finset (Fin m), (d.input.prod (Cal.seedLaw d)).real
      (⋂ a ∈ I, {z | ¬ d.Agree (A a) (Cal.simOutput d G Finset.univ z.1 z.2)
        (Cal.simOutput d G U z.1 z.2)}) ≤ Real.exp (b * I.card)) :
    ∃ (κ : ∀ a : Fin m, Kernel (Config X n) (Config (A a) n))
      (μ : Measure ((Config X n × Config (Site R R) n) × (∀ a, Config (A a) n)))
      (K : Kernel (Config X n) (∀ a, Config (A a) n)),
      (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
      μ.map Prod.fst = (d.input.prod (Cal.seedLaw d)).map
        (fun z => (z.1.1, out (Cal.simOutput d G Finset.univ z.1 z.2))) ∧
      μ.map (fun z => (z.1.1, z.2)) = d.input.map Prod.fst ⊗ₘ K ∧
      (∀ v, K v = Measure.pi fun a => κ a v) ∧
      (∀ a q q', (∀ x, d.block x ∈ W a → q x = q' x) → κ a q = κ a q') ∧
      (∀ I : Finset (Fin m), μ.real
        (⋂ a ∈ I, {z | Cal.restrictField (A a) z.1.2 ≠ z.2 a}) ≤ Real.exp (b * I.card)) ∧
      ∀ a, ∀ v ∈ supp, κ a v =
        (Cal.selectedOutput d (S a) v).map fun r => Cal.restrictField (A a) (out r) := by
  have := hN.markov
  have hinput : IsProbabilityMeasure d.input := by
    have hrun := HistoryRestrictedRun.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
      h.positive.2.2.2 R hR X Y J d h hs ∅ ∅
    have := hrun.1
    rw [← hrun.2.1]
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (h.normalized j).1
  have hseed : IsProbabilityMeasure (Cal.seedLaw d) := by
    unfold Cal.seedLaw
    infer_instance
  have hφ : ∀ a, Measurable (readout (d := d) out (A a)) :=
    fun a => measurable_readout hn hR h hs ho (A a)
  let F : ∀ a, Kernel (State X Y n) (Config (A a) n) :=
    fun a => windowKernel hn hR h hs ho (S a) (A a)
  let N : Kernel (Config X n) (Config Y n) := ResampleCoupled.piKernel ν
  let κ : ∀ a, Kernel (Config X n) (Config (A a) n) := fun a => F a ∘ₖ (Kernel.id ×ₖ N)
  have hF : ∀ a, IsMarkovKernel (F a) := fun a => by dsimp only [F]; infer_instance
  have hκm : ∀ a, IsMarkovKernel (κ a) := fun a => by dsimp only [κ, N]; infer_instance
  let K : Kernel (Config X n) (∀ a, Config (A a) n) := ResampleCoupled.piKernel κ
  have hκ : ∀ a q (f : Config (A a) n → ℝ≥0∞), Measurable f →
      ∫⁻ w, f w ∂κ a q = ∫⁻ V, ∫⁻ w, f w ∂F a (q, V) ∂Measure.pi (fun y => ν y q) := by
    intro a q f hf
    dsimp only [κ]
    rw [Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_prod _ _ _ hf.lintegral_kernel,
      Kernel.lintegral_id' (Measurable.lintegral_prod_right'
        (f := fun p : Config X n × Config Y n => ∫⁻ w, f w ∂F a (p.1, p.2))
        (hf.lintegral_kernel (κ := F a)))]
    rfl
  have hκs : ∀ a q (s : Set (Config (A a) n)), MeasurableSet s →
      κ a q s = ∫⁻ V, F a (q, V) s ∂Measure.pi (fun y => ν y q) := by
    intro a q s hs'
    rw [← lintegral_indicator_one hs', hκ a q _ (measurable_one.indicator hs')]
    simp_rw [lintegral_indicator_one hs']
  have hFW : ∀ a (r r' : State X Y n), d.Agree (W a) r r' → F a r = F a r' :=
    fun a r r' hr => windowKernel_congr (hsep.window a) (hsep.patch a) hr
  have hFm : ∀ a q (s : Set (Config (A a) n)), MeasurableSet s →
      Measurable (fun V => F a (q, V) s) := fun a q s hs' =>
    ((F a).measurable_coe hs').comp measurable_prodMk_left
  let T : Fin m → Finset Y := fun a => Finset.univ.filter fun y => d.obsBlock y ∈ W a
  have hFT : ∀ a q q' V V', (∀ x, d.block x ∈ W a → q x = q' x) → (∀ y ∈ T a, V y = V' y) →
      F a (q, V) = F a (q', V') := by
    intro a q q' V V' hq hV
    refine hFW a _ _ fun z hz => ?_
    cases z with
    | inl x => exact hq x hz
    | inr y => exact hV y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have hTd : ∀ a a', a ≠ a' → Disjoint (T a) (T a') := by
    intro a a' haa
    refine Finset.disjoint_left.mpr fun y hy hy' => ?_
    exact Finset.disjoint_left.mp (hsep.disjoint a a' haa) (Finset.mem_filter.mp hy).2
      (Finset.mem_filter.mp hy').2
  -- locality of the window laws
  have hloc : ∀ a q q', (∀ x, d.block x ∈ W a → q x = q' x) → κ a q = κ a q' := by
    intro a q q' hq
    refine Measure.ext fun s hs' => ?_
    rw [hκs a q s hs', hκs a q' s hs']
    have h1 : ∀ V, F a (q, V) = F a (q', V) := fun V => hFT a q q' V V hq fun _ _ => rfl
    simp_rw [h1]
    refine lintegral_pi_congr_marginals (fun y => ν y q) (fun y => ν y q')
      (fun y => d.obsBlock y ∈ W a) (fun y hy => ?_) (hFm a q' s hs') fun V V' hV => ?_
    · exact hN.local_block y q q' fun x hx => hq x (hx ▸ hy)
    · rw [hFT a q' q' V V' (fun _ _ => rfl) fun y hy => hV y (Finset.mem_filter.mp hy).2]
  -- conditional law of all windows given the input
  let Φ : State X Y n × Cal.Seeds d → ∀ a, Config (A a) n :=
    fun z a => readout out (A a) (z.1, G (S a) z)
  have hΦ : Measurable Φ := Measurable.of_eval fun a =>
    (hφ a).comp (measurable_fst.prodMk (hG (S a)).1)
  have hdisjS : ∀ a a', a ≠ a' → Disjoint (S a) (S a') := by
    intro a a' haa
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨x, hx⟩ := (h.moving j).1.mono (h.locality j).1
    exact Finset.disjoint_left.mp (hsep.disjoint a a' haa) (hsep.patch a j hj hx)
      (hsep.patch a' j hj' hx)
  have hjoint : ∀ᵐ r ∂d.input,
      (Cal.seedLaw d).map (fun u => Φ (r, u)) = Measure.pi fun a => F a r := by
    have hone := ae_all_iff.mpr fun a =>
      map_seed_eq_windowKernel (hn := hn) (hR := hR) (h := h) (hs := hs) (ho := ho)
        (S := S a) (A := A a) hG
    refine hone.mono fun r hr => (Measure.pi_eq fun s hs' => ?_).symm
    have hm : ∀ a, Measurable (fun u => readout out (A a) (r, G (S a) (r, u))) := fun a =>
      (hφ a).comp (measurable_const.prodMk ((hG (S a)).1.comp measurable_prodMk_left))
    let f : Fin m → Cal.Seeds d → ℝ≥0∞ :=
      fun a u => (s a).indicator 1 (readout out (A a) (r, G (S a) (r, u)))
    have hf : ∀ a, Measurable (f a) := fun a => (measurable_one.indicator (hs' a)).comp (hm a)
    have hfdep : ∀ a u u', (∀ j ∈ S a, u j = u' j) → f a u = f a u' := by
      intro a u u' hu
      dsimp only [f]
      rw [(hG (S a)).2.2 r r u u' (fun _ _ => rfl) hu]
    have hind : ∫⁻ u, ∏ a, f a u ∂Cal.seedLaw d = ∏ a, ∫⁻ u, f a u ∂Cal.seedLaw d :=
      lintegral_pi_prod_of_disjoint
        (fun j => (volume : Measure unitInterval).prod
          (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval).prod
            (Measure.infinitePi fun _ : ℕ => (d.rules j).reference.prod volume)))
        Finset.univ S f hf hfdep hdisjS
    have hfa : ∀ a, ∫⁻ u, f a u ∂Cal.seedLaw d = F a r (s a) := by
      intro a
      dsimp only [f, F]
      rw [← hr a, Measure.map_apply (hm a) (hs' a),
        ← lintegral_indicator_one (hm a (hs' a))]
      rfl
    have hprod : ∀ u, ∏ a, f a u =
        ((fun u => Φ (r, u)) ⁻¹' Set.univ.pi s).indicator 1 u := by
      intro u
      by_cases hu : u ∈ (fun u => Φ (r, u)) ⁻¹' Set.univ.pi s
      · rw [Set.indicator_of_mem hu]
        refine Finset.prod_eq_one fun a _ => ?_
        exact Set.indicator_of_mem (hu a (Set.mem_univ a)) _
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_preimage, Set.mem_univ_pi, not_forall] at hu
        obtain ⟨a, ha⟩ := hu
        exact Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)
    have hΦr : Measurable (fun u => Φ (r, u)) := hΦ.comp measurable_prodMk_left
    rw [Measure.map_apply hΦr (MeasurableSet.univ_pi hs'),
      ← lintegral_indicator_one (hΦr (MeasurableSet.univ_pi hs'))]
    simp_rw [← hprod]
    rw [hind]
    exact Finset.prod_congr rfl fun a _ => hfa a
  -- averaging over the observations
  let Pk : Kernel (State X Y n) (∀ a, Config (A a) n) := ResampleCoupled.piKernel F
  have hbind : ∀ q (g : (∀ a, Config (A a) n) → ℝ≥0∞), Measurable g →
      ∫⁻ V, ∫⁻ w, g w ∂Pk (q, V) ∂Measure.pi (fun y => ν y q) = ∫⁻ w, g w ∂K q := by
    intro q g hg
    have hmeas : Measurable (fun V => Pk (q, V)) := Pk.measurable.comp measurable_prodMk_left
    have e : (Measure.pi (fun y => ν y q)).bind (fun V => Pk (q, V)) = K q := by
      change _ = Measure.pi fun a => κ a q
      refine (Measure.pi_eq fun s hs' => ?_).symm
      rw [Measure.bind_apply (MeasurableSet.univ_pi hs') hmeas.aemeasurable]
      have h1 : ∀ V, Pk (q, V) (Set.univ.pi s) = ∏ a, F a (q, V) (s a) := fun V => by
        dsimp only [Pk]
        rw [ResampleCoupled.piKernel_apply, Measure.pi_pi]
      simp_rw [h1]
      rw [lintegral_pi_prod_of_disjoint (fun y => ν y q) Finset.univ T
        (fun a V => F a (q, V) (s a)) (fun a => hFm a q _ (hs' a))
        (fun a V V' hV => by
          rw [hFT a q q V V' (fun _ _ => rfl) hV]) hTd]
      exact Finset.prod_congr rfl fun a _ => (hκs a q _ (hs' a)).symm
    rw [← e, Measure.lintegral_bind hmeas.aemeasurable hg.aemeasurable]
  let Z : State X Y n × Cal.Seeds d →
      (Config X n × Config (Site R R) n) × (∀ a, Config (A a) n) := fun z =>
    ((z.1.1, out (Cal.simOutput d G Finset.univ z.1 z.2)),
      fun a => readout out (A a) (z.1, G U z))
  have hend : ∀ V : Finset J, Measurable
      (fun z : State X Y n × Cal.Seeds d => Cal.simOutput d G V z.1 z.2) := fun V =>
    (measurable_endState hn hR h hs).comp (measurable_fst.prodMk (hG V).1)
  have hZ : Measurable Z :=
    (measurable_fst.fst.prodMk (ho.measurable.comp (hend Finset.univ))).prodMk
      (Measurable.of_eval fun a => (hφ a).comp (measurable_fst.prodMk (hG U).1))
  have hZΦ : ∀ᵐ z ∂d.input.prod (Cal.seedLaw d), (Z z).2 = Φ z := by
    refine (ae_all_iff.mpr hae).mono fun z hz => ?_
    funext a x
    exact ho.agree (A a) _ _ (hz a) _ x.2
  refine ⟨κ, (d.input.prod (Cal.seedLaw d)).map Z, K, hκm, by dsimp only [K]; infer_instance,
    ?_, ?_, ?_, fun v => rfl, hloc, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · rw [Measure.map_map measurable_fst hZ]
    rfl
  · have hW : Measurable (fun z : (Config X n × Config (Site R R) n) × (∀ a, Config (A a) n) =>
        (z.1.1, z.2)) := measurable_fst.fst.prodMk measurable_snd
    have hpair : Measurable (fun z : State X Y n × Cal.Seeds d => (z.1.1, Φ z)) :=
      measurable_fst.fst.prodMk hΦ
    rw [Measure.map_map hW hZ]
    have e : (d.input.prod (Cal.seedLaw d)).map
        ((fun z => (z.1.1, z.2)) ∘ Z) =
        (d.input.prod (Cal.seedLaw d)).map (fun z => (z.1.1, Φ z)) :=
      Measure.map_congr (hZΦ.mono fun z hz => Prod.ext rfl hz)
    rw [e]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hfK : Measurable (fun q => ∫⁻ w, f (q, w) ∂K q) := hf.lintegral_kernel_prod_right'
    have hfP : Measurable (fun r : State X Y n => ∫⁻ w, f (r.1, w) ∂Pk r) :=
      Measurable.lintegral_kernel_prod_right'
        (f := fun p : State X Y n × (∀ a, Config (A a) n) => f (p.1.1, p.2))
        (hf.comp (measurable_fst.fst.prodMk measurable_snd))
    calc ∫⁻ w, f w ∂(d.input.prod (Cal.seedLaw d)).map (fun z => (z.1.1, Φ z))
        = ∫⁻ r, ∫⁻ u, f (r.1, Φ (r, u)) ∂Cal.seedLaw d ∂d.input := by
          rw [lintegral_map hf hpair]
          exact lintegral_prod _ (hf.comp hpair).aemeasurable
      _ = ∫⁻ r, ∫⁻ w, f (r.1, w) ∂Pk r ∂d.input := by
          refine lintegral_congr_ae (hjoint.mono fun r hr => ?_)
          change _ = ∫⁻ w, f (r.1, w) ∂Measure.pi fun a => F a r
          rw [← hr]
          exact (lintegral_map (f := fun w => f (r.1, w)) (hf.comp measurable_prodMk_left)
            (hΦ.comp measurable_prodMk_left)).symm
      _ = ∫⁻ q, ∫⁻ w, f (q, w) ∂K q ∂d.input.map Prod.fst := by
          rw [hN.disintegration _ hfP]
          exact lintegral_congr fun q =>
            hbind q (fun w => f (q, w)) (hf.comp measurable_prodMk_left)
      _ = ∫⁻ w, f w ∂(d.input.map Prod.fst ⊗ₘ K) := by
          have : IsMarkovKernel K := by dsimp only [K]; infer_instance
          rw [Measure.lintegral_compProd hf]
  · intro I
    have hE : MeasurableSet (⋂ a ∈ I,
        {z : (Config X n × Config (Site R R) n) × (∀ a, Config (A a) n) |
          Cal.restrictField (A a) z.1.2 ≠ z.2 a}) := by
      refine I.measurableSet_biInter fun a _ => (measurableSet_eq_fun ?_ ?_).compl
      · exact Measurable.of_eval fun x => (measurable_pi_apply x.val).comp measurable_fst.snd
      · exact (measurable_pi_apply a).comp measurable_snd
    rw [map_measureReal_apply hZ hE]
    refine le_trans (measureReal_mono (fun z hz => ?_)) (hbound I)
    simp only [Set.mem_preimage, Set.mem_iInter] at hz ⊢
    intro a ha hag
    refine hz a ha ?_
    funext x
    exact ho.agree (A a) _ _ hag _ x.2
  · intro a v hv
    have hrun : Measurable (fun p : State X Y n × d.Word => runState p.1 p.2.attempts) :=
      measurable_endState hn hR h hs
    have hρ : Measurable (fun r : State X Y n => Cal.restrictField (A a) (out r)) :=
      Measurable.of_eval fun x => (measurable_pi_apply x.val).comp ho.measurable
    have := isSFiniteKernel_wordKernel h (S a)
    let Q : Kernel (State X Y n) (State X Y n) :=
      (Kernel.id ×ₖ wordKernel h (S a)).map (fun p => runState p.1 p.2.attempts)
    have hQ : ∀ r, Q r = (Cal.wordLaw d (S a) r).map (fun g => runState r g.attempts) := by
      intro r
      dsimp only [Q]
      rw [Kernel.map_apply _ hrun, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hrun measurable_prodMk_left, wordKernel_apply h]
      rfl
    have hsel : Cal.selectedOutput d (S a) v =
        (Measure.pi (fun y => ν y v)).bind (fun V => Q (v, V)) := by
      unfold Cal.selectedOutput
      rw [hN.law v hv]
      congr 1
      funext V
      exact (hQ (v, V)).symm
    refine Measure.ext fun s hs' => ?_
    have hQm : Measurable (fun V => Q (v, V)) := Q.measurable.comp measurable_prodMk_left
    rw [hsel, Measure.map_apply hρ hs', Measure.bind_apply (hρ hs') hQm.aemeasurable,
      hκs a v s hs']
    refine lintegral_congr_ae ((hN.mem v hv).mono fun V hV => ?_)
    have hm' : Measurable (fun g => readout (d := d) out (A a) ((v, V), g)) :=
      (hφ a).comp measurable_prodMk_left
    have hm'' : Measurable (fun g : d.Word => runState (v, V) g.attempts) :=
      hrun.comp measurable_prodMk_left
    change windowKernel hn hR h hs ho (S a) (A a) (v, V) s = Q (v, V) _
    rw [windowKernel_of_mem hV, hQ]
    unfold rawWindow
    rw [Measure.map_apply hm' hs', Measure.map_apply hm'' (hρ hs')]
    rfl

end SigmaModel.CalRestrictedCoupling
