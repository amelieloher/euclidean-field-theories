module

public import SigmaModel.Proofs.Cal.ForwardCompose.Chain
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.ProductMeasure

/-!
# The coupling of several requests

For `CalForwardCompose` (P2:L4644–4647). For each request the input outside its retained region is
drawn afresh given the retained values, the seeds are shared inside the regions and fresh
elsewhere. Each simulation has the right law and simulations with disjoint regions are
conditionally independent given the input.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace SigmaModel.CalForwardCompose

/-- Redrawing a random variable given a function of it, with a uniform variable as noise. -/
theorem exists_resample {Q B : Type*} [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
    [MeasurableSpace B] [MeasurableEq B] (μ : Measure Q) [IsProbabilityMeasure μ]
    (res : Q → B) (hres : Measurable res) :
    ∃ g : B → I → Q, Measurable (Function.uncurry g) ∧
      (μ.prod volume).map (fun p => g (res p.1) p.2) = μ ∧
      ∀ᵐ p ∂μ.prod volume, res (g (res p.1) p.2) = res p.1 := by
  obtain ⟨g, hg, hgk⟩ :=
    Kernel.exists_measurable_map_eq_unitInterval (condDistrib id res μ)
  have hgb (b : B) : Measurable (g b) := hg.comp measurable_prodMk_left
  have hm : Measurable fun p : Q × I => (res p.1, g (res p.1) p.2) :=
    (hres.comp measurable_fst).prodMk
      (hg.comp ((hres.comp measurable_fst).prodMk measurable_snd))
  have hid : Measurable fun q => (res q, q) := hres.prodMk measurable_id
  have : IsProbabilityMeasure (μ.map res) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).mpr inferInstance
  have hjoint : (μ.prod volume).map (fun p => (res p.1, g (res p.1) p.2))
      = μ.map (fun q => (res q, q)) := by
    have h : (μ.map res) ⊗ₘ condDistrib id res μ = μ.map (fun q => (res q, q)) :=
      compProd_map_condDistrib hres.aemeasurable aemeasurable_id
    rw [← h]
    ext t ht
    rw [Measure.map_apply hm ht, Measure.compProd_apply ht,
      lintegral_map (Kernel.measurable_kernel_prodMk_left ht) hres,
      Measure.prod_apply (hm ht)]
    refine lintegral_congr fun q => ?_
    rw [← hgk, Measure.map_apply (hgb _) (measurable_prodMk_left ht)]
    rfl
  refine ⟨g, hg, ?_, ?_⟩
  · have h := congrArg (Measure.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd hm, Measure.map_map measurable_snd hid] at h
    exact h.trans Measure.map_id
  · have hs : MeasurableSet {z : B × Q | res z.2 = z.1} :=
      measurableSet_eq_fun (hres.comp measurable_snd) measurable_fst
    have h : ∀ᵐ z ∂μ.map (fun q => (res q, q)), res z.2 = z.1 :=
      (ae_map_iff hid.aemeasurable hs).mpr (ae_of_all _ fun _ => rfl)
    rw [← hjoint] at h
    exact ae_of_ae_map hm.aemeasurable h

/-- Disjoint blocks of coordinates of a product of copies of one law are independent. -/
theorem measurePreserving_pi_blocks {ι γ κ α : Type*} [Fintype ι] [Fintype γ] [Fintype κ]
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (e : ι × γ → κ)
    (he : Function.Injective e) :
    MeasurePreserving (fun f : κ → α => fun a c => f (e (a, c))) (Measure.pi fun _ => ν)
      (Measure.pi fun _ : ι => Measure.pi fun _ : γ => ν) := by
  have h1 := measurePreserving_pi_comp_injective ν e he
  have h2 : MeasurePreserving (MeasurableEquiv.curry ι γ α) (Measure.pi fun _ : ι × γ => ν)
      (Measure.pi fun _ : ι => Measure.pi fun _ : γ => ν) := by
    refine ⟨(MeasurableEquiv.curry ι γ α).measurable, ?_⟩
    have h := Measure.infinitePi_map_curry (X := α) (fun (_ : ι) (_ : γ) => ν)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  exact h2.comp h1

open CalForwardCompose.Stages in
/-- The coupling of a finite family of requests to a chain of local stages. -/
theorem exists_coupling {J : ℕ} {Q : Type} {X Z : Fin (J+1) → Type} {Y Θ Ω : Type}
    [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q] [∀ i, MeasurableSpace (X i)]
    [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace Ω] [∀ i, Fintype (Z i)]
    (S : Stages J Q X Z Y Θ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : Ω → Q) (hq : Measurable q)
    (o : Ω → Y) (ho : Measurable o)
    (Γ : (Q × (Coord Z → Θ)) × I → Ω) (hΓ : Measurable Γ)
    (hΓP : (((P.map q).prod (seeds Z ν)).prod volume).map Γ = P)
    (hΓq : ∀ p, q (Γ p) = p.1.1) (hΓo : ∀ p, o (Γ p) = S.out p.1.1 p.1.2)
    (m : ℕ) {B R : Fin m → Type} [∀ a, MeasurableSpace (B a)] [∀ a, MeasurableEq (B a)]
    [∀ a, MeasurableSpace (R a)] [∀ a, MeasurableEq (R a)]
    (res : ∀ a, Q → B a) (hres : ∀ a, Measurable (res a))
    (rd : ∀ a, Y → R a) (hrd : ∀ a, Measurable (rd a))
    (shared : Fin m → Set (Coord Z)) :
    ∃ (κ : ∀ a, Kernel Q (R a)) (K : Kernel Q (∀ a, R a)) (μ : Measure (Ω × (∀ a, R a))),
      (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
      μ.map Prod.fst = P ∧
      μ.map (fun z => (q z.1, z.2)) = (P.map q) ⊗ₘ K ∧
      (∀ a x, (K.map fun z => z a) x = κ a x) ∧
      (∀ a x x', res a x = res a x' → κ a x = κ a x') ∧
      (∀ A : Finset (Fin m), (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (shared a) (shared b)) →
        ∀ x, (K.map fun z (a : A) => z a.val) x = Measure.pi (fun a : A => κ a.val x)) ∧
      ∀ a, μ.map (fun z => z.2 a) = P.map (fun ω => rd a (o ω)) ∧
        ∀ bound : ℝ,
          (∀ (Ξ : Type) [MeasurableSpace Ξ] (M : Measure Ξ) [IsProbabilityMeasure M]
            (x x' : Ξ → Q) (w w' : Ξ → Coord Z → Θ),
            (Measurable fun ξ => (x ξ, w ξ)) → (Measurable fun ξ => (x' ξ, w' ξ)) →
            M.map (fun ξ => (x ξ, w ξ)) = (P.map q).prod (seeds Z ν) →
            M.map (fun ξ => (x' ξ, w' ξ)) = (P.map q).prod (seeds Z ν) →
            (∀ᵐ ξ ∂M, res a (x' ξ) = res a (x ξ)) →
            (∀ ξ, ∀ c ∈ shared a, w ξ c = w' ξ c) →
            M.real {ξ | rd a (S.out (x ξ) (w ξ)) ≠ rd a (S.out (x' ξ) (w' ξ))} ≤ bound) →
          μ.real {z | rd a (o z.1) ≠ z.2 a} ≤ bound := by
  classical
  have : IsProbabilityMeasure (P.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  set lam := P.map q with hlam
  choose g hg hgm hgres using fun a => exists_resample lam (res a) (hres a)
  let mix : Fin m → Coord Z → Coord Z ⊕ (Fin m × Coord Z) := fun a c =>
    if c ∈ shared a then .inl c else .inr (a, c)
  have hmix_in : ∀ a c, c ∈ shared a → mix a c = .inl c := fun a c h => ite_eq_left h
  have hmix_out : ∀ a c, c ∉ shared a → mix a c = .inr (a, c) := fun a c h => ite_eq_right h
  have hmix_inj : ∀ a b c d, mix a c = mix b d →
      c = d ∧ (a = b ∨ c ∈ shared a ∧ d ∈ shared b) := by
    intro a b c d h
    by_cases hc : c ∈ shared a <;> by_cases hd : d ∈ shared b
    · rw [hmix_in a c hc, hmix_in b d hd] at h
      exact ⟨Sum.inl.inj h, .inr ⟨hc, hd⟩⟩
    · rw [hmix_in a c hc, hmix_out b d hd] at h
      exact absurd h Sum.inl_ne_inr
    · rw [hmix_out a c hc, hmix_in b d hd] at h
      exact absurd h Sum.inr_ne_inl
    · rw [hmix_out a c hc, hmix_out b d hd] at h
      have h' := Prod.ext_iff.mp (Sum.inr.inj h)
      exact ⟨h'.2, .inl h'.1⟩
  set η := seeds Z ν with hη
  set ζU : Measure (Fin m → I) := Measure.pi fun _ => volume with hζU
  set ζV : Measure (Coord Z ⊕ (Fin m × Coord Z) → Θ) := Measure.pi fun _ => ν with hζV
  let G : ∀ a, Q → I × (Coord Z → Θ) → R a := fun a x p =>
    rd a (S.out (g a (res a x) p.1) p.2)
  have hf (a : Fin m) : Measurable fun p : Q × I => g a (res a p.1) p.2 :=
    (hg a).comp (((hres a).comp measurable_fst).prodMk measurable_snd)
  have hG (a : Fin m) : Measurable fun p : Q × (I × (Coord Z → Θ)) => G a p.1 p.2 := by
    have h : Measurable fun p : Q × (I × (Coord Z → Θ)) =>
        (g a (res a p.1) p.2.1, p.2.2) :=
      ((hf a).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    exact (hrd a).comp (S.measurable_out.comp h)
  let pick : ∀ a, (Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ) → I × (Coord Z → Θ) :=
    fun a p => (p.1 a, fun c => p.2 (mix a c))
  have hpick (a : Fin m) : MeasurePreserving (pick a) (ζU.prod ζV) (volume.prod η) :=
    (measurePreserving_eval (fun _ : Fin m => (volume : Measure I)) a).prod
      (measurePreserving_pi_comp_injective ν (mix a) fun c d h => (hmix_inj a a c d h).1)
  let Xf : Q → (Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ) → ∀ a, R a :=
    fun x p a => G a x (pick a p)
  have hXf : Measurable fun p : Q × ((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) =>
      Xf p.1 p.2 :=
    Measurable.of_eval fun a =>
      (hG a).comp (measurable_fst.prodMk ((hpick a).measurable.comp measurable_snd))
  have hXfx (x : Q) : Measurable (Xf x) := hXf.comp measurable_prodMk_left
  have hGx (a : Fin m) (x : Q) : Measurable (G a x) := (hG a).comp measurable_prodMk_left
  set κ : ∀ a, Kernel Q (R a) := fun a => noiseKernel (volume.prod η) (G a) with hκ
  set K : Kernel Q (∀ a, R a) := noiseKernel (ζU.prod ζV) Xf with hK
  have hκa (a : Fin m) (x : Q) : κ a x = (volume.prod η).map (G a x) :=
    noiseKernel_apply _ _ (hG a) x
  have hKx (x : Q) : K x = (ζU.prod ζV).map (Xf x) := noiseKernel_apply _ _ hXf x
  -- the coupling space
  set M := lam.prod ((ζU.prod ζV).prod (volume : Measure I)) with hM
  have hbase : MeasurePreserving (fun p : ((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) =>
      fun c => p.2 (.inl c)) (ζU.prod ζV) η :=
    (measurePreserving_pi_comp_injective ν (fun c : Coord Z => Sum.inl c)
      Sum.inl_injective).comp measurePreserving_snd
  let V0 : Q × (((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) → Coord Z → Θ :=
    fun p c => p.2.1.2 (.inl c)
  let Φ : Q × (((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) → Ω × (∀ a, R a) :=
    fun p => (Γ ((p.1, V0 p), p.2.2), Xf p.1 p.2.1)
  have hV0 : Measurable V0 := hbase.measurable.comp (measurable_fst.comp measurable_snd)
  have hΓ0 : Measurable fun p => Γ ((p.1, V0 p), p.2.2) :=
    hΓ.comp ((measurable_fst.prodMk hV0).prodMk (measurable_snd.comp measurable_snd))
  have hXM : Measurable fun p : Q × (((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) =>
      Xf p.1 p.2.1 :=
    hXf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hΦ : Measurable Φ := hΓ0.prodMk hXM
  set μ := M.map Φ with hμ
  have hμprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  have hfst : MeasurePreserving (fun p : Q × (((Fin m → I) ×
      (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) => (p.1, p.2.1)) M (lam.prod (ζU.prod ζV)) :=
    (MeasurePreserving.id lam).prod measurePreserving_fst
  refine ⟨κ, K, μ, fun a => isMarkovKernel_noiseKernel _ _ (hG a),
    isMarkovKernel_noiseKernel _ _ hXf, hμprob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : MeasurePreserving (fun p : Q × (((Fin m → I) ×
        (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) => ((p.1, V0 p), p.2.2)) M
        ((lam.prod η).prod volume) := by
      have h1 : MeasurePreserving (fun p : ((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I
          => ((fun c => p.1.2 (.inl c)), p.2)) ((ζU.prod ζV).prod volume) (η.prod volume) :=
        hbase.prod (MeasurePreserving.id _)
      exact ((measurePreserving_prodAssoc lam η volume).symm
        MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id lam).prod h1)
    rw [hμ, Measure.map_map measurable_fst hΦ]
    change M.map (fun p => Γ ((p.1, V0 p), p.2.2)) = P
    conv_rhs => rw [← hΓP, ← h.map_eq, Measure.map_map hΓ h.measurable]
    rfl
  · have hm : Measurable fun p : Ω × (∀ a, R a) => (q p.1, p.2) :=
      (hq.comp measurable_fst).prodMk measurable_snd
    have hn : Measurable fun p : Q × ((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) =>
        (p.1, Xf p.1 p.2) := measurable_fst.prodMk hXf
    rw [hμ, Measure.map_map hm hΦ, hK, compProd_noiseKernel _ _ hXf, ← hfst.map_eq,
      Measure.map_map hn hfst.measurable]
    congr 1
    funext p
    exact Prod.ext (hΓq _) rfl
  · intro a x
    rw [Kernel.map_apply _ (measurable_pi_apply a), hKx, hκa,
      Measure.map_map (measurable_pi_apply a) (hXfx x), ← (hpick a).map_eq,
      Measure.map_map (hGx a x) (hpick a).measurable]
    rfl
  · intro a x x' h
    have e : G a x = G a x' := by
      funext p
      change rd a (S.out (g a (res a x) p.1) p.2) = rd a (S.out (g a (res a x') p.1) p.2)
      rw [h]
    rw [hκa, hκa, e]
  · intro A hA x
    have hσ : Function.Injective fun p : A × Coord Z => mix p.1.val p.2 := by
      rintro ⟨a, c⟩ ⟨b, d⟩ h
      obtain ⟨rfl, hab | ⟨hc, hd⟩⟩ := hmix_inj _ _ _ _ h
      · exact Prod.ext (Subtype.ext hab) rfl
      · refine Prod.ext (Subtype.ext (by_contra fun hne => ?_)) rfl
        exact Set.disjoint_left.mp (hA a.val a.property b.val b.property hne) hc hd
    have hU : MeasurePreserving (fun U : Fin m → I => fun a : A => U a.val) ζU
        (Measure.pi fun _ : A => volume) :=
      measurePreserving_pi_comp_injective volume (fun a : A => a.val) Subtype.val_injective
    have hV := measurePreserving_pi_blocks (ι := A) (γ := Coord Z) ν _ hσ
    have hzip := (measurePreserving_arrowProdEquivProdArrow I (Coord Z → Θ) A
      (fun _ => volume) (fun _ => η)).symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
    have hT : MeasurePreserving (fun p : (Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ) =>
        fun a : A => pick a.val p) (ζU.prod ζV) (Measure.pi fun _ : A => volume.prod η) :=
      hzip.comp (hU.prod hV)
    have hH : Measurable fun y : A → I × (Coord Z → Θ) => fun a : A => G a.val x (y a) :=
      Measurable.of_eval fun a => (hGx a.val x).comp (measurable_pi_apply a)
    have hres' : Measurable fun z : (∀ a, R a) => fun a : A => z a.val :=
      Measurable.of_eval fun a => measurable_pi_apply _
    have : ∀ a : A, IsProbabilityMeasure ((volume.prod η).map (G a.val x)) := fun a =>
      (Measure.isProbabilityMeasure_map_iff (hGx a.val x).aemeasurable).mpr inferInstance
    have e : (fun a : A => κ a.val x) = fun a : A => (volume.prod η).map (G a.val x) :=
      funext fun a => hκa _ _
    rw [Kernel.map_apply _ hres', hKx, Measure.map_map hres' (hXfx x), e,
      ← Measure.pi_map_pi (μ := fun _ : A => volume.prod η) (f := fun a : A => G a.val x)
        (fun a => (hGx a.val x).aemeasurable), ← hT.map_eq, Measure.map_map hH hT.measurable]
    rfl
  · intro a
    have hXa : Measurable fun z : Ω × (∀ a, R a) => z.2 a :=
      (measurable_pi_apply a).comp measurable_snd
    constructor
    · have h1 : MeasurePreserving (fun p : Q × ((Fin m → I) ×
          (Coord Z ⊕ (Fin m × Coord Z) → Θ)) => (p.1, pick a p.2))
          (lam.prod (ζU.prod ζV)) (lam.prod (volume.prod η)) :=
        (MeasurePreserving.id lam).prod (hpick a)
      have h2 : MeasurePreserving (fun p : Q × (I × (Coord Z → Θ)) =>
          (g a (res a p.1) p.2.1, p.2.2)) (lam.prod (volume.prod η)) (lam.prod η) := by
        have h3 : MeasurePreserving (fun p : Q × I => g a (res a p.1) p.2)
            (lam.prod volume) lam := ⟨hf a, hgm a⟩
        exact (h3.prod (MeasurePreserving.id η)).comp
          ((measurePreserving_prodAssoc lam volume η).symm MeasurableEquiv.prodAssoc)
      have h4 := (h2.comp h1).comp hfst
      have hout : Measurable fun p : Q × (Coord Z → Θ) => rd a (S.out p.1 p.2) :=
        (hrd a).comp S.measurable_out
      have hΓ' : (lam.prod η).map (fun p => rd a (S.out p.1 p.2)) = P.map fun ω => rd a (o ω) := by
        have h5 : MeasurePreserving (Prod.fst : (Q × (Coord Z → Θ)) × I → _)
            ((lam.prod η).prod (volume : Measure I)) (lam.prod η) := measurePreserving_fst
        have hrdo : Measurable fun ω => rd a (o ω) := (hrd a).comp ho
        have h6 : ((lam.prod η).prod (volume : Measure I)).map
              (fun p => rd a (S.out p.1.1 p.1.2))
            = (lam.prod η).map (fun p => rd a (S.out p.1 p.2)) := by
          conv_rhs => rw [← h5.map_eq]
          exact (Measure.map_map hout h5.measurable).symm
        have h7 : (((lam.prod η).prod (volume : Measure I)).map Γ).map (fun ω => rd a (o ω))
            = ((lam.prod η).prod (volume : Measure I)).map
              (fun p => rd a (S.out p.1.1 p.1.2)) := by
          rw [Measure.map_map hrdo hΓ]
          exact congrArg (fun f => Measure.map f ((lam.prod η).prod (volume : Measure I)))
            (funext fun p => congrArg (rd a) (hΓo p))
        rw [← h6, ← h7, hΓP]
      rw [hμ, Measure.map_map hXa hΦ, ← hΓ', ← h4.map_eq, Measure.map_map hout h4.measurable]
      rfl
    · intro bound hbound
      have hset : MeasurableSet {z : Ω × (∀ a, R a) | rd a (o z.1) ≠ z.2 a} :=
        (measurableSet_eq_fun ((hrd a).comp (ho.comp measurable_fst)) hXa).compl
      let x' : Q × (((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) → Q :=
        fun p => g a (res a p.1) (p.2.1.1 a)
      let w' : Q × (((Fin m → I) × (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) → Coord Z → Θ :=
        fun p c => p.2.1.2 (mix a c)
      have hsnd : MeasurePreserving (fun p : Q × (((Fin m → I) ×
          (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) => (p.1, pick a p.2.1)) M
          (lam.prod (volume.prod η)) :=
        ((MeasurePreserving.id lam).prod (hpick a)).comp hfst
      have h' : MeasurePreserving (fun p => (x' p, w' p)) M (lam.prod η) := by
        have h3 : MeasurePreserving (fun p : Q × I => g a (res a p.1) p.2)
            (lam.prod volume) lam := ⟨hf a, hgm a⟩
        exact ((h3.prod (MeasurePreserving.id η)).comp
          ((measurePreserving_prodAssoc lam volume η).symm MeasurableEquiv.prodAssoc)).comp hsnd
      have h0 : MeasurePreserving (fun p => (p.1, V0 p)) M (lam.prod η) :=
        ((MeasurePreserving.id lam).prod hbase).comp hfst
      have hae : ∀ᵐ p ∂M, res a (x' p) = res a p.1 := by
        have h6 : MeasurePreserving (fun p : Q × (((Fin m → I) ×
            (Coord Z ⊕ (Fin m × Coord Z) → Θ)) × I) => (p.1, p.2.1.1 a)) M (lam.prod volume) :=
          (MeasurePreserving.id lam).prod
            (((measurePreserving_eval (fun _ : Fin m => (volume : Measure I)) a).comp
              measurePreserving_fst).comp measurePreserving_fst)
        have h7 := hgres a
        rw [← h6.map_eq] at h7
        exact ae_of_ae_map h6.measurable.aemeasurable h7
      have h8 := hbound _ M Prod.fst x' V0 w' h0.measurable h'.measurable h0.map_eq h'.map_eq hae
        fun p c hc => by
          change p.2.1.2 (.inl c) = p.2.1.2 (mix a c)
          rw [hmix_in a c hc]
      refine le_of_eq_of_le ?_ h8
      unfold Measure.real
      rw [hμ, Measure.map_apply hΦ hset]
      congr 2
      ext p
      change rd a (o (Γ ((p.1, V0 p), p.2.2))) ≠ rd a (S.out (x' p) (w' p)) ↔ _
      rw [hΓo]
      rfl

end SigmaModel.CalForwardCompose
