module

public import SigmaModel.Proofs.Cal.ForwardCompose.Markov
public import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
public import SigmaModel.Proofs.Cal.RestrictedCoupling.AppendLaw
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# The reference kernels given the visited fields, for CalEntropyJoint

For `CalEntropyJoint` (P2:L4815: "The reference law is Markov in either direction, so the kernel
condition holds"; "Given `v^k` the separate cutoff is independent of all these other fields").
Three joint-measure identities: a reverse step given all later levels, a forward step given all
earlier levels, and an appended draw given all levels. The forward Markov property of the levels
is `CalForwardCompose.level_markov`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyJoint

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

/-- A joint-measure identity from the disintegration of nonnegative integrals. -/
theorem map_pair_eq_compProd {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (P : Measure Ω) [IsFiniteMeasure P] (inp : Ω → A) (out : Ω → B)
    (hi : Measurable inp) (ho : Measurable out) (K : Kernel A B) [IsSFiniteKernel K]
    (h : ∀ f : A × B → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (inp z, out z) ∂P = ∫⁻ z, ∫⁻ b, f (inp z, b) ∂K (inp z) ∂P) :
    P.map (fun z => (inp z, out z)) = (P.map inp) ⊗ₘ K := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (hi.prodMk ho), Measure.lintegral_compProd hf,
    lintegral_map hf.lintegral_kernel_prod_right' hi]
  exact h f hf

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}

/-- All the levels of a run. -/
abbrev Fields (s : Schedule) := (j : Fin (s.J+1)) → Level s true j

def fields (z : Run s true) : Fields s := z.1.2

theorem measurable_fields : Measurable (fields (s := s)) := measurable_fst.snd

theorem measurable_level (j : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := true) j) :=
  (measurable_pi_apply j).comp measurable_fields

/-- The forward Markov property read on functions of the first `m+1` levels. -/
theorem lintegral_forward (hr : r.Valid) (hE : E.Valid r) (m : Fin s.J)
    (F : Fields s → ℝ≥0∞) (hF : Measurable F)
    (hdep : ∀ x y : Fields s, (∀ j, j ≤ m.succ → x j = y j) → F x = F y) :
    ∫⁻ z, F (fields z) ∂E.P =
      ∫⁻ z, ∫⁻ w, F (Function.update (fields z) m.succ w)
        ∂((E.givenV m.castSucc).map (Run.v m.succ)) (z.v m.castSucc) ∂E.P := by
  obtain ⟨N, hN, hmk⟩ := CalForwardCompose.level_markov hr hE.1 E hE m
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hg : ∀ i, IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1
  have := hg m.castSucc
  set K : Kernel (Level s true m.castSucc) (Level s true m.succ) :=
    (E.givenV m.castSucc).map (Run.v m.succ) with hK
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (measurable_level _)
  have : Nonempty (Run s true) := nonempty_of_isProbabilityMeasure E.P
  obtain ⟨z0⟩ := this
  have : Nonempty (Level s true m.succ) := ⟨z0.v m.succ⟩
  let last : Prefix s true m.castSucc → Level s true m.castSucc :=
    fun p => p.2 ⟨m.castSucc, le_rfl⟩
  have hlast : Measurable last := (measurable_pi_apply _).comp measurable_snd
  have hpre : Measurable (Run.prefix (s := s) (ref := true) m.castSucc) :=
    (measurable_fst.comp measurable_fst).prodMk
      (Measurable.of_eval fun k => measurable_level k.val)
  have hm := measurable_level (s := s) m.castSucc
  have hm' := measurable_level (s := s) m.succ
  -- the kernel of the Markov property is the reference kernel almost everywhere
  have hae : ∀ᵐ v ∂E.P.map (Run.v m.castSucc), N v = K v := by
    have h1 : E.P.map (fun z => (z.v m.castSucc, z.v m.succ)) =
        E.P.map (Run.v m.castSucc) ⊗ₘ N := by
      have h := CalForwardCompose.map_prodMap_compProd_comap
        (E.P.map (Run.prefix m.castSucc)) last id hlast measurable_id N
      rw [Kernel.comap_id, Measure.map_map hlast hpre] at h
      have h' : (E.P.map (fun z => (Run.prefix m.castSucc z, z.v m.succ))).map
          (Prod.map last id) = E.P.map (Run.v m.castSucc) ⊗ₘ N := by
        rw [hmk]
        exact h
      rw [Measure.map_map (hlast.prodMap measurable_id) (hpre.prodMk hm')] at h'
      exact h'
    have h2 : E.P.map (fun z => (z.v m.castSucc, z.v m.succ)) =
        E.P.map (Run.v m.castSucc) ⊗ₘ K := by
      have h3 := hE.2.2.2.2.2.1.2.2.1 m.castSucc
      rw [hK, Measure.compProd_map hm', ← h3]
      exact (Measure.map_map (measurable_id.prodMap hm') (hm.prodMk measurable_id)).symm
    exact Kernel.ae_eq_of_compProd_eq (h1.symm.trans h2)
  have hae' : ∀ᵐ z ∂E.P, N (z.v m.castSucc) = K (z.v m.castSucc) := ae_of_ae_map hm.aemeasurable hae
  let fill : Prefix s true m.castSucc × Level s true m.succ → Fields s := fun q =>
    Function.update (fun j => if h : j ≤ m.castSucc then q.1.2 ⟨j, h⟩ else z0.v j) m.succ q.2
  have hfill : Measurable fill := by
    have h1 : Measurable fun q : Prefix s true m.castSucc × Level s true m.succ =>
        (fun j => if h : j ≤ m.castSucc then q.1.2 ⟨j, h⟩ else z0.v j : Fields s) := by
      refine Measurable.of_eval fun j => ?_
      by_cases h : j ≤ m.castSucc
      · simp only [h, dite_true]
        exact (measurable_pi_apply _).comp measurable_fst.snd
      · simp only [h, dite_false]
        exact measurable_const
    exact measurable_update'.comp (h1.prodMk measurable_snd)
  have hagree : ∀ (z : Run s true) (w : Level s true m.succ),
      F (fill (Run.prefix m.castSucc z, w)) = F (Function.update (fields z) m.succ w) := by
    intro z w
    refine hdep _ _ fun j hj => ?_
    by_cases h : j = m.succ
    · subst h
      simp [fill]
    · have h' : j ≤ m.castSucc := Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hj h)
      simp only [fill, Function.update_of_ne h, h', dite_true]
      rfl
  have hFF : Measurable fun q => F (fill q) := hF.comp hfill
  have h1 : ∫⁻ z, F (fields z) ∂E.P =
      ∫⁻ q, F (fill q) ∂E.P.map (fun z => (Run.prefix m.castSucc z, z.v m.succ)) := by
    rw [lintegral_map hFF (hpre.prodMk hm')]
    refine lintegral_congr fun z => ?_
    rw [hagree, show z.v m.succ = fields z m.succ from rfl, Function.update_eq_self]
  rw [h1, hmk, Measure.lintegral_compProd hFF,
    lintegral_map (hFF.lintegral_kernel_prod_right') hpre]
  refine lintegral_congr_ae (hae'.mono fun z hz => ?_)
  change ∫⁻ w, F (fill (Run.prefix m.castSucc z, w)) ∂N (z.v m.castSucc) =
    ∫⁻ w, F (Function.update (fields z) m.succ w) ∂K (z.v m.castSucc)
  rw [hz]
  exact lintegral_congr fun w => hagree z w

/-- A reverse step from `v_{l+1}` given all levels after `l`. -/
theorem lintegral_backward (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J)
    (f : Level s true i.castSucc × Fields s → ℝ≥0∞) (hf : Measurable f)
    (hdep : ∀ w (x y : Fields s), (∀ j, i.castSucc < j → x j = y j) → f (w, x) = f (w, y)) :
    ∫⁻ z, f (z.v i.castSucc, fields z) ∂E.P =
      ∫⁻ z, ∫⁻ w, f (w, fields z) ∂(E.reverse.steps i) (z.v i.succ) ∂E.P := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hsteps : IsMarkovKernel (E.reverse.steps i) := hE.2.2.2.1.2.2.2.1 i
  let B : Kernel (Level s true i.succ) (Level s true i.castSucc) := E.reverse.steps i
  have : IsMarkovKernel B := hsteps
  have hgiven : ∀ j, IsMarkovKernel (E.givenV j) := hE.2.2.2.1.2.2.2.2.2.2.1
  have : Nonempty (Run s true) := nonempty_of_isProbabilityMeasure E.P
  obtain ⟨z0⟩ := this
  -- the pair law of two adjacent levels
  have hpair : E.P.map (fun z => (z.v i.succ, z.v i.castSucc)) =
      E.P.map (Run.v i.succ) ⊗ₘ B := by
    refine CalForwardStage.reference_step_reverse hE i ?_
    obtain ⟨-, -, -, -, hrev, hlaw, -, -, hsupp, -⟩ := id hE
    have hlev := CalForwardCompose.level_bind hr hE.1 E hrev hlaw hsupp i
    change E.reverse.steps i ∘ₘ E.P.map (Run.v i.succ) = E.P.map (Run.v i.castSucc)
    rw [hlaw.2.1, hlaw.2.1]
    exact hlev
  have key : ∀ m : Fin (s.J+1), i.succ ≤ m →
      ∀ f : Level s true i.castSucc × Fields s → ℝ≥0∞, Measurable f →
      (∀ w (x y : Fields s), (∀ j, i.castSucc < j → j ≤ m → x j = y j) →
        f (w, x) = f (w, y)) →
      ∫⁻ z, f (z.v i.castSucc, fields z) ∂E.P =
        ∫⁻ z, ∫⁻ w, f (w, fields z) ∂B (z.v i.succ) ∂E.P := by
    intro m
    induction m using Fin.induction with
    | zero =>
      intro h
      exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
    | succ m ih =>
      intro hm f hf hdep
      rcases hm.eq_or_lt with he | hlt
      · have he' : i = m := Fin.succ_injective _ he
        subst he'
        have hg : Measurable fun p : Level s true i.succ × Level s true i.castSucc =>
            f (p.2, Function.update (fields z0) i.succ p.1) :=
          hf.comp (measurable_snd.prodMk ((measurable_update (fields z0)).comp measurable_fst))
        have hag : ∀ (w : Level s true i.castSucc) (z : Run s true),
            f (w, Function.update (fields z0) i.succ (z.v i.succ)) = f (w, fields z) := by
          intro w z
          refine hdep w _ _ fun j h1 h2 => ?_
          have : j = i.succ := le_antisymm h2 (Fin.castSucc_lt_iff_succ_le.mp h1)
          subst this
          rw [Function.update_self]
          rfl
        have h := congrArg (fun μ => ∫⁻ p, f (p.2, Function.update (fields z0) i.succ p.1) ∂μ)
          hpair
        rw [lintegral_map hg ((measurable_level _).prodMk (measurable_level _)),
          Measure.lintegral_compProd hg,
          lintegral_map (hg.lintegral_kernel_prod_right') (measurable_level _)] at h
        simp only [hag] at h
        exact h
      · have hm' : i.succ ≤ m.castSucc := Fin.le_castSucc_iff.mpr hlt
        have hlm : i.castSucc < m.castSucc := Fin.castSucc_lt_iff_succ_le.mpr hm'
        have hne : i.castSucc ≠ m.succ :=
          (hlm.trans (Fin.castSucc_lt_succ (i := m))).ne
        have hne' : i.succ ≠ m.succ := hlt.ne
        have := hgiven m.castSucc
        set K : Kernel (Level s true m.castSucc) (Level s true m.succ) :=
          (E.givenV m.castSucc).map (Run.v m.succ) with hK
        have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (measurable_level _)
        have hupd : Measurable fun p : (Level s true i.castSucc × Fields s) × Level s true m.succ =>
            f (p.1.1, Function.update p.1.2 m.succ p.2) :=
          hf.comp (measurable_fst.fst.prodMk
            (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))
        -- integrate the last level out
        let g : Level s true i.castSucc × Fields s → ℝ≥0∞ := fun p =>
          ∫⁻ y, f (p.1, Function.update p.2 m.succ y) ∂K (p.2 m.castSucc)
        have hg : Measurable g := by
          let κ : Kernel (Level s true i.castSucc × Fields s) (Level s true m.succ) :=
            Kernel.comap K (fun p => p.2 m.castSucc)
              ((measurable_pi_apply _).comp measurable_snd)
          exact hupd.lintegral_kernel_prod_right' (κ := κ)
        have hgdep : ∀ w (x y : Fields s), (∀ j, i.castSucc < j → j ≤ m.castSucc → x j = y j) →
            g (w, x) = g (w, y) := by
          intro w x y h
          have he : x m.castSucc = y m.castSucc := h _ hlm le_rfl
          change ∫⁻ a, f (w, Function.update x m.succ a) ∂K (x m.castSucc) =
            ∫⁻ a, f (w, Function.update y m.succ a) ∂K (y m.castSucc)
          rw [he]
          refine lintegral_congr fun a => hdep w _ _ fun j h1 h2 => ?_
          by_cases hj : j = m.succ
          · subst hj
            simp
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
            exact h j h1 (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne h2 hj))
        -- the left side
        have h1 : ∫⁻ z, f (z.v i.castSucc, fields z) ∂E.P =
            ∫⁻ z, g (z.v i.castSucc, fields z) ∂E.P := by
          have hF : Measurable fun x : Fields s => f (x i.castSucc, x) :=
            hf.comp ((measurable_pi_apply _).prodMk measurable_id)
          have h := lintegral_forward hr hE m (fun x => f (x i.castSucc, x)) hF (by
            intro x y h
            rw [h i.castSucc (hlm.trans (Fin.castSucc_lt_succ (i := m))).le]
            exact hdep _ _ _ fun j _ h2 => h j h2)
          refine h.trans (lintegral_congr fun z => lintegral_congr fun w => ?_)
          rw [Function.update_of_ne hne]
          rfl
        -- the right side
        let h' : Fields s → ℝ≥0∞ := fun x => ∫⁻ w, f (w, x) ∂B (x i.succ)
        have hh : Measurable h' := by
          let κ : Kernel (Fields s) (Level s true i.castSucc) :=
            Kernel.comap B (fun x => x i.succ) (measurable_pi_apply _)
          have hsw : Measurable fun p : Fields s × Level s true i.castSucc => f (p.2, p.1) :=
            hf.comp (measurable_snd.prodMk measurable_fst)
          exact hsw.lintegral_kernel_prod_right' (κ := κ)
        have h2 : ∫⁻ z, ∫⁻ w, f (w, fields z) ∂B (z.v i.succ) ∂E.P =
            ∫⁻ z, ∫⁻ w, g (w, fields z) ∂B (z.v i.succ) ∂E.P := by
          have h := lintegral_forward hr hE m h' hh (by
            intro x y h
            have he : x i.succ = y i.succ := h _ hlt.le
            change ∫⁻ w, f (w, x) ∂B (x i.succ) = ∫⁻ w, f (w, y) ∂B (y i.succ)
            rw [he]
            exact lintegral_congr fun w => hdep _ _ _ fun j _ h2 => h j h2)
          refine h.trans (lintegral_congr fun z => ?_)
          change ∫⁻ y, h' (Function.update (fields z) m.succ y) ∂K (z.v m.castSucc) =
            ∫⁻ w, ∫⁻ y, f (w, Function.update (fields z) m.succ y) ∂K (z.v m.castSucc)
              ∂B (z.v i.succ)
          have e : ∀ y, h' (Function.update (fields z) m.succ y) =
              ∫⁻ w, f (w, Function.update (fields z) m.succ y) ∂B (z.v i.succ) := by
            intro y
            change ∫⁻ w, f (w, Function.update (fields z) m.succ y)
              ∂B (Function.update (fields z) m.succ y i.succ) = _
            rw [Function.update_of_ne hne']
            rfl
          rw [lintegral_congr e]
          have hsw : Measurable fun p : Level s true m.succ × Level s true i.castSucc =>
              f (p.2, Function.update (fields z) m.succ p.1) :=
            hf.comp (measurable_snd.prodMk ((measurable_update (fields z)).comp measurable_fst))
          exact lintegral_lintegral_swap (μ := K (z.v m.castSucc)) (ν := B (z.v i.succ))
            (f := fun y w => f (w, Function.update (fields z) m.succ y)) hsw.aemeasurable
        rw [h1, h2]
        exact ih hm' g hg hgdep
  exact key (Fin.last s.J) (Fin.le_last _) f hf fun w x y h =>
    hdep w x y fun j hj => h j hj (Fin.le_last _)

/-- The reverse kernel given the later levels, as a joint-measure identity. -/
theorem markov_backward (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J) (p : Fin (s.J+1) → Prop)
    (hp : ∀ j, p j → i.castSucc < j) (hsrc : p i.succ) :
    let inp := fun z : Run s true =>
      (z.v i.succ, fun j : {j // p j} => z.v j.val)
    E.P.map (fun z => (inp z, z.v i.castSucc)) =
      (E.P.map inp) ⊗ₘ (Kernel.comap (E.reverse.steps i) Prod.fst measurable_fst) := by
  intro inp
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  let B : Kernel (Level s true i.succ) (Level s true i.castSucc) := E.reverse.steps i
  have : IsMarkovKernel B := hE.2.2.2.1.2.2.2.1 i
  change E.P.map (fun z => (inp z, z.v i.castSucc)) =
    (E.P.map inp) ⊗ₘ (Kernel.comap B Prod.fst measurable_fst)
  have haux : Measurable fun z : Run s true => fun j : {j // p j} => z.v j.val :=
    Measurable.of_eval fun j => measurable_level j.val
  have hinp : Measurable inp := (measurable_level _).prodMk haux
  refine map_pair_eq_compProd E.P inp _ hinp (measurable_level _) _ fun f hf => ?_
  let F : Level s true i.castSucc × Fields s → ℝ≥0∞ := fun q =>
    f ((q.2 i.succ, fun j => q.2 j.val), q.1)
  have hF : Measurable F := by
    unfold F
    fun_prop
  refine lintegral_backward hr hE i F hF fun w x y h => ?_
  have h1 : (fun j : {j // p j} => x j.val) = fun j : {j // p j} => y j.val :=
    funext fun j => h j.val (hp _ j.2)
  change f ((x i.succ, fun j : {j // p j} => x j.val), w) =
    f ((y i.succ, fun j : {j // p j} => y j.val), w)
  rw [h i.succ (hp _ hsrc), h1]

/-- The forward kernel given the earlier levels, as a joint-measure identity. -/
theorem markov_forward (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J) (p : Fin (s.J+1) → Prop)
    (hp : ∀ j, p j → j ≤ i.castSucc) :
    let inp := fun z : Run s true =>
      (z.v i.castSucc, fun j : {j // p j} => z.v j.val)
    E.P.map (fun z => (inp z, z.v i.succ)) =
      (E.P.map inp) ⊗ₘ (Kernel.comap ((E.givenV i.castSucc).map (Run.v i.succ)) Prod.fst
        measurable_fst) := by
  intro inp
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hg : ∀ i, IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1
  have := hg i.castSucc
  have : IsMarkovKernel ((E.givenV i.castSucc).map (Run.v i.succ)) :=
    Kernel.IsMarkovKernel.map _ (measurable_level _)
  have haux : Measurable fun z : Run s true => fun j : {j // p j} => z.v j.val :=
    Measurable.of_eval fun j => measurable_level j.val
  have hinp : Measurable inp := (measurable_level _).prodMk haux
  refine map_pair_eq_compProd E.P inp _ hinp (measurable_level _) _ fun f hf => ?_
  let F : Fields s → ℝ≥0∞ := fun x => f ((x i.castSucc, fun j => x j.val), x i.succ)
  have hF : Measurable F := hf.comp (((measurable_pi_apply _).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply _)).prodMk (measurable_pi_apply _))
  have hdep : ∀ x y : Fields s, (∀ j, j ≤ i.succ → x j = y j) → F x = F y := by
    intro x y h
    have hle : i.castSucc ≤ i.succ := (Fin.castSucc_lt_succ (i := i)).le
    have h1 : (fun j : {j // p j} => x j.val) = fun j : {j // p j} => y j.val :=
      funext fun j => h j.val ((hp _ j.2).trans hle)
    change f ((x i.castSucc, fun j : {j // p j} => x j.val), x i.succ) =
      f ((y i.castSucc, fun j : {j // p j} => y j.val), y i.succ)
    rw [h i.castSucc hle, h1, h i.succ le_rfl]
  refine (lintegral_forward hr hE i F hF hdep).trans (lintegral_congr fun z => ?_)
  refine lintegral_congr fun w => ?_
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have h1 : (fun j : {j // p j} => Function.update (fields z) i.succ w j.val) =
      fun j : {j // p j} => z.v j.val := by
    funext j
    exact Function.update_of_ne ((hp _ j.2).trans_lt (Fin.castSucc_lt_succ (i := i))).ne _ _
  change f ((Function.update (fields z) i.succ w i.castSucc,
    fun j : {j // p j} => Function.update (fields z) i.succ w j.val),
    Function.update (fields z) i.succ w i.succ) = f (inp z, w)
  rw [h1, Function.update_of_ne hne, Function.update_self]
  rfl

/-- The appended draw at level `i` given all levels. -/
theorem markov_append (hE : E.Valid r) (i : Fin (s.J+1))
    (hout : Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers)) :
    let inp := fun z : Run s true => (z.v i, fields z)
    E.P.map (fun z => (inp z, z.M E.samplers i)) =
      (E.P.map inp) ⊗ₘ (Kernel.comap ((E.observe i).map (output (K := s.mesh) E.samplers))
        Prod.fst measurable_fst) := by
  intro inp
  obtain ⟨-, -, -, hM, -, hL, -⟩ := id hE
  have hP : IsProbabilityMeasure E.P := hM.1
  have hobs := hM.2.2.2.2.2.1
  have hjoint : IsMarkovKernel E.jointDraws := hM.2.2.2.2.2.2.2.2.2
  have := hobs i
  have : IsMarkovKernel ((E.observe i).map (output (K := s.mesh) E.samplers)) :=
    Kernel.IsMarkovKernel.map _ hout
  have hinp : Measurable inp := (measurable_level _).prodMk measurable_fields
  have happ : Measurable (Run.ωApp (s := s) (ref := true) i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have hres : Measurable fun z : Run s true => z.M E.samplers i := hout.comp happ
  refine map_pair_eq_compProd E.P inp _ hinp hres _ fun f hf => ?_
  have hprod : E.P = (E.P.map Prod.fst) ⊗ₘ E.jointDraws := hL.2.2.2.2.2.2.2
  have key : ∀ g : Run s true → ℝ≥0∞, Measurable g →
      ∫⁻ z, g z ∂E.P = ∫⁻ c, ∫⁻ d, g (c, d) ∂E.jointDraws c ∂(E.P.map Prod.fst) := by
    intro g hg
    conv_lhs => rw [hprod]
    exact Measure.lintegral_compProd hg
  let κ : Kernel (Level s true i × Fields s) (VArray s true i) :=
    Kernel.comap (E.observe i) Prod.fst measurable_fst
  let G : Level s true i × Fields s → ℝ≥0∞ := fun q =>
    ∫⁻ w, f (q, output (K := s.mesh) E.samplers w) ∂E.observe i q.1
  have hfo : Measurable fun p : (Level s true i × Fields s) × VArray s true i =>
      f (p.1, output (K := s.mesh) E.samplers p.2) :=
    hf.comp (measurable_fst.prodMk (hout.comp measurable_snd))
  have hG : Measurable G := hfo.lintegral_kernel_prod_right' (κ := κ)
  have hR : ∀ z : Run s true,
      ∫⁻ b, f (inp z, b) ∂((E.observe i).map (output (K := s.mesh) E.samplers)) (z.v i) =
        G (inp z) := by
    intro z
    rw [Kernel.map_apply _ hout]
    exact lintegral_map (hf.comp measurable_prodMk_left) hout
  change ∫⁻ z, f (inp z, z.M E.samplers i) ∂E.P =
    ∫⁻ z, ∫⁻ b, f (inp z, b) ∂((E.observe i).map (output (K := s.mesh) E.samplers)) (z.v i) ∂E.P
  simp_rw [hR]
  have hleft : Measurable fun z : Run s true => f (inp z, z.M E.samplers i) :=
    hf.comp (hinp.prodMk hres)
  have hright : Measurable fun z : Run s true => G (inp z) := hG.comp hinp
  rw [key _ hleft, key _ hright]
  refine lintegral_congr fun c => ?_
  have hmarg := (CalRestrictedCoupling.draws_marginals E hM hL c).1 i
  have hgc : Measurable fun w : VArray s true i =>
      f ((c.2 i, c.2), output (K := s.mesh) E.samplers w) :=
    hf.comp (measurable_const.prodMk hout)
  have hd : Measurable fun d : Draws s true => d.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  change ∫⁻ d, f ((c.2 i, c.2), output (K := s.mesh) E.samplers (d.2 i)) ∂E.jointDraws c =
    ∫⁻ _, G (c.2 i, c.2) ∂E.jointDraws c
  rw [lintegral_const, measure_univ, mul_one, ← lintegral_map hgc hd, hmarg]

end SigmaModel.CalEntropyJoint
