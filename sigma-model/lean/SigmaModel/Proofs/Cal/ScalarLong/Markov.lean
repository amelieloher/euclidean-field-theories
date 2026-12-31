module

public import SigmaModel.Proofs.Cal.ScalarLong.Average
public import SigmaModel.Proofs.Cal.ScalarLong.Reverse
public import SigmaModel.Proofs.Cal.ConstantSupport

/-!
# The reverse run of the reference: support, symmetries and the Markov property
For `CalScalarLong`, P2:L4654, L4875–4876 and L5043. The support of each level is invariant
under translations and rotations, one reverse step commutes with them, and the run started at a
level is the run started at any finer level from the field drawn there.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

/-- The reverse kernel of a step, between the fields of the two levels. -/
noncomputable abbrev stepK (E : Reference D true) (i : Fin s.J) :
    Kernel (Level s true i.succ) (Level s true i.castSucc) :=
  E.reverse.steps i

/-- The reverse steps keep the support. -/
@[expose] def StepSupport (E : Reference D true) (r : Cal.Rules) : Prop :=
  ∀ i : Fin s.J, ∀ V ∈ levelSupport D r.t true i.succ,
    stepK E i V (levelSupport D r.t true i.castSucc)ᶜ = 0

theorem tests_valid {E : Reference D true} (hE : E.Valid r) : r.t.Valid :=
  have _ := s.levelNeZero hs true 0
  (hE.1.2.2.2.2.2.2.2.2.2.2.2.1 true 0).1.1

theorem support_rot {E : Reference D true} (hE : E.Valid r) (m : Fin (s.J+1))
    (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) {V : Level s true m}
    (hV : V ∈ levelSupport D r.t true m) : rotConfig a V ∈ levelSupport D r.t true m := by
  have _ := s.levelNeZero hs true m
  have hlevel := hE.1.2.2.2.2.2.2.2.1
  have hU := ((hlevel m).1 true).1.2.1
  refine mapsTo_closure_pos (compactWeight r.t (D.b m.val) ((D.laws true).U m)) (rotConfig a)
    (continuous_rot a) (fun q => ?_) hV
  exact compactWeight_rot r.t _ _ a (fun q hq => hU a q hq) q

theorem support_shift {E : Reference D true} (hE : E.Valid r) (m : Fin (s.J+1))
    (a : s.LevelSite true m) {V : Level s true m}
    (hV : V ∈ levelSupport D r.t true m) : shiftEquiv s.n a V ∈ levelSupport D r.t true m := by
  have _ := s.levelNeZero hs true m
  have hlevel := hE.1.2.2.2.2.2.2.2.1
  have hU := (hlevel m).2.1.1.1
  refine mapsTo_closure_pos (compactWeight r.t (D.b m.val) ((D.laws true).U m))
    (shiftEquiv s.n a) (continuous_shift a) (fun q => ?_) hV
  refine compactWeight_shift r.t _ _ a (fun q hq => ?_) q
  have h := hU (-a) q hq
  rw [shiftEquiv_eq]
  simpa only [← sub_eq_add_neg] using h

/-- A constant field lies in the support, P2:L4891. -/
theorem support_const {E : Reference D true} (hr : r.Valid) (hE : E.Valid r)
    (m : Fin (s.J+1)) (e : Sph s.n) : (fun _ => e) ∈ levelSupport D r.t true m := by
  have _ := s.levelNeZero hs true m
  have ht := tests_valid hE
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hchord : ∀ b : Bond (s.sideAt true m),
      chord (fun _ : s.LevelSite true m => e) b = 0 := fun b => by
    unfold chord
    simp
  refine CalConstantSupport.proof s hs D r hr hE.1 true m _ (fun b => ?_) (fun x => ?_)
  · rw [hchord]
    exact hτ
  · have h0 : r.t.Ezero (fun _ : s.LevelSite true m => e) x = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs
      · rw [hchord, Real.zero_rpow (by norm_num [Compact.p]), mul_zero, zero_mul]
      · rfl
    unfold Tests.χ
    rw [h0, zero_div]
    exact r.t.cut.one 0 zero_le_one

theorem support_chart {E : Reference D true} (hE : E.Valid r) (m : Fin (s.J+1))
    {V : Level s true m} (hV : V ∈ levelSupport D r.t true m) :
    (V : Config (s.LevelSite true m) s.n) ∈
      (letI := s.levelNeZero hs true m; chart (4 * r.t.τ)) := by
  have _ := s.levelNeZero hs true m
  have ht := tests_valid hE
  exact closure_pos_subset_chart r.t ht.2.2.2.2.1 _ _ hV

/-- One reverse step commutes with simultaneous rotations. -/
theorem steps_rot {E : Reference D true} (hE : E.Valid r) (i : Fin s.J)
    (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) {V : Level s true i.succ}
    (hV : V ∈ levelSupport D r.t true i.succ) :
    stepK E i (rotConfig a V) = (stepK E i V).map (rotConfig a) := by
  have hrot := support_rot hE i.succ a hV
  have hVc := support_chart hE i.succ hV
  obtain ⟨⟨-, -, -, -, -, -, hist, hlevel, hobs, -, hsym, hguards, -⟩, -, -, -, hR, -⟩ := hE
  have hrevEq := hR.2.1 i
  have hrotSym := hsym.2.1 true i
  have _ := s.levelNeZero hs true i.succ
  have _ := s.levelNeZero hs true i.castSucc
  have : NeZero (s.grid hs true i).fine := (s.grid hs true i).fine_pos
  have : NeZero (s.grid hs true i).coarse := (s.grid hs true i).coarse_pos
  let := (D.steps true i).order
  obtain ⟨hprop, hsm, hstep, -, -, -⟩ := (hist true).2.2.1 i
  obtain ⟨hleg, -, -, -, -, -, -, -, ⟨Sstar, hcent⟩, -⟩ := hobs true i
  have h := reverse_rot (g := s.grid hs true i) hs.1 hleg hprop hsm hstep
    (hguards true i.succ).1 hrotSym (fun b q hq => ((hlevel i.castSucc).1 true).1.2.1 b q hq)
    hcent.2.1.1 (D.b i.val) a hVc
  exact (hrevEq _ hrot).trans (h.trans
    (congrArg (Measure.map (rotConfig a)) (hrevEq V hV).symm))

/-- One reverse step commutes with block translations. -/
theorem steps_shift {E : Reference D true} (hE : E.Valid r) (i : Fin s.J)
    (a : s.LevelSite true i.succ) {V : Level s true i.succ}
    (hV : V ∈ levelSupport D r.t true i.succ) :
    stepK E i (shiftEquiv s.n a V) =
      (stepK E i V).map (shiftEquiv s.n (blockLift i a)) := by
  have hsh := support_shift hE i.succ a hV
  have hVc := support_chart hE i.succ hsh
  obtain ⟨⟨-, -, -, -, -, -, hist, hlevel, hobs, -, hsym, -, -⟩, -, -, -, hR, -⟩ := hE
  have hrevEq := hR.2.1 i
  have htrans := hsym.2.2.2.2 i
  have _ := s.levelNeZero hs true i.succ
  have _ := s.levelNeZero hs true i.castSucc
  have : NeZero (s.grid hs true i).fine := (s.grid hs true i).fine_pos
  have : NeZero (s.grid hs true i).coarse := (s.grid hs true i).coarse_pos
  let := (D.steps true i).order
  obtain ⟨hprop, hsm, hstep, -, -, -⟩ := (hist true).2.2.1 i
  obtain ⟨hleg, -, -, -, -, -, -, -, -, href⟩ := hobs true i
  have h := reverse_shift (g := s.grid hs true i) hs.1 hleg (remainder_true i) hprop hsm
    hstep (href rfl) (D.b i.val) a (htrans a) (fun q hq => by
      have h := (hlevel i.castSucc).2.1.1.1 (-fineShift (s.grid hs true i) a) q hq
      rw [shiftEquiv_eq]
      simp only [sub_eq_add_neg]
      exact h) hVc
  exact (hrevEq _ hsh).trans (h.trans
    (congrArg (Measure.map (shiftEquiv s.n (blockLift i a))) (hrevEq V hV).symm))

theorem measurable_level (i : Fin (s.J+1)) :
    Measurable (Run.v (s := s) (ref := true) i) := by
  unfold Run.v
  fun_prop

theorem measurable_prefix (i : Fin (s.J+1)) :
    Measurable (Run.prefix (s := s) (ref := true) i) := by
  unfold Run.prefix
  fun_prop

theorem isMarkov_givenV {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1)) :
    IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1 i

theorem isMarkov_steps {E : Reference D true} (hE : E.Valid r) (i : Fin s.J) :
    IsMarkovKernel (stepK E i) := hE.2.2.2.1.2.2.2.1 i

/-- The run given a level has that level field. -/
theorem given_level {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1))
    {V : Level s true i} (hV : V ∈ levelSupport D r.t true i) :
    ∀ᵐ z ∂E.givenV i V, z.v i = V :=
  (hE.2.2.2.2.2.1.2.2.2.1 i V hV).mono fun _ h => h.1

theorem given_map_level {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1))
    {V : Level s true i} (hV : V ∈ levelSupport D r.t true i) :
    (E.givenV i V).map (Run.v i) = Measure.dirac V := by
  have _ := isMarkov_givenV hE i
  rw [Measure.map_congr (given_level hE i hV), Measure.map_const, measure_univ, one_smul]

/-- The fields at the finer level of one step, given the coarser one. -/
theorem given_map_fine {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (i : Fin s.J) {V : Level s true i.succ} (hV : V ∈ levelSupport D r.t true i.succ) :
    (E.givenV i.succ V).map (Run.v i.castSucc) = stepK E i V := by
  have h : (E.givenV i.succ V).map (Run.prefix i.castSucc) =
      ((E.givenV i.castSucc).map (Run.prefix i.castSucc)) ∘ₘ stepK E i V :=
    hE.2.2.2.2.2.1.2.2.2.2.2.1 i V hV
  let e : Prefix s true i.castSucc → Level s true i.castSucc := fun p => p.2 ⟨i.castSucc, le_rfl⟩
  have he : Measurable e := (measurable_pi_apply _).comp measurable_snd
  have h1 : (E.givenV i.succ V).map (Run.v i.castSucc) =
      ((E.givenV i.succ V).map (Run.prefix i.castSucc)).map e :=
    (Measure.map_map he (measurable_prefix _)).symm
  have hae : ∀ᵐ q ∂stepK E i V, q ∈ levelSupport D r.t true i.castSucc := hsup i V hV
  have h2 : (((E.givenV i.castSucc).map (Run.prefix i.castSucc)).map e) =ᵐ[stepK E i V]
      (Kernel.id : Kernel (Level s true i.castSucc) (Level s true i.castSucc)) := by
    refine hae.mono fun q hq => ?_
    rw [Kernel.map_apply _ he, Kernel.map_apply _ (measurable_prefix _), Kernel.id_apply,
      Measure.map_map he (measurable_prefix _)]
    exact given_map_level hE i.castSucc hq
  rw [h1, h, Measure.map_comp _ _ he, Measure.bind_congr_right h2, Measure.id_comp]

/-- The Markov property of the reverse run: below the level `w0` the run started at a finer
level is the run started at `w0` from the field drawn there. -/
theorem given_prefix {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (w0 w : Fin (s.J+1)) (hw : w0 ≤ w) {V : Level s true w}
    (hV : V ∈ levelSupport D r.t true w) :
    (E.givenV w V).map (Run.prefix w0) =
      ((E.givenV w0).map (Run.prefix w0)) ∘ₘ ((E.givenV w V).map (Run.v w0)) := by
  obtain ⟨m, hm⟩ : ∃ m, w.val = w0.val + m := ⟨w.val - w0.val, by
    have : w0.val ≤ w.val := hw
    omega⟩
  induction m generalizing w with
  | zero =>
    obtain rfl : w = w0 := Fin.ext (by simpa using hm)
    rw [given_map_level hE w hV, Measure.dirac_bind (Kernel.measurable _),
      Kernel.map_apply _ (measurable_prefix _)]
  | succ m ih =>
    have hJ : w0.val + m < s.J := by omega
    let k : Fin s.J := ⟨w0.val + m, hJ⟩
    obtain rfl : w = k.succ := Fin.ext (by simp [k]; omega)
    have hk : w0 ≤ k.castSucc := by
      change w0.val ≤ w0.val + m
      omega
    let cut : Prefix s true k.castSucc → Prefix s true w0 := fun p =>
      (p.1, fun j => p.2 ⟨j.val, j.2.trans hk⟩)
    have hcut : Measurable cut := by
      unfold cut
      fun_prop
    let ev : Prefix s true k.castSucc → Level s true w0 := fun p => p.2 ⟨w0, hk⟩
    have hev : Measurable ev := (measurable_pi_apply _).comp measurable_snd
    have h : (E.givenV k.succ V).map (Run.prefix k.castSucc) =
        ((E.givenV k.castSucc).map (Run.prefix k.castSucc)) ∘ₘ stepK E k V :=
      hE.2.2.2.2.2.1.2.2.2.2.2.1 k V hV
    have h1 : (E.givenV k.succ V).map (Run.prefix w0) =
        (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map cut) ∘ₘ stepK E k V := by
      have e1 : (E.givenV k.succ V).map (Run.prefix w0) =
          ((E.givenV k.succ V).map (Run.prefix k.castSucc)).map cut :=
        (Measure.map_map hcut (measurable_prefix _)).symm
      rw [e1, h, Measure.map_comp _ _ hcut]
    have h2 : (E.givenV k.succ V).map (Run.v w0) =
        (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map ev) ∘ₘ stepK E k V := by
      have e1 : (E.givenV k.succ V).map (Run.v w0) =
          ((E.givenV k.succ V).map (Run.prefix k.castSucc)).map ev :=
        (Measure.map_map hev (measurable_prefix _)).symm
      rw [e1, h, Measure.map_comp _ _ hev]
    have hae : ∀ᵐ q ∂stepK E k V, q ∈ levelSupport D r.t true k.castSucc := hsup k V hV
    have h3 : (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map cut)
        =ᵐ[stepK E k V]
        (((E.givenV w0).map (Run.prefix w0)) ∘ₖ
          (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map ev)) := by
      refine hae.mono fun q hq => ?_
      rw [Kernel.comp_apply, Kernel.map_apply _ hcut, Kernel.map_apply _ hev,
        Kernel.map_apply _ (measurable_prefix _), Measure.map_map hcut (measurable_prefix _),
        Measure.map_map hev (measurable_prefix _)]
      exact ih k.castSucc hk hq rfl
    rw [h1, h2, Measure.bind_congr_right h3, Measure.comp_assoc]

/-- The same for a run started at `w` from any law on the support. -/
theorem restart_prefix {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (w0 w : Fin (s.J+1)) (hw : w0 ≤ w) (ν : Measure (Level s true w))
    (hν : ν (levelSupport D r.t true w)ᶜ = 0) :
    (E.restart w ν).map (Run.prefix w0) =
      (E.restart w0 ((E.restart w ν).map (Run.v w0))).map (Run.prefix w0) := by
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true w := hν
  have h : ((E.givenV w).map (Run.prefix w0)) =ᵐ[ν]
      (((E.givenV w0).map (Run.prefix w0)) ∘ₖ ((E.givenV w).map (Run.v w0))) := by
    refine hae.mono fun V hV => ?_
    rw [Kernel.comp_apply, Kernel.map_apply _ (measurable_prefix _),
      Kernel.map_apply _ (measurable_level _)]
    exact given_prefix hE hsup w0 w hw hV
  unfold Reference.restart
  rw [Measure.map_comp _ _ (measurable_prefix _), Measure.map_comp _ _ (measurable_prefix _),
    Measure.map_comp _ _ (measurable_level _), Measure.bind_congr_right h, Measure.comp_assoc]

end SigmaModel.CalScalarLong
