module

public import SigmaModel.Proofs.Cal.TiltProjection.Support

/-!
# `CalTiltProjection`: restarts of the reference and its Markov property, P2:L4712–4721
A run started at a level from a supported field keeps that field, and below a level `w₀` the run
started at a finer level `w` is the run started at `w₀` from the field drawn there.
-/

public section

namespace SigmaModel.CalTiltProjection

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules} {E : Reference D true}

theorem measurable_level (i : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := true) i) := by
  unfold Run.v
  fun_prop

theorem measurable_prefix (i : Fin (s.J+1)) :
    Measurable (Run.prefix (s := s) (ref := true) i) := by
  unfold Run.prefix
  fun_prop

theorem isMarkov_givenV (hE : E.Valid r) (i : Fin (s.J+1)) : IsMarkovKernel (E.givenV i) :=
  hE.2.2.2.1.2.2.2.2.2.2.1 i

/-- The run given a supported level field has that field. -/
theorem given_map_level (hE : E.Valid r) (i : Fin (s.J+1)) {V : Level s true i}
    (hV : V ∈ levelSupport D r.t true i) :
    (E.givenV i V).map (Run.v i) = Measure.dirac V := by
  have _ := isMarkov_givenV hE i
  have h : ∀ᵐ z ∂E.givenV i V, z.v i = V :=
    (hE.2.2.2.2.2.1.2.2.2.1 i V hV).mono fun _ h => h.1
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

/-- The Markov property of the reverse run at every supported field. -/
theorem given_prefix (hE : E.Valid r) (w0 w : Fin (s.J+1)) (hw : w0 ≤ w) {V : Level s true w}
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
        ((E.givenV k.castSucc).map (Run.prefix k.castSucc)) ∘ₘ stepKernel E k V :=
      hE.2.2.2.2.2.1.2.2.2.2.2.1 k V hV
    have h1 : (E.givenV k.succ V).map (Run.prefix w0) =
        (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map cut) ∘ₘ stepKernel E k V := by
      have e1 : (E.givenV k.succ V).map (Run.prefix w0) =
          ((E.givenV k.succ V).map (Run.prefix k.castSucc)).map cut :=
        (Measure.map_map hcut (measurable_prefix _)).symm
      rw [e1, h, Measure.map_comp _ _ hcut]
    have h2 : (E.givenV k.succ V).map (Run.v w0) =
        (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map ev) ∘ₘ stepKernel E k V := by
      have e1 : (E.givenV k.succ V).map (Run.v w0) =
          ((E.givenV k.succ V).map (Run.prefix k.castSucc)).map ev :=
        (Measure.map_map hev (measurable_prefix _)).symm
      rw [e1, h, Measure.map_comp _ _ hev]
    have h3 : (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map cut)
        =ᵐ[stepKernel E k V]
        (((E.givenV w0).map (Run.prefix w0)) ∘ₖ
          (((E.givenV k.castSucc).map (Run.prefix k.castSucc)).map ev)) := by
      refine (stepKernel_support hE k V hV).mono fun q hq => ?_
      rw [Kernel.comp_apply, Kernel.map_apply _ hcut, Kernel.map_apply _ hev,
        Kernel.map_apply _ (measurable_prefix _), Measure.map_map hcut (measurable_prefix _),
        Measure.map_map hev (measurable_prefix _)]
      exact ih k.castSucc hk hq rfl
    rw [h1, h2, Measure.bind_congr_right h3, Measure.comp_assoc]

/-- A restart from a law on the closed support has this law at its level. -/
theorem restart_map_level (hE : E.Valid r) (i : Fin (s.J+1)) (ν : Measure (Level s true i))
    (hν : ν (levelSupport D r.t true i)ᶜ = 0) : (E.restart i ν).map (Run.v i) = ν := by
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true i := hν
  have h : ((E.givenV i).map (Run.v i)) =ᵐ[ν]
      (Kernel.id : Kernel (Level s true i) (Level s true i)) := by
    refine hae.mono fun V hV => ?_
    rw [Kernel.map_apply _ (measurable_level i), Kernel.id_apply]
    exact given_map_level hE i hV
  unfold Reference.restart
  rw [Measure.map_comp _ _ (measurable_level i), Measure.bind_congr_right h, Measure.id_comp]

/-- A restart at `w` and the restart at a finer level `w₀` from the field it draws there have the
same prefix below `w₀`. -/
theorem restart_prefix (hE : E.Valid r) (w0 w : Fin (s.J+1)) (hw : w0 ≤ w)
    (ν : Measure (Level s true w)) (hν : ν (levelSupport D r.t true w)ᶜ = 0) :
    (E.restart w ν).map (Run.prefix w0) =
      (E.restart w0 ((E.restart w ν).map (Run.v w0))).map (Run.prefix w0) := by
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true w := hν
  have h : ((E.givenV w).map (Run.prefix w0)) =ᵐ[ν]
      (((E.givenV w0).map (Run.prefix w0)) ∘ₖ ((E.givenV w).map (Run.v w0))) := by
    refine hae.mono fun V hV => ?_
    rw [Kernel.comp_apply, Kernel.map_apply _ (measurable_prefix _),
      Kernel.map_apply _ (measurable_level _)]
    exact given_prefix hE w0 w hw hV
  unfold Reference.restart
  rw [Measure.map_comp _ _ (measurable_prefix _), Measure.map_comp _ _ (measurable_prefix _),
    Measure.map_comp _ _ (measurable_level _), Measure.bind_congr_right h, Measure.comp_assoc]

end SigmaModel.CalTiltProjection
