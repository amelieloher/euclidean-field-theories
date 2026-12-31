module

public import SigmaModel.Proofs.Exp.Invariant.MeasurableFields
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth

/-!
# WeightInvariant: incoming smooth terms with their masks (L1467, L1750)
-/

public section

open MeasureTheory

namespace SigmaModel.ExpInvariant

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- Local rotational smoothness gives continuity on a finite set of spins. -/
private theorem continuousAt_rotations_real {I : Type} [Fintype I] {r : ℕ}
    {f : Config I n → ℝ} (q : Config I n)
    (hf : ∀ (m : ℕ) (A : Fin m → I → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) : ContinuousAt f q := by
  classical
  let read (p : I → Amb n) : Config I n := fun x =>
    if h : p x ∈ Metric.sphere (0 : Amb n) 1 then ⟨p x, h⟩ else q x
  have hread (p : Config I n) : read (Bg.ambientConfig p) = p := by
    funext x
    simp [read, Bg.ambientConfig]
  let g := (f ∘ read) ∘ Bg.moveSpins (fun _ : I => 1) q
  have hg : ContinuousAt g 0 := ((AmbientSmooth.proof r (fun _ : I => 1) q (f ∘ read)
    (fun _ => one_pos)).2 (fun m A => by
      change ContDiffAt ℝ r (fun z => f (read (Bg.ambientConfig (rotateSpins A z q)))) 0
      simpa only [hread] using hf m A)).continuousAt
  let t (p : Config I n) := Bg.ambientConfig p - Bg.ambientConfig q
  have ht : Continuous t :=
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)).sub continuous_const
  have htq : t q = 0 := sub_self _
  have he (p : Config I n) : Bg.moveSpins (fun _ : I => 1) q (t p) = Bg.ambientConfig p := by
    funext x
    simp [Bg.moveSpins, Bg.normalizeVector, t, Bg.ambientConfig]
  have hcomp : ContinuousAt (g ∘ t) q := hg.comp_of_eq ht.continuousAt htq
  simpa only [Function.comp_def, g, he, hread] using hcomp

private theorem continuousAt_rotations {I : Type} [Fintype I] {r : ℕ}
    {f : Config I n → 𝕜} (q : Config I n)
    (hf : ∀ (m : ℕ) (A : Fin m → I → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) : ContinuousAt f q := by
  have hre := continuousAt_rotations_real q (r := r) (f := fun p => RCLike.re (f p))
    (fun m A => (RCLike.reCLM (K := 𝕜)).contDiff.contDiffAt.comp _ (hf m A))
  have him := continuousAt_rotations_real q (r := r) (f := fun p => RCLike.im (f p))
    (fun m A => (RCLike.imCLM (K := 𝕜)).contDiff.contDiffAt.comp _ (hf m A))
  have hcast : Continuous (fun t : ℝ => (t : 𝕜)) := RCLike.continuous_ofReal
  have h := (hcast.continuousAt.comp hre).add
    ((hcast.continuousAt.comp him).mul (continuousAt_const (y := (RCLike.I : 𝕜))))
  change ContinuousAt (fun p => (RCLike.re (f p) : 𝕜) +
    (RCLike.im (f p) : 𝕜) * RCLike.I) q at h
  simpa only [RCLike.re_add_im] using h

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem measurable_short (u : ℝ) (E : Finset (EdgeOf G)) :
    MeasurableSet {q : Config G n | T.Short u E q} := by
  rw [show {q : Config G n | T.Short u E q} = ⋂ e : E, {q | ‖T.diff q e‖ ≤ u} by
    ext q
    simp [Periods.Short]]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le (measurable_diff T measurable_id e).norm measurable_const

open Classical in
theorem measurable_smooth_short {F : TermFamily 𝕜 n G} {r M : ℕ} {u δ : ℝ}
    (hf : F.IsRegular T r M u 32 δ) (hu : 0 < u) (q₀ : Config G n)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    Measurable (fun q => if T.Short u E q then F o P E q else 0) := by
  classical
  let S := T.sites E
  let read (q : Config G n) : Config S n := fun x => q x
  let extend (p : Config S n) : Config G n := fun x =>
    if hx : x ∈ S then p ⟨x,hx⟩ else q₀ x
  have hread : Measurable read := Measurable.of_eval fun x => measurable_pi_apply (x : G)
  have hext : Measurable extend := by
    apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ S
    · simpa only [extend, hx, dite_true] using
        (show Measurable (fun p : Config S n => p ⟨x,hx⟩) from measurable_pi_apply _)
    · simp [extend, hx]
  have hagree (q : Config G n) : ∀ x ∈ S, extend (read q) x = q x := by
    intro x hx
    simp [extend, read, hx]
  have hshort (q : Config G n) :
      T.Short u E (extend (read q)) ↔ T.Short u E q := by
    unfold Periods.Short
    apply forall_congr'
    intro e
    apply imp_congr_right
    intro he
    have h1 : e.1 ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    have h2 : T.tip e ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    simp only [Periods.diff, hagree q _ h1, hagree q _ h2]
  let f (p : Config S n) := F o P E (extend p)
  let D := {p : Config S n | T.Short u E (extend p)}
  have hD : MeasurableSet D := (measurable_short T u E).preimage hext
  have hcont : ContinuousOn f D := by
    intro p hp
    have hs : ∀ e ∈ E, ‖T.diff (extend p) e‖ < 4 * u :=
      fun e he => (hp e he).trans_lt (by linarith)
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_rotations (r := r)
    intro k A
    let A' : Fin k → G → Skew n := fun j x => if hx : x ∈ S then A j ⟨x,hx⟩ else 0
    have hrot (z : Fin k → ℝ) :
        rotateSpins A' z (extend p) = extend (rotateSpins A z p) := by
      funext x
      by_cases hx : x ∈ S
      · simp [rotateSpins, A', extend, hx]
      · apply Subtype.ext
        simp [rotateSpins, A', extend, hx, skewRot]
    simpa only [f, ← hrot] using hf.smooth o P E (extend p) hs k A'
  have hmeas : Measurable (fun p : Config S n => if p ∈ D then f p else 0) :=
    hcont.measurable_piecewise continuous_const.continuousOn hD
  have he (q : Config G n) : (if read q ∈ D then f (read q) else 0) =
      (if T.Short u E q then F o P E q else 0) := by
    have hloc : F o P E (extend (read q)) = F o P E q :=
      hf.isLocal o P E (hagree q)
    change (if T.Short u E (extend (read q)) then F o P E (extend (read q)) else 0) = _
    rw [hshort, hloc]
  simpa only [Function.comp_def, he] using hmeas.comp hread

end SigmaModel.ExpInvariant
