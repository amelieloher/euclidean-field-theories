module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Step.FoldTerm.Projection
public import SigmaModel.Proofs.Exp.LogSmooth.Grouping

/-! Termwise differentiation of finite linear combinations of absolutely convergent
rotation series (L7030). -/

public section

namespace SigmaModel.DiskSums

open Filter
open scoped Topology

/-- The mixed derivative used in the disk statements. -/
@[expose] noncomputable def mixed (j : ℕ) (f : (Fin j → ℝ) → ℂ) : ℂ :=
  iteratedFDeriv ℝ j f 0 (fun i => Pi.single i 1)

theorem mixed_add {j : ℕ} {f g : (Fin j → ℝ) → ℂ}
    (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0) :
    mixed j (fun t => f t + g t) = mixed j f + mixed j g := by
  unfold mixed
  change iteratedFDeriv ℝ j (f + g) 0 _ = _
  rw [iteratedFDeriv_add_apply hf hg]
  rfl

theorem mixed_mul {j : ℕ} {f : (Fin j → ℝ) → ℂ} (c : ℂ)
    (hf : ContDiffAt ℝ j f 0) :
    mixed j (fun t => c * f t) = c * mixed j f := by
  unfold mixed
  change iteratedFDeriv ℝ j (fun t => c • f t) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' hf]
  rfl

/-- Convergence data for a differentiated series at the origin. -/
structure RotationSeries {ι : Type} (j : ℕ) (f : ι → (Fin j → ℝ) → ℂ) : Prop where
  term_smooth : ∀ i, ContDiffAt ℝ j (f i) 0
  sum_smooth : ContDiffAt ℝ j (fun t => ∑' i, f i t) 0
  near_sum : ∀ᶠ t in 𝓝 0, Summable (fun i => f i t)
  derivative_sum : HasSum (fun i => mixed j (f i)) (mixed j (fun t => ∑' i, f i t))

namespace RotationSeries

variable {ι : Type} {j : ℕ} {f g : ι → (Fin j → ℝ) → ℂ}

theorem add (hf : RotationSeries j f) (hg : RotationSeries j g) :
    RotationSeries j (fun i t => f i t + g i t) := by
  have he : (fun t => (∑' i, f i t) + (∑' i, g i t)) =ᶠ[𝓝 0]
      fun t => ∑' i, (f i t + g i t) := by
    filter_upwards [hf.near_sum, hg.near_sum] with t ht ht'
    exact (ht.tsum_add ht').symm
  refine ⟨fun i => (hf.term_smooth i).add (hg.term_smooth i),
    (hf.sum_smooth.add hg.sum_smooth).congr_of_eventuallyEq he.symm, ?_, ?_⟩
  · filter_upwards [hf.near_sum, hg.near_sum] with t ht ht'
    exact ht.add ht'
  · have hj := (hf.derivative_sum.add hg.derivative_sum)
    have hjet : mixed j (fun t => (∑' i, f i t) + (∑' i, g i t)) =
        mixed j (fun t => ∑' i, (f i t + g i t)) := by
      unfold mixed
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    rw [mixed_add hf.sum_smooth hg.sum_smooth] at hjet
    rw [← hjet]
    exact hj.congr_fun fun i => mixed_add (hf.term_smooth i) (hg.term_smooth i)

theorem mul (hf : RotationSeries j f) (c : ℂ) :
    RotationSeries j (fun i t => c * f i t) := by
  have he : (fun t => ∑' i, c * f i t) = fun t => c * ∑' i, f i t := by
    funext t
    rw [tsum_mul_left]
  refine ⟨fun i => contDiffAt_const.mul (hf.term_smooth i), ?_, ?_, ?_⟩
  · rw [he]
    exact contDiffAt_const.mul hf.sum_smooth
  · filter_upwards [hf.near_sum] with t ht
    exact ht.mul_left c
  · rw [he, mixed_mul c hf.sum_smooth]
    exact (hf.derivative_sum.mul_left c).congr_fun fun i => mixed_mul c (hf.term_smooth i)

/-- A summable family of constants multiplying one smooth function. -/
theorem weighted (a : ι → ℂ) (ha : Summable a) (g : (Fin j → ℝ) → ℂ)
    (hg : ContDiffAt ℝ j g 0) :
    RotationSeries j (fun i t => a i * g t) := by
  have he : (fun t => ∑' i, a i * g t) = fun t => (∑' i, a i) * g t := by
    funext t
    rw [tsum_mul_right]
  refine ⟨fun i => contDiffAt_const.mul hg, ?_, ?_, ?_⟩
  · rw [he]
    exact contDiffAt_const.mul hg
  · exact Eventually.of_forall fun t => ha.mul_right (g t)
  · rw [he, mixed_mul _ hg]
    exact (ha.hasSum.mul_right (mixed j g)).congr_fun fun i => mixed_mul (a i) hg

end RotationSeries

open Classical

variable {n r j M : ℕ} {G : Type} [AddCommGroup G]

/-- Absolute folding and termwise mixed derivative on one tested graph, using the
plane norm and locality of the fixed family. -/
theorem folded_series (T : Periods G) {u N : ℝ} (hu : 0 < u)
    {F : TermFamily ℂ n Lattice}
    (hL : F.IsLocal Periods.plane r u) (hN : F.NormLe Periods.plane r M u 0 N)
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n)
    (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u) (hj : j ≤ r) (A : Fin j → G → Skew n) :
    RotationSeries j (fun (p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
        p.1.image T.proj = P ∧ p.2.image T.projEdge = E}) t =>
      F (T.lift Y) p.val.1 p.val.2 (fun x => rotateSpins A t V (T.proj x))) := by
  obtain ⟨B, hB, hsum⟩ := hN
  let I := {p : Finset Lattice × Finset (EdgeOf Lattice) //
    p.1.image T.proj = P ∧ p.2.image T.projEdge = E}
  let b (p : I) := B (T.lift Y) p.val.1 p.val.2
  let f (p : I) (q : Config G n) :=
    F (T.lift Y) p.val.1 p.val.2 (fun x => q (T.proj x))
  have hl (p : I) : DependsOn (f p) (T.sites E : Set G) := by
    intro q q' hq
    apply hL.isLocal
    intro x hx
    apply hq
    change T.proj x ∈ T.sites E
    rw [← p.property.2, T.sites_projEdge]
    exact Finset.mem_image_of_mem T.proj hx
  have hs (p : I) (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
      (m : ℕ) (D : Fin m → G → Skew n) :
      ContDiffAt ℝ r (fun t => f p (rotateSpins D t q)) 0 :=
    hL.smooth _ _ _ (fun x => q (T.proj x)) (fun e he => by
      rw [T.diff_pullback]
      apply hq
      rw [← p.property.2]
      exact Finset.mem_image_of_mem _ he) m (fun k x => D k (T.proj x))
  have hjet (p : I) : T.JetLe r u Y E (f p) (b p) := by
    simpa only [f, b, T.proj_lift, p.property.2] using
      T.jetLe_pullback hu.le (hB (T.lift Y) p.val.1 p.val.2)
  have hb0 (p : I) : 0 ≤ b p :=
    (norm_nonneg _).trans (LogSmooth.jet_value (hjet p) hu V hV)
  have hb : Summable b := by
    have hnon (p : Finset Lattice × Finset (EdgeOf Lattice)) :
        0 ≤ B (T.lift Y) p.1 p.2 :=
      (norm_nonneg _).trans (LogSmooth.jet_value (hB _ _ _) hu
        (fun _ => V Y) (by intro e he; simp [Periods.diff]; positivity))
    have hb' : Summable (fun (p : Finset Lattice × Finset (EdgeOf Lattice)) =>
        B (T.lift Y) p.1 p.2) := summable_of_sum_le hnon (c := N) fun S => by
      simpa only [zero_mul, Real.exp_zero, one_mul] using hsum (T.lift Y) S
    exact hb'.subtype _
  obtain ⟨hsm, heq, hsumm⟩ := LogSmooth.local_rotation_series hu hb hb0 hl hs hjet V hV j A
  refine ⟨fun p => (hs p V hV j A).of_le (by exact_mod_cast hj),
    hsm.of_le (by exact_mod_cast hj), ?_, ?_⟩
  · filter_upwards [LogSmooth.rotate_good hu V hV j A] with t ht
    exact (hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      LogSmooth.jet_value (hjet p) hu _ ht).of_norm
  · have hsum := (hsumm j hj).hasSum
    rw [← heq j hj] at hsum
    exact ContinuousMultilinearMap.hasSum_eval hsum (fun i => Pi.single i 1)

end SigmaModel.DiskSums
