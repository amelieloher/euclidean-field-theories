module

public import SigmaModel.Proofs.Exp.Integrands.Fields
import SigmaModel.Proofs.Obs.Jets.AmbientSmooth

/-!
# Measurability and boundedness of inherited smooth values (L1467–L1468, L1648–L1656)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

theorem short_measurable (T : Periods G) (u : ℝ) (E : Finset (EdgeOf G)) :
    MeasurableSet {q : Config G n | T.Short u E q} := by
  classical
  rw [show {q : Config G n | T.Short u E q} = ⋂ e : E, {q | ‖T.diff q e‖ ≤ u} by
    ext q; simp [Periods.Short]]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le (bounded_diff T e.1).1.norm measurable_const

private theorem smooth_value_bound (T : Periods G) {r : ℕ} {u N : ℝ} {o : G}
    {E : Finset (EdgeOf G)} {f : Config G n → 𝕜} (hf : T.JetLe r u o E f N)
    (hu : 0 < u) {q : Config G n} (hq : T.Short u E q) : ‖f q‖ ≤ N := by
  obtain ⟨c, hc, hj⟩ := hf
  have hz j (hj' : j ≤ r) := hj j hj' q (fun e he => (hq e he).trans_lt (by linarith)) 0
    (fun j x v => by
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
      positivity)
  have hval := hz 0 (Nat.zero_le r)
  rw [iteratedFDeriv_zero_apply] at hval
  have he (z : Fin 0 → ℝ) : rotateSpins (0 : Fin 0 → G → Skew n) z q = q := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  simp only [he] at hval
  exact hval.trans ((Finset.single_le_sum
    (fun j hj => (norm_nonneg _).trans (hz j (by simpa using hj)))
    (show 0 ∈ Finset.range (r + 1) by simp)).trans hc)

private theorem continuousAt_local_rotations (T : Periods G) {r : ℕ} {E : Finset (EdgeOf G)}
    {f : Config G n → ℝ} (q : Config G n) (hlocal : DependsOn f (T.sites E : Set G))
    (hf : ∀ (l : ℕ) (A : Fin l → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) :
    ContinuousAt f q := by
  classical
  let I := ↥(T.sites E)
  let q₀ : Config I n := fun x => q x
  let extend (p : Config I n) : Config G n := fun x =>
    if h : x ∈ T.sites E then p ⟨x,h⟩ else q x
  let read (p : I → Amb n) : Config I n := fun x =>
    if h : p x ∈ Metric.sphere (0 : Amb n) 1 then ⟨p x,h⟩ else q₀ x
  have hread (p : Config I n) : read (Bg.ambientConfig p) = p := by
    funext x
    simp [read, Bg.ambientConfig]
  let g := (f ∘ extend ∘ read) ∘ Bg.moveSpins (fun _ : I => 1) q₀
  have hg : ContinuousAt g 0 := ((AmbientSmooth.proof r (fun _ : I => 1) q₀
      (f ∘ extend ∘ read) (fun _ => one_pos)).2 (fun l A => by
    let A' : Fin l → G → Skew n := fun j x =>
      if h : x ∈ T.sites E then A j ⟨x,h⟩ else 0
    have he (z : Fin l → ℝ) : f (extend (rotateSpins A z q₀)) = f (rotateSpins A' z q) := by
      apply hlocal
      intro x hx
      change x ∈ T.sites E at hx
      simp [extend, rotateSpins, A', q₀, hx]
    change ContDiffAt ℝ r (fun z => f (extend
      (read (Bg.ambientConfig (rotateSpins A z q₀))))) 0
    simpa only [hread, he] using hf l A')).continuousAt
  let t (p : Config G n) : I → Amb n := fun x => (p x : Amb n) - q x
  have ht : Continuous t := continuous_pi fun x => (continuous_spin x.1).sub continuous_const
  have htq : t q = 0 := by ext x; exact sub_self _
  have he (p : Config G n) :
      Bg.moveSpins (fun _ : I => 1) q₀ (t p) = Bg.ambientConfig (fun x : I => p x) := by
    funext x
    simp [Bg.moveSpins, Bg.normalizeVector, t, Bg.ambientConfig, q₀]
  have hcomp : ContinuousAt (g ∘ t) q := hg.comp_of_eq ht.continuousAt htq
  have hfun : g ∘ t = f := by
    funext p
    simp only [Function.comp_apply, g, he, hread]
    apply hlocal
    intro x hx
    change x ∈ T.sites E at hx
    simp [extend, hx]
  rwa [hfun] at hcomp

open Classical in
theorem bm_smoothTerm {r : ℕ} {δ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hu : 0 < X.u) (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    BoundedMeasurable (fun q => if X.T.Short X.u E q then X.F o P E q else 0) := by
  classical
  let : Countable G := Function.Surjective.countable (f := X.T.proj)
    fun x => ⟨X.T.lift x, X.T.proj_lift x⟩
  obtain ⟨N, hN, _⟩ := hF.bound
  have hc : ContinuousOn (X.F o P E) {q | X.T.Short X.u E q} := by
    intro q hq
    have hs : ∀ e ∈ E, ‖X.T.diff q e‖ < 4 * X.u :=
      fun e he => (hq e he).trans_lt (by linarith)
    have hre := continuousAt_local_rotations X.T q
      (f := fun p => RCLike.re (X.F o P E p))
      (fun _ _ h => congrArg RCLike.re (hF.isLocal o P E h))
      (fun l A => (RCLike.reCLM (K := 𝕜)).contDiff.contDiffAt.comp _
        (hF.smooth o P E q hs l A))
    have him := continuousAt_local_rotations X.T q
      (f := fun p => RCLike.im (X.F o P E p))
      (fun _ _ h => congrArg RCLike.im (hF.isLocal o P E h))
      (fun l A => (RCLike.imCLM (K := 𝕜)).contDiff.contDiffAt.comp _
        (hF.smooth o P E q hs l A))
    have hcast : Continuous (fun t : ℝ => (t : 𝕜)) := RCLike.continuous_ofReal
    have h := (hcast.continuousAt.comp hre).add
      ((hcast.continuousAt.comp him).mul (continuousAt_const (y := (RCLike.I : 𝕜))))
    change ContinuousAt (fun p => (RCLike.re (X.F o P E p) : 𝕜) +
      (RCLike.im (X.F o P E p) : 𝕜) * RCLike.I) q at h
    simpa only [RCLike.re_add_im] using h.continuousWithinAt
  refine ⟨hc.measurable_piecewise continuous_const.continuousOn (short_measurable X.T X.u E),
    max (N o P E) 0, fun q => ?_⟩
  dsimp only
  split_ifs with hq
  · exact (smooth_value_bound X.T (hN o P E) hu hq).trans (le_max_left _ _)
  · simpa only [norm_zero] using le_max_right (N o P E) (0 : ℝ)

end SigmaModel.IntegrandBounded
