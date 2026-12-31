module

public import SigmaModel.Proofs.Bg.Oper.Wave.Bounded
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# `SpectrumWaveApproximation.Stmt`

The strong limit of the bounded exponential groups gives the group in L7402–L7407.
Uniform convergence on bounded time intervals also gives the derivative on the graph domain.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.Bg
namespace SpectrumWaveApproximation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private noncomputable def wave (B : ℕ → V →L[ℂ] V) (j : ℕ) (t : ℝ) : V →L[ℂ] V :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • B j)

omit [CompleteSpace V] in
private theorem uniform_cauchy {K : Submodule ℂ (WithLp 2 (V × V))}
    (hK : Spectrum.IsClosedGraph K) {B : ℕ → V →L[ℂ] V}
    (hB : ∀ f g : V, WithLp.toLp 2 (f, g) ∈ K →
      Tendsto (fun j => B j f) atTop (𝓝 g))
    {U : ℕ → ℝ → V →L[ℂ] V} (hi : ∀ j t, Isometry (U j t))
    (hd : ∀ j k t f, ‖U j t f - U k t f‖ ≤ |t| * ‖B j f - B k f‖)
    (f : V) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ t : ℝ, |t| ≤ M →
      dist (U j t f) (U k t f) < ε := by
  obtain ⟨y, ⟨z, hz⟩, hfy⟩ :=
    Metric.mem_closure_iff.mp (hK.dense_domain f) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hB y z hz).cauchySeq
    (ε / 3 / M) (by positivity)
  refine ⟨N, fun j hj k hk t ht => ?_⟩
  have hclose := (lt_div_iff₀ hM).mp (hN j hj k hk)
  have hbound : dist (U j t y) (U k t y) ≤ M * dist (B j y) (B k y) := by
    simp only [dist_eq_norm]
    exact (hd j k t y).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h₁ := dist_triangle (U j t f) (U j t y) (U k t f)
  have h₂ := dist_triangle (U j t y) (U k t y) (U k t f)
  rw [(hi j t).dist_eq] at h₁
  rw [(hi k t).dist_eq, dist_comm y f] at h₂
  linarith

private noncomputable def limitMap
    {U : ℕ → ℝ → V →L[ℂ] V} {w : ℝ → V → V}
    (hi : ∀ j t, Isometry (U j t))
    (hw : ∀ t f, Tendsto (fun j => U j t f) atTop (𝓝 (w t f))) (t : ℝ) :
    V →L[ℂ] V := by
  let A : V →ₗ[ℂ] V :=
    { toFun := w t
      map_add' := fun x y => tendsto_nhds_unique (hw t (x + y))
        (by simpa only [map_add] using (hw t x).add (hw t y))
      map_smul' := fun a x => tendsto_nhds_unique (hw t (a • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hw t x).const_smul a) }
  refine A.mkContinuous 1 fun x => ?_
  have ht : Tendsto (fun j => ‖U j t x‖) atTop (𝓝 ‖x‖) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 ‖x‖)) using 1
    funext j
    exact (AddMonoidHomClass.isometry_iff_norm _).mp (hi j t) x
  change ‖w t x‖ ≤ 1 * ‖x‖
  rw [one_mul, tendsto_nhds_unique (hw t x).norm ht]


omit [CompleteSpace V] in
private theorem uniform_limit {U : ℕ → ℝ → V →L[ℂ] V} {W : ℝ → V →L[ℂ] V}
    (hw : ∀ t f, Tendsto (fun j => U j t f) atTop (𝓝 (W t f))) (f : V) {M : ℝ}
    (hc : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ t : ℝ, |t| ≤ M →
      dist (U j t f) (U k t f) < ε) :
    TendstoUniformlyOn (fun j t => U j t f) (fun t => W t f) atTop {t | |t| < M} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with j hj t ht
  have hd : dist (W t f) (U j t f) ≤ ε / 2 := by
    have hconst : Tendsto (fun _ : ℕ => U j t f) atTop (𝓝 (U j t f)) := tendsto_const_nhds
    apply le_of_tendsto ((hw t f).dist hconst)
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (hN k hk j hj t (le_of_lt ht)).le
  linarith

omit [CompleteSpace V] in
private theorem composition_limit {U : ℕ → ℝ → V →L[ℂ] V} {W : ℝ → V →L[ℂ] V}
    (hi : ∀ j t, Isometry (U j t))
    (hw : ∀ t f, Tendsto (fun j => U j t f) atTop (𝓝 (W t f)))
    (s t : ℝ) (f : V) :
    Tendsto (fun j => U j s (U j t f)) atTop (𝓝 (W s (W t f))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hw t f) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hw s (W t f)) (ε / 2) (half_pos hε)
  refine ⟨max N M, fun j hj => ?_⟩
  have h₁ := hN j (le_trans (le_max_left _ _) hj)
  have h₂ := hM j (le_trans (le_max_right _ _) hj)
  have h := dist_triangle (U j s (U j t f)) (U j s (W t f)) (W s (W t f))
  rw [(hi j s).dist_eq] at h
  linarith

omit [CompleteSpace V] in
private theorem uniform_derivative {U : ℕ → ℝ → V →L[ℂ] V} {W : ℝ → V →L[ℂ] V}
    (hi : ∀ j t, Isometry (U j t)) {B : ℕ → V →L[ℂ] V} {f g : V}
    (hg : Tendsto (fun j => B j f) atTop (𝓝 g)) (s : Set ℝ)
    (hw : TendstoUniformlyOn (fun j t => U j t g) (fun t => W t g) atTop s) :
    TendstoUniformlyOn (fun j t => Complex.I • U j t (B j f))
      (fun t => Complex.I • W t g) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have h₁ : ∀ᶠ j in atTop, dist (B j f) g < ε / 2 :=
    hg.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw (ε / 2) (half_pos hε), h₁]
    with j hj hj' t ht
  have h₂ := hj t ht
  have h := dist_triangle (W t g) (U j t g) (U j t (B j f))
  rw [(hi j t).dist_eq, dist_comm g (B j f)] at h
  rw [dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_I, one_mul, ← dist_eq_norm]
  linarith


end SpectrumWaveApproximation

open SpectrumWaveApproximation in
/-- The strong limit is an isometric wave group and differentiates on the graph domain. -/
theorem SpectrumWaveApproximation.proof : SpectrumWaveApproximation.Stmt := by
  intro V _ _ _ K hK B hsa hcomm hB
  let U := wave B
  have hu (j k : ℕ) := SpectrumBoundedWave.proof V (B j) (B k) (hsa j) (hsa k) (hcomm j k)
  have hi (j : ℕ) (t : ℝ) : Isometry (U j t) := (hu j j).1 t
  have hderiv (j : ℕ) (t : ℝ) (f : V) :
      HasDerivAt (fun s => U j s f) (Complex.I • U j t (B j f)) t := (hu j j).2.2.1 t f
  have hc (f : V) (M : ℝ) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :=
    uniform_cauchy hK hB hi (fun j k => (hu j k).2.2.2) f hM hε
  have hex (t : ℝ) (f : V) : ∃ x, Tendsto (fun j => U j t f) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_)
    intro ε hε
    obtain ⟨N, hN⟩ := hc f (|t| + 1) (by positivity) ε hε
    exact ⟨N, fun j hj k hk => hN j hj k hk t (by linarith)⟩
  choose w hw using hex
  let W := limitMap hi hw
  have hW (t : ℝ) (f : V) : Tendsto (fun j => U j t f) atTop (𝓝 (W t f)) := hw t f
  have hlim (f : V) (M : ℝ) (hM : 0 < M) :=
    uniform_limit hW f (hc f M hM)
  have hopen (M : ℝ) : IsOpen {t : ℝ | |t| < M} :=
    isOpen_lt continuous_abs continuous_const
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · ext f
    apply tendsto_nhds_unique (hW 0 f)
    have hzero (j : ℕ) : U j 0 f = f := by simp [U, wave, NormedSpace.exp_zero]
    exact tendsto_const_nhds.congr (fun j => (hzero j).symm)
  · intro s t
    ext f
    have he (j : ℕ) : U j (s + t) f = U j s (U j t f) :=
      DFunLike.congr_fun ((hu j j).2.1 s t) f
    exact tendsto_nhds_unique (hW (s + t) f)
      ((composition_limit hi hW s t f).congr (fun j => (he j).symm))
  · intro t
    apply Isometry.of_dist_eq
    intro x y
    have hd := (hW t x).dist (hW t y)
    exact tendsto_nhds_unique hd (tendsto_const_nhds.congr (fun j => ((hi j t).dist_eq x y).symm))
  · intro f
    apply continuous_iff_continuousAt.mpr
    intro t
    let M := |t| + 1
    have ht : t ∈ {s : ℝ | |s| < M} := by change |t| < |t| + 1; linarith
    have hcon := (hlim f M (by dsimp [M]; positivity)).continuousOn
      (Frequently.of_forall fun j => (continuous_iff_continuousAt.mpr
        (fun s => (hderiv j s f).continuousAt)).continuousOn)
    exact (hcon t ht).continuousAt ((hopen M).mem_nhds ht)
  · intro f g hfg t
    let M := |t| + 1
    have ht : t ∈ {s : ℝ | |s| < M} := by change |t| < |t| + 1; linarith
    have hconv := uniform_derivative hi (hB f g hfg) _
      (hlim g M (by dsimp [M]; positivity))
    exact hasDerivAt_of_tendstoUniformlyOn (hopen M) hconv
      (Eventually.of_forall fun j s _ => hderiv j s f) (fun s _ => hW s f) ht

end SigmaModel.Bg

