module

public import SigmaModel.Proofs.Bg.Complex.Wave.Compress
public import SigmaModel.Proofs.Bg.Complex.Wave.Bound
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The compressed wave for `ScreenWaveLayer`
The projected equation and zero-initial-data estimate at L5983–L5987.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace SigmaModel.ScreenWaveProof

open Bg

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def includeGraph (S : Submodule ℂ E) : WithLp 2 (S × K) →ₗ[ℂ] WithLp 2 (E × K) where
  toFun w := WithLp.toLp 2 ((w.fst : E), w.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def compression (S : Submodule ℂ E)
    (G : Submodule ℂ (WithLp 2 (E × K))) : Submodule ℂ (WithLp 2 (S × K)) :=
  G.comap (includeGraph S)

private theorem adjoint_subtype_eq_projection (S : Submodule ℂ E)
    [CompleteSpace S] [S.HasOrthogonalProjection] :
    S.subtypeL.adjoint = S.orthogonalProjectionOnto := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (S.inner_orthogonalProjectionOnto_eq_of_mem_right w v).symm

omit [CompleteSpace E] [CompleteSpace K] in
private theorem compression_closed (S : Submodule ℂ E) (G : Submodule ℂ (WithLp 2 (E × K)))
    (hG : IsClosed (G : Set (WithLp 2 (E × K)))) :
    IsClosed (compression S G : Set (WithLp 2 (S × K))) := by
  apply hG.preimage
  change Continuous fun w : WithLp 2 (S × K) => WithLp.toLp 2 ((w.fst : E), w.snd)
  fun_prop

omit [CompleteSpace E] [CompleteSpace K] in
private theorem compression_dense (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (G : Submodule ℂ (WithLp 2 (E × K)))
    (hd : Dense {f : E | ∃ d : K, WithLp.toLp 2 (f, d) ∈ G})
    (hp : ∀ w ∈ G, ∃ d : K, WithLp.toLp 2 (S.starProjection w.fst, d) ∈ G) :
    Dense {f : S | ∃ d : K, WithLp.toLp 2 (f, d) ∈ compression S G} := by
  have hs : Function.Surjective S.orthogonalProjectionOnto := fun v =>
    ⟨v, S.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
  apply (hs.denseRange.dense_image S.orthogonalProjectionOnto.continuous hd).mono
  rintro _ ⟨x, ⟨d, hxd⟩, rfl⟩
  exact hp (WithLp.toLp 2 (x, d)) hxd

omit [CompleteSpace E] [CompleteSpace K] in
private theorem complex_cross (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (G : Submodule ℂ (WithLp 2 (E × K))) (A : E →L[ℂ] E)
    (hr : ∀ w ∈ G, ∀ m ∈ G, w.fst ∈ S → m.fst ∈ Sᗮ →
      (⟪w.snd, m.snd⟫_ℂ).re = -(⟪w.fst, A m.fst⟫_ℂ).re)
    (w : WithLp 2 (E × K)) (hw : w ∈ G) (m : WithLp 2 (E × K)) (hm : m ∈ G)
    (hs : w.fst ∈ S) (ho : m.fst ∈ Sᗮ) :
    ⟪w.snd, m.snd⟫_ℂ = -⟪w.fst, A m.fst⟫_ℂ := by
  apply Complex.ext
  · simpa using hr w hw m hm hs ho
  · have h := hr w hw (Complex.I • m) (G.smul_mem _ hm) hs ((Sᗮ).smul_mem _ ho)
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, inner_smul_right,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
    simpa using congrArg Neg.neg h

omit [CompleteSpace K] in
private theorem compression_lift (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (G : Submodule ℂ (WithLp 2 (E × K))) (A : E →L[ℂ] E)
    (hp : ∀ w ∈ G, ∃ d : K, WithLp.toLp 2 (S.starProjection w.fst, d) ∈ G)
    (hr : ∀ w ∈ G, ∀ m ∈ G, w.fst ∈ S → m.fst ∈ Sᗮ →
      (⟪w.snd, m.snd⟫_ℂ).re = -(⟪w.fst, A m.fst⟫_ℂ).re)
    (ha : ∀ w, A (S.starProjection w) = 0)
    (f h : S) (d : K) (hd : WithLp.toLp 2 (f, d) ∈ compression S G)
    (hh : GraphAdjoint (compression S G) d h) :
    ∃ d' : K, WithLp.toLp 2 ((f : E), d') ∈ G ∧
      GraphAdjoint G d' ((h : E) - A.adjoint f) := by
  refine ⟨d, hd, ?_⟩
  intro m hm
  obtain ⟨e, he⟩ := hp m hm
  let p := WithLp.toLp 2 (S.starProjection m.fst, e)
  have hsplit : (m - p).fst ∈ Sᗮ := S.sub_starProjection_mem_orthogonal m.fst
  have hc := complex_cross S G A hr (WithLp.toLp 2 ((f : E), d)) hd
    (m - p) (G.sub_mem hm he) f.property hsplit
  have ha' : A (m - p).fst = A m.fst := by
    change A (m.fst - S.starProjection m.fst) = _
    rw [map_sub, ha, sub_zero]
  rw [ha'] at hc
  have hdiag := hh (WithLp.toLp 2 (S.orthogonalProjectionOnto m.fst, e)) he
  have hdiag' : ⟪(h : E), m.fst⟫_ℂ = ⟪d, e⟫_ℂ :=
    (S.inner_orthogonalProjectionOnto_eq_of_mem_left h m.fst).symm.trans hdiag
  change ⟪d, m.snd - e⟫_ℂ = -⟪(f : E), A m.fst⟫_ℂ at hc
  rw [inner_sub_left, A.adjoint_inner_left, hdiag']
  rw [inner_sub_right] at hc
  linear_combination -hc

/-- Zero-data bound for a graph compression with a bounded cross term. -/
theorem projected_wave_bound (S : Submodule ℂ E) [CompleteSpace S]
    (G : Submodule ℂ (WithLp 2 (E × K))) (A : E →L[ℂ] E)
    (hG : IsClosed (G : Set (WithLp 2 (E × K))))
    (hd : Dense {f : E | ∃ d : K, WithLp.toLp 2 (f, d) ∈ G})
    (hp : ∀ w ∈ G, ∃ d : K, WithLp.toLp 2 (S.starProjection w.fst, d) ∈ G)
    (hr : ∀ w ∈ G, ∀ m ∈ G, w.fst ∈ S → m.fst ∈ Sᗮ →
      (⟪w.snd, m.snd⟫_ℂ).re = -(⟪w.fst, A m.fst⟫_ℂ).re)
    (ha : ∀ w, A (S.starProjection w) = 0)
    {x v F : E} {Z : ℝ → E} (hZ : IsWave G x v (fun _ => F) Z)
    (hx : S.starProjection x = 0) (hv : S.starProjection v = 0)
    (hF : S.starProjection F = 0) :
    ∀ t, ‖S.starProjection (Z t)‖ ≤
      |∫ u in (0 : ℝ)..t, |t - u| * ‖S.orthogonalProjectionOnto (A (Z u))‖| := by
  let J : S →L[ℂ] E := S.subtypeL
  let C : S →L[ℂ] E := -(A.adjoint.comp J)
  have hLift (f h : S) (d : K) (hf : WithLp.toLp 2 (f, d) ∈ compression S G)
      (hh : GraphAdjoint (compression S G) d h) :
      ∃ d' : K, WithLp.toLp 2 (J f, d') ∈ G ∧ GraphAdjoint G d' (J h + C f) := by
    simpa [J, C, sub_eq_add_neg] using compression_lift S G A hp hr ha f h d hf hh
  have hW := WaveCompress.proof G (compression S G) J C hLift x v (fun _ => F) Z hZ
  have hJ : J.adjoint = S.orthogonalProjectionOnto := adjoint_subtype_eq_projection S
  have hC : C.adjoint = -(S.orthogonalProjectionOnto.comp A) := by
    simp [C, hJ, ContinuousLinearMap.adjoint_comp]
  have hz (y : E) (hy : S.starProjection y = 0) : S.orthogonalProjectionOnto y = 0 :=
    Subtype.ext hy
  rw [hJ, hC, hz x hx, hz v hv] at hW
  simp only [hz F hF, neg_apply, ContinuousLinearMap.comp_apply,
    sub_neg_eq_add, zero_add] at hW
  intro t
  have hcont := S.orthogonalProjectionOnto.continuous.comp (A.continuous.comp hZ.cont)
  have hb := (WaveBound.proof (compression S G) (compression_closed S G hG)
    (compression_dense S G hd hp) 0 0 _ hcont).1 _ hW t
  simpa using hb

end SigmaModel.ScreenWaveProof
