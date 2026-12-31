module

public import SigmaModel.Statements.FormCalc.Operators
public import SigmaModel.Proofs.Bg.Oper.Wave.Graph
public import SigmaModel.Statements.Bg.Complex.Wave
public import SigmaModel.Proofs.Point.ConditionalWave.Exactness
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! First-order wave graph calculus used in RangeWaveLayer and RangeWave, L7423–L7439. -/

public section

open scoped InnerProductSpace
namespace SigmaModel.WaveLayer

open Bg FormCalc

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Submodule ℂ (WithLp 2 (E × F))}
    {W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}

local notation "V" => WithLp 2 (E × F)
local notation "pair" => WithLp.toLp 2

omit [CompleteSpace E] [CompleteSpace F] in
/-- The norm of a first-order unitary orbit. -/
theorem wave_norm (hW : IsWaveGroup G W) (s : ℝ) (x : V) : ‖W s x‖ = ‖x‖ := by
  simpa only [map_zero, dist_zero_right] using (hW.isometry s).dist_eq x 0

omit [CompleteSpace E] [CompleteSpace F] in
/-- Moving the unitary group across an inner product reverses time. -/
theorem wave_inner (hW : IsWaveGroup G W) (s : ℝ) (x y : V) :
    ⟪W (-s) x, y⟫_ℂ = ⟪x, W s y⟫_ℂ := by
  let L : V →ₗᵢ[ℂ] V := ⟨(W s).toLinearMap, wave_norm hW s⟩
  have hinv : W s (W (-s) x) = x := by
    change (W s * W (-s)) x = x
    rw [← hW.add, add_neg_cancel, hW.zero]
    rfl
  have h := L.inner_map_map (W (-s) x) y
  change ⟪W s (W (-s) x), W s y⟫_ℂ = ⟪W (-s) x, y⟫_ℂ at h
  rwa [hinv, eq_comm] at h

/-- A first-order wave preserves its block operator graph and commutes with its action.
The invariant-pairing proof is adapted from FormCalc/Wave/Unique.lean in this repository. -/
theorem wave_preserves (hG : Spectrum.IsClosedGraph G) (hW : IsWaveGroup G W)
    {x y : V} (hd : pair (x.fst, y.snd) ∈ G) (ha : GraphAdjoint G x.snd y.fst)
    (t : ℝ) :
    pair ((W t x).fst, (W t y).snd) ∈ G ∧
      GraphAdjoint G (W t x).snd (W t y).fst := by
  obtain ⟨K, _, hblock, hself⟩ := SpectrumWaveGraph.proof E F G hG
  have hderiv (v w : V) (hv : pair (v, w) ∈ K) (s : ℝ) :
      HasDerivAt (fun r => W r v) (Complex.I • W s w) s := by
    obtain ⟨hd', ha'⟩ := (hblock v.fst w.fst v.snd w.snd).mp hv
    exact hW.deriv _ _ _ _ hd' ha' s
  have hxy : pair (x, y) ∈ K := (hblock _ _ _ _).mpr ⟨hd, ha⟩
  apply (hblock _ _ _ _).mp
  apply (hself _ _).mpr
  intro p hp
  have hpair : (fun s : ℝ => ⟪W (s+t) x, W s p.fst⟫_ℂ) =
      fun _ => ⟪W t x, p.fst⟫_ℂ := by
    funext s
    rw [hW.add, mul_apply_eq_comp]
    let U : V →ₗᵢ[ℂ] V := ⟨(W s).toLinearMap, wave_norm hW s⟩
    exact U.inner_map_map (W t x) p.fst
  have hshift := HasDerivAt.comp_add_const 0 t (hderiv x y hxy (0+t))
  have h := hshift.inner ℂ (hderiv p.fst p.snd hp 0)
  rw [hpair] at h
  have he := h.unique (hasDerivAt_const 0 ⟪W t x, p.fst⟫_ℂ)
  simp only [zero_add, hW.zero, one_apply_eq_self, inner_smul_right, inner_smul_left,
    Complex.conj_I, neg_mul, ← sub_eq_add_neg, ← mul_sub] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)).symm

/-- The form component of a first-order wave solves the weak joint-graph wave equation
when successive differentials compose to zero. -/
theorem wave_joint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (H : Submodule ℂ (WithLp 2 (F × K)))
    (hcomplex : ∀ f d, pair (f, d) ∈ G → pair (d, (0 : K)) ∈ H)
    (hG : Spectrum.IsClosedGraph G) (hW : IsWaveGroup G W)
    (f : E) (d : F) (hd : pair (f, d) ∈ G) :
    IsWave (𝕜 := ℂ) (E := F) (K := WithLp 2 (E × K))
      (jointGraph ℂ G H) (0 : F) (Complex.I • d) (fun _ => (0 : F))
      (fun t => (W t (pair (f, (0 : F)))).snd) := by
  let x : V := pair (f, 0)
  let y : V := pair (0, d)
  have ha : GraphAdjoint G (0 : F) (0 : E) := by intro p hp; simp
  have hp (t : ℝ) := wave_preserves hG hW (x := x) (y := y) hd ha t
  have hder (t : ℝ) := hW.deriv f 0 0 d hd ha t
  have hf (t : ℝ) : HasDerivAt (fun s => (W s x).fst)
      (Complex.I • (W t y).fst) t := by
    have he := ((WithLp.fstL 2 ℂ E F).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hder t)
    change HasDerivAt (fun s => (W s x).fst) ((Complex.I • W t y).fst) t at he
    simpa only [WithLp.smul_fst] using he
  have hV (t : ℝ) : HasDerivAt (fun s => (W s x).snd)
      (Complex.I • (W t y).snd) t := by
    have he := ((WithLp.sndL 2 ℂ E F).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hder t)
    change HasDerivAt (fun s => (W s x).snd) ((Complex.I • W t y).snd) t at he
    simpa only [WithLp.smul_snd] using he
  constructor
  · exact (WithLp.sndL 2 ℂ E F).continuous.comp (hW.continuous x)
  intro k l v hk hl
  have hk₀ : GraphAdjoint G k v.fst := hk.1
  let p : ℝ → ℂ := fun t => Complex.I * ⟪v.fst, (W t x).fst⟫_ℂ
  refine ⟨p, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have he := (hasDerivAt_const t k).inner ℂ (hV t)
    have heq := hk₀ _ (hp t).1
    change ⟪v.fst, (W t x).fst⟫_ℂ = ⟪k, (W t y).snd⟫_ℂ at heq
    simpa [p, inner_smul_right, heq] using he
  · have he := ((hasDerivAt_const t v.fst).inner ℂ (hf t)).const_mul Complex.I
    have hExact := ConditionalWave.exact_form hG.closed hW f t
    have hZ := hcomplex _ _ hExact
    have htest : pair ((W t x).snd, pair ((W t y).fst, (0 : K))) ∈
        jointGraph ℂ G H := ⟨(hp t).2, hZ⟩
    have heq := hl _ htest
    change ⟪l, (W t x).snd⟫_ℂ =
      ⟪v, pair ((W t y).fst, (0 : K))⟫_ℂ at heq
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero] at heq
    simp only [inner_zero_right, zero_sub]
    change HasDerivAt (fun s => p s) (-⟪l, (W t x).snd⟫_ℂ) t
    rw [heq]
    simpa [p, inner_smul_right, ← mul_assoc, Complex.I_mul_I] using he
  · simp [hW.zero]
  · have heq := hk₀ _ hd
    simpa [p, x, hW.zero, inner_smul_right, heq]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The norm of the difference of two strong solutions with the same initial state vanishes. -/
theorem wave_flow_unique {u v du dv : ℝ → V}
    (hu : ∀ t, HasDerivAt u (Complex.I • du t) t)
    (hv : ∀ t, HasDerivAt v (Complex.I • dv t) t)
    (hgu : ∀ t, pair ((u t).fst, (du t).snd) ∈ G ∧
      GraphAdjoint G (u t).snd (du t).fst)
    (hgv : ∀ t, pair ((v t).fst, (dv t).snd) ∈ G ∧
      GraphAdjoint G (v t).snd (dv t).fst)
    (hzero : u 0 = v 0) (t : ℝ) : u t = v t := by
  let w := fun t => u t - v t
  let dw := fun t => du t - dv t
  have hgraph (s : ℝ) : pair ((w s).fst, (dw s).snd) ∈ G :=
    G.sub_mem (hgu s).1 (hgv s).1
  have hadj (s : ℝ) : GraphAdjoint G (w s).snd (dw s).fst := by
    intro p hp
    simpa only [w, dw, WithLp.sub_fst, WithLp.sub_snd, inner_sub_left] using
      congrArg₂ (· - ·) ((hgu s).2 p hp) ((hgv s).2 p hp)
  have henergy (s : ℝ) : HasDerivAt (fun r => ⟪w r, w r⟫_ℂ) 0 s := by
    have he := hadj s _ (hgraph s)
    have hesym : ⟪dw s, w s⟫_ℂ = ⟪w s, dw s⟫_ℂ := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change ⟪(dw s).fst, (w s).fst⟫_ℂ = ⟪(w s).snd, (dw s).snd⟫_ℂ at he
      change ⟪(dw s).fst, (w s).fst⟫_ℂ + ⟪(dw s).snd, (w s).snd⟫_ℂ =
        ⟪(w s).fst, (dw s).fst⟫_ℂ + ⟪(w s).snd, (dw s).snd⟫_ℂ
      have he' : ⟪(dw s).snd, (w s).snd⟫_ℂ = ⟪(w s).fst, (dw s).fst⟫_ℂ := by
        calc
          _ = star ⟪(w s).snd, (dw s).snd⟫_ℂ := (inner_conj_symm _ _).symm
          _ = star ⟪(dw s).fst, (w s).fst⟫_ℂ := congrArg star he.symm
          _ = _ := inner_conj_symm _ _
      rw [he, he', add_comm]
    have hw : HasDerivAt w (Complex.I • dw s) s := by
      rw [smul_sub]
      exact (hu s).sub (hv s)
    simpa only [inner_smul_right, inner_smul_left, Complex.conj_I, neg_mul, hesym,
      add_neg_cancel] using hw.inner ℂ hw
  have he := is_const_of_deriv_eq_zero (fun s => (henergy s).differentiableAt)
    (fun s => (henergy s).deriv) t 0
  apply sub_eq_zero.mp
  have hz : w 0 = 0 := sub_eq_zero.mpr hzero
  rw [hz, inner_zero_left] at he
  exact inner_self_eq_zero.mp he

/-- Intertwining on the operator graph intertwines the strong wave orbits. -/
theorem wave_intertwine {E' F' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [CompleteSpace E'] [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] [CompleteSpace F']
    {G' : Submodule ℂ (WithLp 2 (E' × F'))}
    {W' : ℝ → WithLp 2 (E' × F') →L[ℂ] WithLp 2 (E' × F')}
    (J : WithLp 2 (E' × F') →L[ℂ] V)
    (hG : Spectrum.IsClosedGraph G) (hG' : Spectrum.IsClosedGraph G')
    (hW : IsWaveGroup G W) (hW' : IsWaveGroup G' W')
    (hJ : ∀ x y, pair (x.fst, y.snd) ∈ G' → GraphAdjoint G' x.snd y.fst →
      pair ((J x).fst, (J y).snd) ∈ G ∧ GraphAdjoint G (J x).snd (J y).fst)
    (x y : WithLp 2 (E' × F')) (hd : pair (x.fst, y.snd) ∈ G')
    (ha : GraphAdjoint G' x.snd y.fst) (t : ℝ) :
    W t (J x) = J (W' t x) := by
  have hxy := hJ x y hd ha
  apply wave_flow_unique (G := G) (du := fun s => W s (J y))
    (dv := fun s => J (W' s y)) (fun s => hW.deriv _ _ _ _ hxy.1 hxy.2 s)
  · intro s
    have h := hW'.deriv _ _ _ _ hd ha s
    have he := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
    change HasDerivAt (fun r => J (W' r x)) (J (Complex.I • W' s y)) s at he
    simpa only [map_smul] using he
  · exact fun s => wave_preserves hG hW hxy.1 hxy.2 s
  · intro s
    have hp := wave_preserves hG' hW' hd ha s
    exact hJ _ _ hp.1 hp.2
  · simp [hW.zero, hW'.zero]
    rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- Changing the scalar speed of a first-order graph rescales the wave's time. -/
theorem wave_rescale {G' : Submodule ℂ V} (c : ℝ) (hc : c ≠ 0)
    (hgrad : ∀ f d, pair (f, d) ∈ G ↔ pair (f, (c : ℂ) • d) ∈ G')
    (hadj : ∀ a z, GraphAdjoint G a z ↔ GraphAdjoint G' a ((c : ℂ) • z))
    (hW : IsWaveGroup G W) : IsWaveGroup G' (fun t => W (t*c)) := by
  refine ⟨?_, ?_, fun t => hW.isometry _, ?_, ?_⟩
  · rw [zero_mul, hW.zero]
  · intro s t
    simpa only [add_mul] using hW.add (s*c) (t*c)
  · intro a
    exact (hW.continuous a).comp (continuous_id.mul continuous_const)
  · intro f z a d hd ha t
    let z' := ((c⁻¹ : ℝ) : ℂ) • z
    let d' := ((c⁻¹ : ℝ) : ℂ) • d
    have hz : (c : ℂ) • z' = z := by simp [z', smul_smul, hc]
    have hd' : (c : ℂ) • d' = d := by simp [d', smul_smul, hc]
    have hg := (hgrad f d').mpr (hd' ▸ hd)
    have ha' := (hadj a z').mpr (hz ▸ ha)
    have ht : HasDerivAt (fun s : ℝ => s*c) c t := by
      simpa using (hasDerivAt_id t).mul_const c
    have he := (hW.deriv f z' a d' hg ha' (t*c)).scomp t ht
    have hs : c • (Complex.I • W (t*c) (pair (z', d'))) =
        Complex.I • W (t*c) (pair (z,d)) := by
      rw [smul_comm c Complex.I]
      change Complex.I • ((c : ℂ) • W (t*c) (pair (z', d'))) = _
      rw [← map_smul]
      congr 2
      apply WithLp.ofLp_injective
      exact Prod.ext hz hd'
    simpa only [Function.comp_def, hs] using he

end SigmaModel.WaveLayer
