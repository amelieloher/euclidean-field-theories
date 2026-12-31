module

public import SigmaModel.Proofs.Bg.Oper.WaveCalculus.Calculus
public import SigmaModel.Proofs.Bg.Oper.WaveCalculus.Gaussian
public import SigmaModel.Proofs.Bg.Oper.Uniqueness.Average
public import SigmaModel.Proofs.Bg.Complex.Wave.Bound
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# SpectrumHeatWave

The even Gaussian average of the first-order wave gives the heat flow.
Its odd first moment gives the form derivative (L7486–L7491).
-/

public section

open scoped InnerProductSpace NNReal
open MeasureTheory

namespace SigmaModel.Bg
namespace SpectrumHeatWave

open Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "V" => WithLp 2 (E × F)
local notation "pair" => WithLp.toLp 2

variable {G : Submodule ℂ (WithLp 2 (E × F))}
  {W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}

private abbrev HasBlockDerivative (G : Submodule ℂ V) (W : ℝ → V →L[ℂ] V) : Prop :=
  ∀ (f z : E) (a d : F), pair (f, d) ∈ G → GraphAdjoint G a z →
    ∀ t, HasDerivAt (fun s => W s (pair (f, a))) (Complex.I • W t (pair (z, d))) t

omit [CompleteSpace E] [CompleteSpace F] in
private theorem norm_wave (hiso : ∀ s, Isometry (W s)) (s : ℝ) (u : V) :
    ‖W s u‖ = ‖u‖ := by
  simpa only [map_zero, dist_zero_right] using (hiso s).dist_eq u 0

omit [CompleteSpace E] [CompleteSpace F] in
private theorem inner_group (hzero : W 0 = 1) (hadd : ∀ s t, W (s + t) = W s * W t)
    (hiso : ∀ s, Isometry (W s)) (s : ℝ) (u v : V) :
    ⟪W (-s) u, v⟫_ℂ = ⟪u, W s v⟫_ℂ := by
  let L : V →ₗᵢ[ℂ] V := ⟨(W s).toLinearMap, norm_wave hiso s⟩
  have hinv : W s (W (-s) u) = u := by
    change (W s * W (-s)) u = u
    rw [← hadd, add_neg_cancel, hzero]
    rfl
  have h := L.inner_map_map (W (-s) u) v
  change ⟪W s (W (-s) u), W s v⟫_ℂ = ⟪W (-s) u, v⟫_ℂ at h
  rwa [hinv, eq_comm] at h

omit [CompleteSpace E] [CompleteSpace F] in
private theorem weak_deriv (hzero : W 0 = 1) (hadd : ∀ s t, W (s + t) = W s * W t)
    (hiso : ∀ s, Isometry (W s)) (hderiv : HasBlockDerivative G W)
    {f z : E} {a d : F} (hd : pair (f, d) ∈ G) (ha : GraphAdjoint G a z) (u : V) (s : ℝ) :
    HasDerivAt (fun t => ⟪pair (f, a), W t u⟫_ℂ) (Complex.I * ⟪pair (z, d), W s u⟫_ℂ) s := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id' s).fun_neg
  have h := ((hderiv f z a d hd ha (-s)).scomp s hneg).inner ℂ (hasDerivAt_const s u)
  have he : (fun t => ⟪W (-t) (pair (f, a)), u⟫_ℂ) =
      fun t => ⟪pair (f, a), W t u⟫_ℂ :=
    funext fun t => inner_group hzero hadd hiso t _ _
  change HasDerivAt (fun t => ⟪W (-t) (pair (f, a)), u⟫_ℂ)
    (⟪W (-s) (pair (f, a)), (0 : V)⟫_ℂ +
      ⟪(-1 : ℝ) • (Complex.I • W (-s) (pair (z, d))), u⟫_ℂ) s at h
  rw [he] at h
  simpa only [inner_zero_right, zero_add, neg_smul, one_smul, inner_neg_left, inner_smul_left,
    Complex.conj_I, neg_mul, neg_neg, inner_group hzero hadd hiso, map_zero] using h

omit [CompleteSpace E] [CompleteSpace F] in
private theorem scalar_wave (hzero : W 0 = 1) (hadd : ∀ s t, W (s + t) = W s * W t)
    (hiso : ∀ s, Isometry (W s)) (hcont : ∀ v, Continuous (fun t => W t v))
    (hderiv : HasBlockDerivative G W) (x : E) :
    IsWave G x 0 0 (fun s => (W s (pair (x, (0 : F)))).fst) := by
  let u : V := pair (x, 0)
  refine ⟨(WithLp.fstL 2 ℂ E F).continuous.comp (hcont u), ?_⟩
  intro f h d hd hh
  refine ⟨fun s => Complex.I * ⟪pair ((0 : E), d), W s u⟫_ℂ, ?_, ?_, ?_, ?_⟩
  · intro s
    have htest := weak_deriv hzero hadd hiso hderiv hd
      (show GraphAdjoint G 0 0 from by simp [GraphAdjoint]) u s
    simpa [WithLp.prod_inner_apply] using htest
  · intro s
    have htest := (weak_deriv hzero hadd hiso hderiv G.zero_mem hh u s).const_mul Complex.I
    simpa [WithLp.prod_inner_apply, ← mul_assoc, Complex.I_sq] using htest
  · simp [hzero]
  · simp [hzero, u, WithLp.prod_inner_apply]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem adjoint_pairing_odd (hzero : W 0 = 1)
    (hadd : ∀ s t, W (s + t) = W s * W t) (hiso : ∀ s, Isometry (W s))
    (hderiv : HasBlockDerivative G W) (x : E)
    (heven : ∀ s, (W (-s) (pair (x, (0 : F)))).fst = (W s (pair (x, (0 : F)))).fst)
    {a : F} {z : E} (ha : GraphAdjoint G a z) (s : ℝ) :
    ⟪a, (W (-s) (pair (x, (0 : F)))).snd⟫_ℂ =
      -⟪a, (W s (pair (x, (0 : F)))).snd⟫_ℂ := by
  let u : V := pair (x, 0)
  let g (t : ℝ) := ⟪a, (W t u).snd⟫_ℂ
  let k (t : ℝ) := Complex.I * ⟪z, (W t u).fst⟫_ℂ
  have hd (t : ℝ) : HasDerivAt g (k t) t := by
    simpa [g, k, WithLp.prod_inner_apply] using
      weak_deriv hzero hadd hiso hderiv G.zero_mem ha u t
  have hconst (t : ℝ) : HasDerivAt (fun r => g (-r) + g r) 0 t := by
    have hneg : HasDerivAt (fun r : ℝ => -r) (-1) t := (hasDerivAt_id' t).fun_neg
    have h := ((hd (-t)).scomp t hneg).add (hd t)
    have he : k (-t) = k t :=
      congrArg (fun y => Complex.I * ⟪z, y⟫_ℂ) (heven t)
    change HasDerivAt (fun r => g (-r) + g r) ((-1 : ℝ) • k (-t) + k t) t at h
    simpa only [neg_smul, one_smul, he, neg_add_cancel] using h
  have h := is_const_of_deriv_eq_zero (fun t => (hconst t).differentiableAt)
    (fun t => (hconst t).deriv) s 0
  have hg : g 0 = 0 := by simp [g, u, hzero]
  exact eq_neg_of_add_eq_zero_left (by simpa only [neg_zero, hg, add_zero] using h)

private theorem mem_graph_of_pairing (hG : IsClosedGraph G) (x : E) (d : F)
    (h : ∀ (a : F) (z : E), GraphAdjoint G a z → ⟪z, x⟫_ℂ = ⟪a, d⟫_ℂ) :
    pair (x, d) ∈ G := by
  have hm : pair (x, d) ∈ Gᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro p hp
    rw [Submodule.mem_orthogonal'] at hp
    have ha : GraphAdjoint G (-p.snd) p.fst := by
      intro w hw
      have he := hp w hw
      rw [WithLp.prod_inner_apply] at he
      simpa [inner_neg_left, eq_neg_iff_add_eq_zero] using he
    simpa [WithLp.prod_inner_apply, inner_neg_left, eq_neg_iff_add_eq_zero] using
      h (-p.snd) p.fst ha
  change pair (x, d) ∈ (Gᗮᗮ : Set V) at hm
  rwa [G.orthogonal_orthogonal_eq_closure, G.topologicalClosure_coe, hG.closed.closure_eq] at hm

private noncomputable def cosine (s : ℝ) (r : ℝ≥0) : ℂ :=
  Real.cos (s * Real.sqrt r)

private theorem scalar_orbit_eq_cosine {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hG : IsFormCalculus G P)
    (hzero : W 0 = 1) (hadd : ∀ s t, W (s + t) = W s * W t)
    (hiso : ∀ s, Isometry (W s)) (hcont : ∀ v, Continuous (fun t => W t v))
    (hderiv : HasBlockDerivative G W) (x : E) :
    (fun s => (W s (pair (x, (0 : F)))).fst) = fun s => P (cosine s) x := by
  have hc : IsWave G x 0 0 (fun s => P (cosine s) x) := by
    unfold cosine
    simpa only [map_zero, add_zero] using (WaveCalculus.proof E F G P hG).2 x 0
  exact (WaveBound.proof G hG.graph.closed hG.graph.dense_domain x 0 0
    (show Continuous (0 : ℝ → E) from continuous_const)).2 _ _
    (scalar_wave hzero hadd hiso hcont hderiv x) hc

private theorem scalar_average {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}
    (hP : IsCalculus P) {t : ℝ} (ht : 0 < t) (x : E) :
    heat P t x = ∫ s, (gaussian t s : ℂ) • P (cosine s) x := by
  let m (s : ℝ) (r : ℝ≥0) := (gaussian t s : ℂ) * cosine s r
  have hc : Continuous fun p : ℝ × ℝ≥0 => cosine p.1 p.2 := by
    unfold cosine
    fun_prop
  have hm : Measurable (Function.uncurry m) :=
    ((Complex.continuous_ofReal.comp ((gaussian_continuous t).comp continuous_fst)).mul
      hc).measurable
  have hnorm (s : ℝ) (r : ℝ≥0) : ‖m s r‖ ≤ gaussian t s := by
    simp only [m, cosine, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gaussian_nonneg t s)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (s * Real.sqrt r))
      (gaussian_nonneg t s)
  have havg := (SpectrumAverage.proof E P hP ℝ volume m (gaussian t) hm
    (gaussian_integrable ht) hnorm).2 x
  have hsymbol : (fun r => ∫ s, m s r) = heatSymbol t := by
    funext r
    calc
      _ = (Real.exp (-t * Real.sqrt r ^ 2) : ℂ) := by
        simpa only [m, cosine, ← Complex.ofReal_mul] using
          gaussian_cos_integral ht (Real.sqrt r)
      _ = _ := by
        have hr : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg r)
        rw [hr]
        simp only [heatSymbol, max_eq_left ht.le]
  rw [heat, ← hsymbol, havg.2]
  apply integral_congr_ae
  filter_upwards [] with s
  have hcos : IsSymbol (cosine s) := ⟨by unfold cosine; fun_prop, 1, fun r => by
    change ‖((Real.cos (s * Real.sqrt r) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real]
    exact Real.abs_cos_le_one _⟩
  change P (fun r => (gaussian t s : ℂ) * cosine s r) x = _
  rw [hP.smul _ _ hcos]
  rfl

omit [CompleteSpace E] [CompleteSpace F] in
private theorem integrable_orbit (hiso : ∀ s, Isometry (W s))
    (hcont : ∀ v, Continuous (fun t => W t v)) (u : V) {w : ℝ → ℝ}
    (hc : Continuous w) (hi : Integrable w) :
    Integrable (fun s => (w s : ℂ) • W s u) := by
  refine (hi.norm.mul_const ‖u‖).mono'
    ((Complex.continuous_ofReal.comp hc).smul (hcont u)).aestronglyMeasurable
    (.of_forall fun s => ?_)
  rw [norm_smul, Complex.norm_real, norm_wave hiso s u]

private theorem integral_odd_eq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : ℝ → H} (h : ∀ s, g (-s) = -g s) : (∫ s, g s) = 0 := by
  have he := integral_neg_eq_self g volume
  simp_rw [h, integral_neg] at he
  have hz : (2 : ℝ) • (∫ s, g s) = 0 := by
    rw [two_smul]
    exact (congrArg (fun y => y + ∫ s, g s) he).symm.trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem fst_average {w : ℝ → ℝ} {U : ℝ → V}
    (hi : Integrable (fun s => (w s : ℂ) • U s)) :
    (∫ s, (w s : ℂ) • U s).fst = ∫ s, (w s : ℂ) • (U s).fst := by
  have h := (WithLp.fstL 2 ℂ E F).integral_comp_comm hi
  exact h.symm

private theorem inner_average {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {w : ℝ → ℝ} {U : ℝ → H}
    (hi : Integrable (fun s => (w s : ℂ) • U s)) (a : H) :
    ⟪a, ∫ s, (w s : ℂ) • U s⟫_ℂ = ∫ s, (w s : ℂ) * ⟪a, U s⟫_ℂ := by
  have h := (innerSL ℂ a).integral_comp_comm hi
  change (∫ s, ⟪a, (w s : ℂ) • U s⟫_ℂ) = ⟪a, ∫ s, (w s : ℂ) • U s⟫_ℂ at h
  simpa only [inner_smul_right] using h.symm

omit [CompleteSpace E] [CompleteSpace F] in
private theorem integrable_inner_average {w : ℝ → ℝ} {U : ℝ → V}
    (hi : Integrable (fun s => (w s : ℂ) • U s)) (a : V) :
    Integrable (fun s => (w s : ℂ) * ⟪a, U s⟫_ℂ) := by
  have h := (innerSL ℂ a).integrable_comp hi
  change Integrable (fun s => ⟪a, (w s : ℂ) • U s⟫_ℂ) at h
  simpa only [inner_smul_right] using h

private theorem even_average_snd_eq_zero (hG : IsClosedGraph G)
    (hzero : W 0 = 1) (hadd : ∀ s t, W (s + t) = W s * W t)
    (hiso : ∀ s, Isometry (W s)) (hderiv : HasBlockDerivative G W)
    (x : E) (t : ℝ)
    (heven : ∀ s, (W (-s) (pair (x, (0 : F)))).fst = (W s (pair (x, (0 : F)))).fst)
    (hi : Integrable (fun s => (gaussian t s : ℂ) • W s (pair (x, (0 : F))))) :
    (∫ s, (gaussian t s : ℂ) • W s (pair (x, (0 : F)))).snd = 0 := by
  apply hG.single_valued
  apply mem_graph_of_pairing hG
  intro a z ha
  have h := inner_average hi (pair ((0 : E), a))
  rw [inner_zero_right]
  rw [WithLp.prod_inner_apply, inner_zero_left, zero_add] at h
  change ⟪a, (∫ s, (gaussian t s : ℂ) • W s (pair (x, (0 : F)))).snd⟫_ℂ =
    ∫ s, (gaussian t s : ℂ) * ⟪pair ((0 : E), a), W s (pair (x, (0 : F)))⟫_ℂ at h
  rw [h]
  symm
  refine integral_odd_eq_zero fun s => ?_
  simp only [WithLp.prod_inner_apply, inner_zero_left, zero_add, gaussian_even]
  change (gaussian t s : ℂ) * ⟪a, (W (-s) (pair (x, (0 : F)))).snd⟫_ℂ = _
  rw [adjoint_pairing_odd hzero hadd hiso hderiv x heven ha s, mul_neg]
  rfl

private theorem odd_average_fst_eq_zero (x : E) (t : ℝ)
    (heven : ∀ s, (W (-s) (pair (x, (0 : F)))).fst = (W s (pair (x, (0 : F)))).fst)
    (hi : Integrable (fun s : ℝ => ((s * gaussian t s : ℝ) : ℂ) •
      (W s (pair (x, (0 : F))) : V))) :
    (∫ s, ((s * gaussian t s : ℝ) : ℂ) • (W s (pair (x, (0 : F))) : V)).fst = 0 := by
  rw [fst_average hi]
  refine integral_odd_eq_zero (g := fun s : ℝ =>
    ((s * gaussian t s : ℝ) : ℂ) • (W s (pair (x, (0 : F)))).fst) fun s => ?_
  rw [gaussian_even, heven, neg_mul, Complex.ofReal_neg, neg_smul]

private theorem gaussian_pairing (hzero : W 0 = 1) (hadd : ∀ s t, W (s + t) = W s * W t)
    (hiso : ∀ s, Isometry (W s)) (hderiv : HasBlockDerivative G W) (u : V) (t : ℝ)
    (hi : Integrable (fun s => (gaussian t s : ℂ) • W s u))
    (hi₁ : Integrable (fun s => ((s * gaussian t s : ℝ) : ℂ) • W s u))
    {a : F} {z : E} (ha : GraphAdjoint G a z) :
    ⟪pair (z, (0 : F)), ∫ s, (gaussian t s : ℂ) • W s u⟫_ℂ =
      ⟪pair ((0 : E), a),
        (-(Complex.I / (2 * t : ℝ))) • ∫ s, ((s * gaussian t s : ℝ) : ℂ) • W s u⟫_ℂ := by
  let f (s : ℝ) := ⟪pair ((0 : E), a), W s u⟫_ℂ
  let k (s : ℝ) := ⟪pair (z, (0 : F)), W s u⟫_ℂ
  have hd (s : ℝ) : HasDerivAt f (Complex.I * k s) s :=
    weak_deriv hzero hadd hiso hderiv G.zero_mem ha u s
  have h₀ : Integrable (fun s => (gaussian t s : ℂ) * f s) := integrable_inner_average hi _
  have h₁ : Integrable (fun s => ((s * gaussian t s : ℝ) : ℂ) * f s) :=
    integrable_inner_average hi₁ _
  have hk : Integrable (fun s => (gaussian t s : ℂ) * k s) := integrable_inner_average hi _
  have hdk : (fun s => (gaussian t s : ℂ) * (Complex.I * k s)) =
      fun s => Complex.I * ((gaussian t s : ℂ) * k s) := by
    funext s
    ring
  have hdki : Integrable (fun s => (gaussian t s : ℂ) * (Complex.I * k s)) := by
    rw [hdk]
    exact hk.const_mul _
  have h := gaussian_integral_deriv hd h₀ h₁ hdki
  rw [hdk, integral_const_mul] at h
  rw [inner_smul_right, inner_average hi, inner_average hi₁]
  change (∫ s, (gaussian t s : ℂ) * k s) = _ * ∫ s, ((s * gaussian t s : ℝ) : ℂ) * f s
  calc
    _ = -Complex.I * (Complex.I * ∫ s, (gaussian t s : ℂ) * k s) := by
      rw [← mul_assoc, neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_mul]
    _ = _ := by rw [h]; ring

private theorem heat_wave : SpectrumHeatWave.Stmt := by
  intro E _ _ _ F _ _ _ G P hG W hzero hadd hiso hcont hderiv t ht x γ
  have hγ : γ = gaussian t := rfl
  rw [hγ]
  let u := pair (x, (0 : F))
  have hcos := scalar_orbit_eq_cosine hG hzero hadd hiso hcont hderiv x
  have heven (s : ℝ) : (W (-s) u).fst = (W s u).fst := by
    change (fun t => (W t u).fst) (-s) = (fun t => (W t u).fst) s
    rw [hcos]
    have hc : cosine (-s) = cosine s := by
      funext r
      simp only [cosine, neg_mul, Real.cos_neg]
    change P (cosine (-s)) x = P (cosine s) x
    rw [hc]
  have hi : Integrable (fun s => (gaussian t s : ℂ) • W s u) :=
    integrable_orbit hiso hcont u (gaussian_continuous t) (gaussian_integrable ht)
  have hi₁ : Integrable (fun s => ((s * gaussian t s : ℝ) : ℂ) • W s u) :=
    integrable_orbit hiso hcont u (continuous_id.mul (gaussian_continuous t))
      (gaussian_moment_integrable ht)
  let A : WithLp 2 (E × F) := ∫ s, (gaussian t s : ℂ) • W s u
  let B : WithLp 2 (E × F) :=
    (-(Complex.I / (2 * t : ℝ))) • ∫ s, ((s * gaussian t s : ℝ) : ℂ) • W s u
  have hAfst : A.fst = heat P t x := by
    change (∫ s, (gaussian t s : ℂ) • W s u).fst = _
    rw [fst_average hi, scalar_average hG.calculus ht x]
    exact integral_congr_ae (.of_forall fun s =>
      congrArg ((gaussian t s : ℂ) • ·) (congrFun hcos s))
  have hA : pair (heat P t x, (0 : F)) = A := by
    rw [← hAfst, ← even_average_snd_eq_zero hG.graph hzero hadd hiso hderiv x t heven hi]
    rfl
  have hB : pair ((0 : E), B.snd) = B := by
    have hBfst : B.fst = 0 := by
      change (-(Complex.I / (2 * t : ℝ))) •
        (∫ s, ((s * gaussian t s : ℝ) : ℂ) • W s u).fst = 0
      rw [odd_average_fst_eq_zero x t heven hi₁, smul_zero]
    rw [← hBfst]
    rfl
  refine ⟨hi, hi₁, hA, B.snd, ?_, hB⟩
  apply mem_graph_of_pairing hG.graph
  intro a z ha
  have h := gaussian_pairing hzero hadd hiso hderiv u t hi hi₁ ha
  change ⟪pair (z, (0 : F)), A⟫_ℂ = ⟪pair ((0 : E), a), B⟫_ℂ at h
  rw [← hA, ← hB] at h
  simpa [WithLp.prod_inner_apply] using h

end SpectrumHeatWave

/-- Heat and its form derivative are the even and odd Gaussian wave averages. -/
theorem SpectrumHeatWave.proof : SpectrumHeatWave.Stmt := SpectrumHeatWave.heat_wave
end SigmaModel.Bg
