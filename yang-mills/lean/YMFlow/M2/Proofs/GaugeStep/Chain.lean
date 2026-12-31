module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# Calculus of order three (l.gauge, helper)

* The symmetry of `D^n f(x)` for `f` of class `C^n` at `x` (`iteratedFDeriv_comp_perm`), copied from M2
  `JetForm/Sym.lean` (read-only, not imported; itself from M1 `Lowest/Sym.lean`).
* `chain3`: the chain rule of order three,
  `D³(G∘P)(x)[c,a,b] = D³G[Pc,Pa,Pb] + D²G[P_{ca},Pb] + D²G[P_{cb},Pa] + D²G[Pc,P_{ab}] + DG[P_{cab}]`
  (`Pv = DP(x)v`, `P_{uv} = D²P(x)[u,v]`, `P_{cab} = D³P(x)[c,a,b]`), by differentiating the nested
  directional derivatives (`HasFDerivAt.clm_apply`).
-/

public section

namespace YMFlow.M2.Proofs.GaugeStep

open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The chain rule of order three -/

section Chain

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_three_apply' {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G)
    (y u v w : E) :
    iteratedFDeriv ℝ 3 f y ![u, v, w] = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y u v w := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

private theorem diff_fderiv_of_contDiffAt {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    {y : E} (h : ContDiffAt ℝ 3 f y) : DifferentiableAt ℝ (fderiv ℝ f) y :=
  (h.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)

private theorem diff_fderiv2_of_contDiffAt {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {y : E} (h : ContDiffAt ℝ 3 f y) : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) y :=
  ((h.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)

/-- The derivative of `y ↦ g(y) v` for `g` with values in the linear maps. -/
private theorem hasFDerivAt_apply_const {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : F → G →L[ℝ] H} {y : F} (hg : DifferentiableAt ℝ g y)
    (v : G) : HasFDerivAt (fun z => g z v) ((fderiv ℝ g y).flip v) y := by
  have h := hg.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  simpa using h

variable {G : E → ℝ} {P : F → E}

/-- The first nested derivative `y ↦ DG(Py)[DP(y)b]` and its derivative. -/
private theorem hasFDerivAt_q1 (hG : ContDiff ℝ 3 G) {y : F} (hP : ContDiffAt ℝ 3 P y) (b : F) :
    HasFDerivAt (fun z => fderiv ℝ G (P z) (fderiv ℝ P z b))
      ((fderiv ℝ G (P y)).comp ((fderiv ℝ (fderiv ℝ P) y).flip b) +
        ((fderiv ℝ (fderiv ℝ G) (P y)).comp (fderiv ℝ P y)).flip (fderiv ℝ P y b)) y := by
  have hGd : DifferentiableAt ℝ (fderiv ℝ G) (P y) := diff_fderiv_of_contDiffAt hG.contDiffAt
  have hc : HasFDerivAt (fun z => fderiv ℝ G (P z)) ((fderiv ℝ (fderiv ℝ G) (P y)).comp (fderiv ℝ P y)) y :=
    hGd.hasFDerivAt.comp y (hP.differentiableAt (by norm_num)).hasFDerivAt
  exact hc.clm_apply (hasFDerivAt_apply_const (diff_fderiv_of_contDiffAt hP) b)

/-- The second nested derivative `y ↦ D²G(Py)[DP a, DP b] + DG(Py)[D²P(y)[a,b]]`. -/
private noncomputable def q2f (G : E → ℝ) (P : F → E) (a b : F) (y : F) : ℝ :=
  fderiv ℝ (fderiv ℝ G) (P y) (fderiv ℝ P y a) (fderiv ℝ P y b) +
    fderiv ℝ G (P y) (fderiv ℝ (fderiv ℝ P) y a b)

private theorem fderiv_q1 (hG : ContDiff ℝ 3 G) {y : F} (hP : ContDiffAt ℝ 3 P y) (a b : F) :
    fderiv ℝ (fun z => fderiv ℝ G (P z) (fderiv ℝ P z b)) y a = q2f G P a b y := by
  rw [(hasFDerivAt_q1 hG hP b).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, q2f]
  ring

private theorem fderiv_q2f (hG : ContDiff ℝ 3 G) {x : F} (hP : ContDiffAt ℝ 3 P x) (c a b : F) :
    fderiv ℝ (q2f G P a b) x c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (P x) (fderiv ℝ P x c) (fderiv ℝ P x a) (fderiv ℝ P x b) +
      fderiv ℝ (fderiv ℝ G) (P x) (fderiv ℝ (fderiv ℝ P) x c a) (fderiv ℝ P x b) +
      fderiv ℝ (fderiv ℝ G) (P x) (fderiv ℝ P x a) (fderiv ℝ (fderiv ℝ P) x c b) +
      fderiv ℝ (fderiv ℝ G) (P x) (fderiv ℝ P x c) (fderiv ℝ (fderiv ℝ P) x a b) +
      fderiv ℝ G (P x) (fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x c a b) := by
  have hPd : HasFDerivAt P (fderiv ℝ P x) x := (hP.differentiableAt (by norm_num)).hasFDerivAt
  have hG2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ G)) (P x) := diff_fderiv2_of_contDiffAt hG.contDiffAt
  have hG1 : DifferentiableAt ℝ (fderiv ℝ G) (P x) := diff_fderiv_of_contDiffAt hG.contDiffAt
  have hc2 : HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ G) (P y))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (P x)).comp (fderiv ℝ P x)) x :=
    HasFDerivAt.comp (g := fderiv ℝ (fderiv ℝ G)) x hG2.hasFDerivAt hPd
  have hc1 : HasFDerivAt (fun y => fderiv ℝ G (P y)) ((fderiv ℝ (fderiv ℝ G) (P x)).comp (fderiv ℝ P x)) x :=
    HasFDerivAt.comp (g := fderiv ℝ G) x hG1.hasFDerivAt hPd
  have hpa := hasFDerivAt_apply_const (diff_fderiv_of_contDiffAt hP) a
  have hpb := hasFDerivAt_apply_const (diff_fderiv_of_contDiffAt hP) b
  have hP3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ P)) x := diff_fderiv2_of_contDiffAt hP
  have hpab : HasFDerivAt (fun z => fderiv ℝ (fderiv ℝ P) z a b)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x).flip a).flip b) x := by
    have h1 := hasFDerivAt_apply_const hP3 a
    exact h1.clm_apply (hasFDerivAt_const b x) |>.congr_fderiv (by ext; simp)
  have hT1 := (hc2.clm_apply hpa).clm_apply hpb
  have hT2 := hc1.clm_apply hpab
  have h := hT1.add hT2
  have h' : HasFDerivAt (q2f G P a b) _ x := h
  rw [h'.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

/-- **The chain rule of order three.** -/
theorem chain3 (hG : ContDiff ℝ 3 G) {x : F} (hP : ContDiffAt ℝ 3 P x) (c a b : F) :
    iteratedFDeriv ℝ 3 (G ∘ P) x ![c, a, b] =
      iteratedFDeriv ℝ 3 G (P x) ![fderiv ℝ P x c, fderiv ℝ P x a, fderiv ℝ P x b] +
      iteratedFDeriv ℝ 2 G (P x) ![iteratedFDeriv ℝ 2 P x ![c, a], fderiv ℝ P x b] +
      iteratedFDeriv ℝ 2 G (P x) ![iteratedFDeriv ℝ 2 P x ![c, b], fderiv ℝ P x a] +
      iteratedFDeriv ℝ 2 G (P x) ![fderiv ℝ P x c, iteratedFDeriv ℝ 2 P x ![a, b]] +
      fderiv ℝ G (P x) (iteratedFDeriv ℝ 3 P x ![c, a, b]) := by
  have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ 3 P y := hP.eventually (by simp)
  have hQ : ∀ y, ContDiffAt ℝ 3 P y → ContDiffAt ℝ 3 (G ∘ P) y := fun y hy =>
    hG.contDiffAt.comp y hy
  -- `D(G∘P)(y)[b]` near `x`
  have hq1 : ∀ y, ContDiffAt ℝ 3 P y → fderiv ℝ (G ∘ P) y b = fderiv ℝ G (P y) (fderiv ℝ P y b) := by
    intro y hy
    rw [fderiv_comp y (hG.contDiffAt.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))]
    rfl
  -- `D²(G∘P)(y)[a,b] = q2f y` near `x`
  have hq2 : ∀ y, (∀ᶠ z in nhds y, ContDiffAt ℝ 3 P z) → ContDiffAt ℝ 3 P y →
      iteratedFDeriv ℝ 2 (G ∘ P) y ![a, b] = q2f G P a b y := by
    intro y hy hy0
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← Lib.LatticeSym.fderiv_apply_const (diff_fderiv_of_contDiffAt (hQ y hy0)) b a, ← fderiv_q1 hG hy0 a b]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hy] with z hz
    exact hq1 z hz
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (G ∘ P)) x :=
    ((hQ x hP).iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Matrix.cons_val_zero]
  rw [← Lib.LatticeSym.fderiv_multi_apply hd2]
  have htail : (Fin.tail ![c, a, b] : Fin 2 → F) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [htail]
  have hloc : (fun y => iteratedFDeriv ℝ 2 (G ∘ P) y ![a, b]) =ᶠ[nhds x] q2f G P a b := by
    filter_upwards [hev.eventually_nhds] with y hy
    exact hq2 y hy hy.self_of_nhds
  rw [hloc.fderiv_eq, fderiv_q2f hG hP c a b]
  have hsym := (hG.contDiffAt (x := P x)).isSymmSndFDerivAt (n := 3) (by simp; norm_num)
  rw [iteratedFDeriv_three_apply', iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply, iteratedFDeriv_three_apply']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hsym.eq (fderiv ℝ P x a)]

end Chain

end YMFlow.M2.Proofs.GaugeStep
