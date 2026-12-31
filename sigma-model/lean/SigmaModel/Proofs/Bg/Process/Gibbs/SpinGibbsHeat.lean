module

public import SigmaModel.Statements.Bg.Process.Gibbs
import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
import SigmaModel.Proofs.Bg.Process.Gibbs.ProcessPerturbedAgreement
import SigmaModel.Proofs.Bg.Process.Dyson.Evolution
import SigmaModel.Proofs.Bg.Process.SpinPolynomial.SpinPolynomialHeat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# SpinGibbsHeat

Gibbs heat for the generator in Paper 1, L218–L226, used in the spin correlation
at L460–L462. This follows the polynomial and bounded perturbation route of the
semigroup.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace SigmaModel.Bg

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace SpinGibbsHeat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem rotDeriv_smooth {F : (ι → Amb n) → ℝ}
    (hF : ContDiff ℝ smoothOrder F) (x : ι) (A : Amb n →L[ℝ] Amb n) :
    ContDiff ℝ smoothOrder (rotDeriv x A F) := by
  unfold rotDeriv
  exact (hF.fderiv_right (m := smoothOrder) (by simp)).clm_apply (siteGenerator x A).contDiff

/-- the potential of the conjugated generator, L220-L226 -/
private def spinHeatPotential {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (V : (ι → Amb n) → ℝ) (v : ι → Amb n) : ℝ :=
  freeSpinGen V v / 2 - (∑ x, ∑ a : RotPlane n, (rotDeriv x (planeGenerator a) V v) ^ 2) / 4

private theorem rot_exp_mul {V h : (ι → Amb n) → ℝ} (hV : ContDiff ℝ smoothOrder V) (hh : ContDiff ℝ
    smoothOrder h) (x : ι) (A : Amb n →L[ℝ] Amb n) :
    rotDeriv x A (fun v => Real.exp (V v / 2) * h v) =
      fun q => Real.exp (V q / 2) * (rotDeriv x A h q + rotDeriv x A V q / 2 * h q) := by
  funext q
  have d1 := ((hV.differentiable (by simp)).differentiableAt (x := q)).hasFDerivAt
  have d2 := ((hh.differentiable (by simp)).differentiableAt (x := q)).hasFDerivAt
  have d3 := ((d1.mul_const (2⁻¹ : ℝ)).exp.mul d2).fderiv
  simp only [rotDeriv, div_eq_mul_inv]
  rw [show (fun v => Real.exp (V v * 2⁻¹) * h v) = (fun v => Real.exp (V v * 2⁻¹)) * h from rfl, d3]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem conjugation {V p : (ι → Amb n) → ℝ} (hV : ContDiff ℝ smoothOrder V) (hp : ContDiff ℝ
    smoothOrder p) (q : ι → Amb n) :
    spinDiffusionGen V (fun v => Real.exp (V v / 2) * p v) q =
      Real.exp (V q / 2) * (freeSpinGen p q + spinHeatPotential V q * p q) := by
  have hR : ∀ x (A : Amb n →L[ℝ] Amb n), rotDeriv x A (rotDeriv x A (fun v => Real.exp (V v / 2) * p
      v)) q -
      rotDeriv x A V q * rotDeriv x A (fun v => Real.exp (V v / 2) * p v) q =
      Real.exp (V q / 2) * (rotDeriv x A (rotDeriv x A p) q + (rotDeriv x A (rotDeriv x A V) q / 2 -
          (rotDeriv x A V q) ^ 2 / 4) * p q) := by
    intro x A
    have s1 := rotDeriv_smooth hp x A
    have s2 := rotDeriv_smooth hV x A
    have s3 : ContDiff ℝ smoothOrder fun v => rotDeriv x A p v + rotDeriv x A V v / 2 * p v :=
        s1.add ((s2.div_const 2).mul hp)
    rw [rot_exp_mul hV hp, rot_exp_mul hV s3]
    have e : rotDeriv x A (fun v => rotDeriv x A p v + rotDeriv x A V v / 2 * p v) q =
        rotDeriv x A (rotDeriv x A p) q + (rotDeriv x A (rotDeriv x A V) q / 2 * p q + rotDeriv x A
            V q / 2 * rotDeriv x A p q) := by
      have d1 := ((s1.differentiable (by simp)).differentiableAt (x := q)).hasFDerivAt
      have d2 := ((s2.differentiable (by simp)).differentiableAt (x := q)).hasFDerivAt
      have d3 := ((hp.differentiable (by simp)).differentiableAt (x := q)).hasFDerivAt
      have d4 := (d1.add ((d2.mul_const (2⁻¹ : ℝ)).mul d3)).fderiv
      rw [rotDeriv, show (fun v => rotDeriv x A p v + rotDeriv x A V v / 2 * p v) =
        rotDeriv x A p + (fun v => rotDeriv x A V v * 2⁻¹) * p from by
          funext v
          simp [div_eq_mul_inv], d4]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp only [rotDeriv]; ring
    beta_reduce; rw [e]; ring
  simp only [spinDiffusionGen, freeSpinGen, spinHeatPotential, ← Finset.sum_sub_distrib, hR, ←
      Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_div]

private theorem c0_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ≥0 → E →L[ℝ] E}
    (hA : IsProcessC0 E A)
    {f g : E} (h : HasProcessGenerator A f g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => A s.toNNReal f) (A t.toNNReal g) (Ici t) t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => s - t) 1 (Ici t) t := (hasDerivWithinAt_id t _).sub_const
      t
  have h2 : HasDerivWithinAt (fun r : ℝ => A r.toNNReal f) g (Ici 0) (t - t) := by
    rw [sub_self]
    exact h
  have h3 := HasDerivWithinAt.scomp (h := fun s : ℝ => s - t) (h' := 1) t h2 h1 (fun s hs =>
      sub_nonneg.mpr hs)
  have h4 := (A t.toNNReal).hasFDerivAt.comp_hasDerivWithinAt t h3
  rw [one_smul] at h4
  refine h4.congr (fun s hs => ?_) ?_
  · show A s.toNNReal f = A t.toNNReal (A (s - t).toNNReal f)
    have : s.toNNReal = t.toNNReal + (s - t).toNNReal := by
      rw [← Real.toNNReal_add ht (sub_nonneg.mpr hs)]; congr 1; ring
    rw [this, hA.add]; rfl
  · show A t.toNNReal f = A t.toNNReal (A (t - t).toNNReal f)
    rw [sub_self, Real.toNNReal_zero, hA.zero]; rfl

omit [DecidableEq ι] in
private theorem coordPoly_smooth (p : MvPolynomial (ι × Fin n) ℝ) : ContDiff ℝ smoothOrder
    (coordPoly p) := by
  unfold coordPoly
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have : ContDiff ℝ smoothOrder fun v : ι → Amb n => v i.1 i.2 := by fun_prop
    simpa using hp.mul this

/-- 1 - ⟨v_x, y⟩ -/
private def capPoly (x : ι) (y : Amb n) : MvPolynomial (ι × Fin n) ℝ := 1 - ∑ i, MvPolynomial.C (y
    i) * MvPolynomial.X (x, i)

omit [Fintype ι] [DecidableEq ι] in
private theorem capPoly_eval (x : ι) (y : Amb n) (v : ι → Amb n) : coordPoly (capPoly x y) v = 1 -
    inner ℝ y (v x) := by
  simp [coordPoly, capPoly, PiLp.inner_apply, mul_comm]

private theorem rot_cap (x x' : ι) (y : Amb n) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    rotDeriv x' A (coordPoly (capPoly x y)) v = if x' = x then -inner ℝ y (A (v x)) else 0 := by
  let L : (ι → Amb n) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.proj x)
  have h : coordPoly (capPoly x y) = fun v => 1 - L v := by funext v; rw [capPoly_eval]; rfl
  have hd : HasFDerivAt (fun v => 1 - L v) (-L) v := L.hasFDerivAt.const_sub 1
  rw [rotDeriv, h, hd.fderiv]
  show -(inner ℝ y ((Pi.single x' (A (v x')) : ι → Amb n) x)) = _
  split_ifs with hx
  · subst hx; simp
  · rw [Pi.single_eq_of_ne (Ne.symm hx)]; simp

private theorem rot_rot_cap (x x' : ι) (y : Amb n) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    rotDeriv x' A (rotDeriv x' A (coordPoly (capPoly x y))) v = if x' = x then -inner ℝ y (A (A (v
        x))) else 0 := by
  by_cases hx : x' = x
  · subst hx
    let L : (ι → Amb n) →L[ℝ] ℝ := (innerSL ℝ y).comp (A.comp (ContinuousLinearMap.proj x'))
    have h : rotDeriv x' A (coordPoly (capPoly x' y)) = fun v => -L v := by
      funext v
      rw [rot_cap, ite_eq_left rfl]
      rfl
    have hd : HasFDerivAt (fun v => -L v) (-L) v := L.hasFDerivAt.neg
    rw [h, rotDeriv, hd.fderiv, ite_eq_left rfl]
    show -(inner ℝ y (A ((Pi.single x' (A (v x')) : ι → Amb n) x'))) = _
    simp
  · have h : rotDeriv x' A (coordPoly (capPoly x y)) = fun _ => 0 := by
      funext v
      rw [rot_cap, ite_eq_right hx]
    rw [h, ite_eq_right hx, rotDeriv]; simp

private def capC (n : ℕ) : ℝ := ∑ a : RotPlane n, ‖planeGenerator a‖ * ‖planeGenerator a‖

private theorem gen_cap (x : ι) (y : Sph n) (q : Config ι n) : freeSpinGen (coordPoly (capPoly x (y
    : Amb n))) (ambientConfig q) ≤ capC n := by
  simp only [freeSpinGen, rot_rot_cap]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, capC]
  refine Finset.sum_le_sum fun a _ => ?_
  have hy : ‖(y : Amb n)‖ = 1 := by simp
  have hq : ‖(ambientConfig q x)‖ = 1 := by simp [ambientConfig]
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [hy, one_mul]
  refine ((planeGenerator a).le_opNorm _).trans ?_
  gcongr
  exact ((planeGenerator a).le_opNorm _).trans (by rw [hq, mul_one])

private theorem gen_cap_sq (x : ι) (y : Sph n) (q : Config ι n) :
    freeSpinGen (coordPoly (capPoly x (y : Amb n) * capPoly x (y : Amb n))) (ambientConfig q) ≤
      (2 * capC n + 4) * coordPoly (capPoly x (y : Amb n)) (ambientConfig q) := by
  set φ := coordPoly (capPoly x (y : Amb n)) with hφ
  have hs : ContDiff ℝ smoothOrder φ := coordPoly_smooth _
  have h1 : coordPoly (capPoly x (y : Amb n) * capPoly x (y : Amb n)) = fun v => φ v * φ v := by
    funext v
    simp [coordPoly, hφ]
  have hd : ∀ {G : (ι → Amb n) → ℝ} (_ : ContDiff ℝ smoothOrder G) v, HasFDerivAt G (fderiv ℝ G v) v
      :=
    fun h v => ((h.differentiable (by simp)).differentiableAt (x := v)).hasFDerivAt
  have hR : ∀ x' (A : Amb n →L[ℝ] Amb n), rotDeriv x' A (fun v => φ v * φ v) = fun v => 2 * (φ v *
      rotDeriv x' A φ v) := by
    intro x' A; funext v
    have e0 : fderiv ℝ (fun v => φ v * φ v) v = _ := ((hd hs v).mul (hd hs v)).fderiv
    rw [rotDeriv, e0]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, rotDeriv]; ring
  have hRR : ∀ x' (A : Amb n →L[ℝ] Amb n) v, rotDeriv x' A (rotDeriv x' A (fun v => φ v * φ v)) v =
      2 * (φ v * rotDeriv x' A (rotDeriv x' A φ) v) + 2 * (rotDeriv x' A φ v) ^ 2 := by
    intro x' A v
    have e0 : fderiv ℝ (fun v => 2 * (φ v * rotDeriv x' A φ v)) v = _ := (((hd hs v).mul (hd
        (rotDeriv_smooth hs x' A) v)).const_mul 2).fderiv
    rw [hR, rotDeriv, e0]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [rotDeriv]; ring
  have hy : ‖(y : Amb n)‖ = 1 := by simp
  have hq : ‖(q x : Amb n)‖ = 1 := by simp
  have hφ0 : 0 ≤ φ (ambientConfig q) := by
    rw [hφ, capPoly_eval]
    have := real_inner_le_norm (y : Amb n) (q x : Amb n)
    rw [hy, hq] at this
    show (0 : ℝ) ≤ 1 - inner ℝ (y : Amb n) (q x : Amb n)
    linarith
  have hΓ : (∑ x', ∑ a : RotPlane n, (rotDeriv x' (planeGenerator a) φ (ambientConfig q)) ^ 2) ≤ 2 *
      φ (ambientConfig q) := by
    simp only [hφ, rot_cap]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, neg_sq]
    have hSC : SphereCalculus.Stmt.{0} := SphereCalculus.proof
    have h := congrArg (fun w => inner ℝ (y : Amb n) w) ((hSC n (q x)).1 (y : Amb n))
    simp only [inner_sum, real_inner_smul_right, spinProj, inner_sub_right,
        real_inner_self_eq_norm_sq, hy] at h
    have e : (∑ a : RotPlane n, inner ℝ (y : Amb n) (planeGenerator a (ambientConfig q x)) ^ 2) =
        1 - inner ℝ (y : Amb n) (q x : Amb n) ^ 2 := by
      rw [real_inner_comm (y : Amb n) (q x : Amb n)] at h
      rw [show (1 : ℝ) - inner ℝ (y : Amb n) (q x : Amb n) ^ 2 = 1 ^ 2 - inner ℝ (y : Amb n) (q x :
          Amb n) * inner ℝ (y : Amb n) (q x : Amb n) by ring, ← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [real_inner_comm (y : Amb n)]; simp only [ambientConfig]; ring
    rw [e, capPoly_eval]
    show 1 - inner ℝ (y : Amb n) (q x : Amb n) ^ 2 ≤ 2 * (1 - inner ℝ (y : Amb n) (q x : Amb n))
    nlinarith [sq_nonneg (1 - inner ℝ (y : Amb n) (q x : Amb n) : ℝ)]
  rw [h1]
  have e : freeSpinGen (fun v => φ v * φ v) (ambientConfig q) = 2 * φ (ambientConfig q) *
      freeSpinGen φ (ambientConfig q) +
      2 * ∑ x', ∑ a : RotPlane n, (rotDeriv x' (planeGenerator a) φ (ambientConfig q)) ^ 2 := by
    simp only [freeSpinGen, hRR, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [e]
  have := gen_cap x y q
  have := mul_le_mul_of_nonneg_left this (mul_nonneg zero_le_two hφ0)
  linarith

private theorem capC_nonneg : 0 ≤ capC n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _



/-- second moment of the cap function under the free heat -/
private theorem free_cap (P : ℝ≥0 → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ)) (hP : IsProcessFeller
    P)
    (hgen : ∀ p : MvPolynomial (ι × Fin n) ℝ, ∃ g, (∀ v, coordPoly g v = freeSpinGen (coordPoly p)
        v) ∧
      HasProcessGenerator P (spinPoly p) (spinPoly g)) (x : ι) (y : Config ι n) (t : ℝ≥0) :
    P t (spinPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb n))) y ≤ (2 * capC n + 4) * capC
        n * (t : ℝ) ^ 2 := by
  have hC := capC_nonneg (n := n)
  have mono : ∀ (t : ℝ≥0) (f g : C(Config ι n, ℝ)), (∀ q, f q ≤ g q) → ∀ q, P t f q ≤ P t g q := by
    intro t f g h q
    have := hP.positive t (g - f) (fun q => sub_nonneg.mpr (h q)) q
    rw [map_sub] at this; exact sub_nonneg.mp this
  have hconst : ∀ (t : ℝ≥0) (c : ℝ), P t (c • 1) = c • 1 := fun t c => by rw [map_smul, hP.constant]
  let ev : C(Config ι n, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
  have hself : inner ℝ (y x : Amb n) (y x : Amb n) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq]; simp
  obtain ⟨g1, h1, h1'⟩ := hgen (capPoly x (y x : Amb n))
  obtain ⟨g2, h2, h2'⟩ := hgen (capPoly x (y x : Amb n) * capPoly x (y x : Amb n))
  have cont : ∀ f : C(Config ι n, ℝ), Continuous fun s : ℝ => P s.toNNReal f y := fun f =>
    ev.continuous.comp ((hP.c0.continuous f).comp continuous_real_toNNReal)
  have u1 : ∀ t : ℝ, 0 ≤ t → P t.toNNReal (spinPoly (capPoly x (y x : Amb n))) y ≤ capC n * t := by
    intro t ht
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := fun s => P s.toNNReal
        (spinPoly (capPoly x (y x : Amb n))) y)
      (f' := fun s => P s.toNNReal (spinPoly g1) y) (B := fun s => capC n * s) (B' := fun _ => capC
          n) (cont _).continuousOn
      (fun s hs => ev.hasFDerivAt.comp_hasDerivWithinAt s (c0_deriv hP.c0 h1' hs.1)) ?_ (by
          fun_prop)
      (fun s _ => by simpa using ((hasDerivAt_id s).const_mul (capC n)).hasDerivWithinAt) (fun s
          _ => ?_) ⟨ht, le_rfl⟩
    · rw [Real.toNNReal_zero, hP.c0.zero]
      show coordPoly _ (ambientConfig y) ≤ _
      rw [capPoly_eval]; simp only [ambientConfig, hself]; simp
    · have := mono s.toNNReal (spinPoly g1) (capC n • 1) (fun q => ?_) y
      · rw [hconst] at this; simpa using this
      · show coordPoly g1 (ambientConfig q) ≤ capC n • 1
        rw [h1]; simpa using gen_cap x (y x) q
  have u2 : ∀ t : ℝ, 0 ≤ t → P t.toNNReal (spinPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb
      n))) y ≤ (2 * capC n + 4) * capC n * t ^ 2 := by
    intro t ht
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := fun s => P s.toNNReal (spinPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb n))) y)
      (f' := fun s => P s.toNNReal (spinPoly g2) y) (B := fun s => (2 * capC n + 4) * capC n * s ^
          2) (B' := fun s => (2 * capC n + 4) * capC n * (2 * s))
      (cont _).continuousOn
      (fun s hs => ev.hasFDerivAt.comp_hasDerivWithinAt s (c0_deriv hP.c0 h2' hs.1)) ?_ (by
          fun_prop)
      (fun s _ => by simpa using ((hasDerivAt_pow 2 s).const_mul ((2 * capC n + 4) * capC
          n)).hasDerivWithinAt) (fun s hs => ?_) ⟨ht, le_rfl⟩
    · rw [Real.toNNReal_zero, hP.c0.zero]
      show coordPoly _ (ambientConfig y) ≤ _
      have : coordPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb n)) (ambientConfig y) =
        coordPoly (capPoly x (y x : Amb n)) (ambientConfig y) * coordPoly (capPoly x (y x : Amb n))
            (ambientConfig y) := by
          simp [coordPoly]
      rw [this, capPoly_eval]; simp only [ambientConfig, hself]; simp
    · have := mono s.toNNReal (spinPoly g2) ((2 * capC n + 4) • spinPoly (capPoly x (y x : Amb n)))
        (fun q => ?_) y
      · rw [map_smul] at this
        refine this.trans ?_
        have h3 := mul_le_mul_of_nonneg_left (u1 s hs.1) (by positivity : 0 ≤ 2 * capC n + 4)
        refine h3.trans ?_
        have : 0 ≤ (2 * capC n + 4) * capC n * s := mul_nonneg (by positivity) hs.1
        linarith
      · show coordPoly g2 (ambientConfig q) ≤ (2 * capC n + 4) * coordPoly _ (ambientConfig q)
        rw [h2]; exact gen_cap_sq x (y x) q
  simpa using u2 t t.2

omit [DecidableEq ι] in
private theorem fourth_le (y q : Config ι n) : processFourthTest y q ≤
    ∑ x, 4 * spinPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb n)) q := by
  have hx : ∀ x, 4 * spinPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb n)) q = dist (q x) (y
      x) ^ 4 := by
    intro x
    have e : spinPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb n)) q = (1 - inner ℝ (y x :
        Amb n) (q x : Amb n)) ^ 2 := by
      show coordPoly _ (ambientConfig q) = _
      have : coordPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb n)) (ambientConfig q) =
        coordPoly (capPoly x (y x : Amb n)) (ambientConfig q) * coordPoly (capPoly x (y x : Amb n))
            (ambientConfig q) := by
          simp [coordPoly]
      rw [this, capPoly_eval]; simp only [ambientConfig]; ring
    have h1 : ‖(q x : Amb n)‖ = 1 := by simp
    have h2 : ‖(y x : Amb n)‖ = 1 := by simp
    have d : dist (q x) (y x) ^ 2 = 2 * (1 - inner ℝ (y x : Amb n) (q x : Amb n)) := by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, h1, h2, real_inner_comm]; ring
    rw [e, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, d]; ring
  simp only [hx]
  set S := ∑ x, dist (q x) (y x) ^ 4 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => pow_nonneg dist_nonneg 4
  have h4 : (S ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 = S := Real.rpow_inv_natCast_pow hS0 (by norm_num)
  have : dist q y ≤ S ^ ((4 : ℕ) : ℝ)⁻¹ := by
    refine (dist_pi_le_iff (Real.rpow_nonneg hS0 _)).mpr fun x => ?_
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.rpow_nonneg hS0 _) ?_
    rw [h4]
    exact Finset.single_le_sum (f := fun x => dist (q x) (y x) ^ 4) (fun _ _ => pow_nonneg
        dist_nonneg 4) (Finset.mem_univ x)
  calc processFourthTest y q = dist q y ^ 4 := rfl
    _ ≤ (S ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 := by gcongr
    _ = S := h4

/-- fourth moment of the free heat -/
private theorem free_fourth (P : ℝ≥0 → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ)) (hP :
    IsProcessFeller P)
    (hgen : ∀ p : MvPolynomial (ι × Fin n) ℝ, ∃ g, (∀ v, coordPoly g v = freeSpinGen (coordPoly p)
        v) ∧
      HasProcessGenerator P (spinPoly p) (spinPoly g)) (t : ℝ≥0) (y : Config ι n) :
    P t (processFourthTest y) y ≤ (Fintype.card ι * (4 * ((2 * capC n + 4) * capC n))) * (t : ℝ) ^
        2 := by
  have h := hP.positive t ((∑ x, (4 : ℝ) • spinPoly (capPoly x (y x : Amb n) * capPoly x (y x : Amb
      n))) - processFourthTest y)
    (fun q => by
      have := fourth_le y q
      simpa [ContinuousMap.sub_apply, ContinuousMap.sum_apply] using this) y
  rw [map_sub, map_sum] at h
  have h' := sub_nonneg.mp h
  refine h'.trans ?_
  rw [ContinuousMap.sum_apply, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  have := free_cap P hP hgen x y t
  linarith

omit [DecidableEq ι] in
private theorem continuousToL2_ae (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (f : C(Config ι n, ℝ)) : continuousToL2 μ f =ᵐ[μ] fun q => (f q : ℂ) := by
  have h1 := Complex.ofRealCLM.coeFn_compLp (ContinuousMap.toLp (E := ℝ) 2 μ ℝ f)
  have h2 := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ f
  filter_upwards [h1, h2] with q h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_ambientConfig : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

/-- polynomials on the spins as an algebra homomorphism -/
private def polyHom : MvPolynomial (ι × Fin n) ℝ →ₐ[ℝ] C(Config ι n, ℝ) :=
  MvPolynomial.aeval fun xi => ⟨fun q => (q xi.1 : Amb n) xi.2, by fun_prop⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem polyHom_eq (p : MvPolynomial (ι × Fin n) ℝ) : polyHom p = spinPoly p := by
  ext q
  show _ = coordPoly p (ambientConfig q)
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyHom, coordPoly]
  | add p r hp hr => simp only [map_add, ContinuousMap.add_apply, hp, hr, coordPoly]
  | mul_X p i hp =>
    rw [map_mul, ContinuousMap.mul_apply, hp]; simp [coordPoly, polyHom, ambientConfig]

omit [Fintype ι] [DecidableEq ι] in
private theorem poly_dense : Dense ((polyHom (ι := ι) (n := n)).range.toSubmodule : Set C(Config ι
    n, ℝ)) := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (polyHom (ι := ι)
      (n := n)).range (by
    intro q r hqr
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hqr
    have : ∃ i, (q x : Amb n) i ≠ (r x : Amb n) i := by
      by_contra hc; push Not at hc
      exact hx (Subtype.ext (by ext i; exact hc i))
    obtain ⟨i, hi⟩ := this
    refine ⟨_, ⟨polyHom (MvPolynomial.X (x, i)), ⟨_, rfl⟩, rfl⟩, ?_⟩
    simpa [polyHom] using hi)
  have h2 : closure ((polyHom (ι := ι) (n := n)).range : Set C(Config ι n, ℝ)) = univ := by
    rw [← Subalgebra.topologicalClosure_coe, h]; rfl
  exact dense_iff_closure_eq.mpr h2

omit [DecidableEq ι] in
private theorem productUnif_openPos (hn : 0 < n) : (productUnif ι n).IsOpenPosMeasure := by
  have h1 : (sphUnif n).IsOpenPosMeasure := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let : Nontrivial (Amb n) := inferInstance
    unfold sphUnif SigmaModel.normalize
    refine ⟨fun U hU hne => ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hU.measure_ne_zero _ hne)
  let := isProbabilityMeasure_sphUnif hn
  unfold productUnif; infer_instance

omit [DecidableEq ι] in
private theorem ac_energy (V : (ι → Amb n) → ℝ) (hV : Continuous V) [IsProbabilityMeasure
    (spinEnergyLaw (ι := ι) V)] :
    productUnif ι n ≪ spinEnergyLaw V := by
  have hm : Measurable fun q : Config ι n => ENNReal.ofReal (Real.exp (-V (ambientConfig q))) := by
    have := (hV.comp (continuous_ambientConfig (ι := ι) (n := n))).measurable
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp this.neg)
  have h1 : productUnif ι n ≪ (productUnif ι n).withDensity fun q => ENNReal.ofReal (Real.exp (-V
      (ambientConfig q))) :=
    withDensity_absolutelyContinuous' hm.aemeasurable (Filter.Eventually.of_forall fun q => by simp
        [Real.exp_pos])
  refine h1.trans ?_
  unfold spinEnergyLaw SigmaModel.normalize
  refine Measure.absolutelyContinuous_smul fun hc => ?_
  have hp : (spinEnergyLaw (ι := ι) V) univ = 1 := measure_univ
  rw [spinEnergyLaw, SigmaModel.normalize, hc] at hp
  simp at hp

omit [DecidableEq ι] in
/-- The embedding of continuous tests into Gibbs L² is injective. -/
private theorem continuousToL2_injective (hn : 0 < n) (V : (ι → Amb n) → ℝ) (hV : Continuous V)
    [IsProbabilityMeasure (spinEnergyLaw (ι := ι) V)]
    {f g : C(Config ι n, ℝ)} (h : continuousToL2 (spinEnergyLaw V) f = continuousToL2 (spinEnergyLaw
        V) g) : f = g := by
  have h1 : (fun q => ((f q : ℝ) : ℂ)) =ᵐ[spinEnergyLaw V] fun q => ((g q : ℝ) : ℂ) :=
    (continuousToL2_ae _ f).symm.trans ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2
        (spinEnergyLaw V) => (z : Config ι n → ℂ)) h)).trans (continuousToL2_ae _ g))
  have h2 : (f : Config ι n → ℝ) =ᵐ[productUnif ι n] g := by
    filter_upwards [(ac_energy V hV).ae_le h1] with q hq using Complex.ofReal_injective hq
  let := productUnif_openPos (ι := ι) hn
  exact DFunLike.coe_injective ((Continuous.ae_eq_iff_eq _ f.continuous g.continuous).mp h2)

local notation "Tests" => C(Config ι n, ℝ)
local notation "Evolution" => ℝ≥0 → Tests →L[ℝ] Tests

omit [Fintype ι] [DecidableEq ι] in
private theorem positive_monotone {t : ℝ≥0} {P : Evolution}
    (hP : ∀ f : Tests, (∀ q, 0 ≤ f q) → ∀ q, 0 ≤ P t f q)
    {f g : Tests} (hfg : ∀ q, f q ≤ g q) (q : Config ι n) : P t f q ≤ P t g q := by
  have h := hP (g - f) (fun x => sub_nonneg.mpr (hfg x)) q
  rw [map_sub] at h
  exact sub_nonneg.mp h

private theorem gibbs_fourth {P Q P0 : Evolution} (hP : IsProcessFeller P)
    (hP0 : IsProcessFeller P0)
    (hgen0 : ∀ p : MvPolynomial (ι × Fin n) ℝ, ∃ g,
      (∀ v, coordPoly g v = freeSpinGen (coordPoly p) v) ∧
      HasProcessGenerator P0 (spinPoly p) (spinPoly g))
    (W a b : Tests) {c : ℝ} (hc0 : 0 ≤ c) (ha0 : ∀ q, 0 < a q) (hb0 : ∀ q, 0 < b q)
    (hPf : ∀ t f, P t f = Real.exp (-(c * t)) • (a * Q t (b * f)))
    (hQpos : ∀ t (f : Tests), (∀ q, 0 ≤ f q) → ∀ q, 0 ≤ Q t f q)
    (hDom : ∀ (f : Tests), (∀ q, 0 ≤ f q) → ∀ (h : ℝ≥0) q,
      Q h f q ≤ Real.exp (‖W‖ * h) * P0 h f q) :
    ∃ M : ℝ≥0, ∀ h q, P h (processFourthTest q) q ≤ (M : ℝ) * (h : ℝ) ^ 2 := by
  let C4 : ℝ := Fintype.card ι * (4 * ((2 * capC n + 4) * capC n))
  have hC40 : 0 ≤ C4 := by have := capC_nonneg (n := n); positivity
  have hbd : ∀ (y q : Config ι n), processFourthTest y q ≤ 16 := by
    intro y q
    have hd : dist q y ≤ 2 := by
      refine (dist_pi_le_iff zero_le_two).mpr fun x => ?_
      rw [Subtype.dist_eq, dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      simp; norm_num
    calc processFourthTest y q = dist q y ^ 4 := rfl
      _ ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  let M : ℝ := 16 + ‖a‖ * (‖b‖ * (Real.exp ‖W‖ * C4))
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M.toNNReal, fun h y => ?_⟩
  rw [Real.coe_toNNReal _ hM0]
  have h4pos : ∀ q, 0 ≤ processFourthTest y q := fun q => pow_nonneg dist_nonneg 4
  rcases le_total (h : ℝ) 1 with h1 | h1
  · have s1 : Q h (b * processFourthTest y) y ≤ ‖b‖ * Q h (processFourthTest y) y := by
      have := hQpos h (‖b‖ • processFourthTest y - b * processFourthTest y) (fun q => by
        show 0 ≤ ‖b‖ * processFourthTest y q - b q * processFourthTest y q
        rw [← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (b.norm_coe_le_norm q))) (h4pos q))
            y
      rw [map_sub, map_smul] at this; exact sub_nonneg.mp this
    have s2 := hDom (processFourthTest y) h4pos h y
    have s3 := free_fourth P0 hP0 hgen0 h y
    have s4 : Q h (processFourthTest y) y ≤ Real.exp ‖W‖ * (C4 * (h : ℝ) ^ 2) := by
      refine s2.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) s3 (hP0.positive _ _ h4pos _)
          (Real.exp_pos _).le)
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    have s5 : 0 ≤ Q h (b * processFourthTest y) y := hQpos h _ (fun q => mul_nonneg (hb0 q).le
        (h4pos q)) y
    calc
      P h (processFourthTest y) y =
          Real.exp (-(c * h)) * (a y * Q h (b * processFourthTest y) y) := by
        rw [hPf]
        rfl
      _ ≤ 1 * (‖a‖ * (‖b‖ * (Real.exp ‖W‖ * (C4 * (h : ℝ) ^ 2)))) := by
          refine mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc0 h.coe_nonneg)))
              ?_ (mul_nonneg (ha0 y).le s5) zero_le_one
          refine mul_le_mul ((le_abs_self _).trans (a.norm_coe_le_norm y)) (s1.trans (by gcongr)) s5
              (norm_nonneg _)
      _ ≤ M * (h : ℝ) ^ 2 := by
          have : 0 ≤ 16 * (h : ℝ) ^ 2 := by positivity
          simp only [M]; linarith
  · have := positive_monotone (hP.positive h) (f := processFourthTest y)
      (g := (16 : ℝ) • 1) (fun q => by simpa using hbd y q) y
    rw [map_smul, hP.constant] at this
    have t1 : P h (processFourthTest y) y ≤ 16 := by simpa using this
    have t2 : 16 ≤ M := le_add_of_nonneg_right (by positivity)
    have t3 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ h1
    exact t1.trans (t2.trans (le_mul_of_one_le_right hM0 t3))

private theorem fixed_of_zero_generator {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ℝ≥0 → Y →L[ℝ] Y} (hH : IsProcessC0 Y H) (hH1 : ∀ t, ‖H t‖ ≤ 1)
    {y : Y} (hz : HasProcessGenerator H y 0) (t : ℝ≥0) : H t y = y := by
  let I : ℝ≥0 → ℝ →L[ℝ] ℝ := fun _ => 1
  have hI : IsProcessC0 ℝ I := ⟨rfl, fun _ _ => by simp [I], fun _ => continuous_const⟩
  have hgen : ∀ r : ℝ, HasProcessGenerator I r 0 := fun r => hasDerivWithinAt_const _ _ _
  have h := ProcessPerturbedAgreement.proof I I H (ContinuousLinearMap.toSpanSingleton ℝ y)
    0 0 ⊤ le_rfl hI hI hH (fun _ => ContinuousLinearMap.norm_id_le)
    (fun s => ⟨by simp [I], by simpa using hH1 s⟩) (by simp) (fun _ _ _ => trivial)
    (fun r _ => ⟨0, hgen r, by simpa using hgen r, by
      have := hz.const_smul r
      simp only [smul_zero] at this
      simpa [HasProcessGenerator, ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_def]
        using this⟩) t (1 : ℝ)
  simpa [I] using h

end SpinGibbsHeat

open SpinGibbsHeat in
theorem SpinGibbsHeat.proof : SpinGibbsHeat.Stmt := by
  intro ι _ _ _ _ n hn V hV μ _ hμ H hH hH1 hHgen
  subst hμ
  have hSP : SpinPolynomialHeat.Stmt := SpinPolynomialHeat.proof
  have hD : ProcessDyson.Stmt.{0} := ProcessDyson.proof
  have hDom : ProcessDysonDomination.Stmt.{0} := ProcessDysonDomination.proof
  obtain ⟨P0, hP0, hpoly⟩ := hSP (ι := ι) n
  have hgen0 : ∀ p : MvPolynomial (ι × Fin n) ℝ, ∃ g, (∀ v, coordPoly g v = freeSpinGen (coordPoly
      p) v) ∧
      HasProcessGenerator P0 (spinPoly p) (spinPoly g) := by
    intro p
    obtain ⟨q, q0, hq, hq'⟩ := hpoly p
    obtain ⟨-, g, hg, hd⟩ := hq' 0
    refine ⟨g, by rwa [q0] at hg, hd.hasDerivWithinAt.congr (fun s hs => ?_) ?_⟩
    · rw [hq, Real.coe_toNNReal s hs]
    · rw [hq, Real.coe_toNNReal 0 le_rfl]
  -- the potential, shifted to be nonnegative
  have hWs : ContDiff ℝ smoothOrder (spinHeatPotential V) := by
    unfold spinHeatPotential freeSpinGen
    refine ContDiff.sub (ContDiff.div_const (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_) 2)
      (ContDiff.div_const (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_) 4)
    · exact rotDeriv_smooth (rotDeriv_smooth hV x _) x _
    · exact (rotDeriv_smooth hV x _).pow 2
  let W0 : C(Config ι n, ℝ) := onSpins (spinHeatPotential V) hWs.continuous
  let c := ‖W0‖
  have hc0 : 0 ≤ c := norm_nonneg _
  let W : C(Config ι n, ℝ) := W0 + c • 1
  have hWpos : ∀ x, 0 ≤ W x := by
    intro x
    have := (abs_le.mp (W0.norm_coe_le_norm x)).1
    show 0 ≤ W0 x + c * 1
    linarith
  obtain ⟨hterm, Q, hQ, hsum, hQpos, hQgen⟩ := hD P0 W hP0
  have hQnorm : ∀ t : ℝ≥0, ‖Q t‖ ≤ Real.exp (‖W‖ * t) := by
    intro t
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f => ?_
    have hs : HasSum (fun j : ℕ => ‖f‖ * (‖W‖ * (t : ℝ)) ^ j / j.factorial) (Real.exp (‖W‖ * t) *
        ‖f‖) := by
      have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (‖W‖ * (t : ℝ))).mul_left ‖f‖
      rw [← Real.exp_eq_exp_ℝ, mul_comm ‖f‖] at this
      simpa [mul_div_assoc] using this
    exact (hsum f t).norm_le_of_bounded hs fun j => (hterm f j).2 t
  -- conjugating weights
  let a : C(Config ι n, ℝ) := onSpins (fun v => Real.exp (V v / 2)) ((hV.div_const
      2).exp).continuous
  let b : C(Config ι n, ℝ) := onSpins (fun v => Real.exp (-V v / 2)) ((hV.neg.div_const
      2).exp).continuous
  have hab : a * b = 1 := by
    ext q
    show Real.exp (V (ambientConfig q) / 2) * Real.exp (-V (ambientConfig q) / 2) = 1
    rw [← Real.exp_add]; simp [neg_div]
  have hba : b * a = 1 := by rw [mul_comm]; exact hab
  have ha0 : ∀ q, 0 < a q := fun q => Real.exp_pos _
  have hb0 : ∀ q, 0 < b q := fun q => Real.exp_pos _
  let μ : Measure (Config ι n) := spinEnergyLaw V
  let J := continuousToL2 μ
  let mulL : C(Config ι n, ℝ) → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ) := fun g =>
      ContinuousLinearMap.mul ℝ _ g
  let H' : ℝ≥0 → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ := fun t => Real.exp (c * t) • H t
  have hH' : IsProcessC0 (Lp ℂ 2 μ) H' := by
    refine ⟨?_, fun s t => ?_, fun f => ?_⟩
    · show Real.exp (c * (0 : ℝ≥0)) • H 0 = 1
      rw [hH.zero, NNReal.coe_zero, mul_zero, Real.exp_zero, one_smul]
    · ext1 f
      show Real.exp (c * (s + t : ℝ≥0)) • H (s + t) f = Real.exp (c * s) • H s (Real.exp (c * t) • H
          t f)
      rw [hH.add, map_smul, smul_smul, ← Real.exp_add, NNReal.coe_add, mul_add]; rfl
    · show Continuous fun t : ℝ≥0 => Real.exp (c * t) • H t f
      have := hH.continuous f
      fun_prop
  -- identification
  have hA : ∀ (t : ℝ≥0) f, Real.exp (c * t) • H t (J (a * f)) = J (a * Q t f) := by
    refine ProcessPerturbedAgreement.proof P0 Q H' ((J).comp (mulL a)) (mulL W) (‖W‖ + c) (polyHom
        (ι := ι) (n := n)).range.toSubmodule
      (by positivity) hP0.c0 hQ hH' hP0.contractive (fun t => ⟨?_, ?_⟩) poly_dense ?_ ?_
    · refine (hQnorm t).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) t.2
    · show ‖Real.exp (c * t) • H t‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (hH1 t)).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg W]) t.2
    · rintro t _ ⟨p, rfl⟩
      obtain ⟨q, -, hq, -⟩ := hpoly p
      refine ⟨q t, ?_⟩
      show polyHom (q t) = P0 t (polyHom p)
      rw [polyHom_eq, polyHom_eq, hq]
    · rintro f ⟨p, hp⟩
      obtain rfl : f = spinPoly p := hp.symm.trans (polyHom_eq p)
      obtain ⟨g, hg, hg'⟩ := hgen0 p
      refine ⟨spinPoly g, hg', hQgen _ _ hg', ?_⟩
      have hF : ContDiff ℝ smoothOrder fun v => Real.exp (V v / 2) * coordPoly p v := ((hV.div_const
          2).exp).mul (coordPoly_smooth p)
      have k1 := hHgen _ hF (a * (spinPoly g + W0 * spinPoly p)) (fun q => by
        rw [conjugation hV (coordPoly_smooth p)]
        show Real.exp (V (ambientConfig q) / 2) * (coordPoly g (ambientConfig q) + _) = _
        rw [hg]
        rfl)
      have k2 : HasDerivWithinAt (fun s : ℝ => Real.exp (c * s)) c (Ici 0) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul c).exp).hasDerivWithinAt (s := Ici 0)
        simpa using this
      have k3 := k2.smul k1
      have e0 : H (0 : ℝ).toNNReal (J (a * spinPoly p)) = J (a * spinPoly p) := by
        rw [Real.toNNReal_zero, hH.zero]
        rfl
      have e1 : (J).comp (mulL a) (spinPoly g + mulL W (spinPoly p)) =
          J (a * (spinPoly g + W0 * spinPoly p)) + c • J (a * spinPoly p) := by
        show J (a * (spinPoly g + (W0 + c • 1) * spinPoly p)) = _
        rw [← map_smul, ← map_add]; congr 1
        rw [add_mul, smul_mul_assoc, one_mul, mul_add, mul_add, mul_add, mul_smul_comm, add_assoc]
      rw [e1]
      refine (k3.congr_deriv ?_).congr (fun s hs => ?_) ?_
      · rw [mul_zero, Real.exp_zero, one_smul]
        exact congrArg (fun z => _ + c • z) e0
      · show Real.exp (c * (s.toNNReal : ℝ)) • H s.toNNReal _ = _
        rw [Real.coe_toNNReal s hs]; rfl
      · show Real.exp (c * ((0 : ℝ).toNNReal : ℝ)) • H (0 : ℝ).toNNReal _ = _
        rw [Real.coe_toNNReal 0 le_rfl]; rfl
  -- the semigroup
  let P : ℝ≥0 → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ) :=
    fun t => Real.exp (-(c * t)) • ((mulL a).comp ((Q t).comp (mulL b)))
  have hPf : ∀ t f, P t f = Real.exp (-(c * t)) • (a * Q t (b * f)) := fun t f => rfl
  have hHP : ∀ t f, H t (J f) = J (P t f) := by
    intro t f
    have := hA t (b * f)
    rw [← mul_assoc, hab, one_mul] at this
    rw [hPf, map_smul, ← this, smul_smul, ← Real.exp_add]; simp
  have hPpos : ∀ t f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P t f x := by
    intro t f hf x
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (ha0 x).le (hQpos hWpos t (b * f) (fun y =>
        mul_nonneg (hb0 y).le (hf y)) x))
  have hP1 : ∀ t, P t 1 = 1 := by
    intro t
    refine continuousToL2_injective hn V hV.continuous ?_
    rw [← hHP]
    have hz : HasProcessGenerator H (J 1) 0 := by
      have := hHgen (fun _ => 1) contDiff_const 0 (fun q => by
        have : ∀ x (A : Amb n →L[ℝ] Amb n), rotDeriv x A (fun _ : ι → Amb n => (1 : ℝ)) = fun _ =>
            0 := by
          intro x A; funext v; simp [rotDeriv]
        have h0 : ∀ x (A : Amb n →L[ℝ] Amb n), rotDeriv x A (fun _ : ι → Amb n => (0 : ℝ)) = fun
            _ => 0 := by
          intro x A; funext v; simp [rotDeriv]
        simp [spinDiffusionGen, freeSpinGen, this, h0])
      rwa [map_zero] at this
    exact fixed_of_zero_generator hH hH1 hz t
  have hPc : ∀ t (r : ℝ), P t (r • 1) = r • 1 := fun t r => by rw [map_smul, hP1]
  have hPcontr : ∀ t, ‖P t‖ ≤ 1 := by
    intro t
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun q => abs_le.mpr ⟨?_, ?_⟩
    · have := positive_monotone (hPpos t) (f := (-‖f‖) • 1) (g := f)
        (fun x => by simpa using (abs_le.mp (f.norm_coe_le_norm x)).1) q
      rw [hPc] at this
      simpa using this
    · have := positive_monotone (hPpos t) (f := f) (g := ‖f‖ • 1)
        (fun x => by simpa using (abs_le.mp (f.norm_coe_le_norm x)).2) q
      rw [hPc] at this; simpa using this
  have hF : IsProcessFeller P := by
    refine ⟨⟨?_, fun s t => ?_, fun f => ?_⟩, hPcontr, hPpos, hP1⟩
    · ext1 f
      rw [hPf, hQ.zero, NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_smul]
      show a * (b * f) = f
      rw [← mul_assoc, hab, one_mul]
    · ext1 f
      show P (s + t) f = P s (P t f)
      rw [hPf, hPf, hPf, hQ.add, mul_smul_comm, map_smul, mul_smul_comm, smul_smul, ← Real.exp_add,
          ← mul_assoc b a, hba, one_mul]
      congr 2; push_cast; ring
    · simp only [hPf]
      have h1 := hQ.continuous (b * f)
      have h2 : Continuous fun t : ℝ≥0 => a * Q t (b * f) := continuous_const.mul h1
      have h3 : Continuous fun t : ℝ≥0 => Real.exp (-(c * t)) := by fun_prop
      exact h3.smul h2
  exact ⟨P, hF, gibbs_fourth hF hP0 hgen0 W a b hc0 ha0 hb0 hPf (hQpos hWpos)
    (hDom P0 Q W hP0 hsum), hHP⟩

end

end SigmaModel.Bg
