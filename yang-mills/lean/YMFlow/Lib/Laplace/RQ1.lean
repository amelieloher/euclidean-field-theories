module

public import YMFlow.Lib.Taylor.RQ1
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# x.reproduction, helper: the Hadamard quotient of the phase

For a smooth `φ(y, B)` and a smooth `c(B)`, `Ψ(B,s,z) = ∫₀¹ (1-t) D²_yφ(c(B) + tsz, B)[z,z] dt`:
`s²Ψ = φ(c + sz) - φ(c) - s D_yφ(c)[z]` (Taylor with integral remainder), `Ψ` is smooth in `(B,s,z)`, even in
`(s,z)`, `Ψ(B,0,z) = ½D²φ(c)[z,z]`, bounded below by the Hessian, and its derivatives in `(B,s)` grow at most
like `(1+‖z‖)^(k+2)` on bounded sets of `B` and `sz`.

Taken from `YMFlow.M3.Proofs.Reproduction.Hadamard`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace YMFlow.Lib.Laplace

open YMFlow.Lib.Taylor (contDiff_integral_unit iteratedFDeriv_integral_unit)

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The partial derivative of `φ` in the first variable. -/
def pd1 (φ : E × P → ℝ) (x : E × P) : E →L[ℝ] ℝ :=
  (fderiv ℝ φ x).comp (ContinuousLinearMap.inl ℝ E P)

/-- The second partial derivative of `φ` in the first variable. -/
def pd2 (φ : E × P → ℝ) (x : E × P) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (pd1 φ) x).comp (ContinuousLinearMap.inl ℝ E P)

/-- **The Hadamard quotient** `Ψ(B,s,z) = ∫₀¹ (1-t) D²φ(c(B) + tsz, B)[z,z] dt`. -/
def hadQ (φ : E × P → ℝ) (c : P → E) (q : P × ℝ × E) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * pd2 φ (c q.1 + (t * q.2.1) • q.2.2, q.1) q.2.2 q.2.2

section Smooth

variable {φ : E × P → ℝ}

theorem contDiff_comp_inl {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E × P → (E × P) →L[ℝ] Y} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (g x).comp (ContinuousLinearMap.inl ℝ E P)) :=
  ((ContinuousLinearMap.compL ℝ E (E × P) Y).flip (ContinuousLinearMap.inl ℝ E P)).contDiff.comp hg

theorem contDiff_pd1 (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd1 φ) :=
  contDiff_comp_inl (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp))

theorem contDiff_pd2 (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd2 φ) :=
  contDiff_comp_inl ((contDiff_pd1 hφ).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp))

theorem hasFDerivAt_partial {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E × P → Y} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (B : P) (y : E) :
    HasFDerivAt (fun y => g (y, B)) ((fderiv ℝ g (y, B)).comp (ContinuousLinearMap.inl ℝ E P)) y := by
  have hd : DifferentiableAt ℝ g (y, B) := (hg.differentiable (by simp)).differentiableAt
  exact hd.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const B y))

theorem hasFDerivAt_pd1 (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (B : P) (y : E) :
    HasFDerivAt (fun y => φ (y, B)) (pd1 φ (y, B)) y :=
  hasFDerivAt_partial hφ B y

theorem hasFDerivAt_pd2 (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (B : P) (y : E) :
    HasFDerivAt (fun y => pd1 φ (y, B)) (pd2 φ (y, B)) y :=
  hasFDerivAt_partial (contDiff_pd1 hφ) B y

/-- **Taylor's formula with integral remainder** along `y + t v`. -/
theorem taylor_pd2 (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (B : P) (y v : E) :
    φ (y + v, B) - φ (y, B) - pd1 φ (y, B) v =
      ∫ t in (0 : ℝ)..1, (1 - t) * pd2 φ (y + t • v, B) v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (y + t • v, B)) (pd1 φ (y + t • v, B) v) t :=
    fun t => HasFDerivAt.comp_hasDerivAt (l := fun y => φ (y, B)) (f := fun t : ℝ => y + t • v) t
      (hasFDerivAt_pd1 hφ B (y + t • v)) (hline t)
  have hg' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => pd1 φ (y + t • v, B) v)
      (pd2 φ (y + t • v, B) v v) t := fun t => by
    have h1 := HasFDerivAt.comp_hasDerivAt (l := fun y => pd1 φ (y, B)) (f := fun t : ℝ => y + t • v) t
      (hasFDerivAt_pd2 hφ B (y + t • v)) (hline t)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h1
    exact h2
  have hh : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (y + t • v, B) + (1 - t) * pd1 φ (y + t • v, B) v)
      ((1 - t) * pd2 φ (y + t • v, B) v v) t := fun t => by
    have h3 := (hg t).add (((hasDerivAt_id t).const_sub 1).mul (hg' t))
    exact h3.congr_deriv (by simp only [id]; ring)
  have hcont : Continuous fun t : ℝ => (1 - t) * pd2 φ (y + t • v, B) v v := by
    have hc2 : Continuous fun t : ℝ => pd2 φ (y + t • v, B) :=
      (contDiff_pd2 hφ).continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const)
    exact (continuous_const.sub continuous_id).mul ((hc2.clm_apply continuous_const).clm_apply continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t) (hcont.intervalIntegrable 0 1)]
  simp only [one_smul, sub_self, zero_mul, add_zero, zero_smul, sub_zero, one_mul]
  ring

variable {c : P → E}

theorem integral_one_sub_unit : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x) intervalIntegrable_const
    (continuous_id.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const, integral_id]
  norm_num

/-- `s²Ψ(B,s,z) = φ(c + sz) - φ(c) - s D_yφ(c)[z]`. -/
theorem hadQ_spec (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (B : P) (s : ℝ) (z : E) :
    s ^ 2 * hadQ φ c (B, s, z) = φ (c B + s • z, B) - φ (c B, B) - s * pd1 φ (c B, B) z := by
  rw [show s * pd1 φ (c B, B) z = pd1 φ (c B, B) (s • z) by simp, taylor_pd2 hφ B (c B) (s • z), hadQ,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [smul_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem hadQ_neg (B : P) (s : ℝ) (z : E) : hadQ φ c (B, -s, -z) = hadQ φ c (B, s, z) := by
  simp only [hadQ]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [mul_neg, neg_smul, smul_neg, neg_neg, map_neg, FunLike.coe_neg, Pi.neg_apply]

/-- The lower bound of `Ψ` from a lower bound of the Hessian along the segment. -/
theorem hadQ_ge (B : P) (s : ℝ) (z : E) {lam : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, lam * ‖z‖ ^ 2 ≤ pd2 φ (c B + (t * s) • z, B) z z)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    lam / 2 * ‖z‖ ^ 2 ≤ hadQ φ c (B, s, z) := by
  have hcont : Continuous fun t : ℝ => (1 - t) * pd2 φ (c B + (t * s) • z, B) z z := by
    have hc2 : Continuous fun t : ℝ => pd2 φ (c B + (t * s) • z, B) :=
      (contDiff_pd2 hφ).continuous.comp ((continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)).prodMk continuous_const)
    exact (continuous_const.sub continuous_id).mul ((hc2.clm_apply continuous_const).clm_apply continuous_const)
  have h1 : ∫ t in (0 : ℝ)..1, (1 - t) * (lam * ‖z‖ ^ 2) ≤ hadQ φ c (B, s, z) := by
    refine intervalIntegral.integral_mono_on zero_le_one (((continuous_const.sub continuous_id).mul
      continuous_const).intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1) fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (h t ht) (by linarith [ht.2])
  have h2 : ∫ t in (0 : ℝ)..1, (1 - t) * (lam * ‖z‖ ^ 2) = lam / 2 * ‖z‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_unit]
    ring
  linarith

theorem contDiff_hadQ_integrand (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (P × ℝ × E) × ℝ =>
      (1 - w.2) * pd2 φ (c w.1.1 + (w.2 * w.1.2.1) • w.1.2.2, w.1.1) w.1.2.2 w.1.2.2) := by
  have hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (P × ℝ × E) × ℝ =>
      (c w.1.1 + (w.2 * w.1.2.1) • w.1.2.2, w.1.1)) := by fun_prop
  have h2 := (contDiff_pd2 hφ).comp hA
  have hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (P × ℝ × E) × ℝ => w.1.2.2) := by fun_prop
  exact (contDiff_const.sub contDiff_snd).mul ((h2.clm_apply hz).clm_apply hz)

/-- `Ψ` is smooth. -/
theorem contDiff_hadQ [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hadQ φ c) :=
  contDiff_integral_unit (contDiff_hadQ_integrand hφ hc)

end Smooth

/-! ## Generic bounds of derivatives -/

section Generic

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bounds of the derivatives up to order `k` on a compact set. -/
theorem bound_upto {g : X → Y} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {K : Set X} (hK : IsCompact K)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn
      ((hg.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn)
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range (k + 1), max (C i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _,
    fun i hi x hx => ?_⟩
  calc ‖iteratedFDeriv ℝ i g x‖ ≤ max (C i) 0 := (hC i x hx).trans (le_max_left _ _)
    _ ≤ ∑ i ∈ Finset.range (k + 1), max (C i) 0 :=
      Finset.single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_range.2 (by omega))

/-- The derivatives of order at least one of a continuous linear map are at most its norm. -/
theorem norm_iteratedFDeriv_clm_le (L : X →L[ℝ] Y) {i : ℕ} (hi : 1 ≤ i) (x : X) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hf : fderiv ℝ L = fun _ => L := funext fun x => L.fderiv
  rw [hf]
  rcases j with _ | j
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- The derivatives of `g ∘ fst`. -/
theorem norm_iteratedFDeriv_comp_fst_le {g : X → Y} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i : ℕ)
    (p : X × ℝ) : ‖iteratedFDeriv ℝ i (fun p : X × ℝ => g p.1) p‖ ≤ ‖iteratedFDeriv ℝ i g p.1‖ := by
  have h : (fun p : X × ℝ => g p.1) = g ∘ ContinuousLinearMap.fst ℝ X ℝ := rfl
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ X ℝ‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_fst_le ℝ X ℝ
  calc ‖iteratedFDeriv ℝ i g ((ContinuousLinearMap.fst ℝ X ℝ) p)‖ *
        ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ X ℝ‖
      ≤ ‖iteratedFDeriv ℝ i g ((ContinuousLinearMap.fst ℝ X ℝ) p)‖ * 1 := by gcongr
    _ = _ := by simp

end Generic

/-! ## The derivatives of `Ψ` in `(B, s)` -/

section DerivBound

/-- The inner map `(B, s) ↦ (c(B) + tsz, B)`. -/
def innerMap (c : P → E) (z : E) (t : ℝ) (p : P × ℝ) : E × P := (c p.1 + (t * p.2) • z, p.1)

/-- The linear part of `innerMap`. -/
def sliceClm (z : E) (t : ℝ) : P × ℝ →L[ℝ] E × P :=
  ((ContinuousLinearMap.snd ℝ P ℝ).smulRight (t • z)).prod 0

theorem innerMap_eq (c : P → E) (z : E) (t : ℝ) :
    innerMap c z t = fun p => (c p.1, p.1) + sliceClm z t p := by
  funext p
  simp only [innerMap, sliceClm, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', zero_apply, Prod.mk_add_mk, add_zero, smul_smul]
  rw [mul_comm t p.2]

theorem norm_slice_clm_le (z : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(sliceClm z t : P × ℝ →L[ℝ] E × P)‖ ≤ ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => ?_
  simp only [sliceClm, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', zero_apply, Prod.norm_mk, norm_zero]
  rw [max_eq_left (norm_nonneg _), norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  have h1 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
  calc |p.2| * (t * ‖z‖) ≤ ‖p‖ * (1 * ‖z‖) := by
        gcongr
        · exact mul_nonneg ht.1 (norm_nonneg _)
        · exact ht.2
    _ = ‖z‖ * ‖p‖ := by ring

theorem norm_iteratedFDeriv_innerMap_le {c : P → E} (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (z : E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i) (p : P × ℝ) :
    ‖iteratedFDeriv ℝ i (innerMap c z t) p‖ ≤
      ‖iteratedFDeriv ℝ i (fun B : P => (c B, B)) p.1‖ + ‖z‖ := by
  have hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B : P => (c B, B)) := hc.prodMk contDiff_id
  have hf : ContDiffAt ℝ i (fun p : P × ℝ => (c p.1, p.1)) p :=
    (hJ.comp contDiff_fst).contDiffAt.of_le (by exact_mod_cast le_top)
  rw [innerMap_eq, fun_iteratedFDeriv_add_apply hf
    ((sliceClm z t).contDiff.contDiffAt.of_le (by exact_mod_cast le_top))]
  have h1 : ‖iteratedFDeriv ℝ i (fun p : P × ℝ => (c p.1, p.1)) p‖ ≤
      ‖iteratedFDeriv ℝ i (fun B : P => (c B, B)) p.1‖ :=
    norm_iteratedFDeriv_comp_fst_le hJ i p
  have h2a := norm_iteratedFDeriv_clm_le (sliceClm (P := P) (E := E) z t) hi p
  have h2b : ‖(sliceClm (P := P) (E := E) z t)‖ ≤ ‖z‖ := norm_slice_clm_le z ht
  exact le_trans (norm_add_le _ _) (add_le_add h1 (h2a.trans h2b))

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] {φ : E × P → ℝ} {c : P → E}

/-- **The derivatives of `Ψ` in `(B, s)`** grow at most like `(1+‖z‖)^(k+2)`, uniformly for `B` in a
compact set and `‖c(B)‖ + ‖sz‖ ≤ R`. -/
theorem hadQ_deriv_bound (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) {KB : Set P} (hKB : IsCompact KB) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ KB, ∀ (s : ℝ) (z : E), ‖c B‖ + ‖s • z‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun p : P × ℝ => hadQ φ c (p.1, p.2, z)) (B, s)‖ ≤ C * (1 + ‖z‖) ^ (k + 2) := by
  have hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B : P => (c B, B)) := hc.prodMk contDiff_id
  obtain ⟨C₂, hC₂0, hC₂⟩ := bound_upto (contDiff_pd2 hφ) ((isCompact_closedBall (0 : E) R).prod hKB) k
  obtain ⟨CJ, hCJ0, hCJ⟩ := bound_upto hJ hKB k
  set M : ℝ := max 1 CJ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨(k.factorial : ℝ) * C₂ * M ^ k, by positivity, fun B hB s z hsz => ?_⟩
  -- the integrand and its derivatives
  set F : (P × ℝ) × ℝ → ℝ := fun w => (1 - w.2) * pd2 φ (c w.1.1 + (w.2 * w.1.2) • z, w.1.1) z z with hF
  have hFc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
    have h := contDiff_hadQ_integrand hφ hc
    exact h.comp ((contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_const)).prodMk contDiff_snd)
  have hfun : (fun p : P × ℝ => hadQ φ c (p.1, p.2, z)) = fun p => ∫ t in (0 : ℝ)..1, F (p, t) := rfl
  rw [hfun, iteratedFDeriv_integral_unit hFc k (B, s)]
  set D : ℝ := M * (1 + ‖z‖) with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    nlinarith
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun p => F (p, t)) (B, s)‖ ≤
      (k.factorial : ℝ) * C₂ * M ^ k * (1 + ‖z‖) ^ (k + 2) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hin : innerMap c z t (B, s) ∈ Metric.closedBall (0 : E) R ×ˢ KB := by
      refine ⟨?_, hB⟩
      simp only [innerMap, Metric.mem_closedBall, dist_zero_right]
      calc ‖c B + (t * s) • z‖ ≤ ‖c B‖ + ‖(t * s) • z‖ := norm_add_le _ _
        _ = ‖c B‖ + t * ‖s • z‖ := by
          rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
        _ ≤ ‖c B‖ + 1 * ‖s • z‖ := by gcongr; exact ht'.2
        _ ≤ R := by linarith
    have hcomp : ‖iteratedFDeriv ℝ k (pd2 φ ∘ innerMap c z t) (B, s)‖ ≤ k.factorial * C₂ * D ^ k := by
      refine norm_iteratedFDeriv_comp_le (contDiff_pd2 hφ) ?_ (by exact_mod_cast le_top) (B, s)
        (fun i hi => hC₂ i hi _ hin) (fun i hi1 hik => ?_)
      · exact (hc.comp contDiff_fst |>.add ((contDiff_const.mul contDiff_snd).smul contDiff_const)).prodMk
          contDiff_fst
      · refine (norm_iteratedFDeriv_innerMap_le hc z ht' hi1 (B, s)).trans ?_
        have h1 : ‖iteratedFDeriv ℝ i (fun B : P => (c B, B)) B‖ ≤ CJ := hCJ i hik B hB
        calc ‖iteratedFDeriv ℝ i (fun B : P => (c B, B)) (B, s).1‖ + ‖z‖ ≤ CJ + ‖z‖ := by simpa using h1
          _ ≤ D := by
            rw [hD]
            nlinarith [le_max_right 1 CJ, norm_nonneg z]
          _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
    have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd2 φ ∘ innerMap c z t) :=
      (contDiff_pd2 hφ).comp ((hc.comp contDiff_fst |>.add ((contDiff_const.mul contDiff_snd).smul
        contDiff_const)).prodMk contDiff_fst)
    have hev1 : ‖iteratedFDeriv ℝ k (fun p => (pd2 φ ∘ innerMap c z t) p z) (B, s)‖ ≤
        ‖z‖ * ‖iteratedFDeriv ℝ k (pd2 φ ∘ innerMap c z t) (B, s)‖ :=
      norm_iteratedFDeriv_clm_apply_const hsm.contDiffAt (by exact_mod_cast le_top)
    have hev2 : ‖iteratedFDeriv ℝ k (fun p => (pd2 φ ∘ innerMap c z t) p z z) (B, s)‖ ≤
        ‖z‖ * ‖iteratedFDeriv ℝ k (fun p => (pd2 φ ∘ innerMap c z t) p z) (B, s)‖ :=
      norm_iteratedFDeriv_clm_apply_const (hsm.clm_apply contDiff_const).contDiffAt
        (by exact_mod_cast le_top)
    have hsc : (fun p => F (p, t)) = fun p => (1 - t) • (pd2 φ ∘ innerMap c z t) p z z := by
      funext p; simp [hF, innerMap, smul_eq_mul]
    rw [hsc, iteratedFDeriv_const_smul_apply' (((hsm.clm_apply contDiff_const).clm_apply
      contDiff_const).contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht'.2])]
    have hz1 : ‖z‖ ≤ 1 + ‖z‖ := by linarith
    have hpow : D ^ k = M ^ k * (1 + ‖z‖) ^ k := by rw [hD, mul_pow]
    calc (1 - t) * ‖iteratedFDeriv ℝ k (fun p => (pd2 φ ∘ innerMap c z t) p z z) (B, s)‖
        ≤ 1 * (‖z‖ * (‖z‖ * (k.factorial * C₂ * D ^ k))) := by
          gcongr
          · linarith [ht'.1]
          · exact hev2.trans (by gcongr; exact hev1.trans (by gcongr))
      _ ≤ (1 + ‖z‖) * ((1 + ‖z‖) * (k.factorial * C₂ * D ^ k)) := by
          rw [one_mul]; gcongr
      _ = (k.factorial : ℝ) * C₂ * M ^ k * (1 + ‖z‖) ^ (k + 2) := by rw [hpow]; ring
  calc ‖∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun p => F (p, t)) (B, s)‖
      ≤ (k.factorial : ℝ) * C₂ * M ^ k * (1 + ‖z‖) ^ (k + 2) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (k.factorial : ℝ) * C₂ * M ^ k * (1 + ‖z‖) ^ (k + 2) := by simp

end DerivBound

end YMFlow.Lib.Laplace
