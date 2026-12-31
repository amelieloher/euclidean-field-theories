module

public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator
public import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
public import SigmaModel.Proofs.Bg.Sphere.Moderate.AmbientJets
public import SigmaModel.Proofs.Bg.Sphere.Moderate.Bilinear
public import SigmaModel.Proofs.Bg.Sphere.Moderate.Derivative
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Nat.Choose.Sum

/-!
# ModerateSpinChart

Chart substitution at L4016–L4020 and L4407–L4416. The tangent projection
resolves the derivative into coordinate-plane rotations. At each order the
bounds use the chart jets, one more rotation letter, and the number of sites.
-/

public section

open ContinuousLinearMap Set Filter
open scoped Topology

namespace SigmaModel.Bg.ModerateSpinProof

private theorem planeBounds {n : ℕ} (a : RotPlane n) :
    SpinSkew (planeGenerator a) ∧ ‖planeGenerator a‖ ≤ 1 := by
  let u : Amb n := EuclideanSpace.single a.1.1 1
  let v : Amb n := EuclideanSpace.single a.1.2 1
  have hu : ‖u‖ = 1 := by simp [u]
  let q : Sph n := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hv : inner ℝ (q : Amb n) v = 0 := by
    change inner ℝ u v = 0
    simp [u, v, EuclideanSpace.inner_single_left, a.2.ne]
  obtain ⟨hs, _, hn, _⟩ := HorizontalGenerator.proof n q v hv
  exact ⟨hs, hn.le.trans (by simp [v])⟩

section Geometry

variable {E W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem innerChartDerivative (Q : E → Amb n) {U : Set E} {v : E}
    (hU : IsOpen U) (hv : v ∈ U) (hQ : DifferentiableAt ℝ Q v)
    (hunit : ∀ y ∈ U, ‖Q y‖ = 1) (w : E) : inner ℝ (Q v) (fderiv ℝ Q v w) = 0 := by
  have he : (fun _ : E => (1 : ℝ)) =ᶠ[𝓝 v] fun y => ‖Q y‖ ^ 2 := by
    filter_upwards [hU.mem_nhds hv] with y hy
    simp [hunit y hy]
  have hz := (hQ.hasFDerivAt.norm_sq.congr_of_eventuallyEq he).unique
    (hasFDerivAt_const (1 : ℝ) v)
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L w) hz
  simp only [two_nsmul, add_apply, comp_apply, innerSL_apply_apply, zero_apply] at hh
  linarith

private noncomputable def planeCovector (a : RotPlane n) : Amb n →L[ℝ] Amb n →L[ℝ] ℝ :=
  (innerSL ℝ).comp (planeGenerator a)

private theorem normPlaneCovector (a : RotPlane n) : ‖planeCovector a‖ ≤ 1 := by
  exact ((innerSL ℝ).opNorm_comp_le (planeGenerator a)).trans
    (by simpa only [one_mul, mul_one] using
      (mul_le_mul (norm_innerSL_le ℝ) (planeBounds a).2 (norm_nonneg _) zero_le_one))

private noncomputable def chartCoefficient (Q : E → ι → Amb n)
    (c : ι × RotPlane n) (v : E) : E →L[ℝ] ℝ :=
  (planeCovector c.2 (Q v c.1)).comp (fderiv ℝ (fun y => Q y c.1) v)

private theorem chartDerivative (Q : E → ι → Amb n) (F : (ι → Amb n) → W)
    {U : Set E} {v : E} (hU : IsOpen U) (hv : v ∈ U)
    (hQ : DifferentiableAt ℝ Q v) (hF : DifferentiableAt ℝ F (Q v))
    (hunit : ∀ y ∈ U, ∀ x, ‖Q y x‖ = 1) :
    fderiv ℝ (fun y => F (Q y)) v =
      ∑ c : ι × RotPlane n, (chartCoefficient Q c v).smulRight
        (rotDeriv c.1 (planeGenerator c.2) F (Q v)) := by
  have hsite (x : ι) : HasFDerivAt (fun y => Q y x)
      ((proj x).comp (fderiv ℝ Q v)) v :=
    (proj x : (ι → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp v hQ.hasFDerivAt
  have hD := (hF.hasFDerivAt.comp v hQ.hasFDerivAt).fderiv
  ext w
  change fderiv ℝ (F ∘ Q) v w = _
  rw [hD]
  let q : Config ι n := fun x => ⟨Q v x, mem_sphere_zero_iff_norm.mpr (hunit v hv x)⟩
  have hrep (x : ι) : (∑ a : RotPlane n, chartCoefficient Q (x, a) v w •
      planeGenerator a (Q v x)) = fderiv ℝ Q v w x := by
    have ht := innerChartDerivative (fun y => Q y x) hU hv (hsite x).differentiableAt
      (fun y hy => hunit y hy x) w
    have he := (SphereCalculus.proof.{0} n (q x)).1 (fderiv ℝ (fun y => Q y x) v w)
    change (∑ a : RotPlane n, chartCoefficient Q (x, a) v w • planeGenerator a (Q v x)) =
      fderiv ℝ (fun y => Q y x) v w - inner ℝ (Q v x) (fderiv ℝ (fun y => Q y x) v w) •
        Q v x at he
    rw [ht, zero_smul, sub_zero, (hsite x).fderiv] at he
    exact he
  have hsplit : (∑ c : ι × RotPlane n, chartCoefficient Q c v w •
      siteGenerator c.1 (planeGenerator c.2) (Q v)) = fderiv ℝ Q v w := by
    funext x
    rw [Fintype.sum_prod_type, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply]
    calc
      _ = ∑ y : ι, Pi.single y (∑ a : RotPlane n,
          chartCoefficient Q (y, a) v w • planeGenerator a (Q v y)) x := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases he : x = y <;> simp [siteGenerator, he]
      _ = _ := by simp [Finset.sum_pi_single, hrep]
  change fderiv ℝ F (Q v) (fderiv ℝ Q v w) = _
  rw [← hsplit, map_sum]
  simp only [sum_apply, smulRight_apply, map_smul, rotDeriv]

end Geometry

section Coefficients

variable {T O : Type*} {V W Y : T → Type*}
  [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
  [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
  [∀ t, NormedAddCommGroup (Y t)] [∀ t, NormedSpace ℝ (Y t)]
  {b : T → ℝ} {U : ∀ t, Set (V t)}

private theorem moderateLinear
    {G : O → ∀ t, V t → W t} (hU : ∀ t, IsOpen (U t))
    (hG : ModerateAmbient b U G) (L : ∀ t, W t →L[ℝ] Y t) (hL : ∀ t, ‖L t‖ ≤ 1) :
    ModerateAmbient b U (fun o t v => L t (G o t v)) := by
  refine ⟨fun o t => (L t).contDiff.comp_contDiffOn (hG.1 o t), fun r => ?_⟩
  obtain ⟨e, he⟩ := hG.2 r
  refine ⟨e, fun o => ?_⟩
  obtain ⟨C, hC, h⟩ := he o
  refine ⟨C, hC, fun t v hv => ?_⟩
  refine ((L t).norm_iteratedFDerivWithin_comp_left (hG.1 o t v hv)
    (hU t).uniqueDiffOn hv (by simp)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (hL t)).trans (h t v hv)

private theorem moderateChartCoefficient {n : ℕ} {ι : T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    {Q : O → ∀ t, V t → ι t → Amb n} (hb : ∀ t, 1 ≤ b t)
    (hU : ∀ t, IsOpen (U t)) (hQ : ModerateAmbient b U Q) :
    ModerateAmbient (fun a : Σ t, ι t × RotPlane n => b a.1) (fun a => U a.1)
      (fun o a => chartCoefficient (Q o a.1) a.2) := by
  let I := Σ t, ι t × RotPlane n
  have hQ' : ModerateAmbient (fun a : I => b a.1) (fun a => U a.1)
      (fun o a v => Q o a.1 v) := by
    refine ⟨fun o a => hQ.1 o a.1, fun r => ?_⟩
    obtain ⟨e, he⟩ := hQ.2 r
    exact ⟨e, fun o => by
      obtain ⟨C, hC, h⟩ := he o
      exact ⟨C, hC, fun a => h a.1⟩⟩
  have hsite := moderateLinear (fun a : I => hU a.1) hQ'
    (fun a => proj a.2.1 : ∀ a : I, (ι a.1 → Amb n) →L[ℝ] Amb n)
    (fun a => (proj a.2.1 : (ι a.1 → Amb n) →L[ℝ] Amb n).opNorm_le_bound zero_le_one
      fun x => by simpa using norm_le_pi_norm x a.2.1)
  have hC := moderateLinear (fun a : I => hU a.1) hsite
    (fun a => planeCovector a.2.2) (fun a => normPlaneCovector a.2.2)
  have hD := ((ModerateDerivative.proof (fun a : I => b a.1) (fun a => U a.1)
    (fun a => hb a.1) (fun a => hU a.1) (fun o a v => Q o a.1 v a.2.1)).mp hsite).2.2
  exact ModerateBilinear.proof (fun a : I => b a.1) (fun a => U a.1)
    (fun a => hb a.1) (fun a => hU a.1) _ _ (fun a => compL ℝ (V a.1) (Amb n) ℝ)
    hC hD (fun a => norm_compL_le ℝ (V a.1) (Amb n) ℝ)

end Coefficients

private theorem smoothRotWord {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    (w : List (ι × (Amb n →L[ℝ] Amb n))) {F : (ι → Amb n) → W}
    (hF : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons c w ih =>
    rcases c with ⟨x, A⟩
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator x A).contDiff

private theorem normJetSmulRightSum {E W α : Type*} [Fintype α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set E} {v : E} (hU : IsOpen U) (hv : v ∈ U)
    (L : α → E → E →L[ℝ] ℝ) (G : α → E → W)
    (hL : ∀ a, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (L a) U)
    (hG : ∀ a, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (G a) U)
    (r : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hAl : ∀ a i, i ≤ r → ‖iteratedFDerivWithin ℝ i (L a) U v‖ ≤ A)
    (hBg : ∀ a i, i ≤ r → ‖iteratedFDerivWithin ℝ i (G a) U v‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ r (fun y => ∑ a, (L a y).smulRight (G a y)) U v‖ ≤
      (Fintype.card α : ℝ) * ((2 : ℝ) ^ r * A * B) := by
  let S := smulRightL ℝ E W
  have hs a : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
      (fun y => (L a y).smulRight (G a y)) U := by
    change ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun y => S (L a y) (G a y)) U
    exact (S.contDiff.comp_contDiffOn (hL a)).clm_apply (hG a)
  rw [iteratedFDerivWithin_fun_sum_apply (hU.uniqueDiffOn) hv
    (fun a _ => (hs a v hv).of_le (by simp))]
  refine (norm_sum_le_of_le (n := fun _ => (2 : ℝ) ^ r * A * B) _ fun a _ => ?_).trans_eq ?_
  · refine (S.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (hL a) (hG a)
      hU.uniqueDiffOn hv (by simp) norm_smulRightL_le).trans ?_
    have hbinom : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) = (2 : ℝ) ^ r := by
      exact_mod_cast Nat.sum_range_choose r
    rw [← hbinom, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hAl a i (Finset.mem_range_succ_iff.mp hi)) (by positivity))
      (hBg a (r - i) (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (by positivity) hA)
  · simp [nsmul_eq_mul]

private theorem chartPullbackJetSucc {E W ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {U : Set E} {v : E} (hU : IsOpen U) (hv : v ∈ U)
    (Q : E → ι → Amb n) (F : (ι → Amb n) → W)
    (hQ : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) Q U)
    (hF : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F)
    (hunit : ∀ y ∈ U, ∀ x, ‖Q y x‖ = 1)
    (hcoeff : ∀ c, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (chartCoefficient Q c) U)
    (r : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hAl : ∀ c i, i ≤ r → ‖iteratedFDerivWithin ℝ i (chartCoefficient Q c) U v‖ ≤ A)
    (hBg : ∀ (c : ι × RotPlane n) i, i ≤ r → ‖iteratedFDerivWithin ℝ i
      (fun y => rotDeriv c.1 (planeGenerator c.2) F (Q y)) U v‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ (r + 1) (fun y => F (Q y)) U v‖ ≤
      (Fintype.card (ι × RotPlane n) : ℝ) * ((2 : ℝ) ^ r * A * B) := by
  have he : EqOn (fderivWithin ℝ (fun y => F (Q y)) U)
      (fun y => ∑ c : ι × RotPlane n, (chartCoefficient Q c y).smulRight
        (rotDeriv c.1 (planeGenerator c.2) F (Q y))) U := by
    intro y hy
    rw [fderivWithin_of_isOpen hU hy]
    exact chartDerivative Q F hU hy
      ((hQ.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy))
      (hF.differentiable (by simp) _) hunit
  rw [← norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hv,
    iteratedFDerivWithin_congr he hv]
  refine normJetSmulRightSum hU hv (chartCoefficient Q)
    (fun c y => rotDeriv c.1 (planeGenerator c.2) F (Q y)) hcoeff (fun c => ?_) r hA hAl hBg
  exact (smoothRotWord [(c.1, planeGenerator c.2)] hF).comp_contDiffOn hQ


end SigmaModel.Bg.ModerateSpinProof

namespace SigmaModel.Bg

open ModerateSpinProof in
theorem ModerateSpinChart.proof : ModerateSpinChart.Stmt := by
  intro T O V W _ _ _ _ n k ι _ _ b U D hU hb hcard F Q hF hQ hD
  obtain ⟨K, hK⟩ := hcard
  let P := max 1 K * (Fintype.card (RotPlane n) : ℝ)
  have hP : 0 ≤ P := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hcount t : (Fintype.card (ι t × RotPlane n) : ℝ) ≤ P * b t ^ k := by
    rw [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ (max 1 K * b t ^ k) * (Fintype.card (RotPlane n) : ℝ) :=
        mul_le_mul_of_nonneg_right ((hK t).trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (pow_nonneg (zero_le_one.trans (hb t)) _))) (by positivity)
      _ = _ := by dsimp [P]; ring
  have hunit o t y (hy : y ∈ U t) (x : ι t) : ‖Q o t y x‖ = 1 := by
    obtain ⟨q, _, eq⟩ := hD o t y hy
    rw [eq]
    exact mem_sphere_zero_iff_norm.mp (q x).property
  have hc := moderateChartCoefficient hb hU hQ
  have hBound (r m : ℕ) : ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ∀ (w : List (ι t × (Amb n →L[ℝ] Amb n))), w.length = m →
      (∀ c ∈ w, SpinSkew c.2 ∧ ‖c.2‖ ≤ 1) →
      ∀ i ≤ r, ‖iteratedFDerivWithin ℝ i (fun y => rotWord w (F o t) (Q o t y)) (U t) v‖ ≤
        C * b t ^ e := by
    induction r generalizing m with
    | zero =>
      obtain ⟨e, he⟩ := hF.2 m
      refine ⟨e, fun o => ?_⟩
      obtain ⟨C, hC, h⟩ := he o
      refine ⟨C, hC, fun t v hv w hw ha i hi => ?_⟩
      obtain ⟨q, hq, eq⟩ := hD o t v hv
      rw [Nat.eq_zero_of_le_zero hi, norm_iteratedFDerivWithin_zero, eq]
      exact h t q hq w hw ha
    | succ r ih =>
      obtain ⟨e, he⟩ := ih m
      obtain ⟨d, hd⟩ := ih (m + 1)
      obtain ⟨j, hj⟩ := ModerateProof.ambientUpTo (fun a : Σ t, ι t × RotPlane n => hb a.1) hc r
      refine ⟨max e (k + j + d), fun o => ?_⟩
      obtain ⟨C, hC, hCold⟩ := he o
      obtain ⟨B, hB, hBnew⟩ := hd o
      obtain ⟨A, hA, hAl⟩ := hj o
      let N := P * (2 : ℝ) ^ r * A * B
      have hN : 0 ≤ N := mul_nonneg (mul_nonneg (mul_nonneg hP (by positivity))
        (zero_le_one.trans hA)) hB.le
      refine ⟨C + N, add_pos_of_pos_of_nonneg hC hN, fun t v hv w hw ha i hi => ?_⟩
      have hb₀ := zero_le_one.trans (hb t)
      by_cases hir : i ≤ r
      · exact (hCold t v hv w hw ha i hir).trans
          (mul_le_mul (le_add_of_nonneg_right hN) (pow_le_pow_right₀ (hb t) (le_max_left _ _))
            (pow_nonneg hb₀ _) (add_pos_of_pos_of_nonneg hC hN).le)
      have hi' : i = r + 1 := by omega
      subst i
      have hstep := chartPullbackJetSucc (hU t) hv (Q o t) (rotWord w (F o t))
        (hQ.1 o t) (smoothRotWord w (hF.1 o t)) (hunit o t)
        (fun c => hc.1 o ⟨t, c⟩) r (mul_nonneg (zero_le_one.trans hA) (pow_nonneg hb₀ _))
        (fun c i hi => hAl ⟨t, c⟩ v hv i hi)
        (fun c i hi => hBnew t v hv ((c.1, planeGenerator c.2) :: w)
          (by simp [hw]) (fun a ha' => by
            rcases List.mem_cons.mp ha' with heq | hm
            · subst a
              exact planeBounds c.2
            · exact ha a hm) i hi)
      refine hstep.trans ((mul_le_mul_of_nonneg_right (hcount t) ?_).trans ?_)
      · exact mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (zero_le_one.trans hA) (pow_nonneg hb₀ _)))
          (mul_nonneg hB.le (pow_nonneg hb₀ _))
      · calc
          _ = N * b t ^ (k + j + d) := by dsimp [N]; simp only [pow_add]; ring
          _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hC.le)
            (pow_le_pow_right₀ (hb t) (le_max_right _ _)) (pow_nonneg hb₀ _)
            (add_pos_of_pos_of_nonneg hC hN).le
  refine ⟨fun o t => (hF.1 o t).comp_contDiffOn (hQ.1 o t), fun r => ?_⟩
  obtain ⟨e, he⟩ := hBound r 0
  refine ⟨e, fun o => ?_⟩
  obtain ⟨C, hC, h⟩ := he o
  exact ⟨C, hC, fun t v hv => h t v hv [] rfl (by simp) r le_rfl⟩

end SigmaModel.Bg
