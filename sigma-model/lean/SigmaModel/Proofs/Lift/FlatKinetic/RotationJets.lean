module

public import SigmaModel.Proofs.Lift.FlatKinetic.Jets
public import SigmaModel.Defs.Loc.Action
import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator
import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
import SigmaModel.Proofs.Bg.Sphere.Rotations.Words
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rotation derivatives for `LiftFlatRemainder`

The scaled rotation-word bounds of L3259–L3260 give the common-coordinate jet
bound used at L3892. Each differentiation of the chart supplies one noise factor.

The frame calculation follows the SigmaModel file
`SigmaModel/Proofs/Bg/Sphere/ModerateSpin/SpinChart.lean` in the same repository.

-/

public section

open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.LiftFlatProof

open Bg

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem unit_plane (a : RotPlane n) :
    SpinSkew (planeGenerator a) ∧ ‖planeGenerator a‖ ≤ 1 := by
  let u : Amb n := EuclideanSpace.single a.1.1 1
  let v : Amb n := EuclideanSpace.single a.1.2 1
  have hu : ‖u‖ = 1 := by simp [u]
  let q : Sph n := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hv : inner ℝ (q : Amb n) v = 0 := by
    change inner ℝ u v = 0
    simp [u, v, EuclideanSpace.inner_single_left, a.2.ne]
  obtain ⟨hs, _, hm, _⟩ := HorizontalGenerator.proof n q v hv
  exact ⟨hs, hm.le.trans (by simp [v])⟩

private def planeFunctional (a : RotPlane n) : Amb n →L[ℝ] Amb n →L[ℝ] ℝ :=
  (innerSL ℝ).comp (planeGenerator a)

private theorem planeFunctional_norm (a : RotPlane n) : ‖planeFunctional a‖ ≤ 1 :=
  ((innerSL ℝ).opNorm_comp_le (planeGenerator a)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ)).trans (unit_plane a).2)

private def chartCoefficient (Q : E → ι → Amb n) (c : ι × RotPlane n) (y : E) :
    E →L[ℝ] ℝ :=
  (planeFunctional c.2 (Q y c.1)).comp (fderiv ℝ (fun t => Q t c.1) y)

omit [Fintype ι] [DecidableEq ι] in
private theorem coefficient_jets (Q : E → ι → Amb n) (c : ι × RotPlane n)
    {y : E} {j : ℕ} (hQ : ContDiffAt ℝ (j + 1 : ℕ) (fun t => Q t c.1) y)
    {A g : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g)
    (hjets : ∀ k ≤ j + 1, ‖iteratedFDeriv ℝ k (fun t => Q t c.1) y‖ ≤ A * g ^ k) :
    ContDiffAt ℝ j (chartCoefficient Q c) y ∧
      ‖iteratedFDeriv ℝ j (chartCoefficient Q c) y‖ ≤
        (2 : ℝ) ^ j * A ^ 2 * g * g ^ j := by
  let P := planeFunctional c.2
  have hd : ContDiffAt ℝ j (fderiv ℝ (fun t => Q t c.1)) y :=
    hQ.fderiv_right (by simp)
  have hq : ContDiffAt ℝ j (fun t => Q t c.1) y := hQ.of_le (by simp)
  have hp : ContDiffAt ℝ j (fun t => P (Q t c.1)) y := P.contDiff.contDiffAt.comp y hq
  have hB := norm_compL_le ℝ E (Amb n) ℝ
  have hcomp : ContDiffAt ℝ j
      (fun t => compL ℝ E (Amb n) ℝ (P (Q t c.1))
        (fderiv ℝ (fun u => Q u c.1) t)) y := hp.clm_comp hd
  have heq : (fun t => compL ℝ E (Amb n) ℝ (P (Q t c.1))
      (fderiv ℝ (fun u => Q u c.1) t)) = chartCoefficient Q c := rfl
  rw [← heq]
  exact ⟨hcomp, by
    have hp' i (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (fun t => P (Q t c.1)) y‖ ≤ A * g ^ i := by
      have hi' : (i : WithTop ENat) ≤ j := by exact_mod_cast hi
      exact (P.norm_iteratedFDeriv_comp_left hq hi').trans
        ((mul_le_of_le_one_left (norm_nonneg _) (planeFunctional_norm c.2)).trans
          (hjets i (by omega)))
    have hd' i (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (fderiv ℝ (fun t => Q t c.1)) y‖ ≤
        (A * g) * g ^ i := by
      rw [norm_iteratedFDeriv_fderiv]
      exact (hjets (i + 1) (by omega)).trans_eq (by rw [pow_succ]; ring)
    have h := norm_jet_bilinear (compL ℝ E (Amb n) ℝ) hp hd hA (mul_nonneg hA hg) hg hg hp' hd'
    rw [max_self] at h
    exact h.trans ((mul_le_of_le_one_left (by positivity) hB).trans_eq (by ring))⟩

private theorem chartDerivative (Q : E → ι → Amb n) (F : (ι → Amb n) → ℝ)
    {y : E} (hQ : DifferentiableAt ℝ Q y) (hF : DifferentiableAt ℝ F (Q y))
    (hunit : ∀ t i, ‖Q t i‖ = 1) :
    fderiv ℝ (F ∘ Q) y = ∑ c : ι × RotPlane n,
      (chartCoefficient Q c y).smulRight (rotDeriv c.1 (planeGenerator c.2) F (Q y)) := by
  have hsite (i : ι) : HasFDerivAt (fun t => Q t i)
      ((proj i).comp (fderiv ℝ Q y)) y :=
    (proj i : (ι → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp y hQ.hasFDerivAt
  ext v
  rw [(hF.hasFDerivAt.comp y hQ.hasFDerivAt).fderiv]
  let q : Config ι n := fun i => ⟨Q y i, mem_sphere_zero_iff_norm.mpr (hunit y i)⟩
  have ht (i : ι) : inner ℝ (Q y i) (fderiv ℝ Q y v i) = 0 := by
    have h := (hsite i).norm_sq.congr_of_eventuallyEq
      (show (fun _ : E => (1 : ℝ)) =ᶠ[𝓝 y] fun t => ‖Q t i‖ ^ 2 by simp [hunit])
    have he := h.unique (hasFDerivAt_const (1 : ℝ) y)
    have he' := DFunLike.congr_fun he v
    simp only [two_nsmul, add_apply, comp_apply, proj_apply, innerSL_apply_apply,
      zero_apply] at he'
    linarith
  have he (i : ι) : ∑ a : RotPlane n, chartCoefficient Q (i, a) y v •
      planeGenerator a (Q y i) = fderiv ℝ Q y v i := by
    have hs := (SphereCalculus.proof.{0} n (q i)).1 (fderiv ℝ Q y v i)
    simpa only [chartCoefficient, planeFunctional, comp_apply, innerSL_apply_apply,
      (hsite i).fderiv, proj_apply, q, spinProj, ht i, zero_smul, sub_zero] using hs
  have hexpand : (∑ c : ι × RotPlane n, chartCoefficient Q c y v •
      siteGenerator c.1 (planeGenerator c.2) (Q y)) = fderiv ℝ Q y v := by
    funext i
    rw [Fintype.sum_prod_type, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply]
    calc
      _ = ∑ k : ι, Pi.single k (∑ a : RotPlane n, chartCoefficient Q (k, a) y v •
          planeGenerator a (Q y k)) i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : i = k <;> simp [siteGenerator, h]
      _ = _ := by simp [he, Finset.sum_pi_single]
  change fderiv ℝ F (Q y) (fderiv ℝ Q y v) = _
  rw [← hexpand, map_sum]
  simp [rotDeriv]

private theorem rotation_step (Q : E → ι → Amb n) (F : (ι → Amb n) → ℝ)
    {y : E} {r : ℕ}
    (hQ : ∀ i, ContDiffAt ℝ (r + 1 : ℕ) (fun t => Q t i) y)
    (hF : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F)
    (hunit : ∀ t i, ‖Q t i‖ = 1)
    {A g C : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g) (hg' : g ≤ 1) (hC : 0 ≤ C)
    (hjet : ∀ i k, k ≤ r + 1 → ‖iteratedFDeriv ℝ k (fun t => Q t i) y‖ ≤ A * g ^ k)
    (hrot : ∀ (c : ι × RotPlane n) k, k ≤ r → ‖iteratedFDeriv ℝ k
      (fun t => rotDeriv c.1 (planeGenerator c.2) F (Q t)) y‖ ≤ C) :
    ‖iteratedFDeriv ℝ (r + 1) (F ∘ Q) y‖ ≤
      (Fintype.card (ι × RotPlane n) : ℝ) * ((2 : ℝ) ^ (2 * r) * A ^ 2 * g * C) := by
  let S := smulRightL ℝ E ℝ
  let G := fun (c : ι × RotPlane n) t => rotDeriv c.1 (planeGenerator c.2) F (Q t)
  have hq : ContDiffAt ℝ (r + 1 : ℕ) Q y := contDiffAt_pi.mpr hQ
  have he : fderiv ℝ (F ∘ Q) =ᶠ[𝓝 y] fun t =>
      ∑ c : ι × RotPlane n, S (chartCoefficient Q c t) (G c t) := by
    filter_upwards [hq.eventually (by simp)] with t ht
    exact chartDerivative Q F (ht.differentiableAt (by simp))
      (hF.differentiable (by simp) _) hunit
  have hD c : ContDiffAt ℝ r (G c) y := by
    have ht : ContDiff ℝ r (rotWord [(c.1, planeGenerator c.2)] F) :=
      RotationWords.contDiff_rotWord _ _ _ (hF.of_le (by simp))
    exact ht.contDiffAt.comp y (hq.of_le (by simp))
  have hc c k (hk : k ≤ r) :=
    coefficient_jets Q c ((hQ c.1).of_le (by exact_mod_cast Nat.succ_le_succ hk)) hA hg
      (fun i hi => hjet c.1 i (by omega))
  rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ r).eq_of_nhds]
  refine (norm_jet_sum Finset.univ (fun c _ =>
    (S.contDiff.contDiffAt.comp y (hc c r le_rfl).1).clm_apply (hD c))
      (A := fun _ => (2 : ℝ) ^ (2 * r) * A ^ 2 * g * C) ?_).trans_eq ?_
  · intro c _
    let U := (2 : ℝ) ^ r * A ^ 2 * g
    have hc' k (hk : k ≤ r) : ‖iteratedFDeriv ℝ k (chartCoefficient Q c) y‖ ≤ U * g ^ k :=
      (hc c k hk).2.trans (by
        dsimp only [U]
        gcongr; norm_num)
    have hrot' k (hk : k ≤ r) : ‖iteratedFDeriv ℝ k (G c) y‖ ≤ C * (1 : ℝ) ^ k := by
      simpa only [one_pow, mul_one] using hrot c k hk
    have h := norm_jet_bilinear S (hc c r le_rfl).1 (hD c)
      (show 0 ≤ U by dsimp [U]; positivity) hC hg zero_le_one hc' hrot'
    rw [max_eq_right hg', one_pow, mul_one] at h
    refine h.trans ((mul_le_of_le_one_left (by dsimp [U]; positivity)
      (norm_smulRightL_le (𝕜 := ℝ) (E := E) (Fₗ := ℝ))).trans_eq ?_)
    rw [mul_comm 2 r, pow_mul, pow_two]
    dsimp [U]
    ring
  · simp [nsmul_eq_mul]

private theorem smooth_word (w : LocWord ι n) (F : (ι → Amb n) → ℝ)
    (hF : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons c w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator c.1 c.2).contDiff

theorem rotation_pullback (Q : E → ι → Amb n) (F : (ι → Amb n) → ℝ)
    {y : E} (r : ℕ) {A g B D : ℝ} (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hsize : (Fintype.card (ι × RotPlane n) : ℝ) * ((2 : ℝ) ^ (2 * r) * A ^ 2) ≤ D)
    (hQ : ∀ i, ContDiffAt ℝ r (fun t => Q t i) y)
    (hF : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F)
    (hunit : ∀ t i, ‖Q t i‖ = 1)
    (hjet : ∀ i k, k ≤ r → ‖iteratedFDeriv ℝ k (fun t => Q t i) y‖ ≤ A * g ^ k)
    (hword : ∀ w : LocWord ι n, w.IsUnit → w.length ≤ r →
      ‖rotWord w F (Q y)‖ ≤ B / g ^ w.length) :
    ∀ k ≤ r, ‖iteratedFDeriv ℝ k (F ∘ Q) y‖ ≤ B * D ^ k := by
  have H (k : ℕ) (w : LocWord ι n) (hw : w.IsUnit) (hkr : k + w.length ≤ r) :
      ‖iteratedFDeriv ℝ k (rotWord w F ∘ Q) y‖ ≤ B * D ^ k / g ^ w.length := by
    induction k using Nat.strong_induction_on generalizing w with
    | h k ih =>
      cases k with
      | zero =>
        simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Function.comp_apply] using
          hword w hw (by omega)
      | succ k =>
        have hs : (Fintype.card (ι × RotPlane n) : ℝ) * (2 ^ (2 * k) * A ^ 2) ≤ D := by
          exact le_trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
              (sq_nonneg A)) (by positivity)) hsize
        let C := B * D ^ k / g ^ (w.length + 1)
        have hC : 0 ≤ C := by dsimp [C]; positivity
        have hcd i : ContDiffAt ℝ (k + 1 : ℕ) (fun t => Q t i) y :=
          (hQ i).of_le (by exact_mod_cast (show k + 1 ≤ r by omega))
        have hnew (c : ι × RotPlane n) j (hj : j ≤ k) : ‖iteratedFDeriv ℝ j
            (fun t => rotDeriv c.1 (planeGenerator c.2) (rotWord w F) (Q t)) y‖ ≤ C := by
          let w' : LocWord ι n := (c.1, planeGenerator c.2) :: w
          have hcw : LocWord.IsUnit w' := by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact unit_plane c.2
            · exact hw z hz
          have hlen : j + w'.length ≤ r := by dsimp [w']; omega
          refine (ih j (by omega) w' hcw hlen).trans ?_
          dsimp [w', C]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hD hj) hB) (by positivity)
        refine (rotation_step Q (rotWord w F) hcd (smooth_word w F hF) hunit
          (zero_le_one.trans hA) hg.le hg' hC (fun i j hj => hjet i j (by omega)) hnew).trans ?_
        dsimp only [C]
        calc
          _ = ((Fintype.card (ι × RotPlane n) : ℝ) * (2 ^ (2 * k) * A ^ 2)) *
                (B * D ^ k / g ^ w.length) := by
            rw [pow_succ g w.length]
            field_simp
          _ ≤ D * (B * D ^ k / g ^ w.length) :=
            mul_le_mul_of_nonneg_right hs (by positivity)
          _ = _ := by rw [pow_succ D k]; ring
  intro k hk
  simpa only [rotWord, List.length_nil, pow_zero, div_one] using
    H k [] (by simp [LocWord.IsUnit]) (by simpa using hk)

end
end SigmaModel.LiftFlatProof
