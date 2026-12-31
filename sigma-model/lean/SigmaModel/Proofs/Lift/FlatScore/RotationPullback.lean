module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Defs.Loc.Action
import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Scaled rotation derivatives for the flat score

For L3892 and L3900, each additional rotation letter in a differentiated
pullback is accompanied by a positive-order derivative of the spin chart.
-/

public section

open Filter ContinuousLinearMap
open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open Bg

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [Fintype I] [DecidableEq I] in
private theorem unit_plane (a : RotPlane n) :
    SpinSkew (planeGenerator a) ∧ ‖planeGenerator a‖ ≤ 1 := by
  let u : Amb n := EuclideanSpace.single a.1.1 1
  let v : Amb n := EuclideanSpace.single a.1.2 1
  let q : Sph n := ⟨u, mem_sphere_zero_iff_norm.mpr (by simp [u])⟩
  have hv : inner ℝ (q : Amb n) v = 0 := by
    simp [q, u, v, EuclideanSpace.inner_single_left, a.2.ne]
  obtain ⟨hs, _, hn, _⟩ := HorizontalGenerator.proof n q v hv
  exact ⟨hs, hn.le.trans (by simp [v])⟩

private def normalComponent (a : RotPlane n) : Amb n →L[ℝ] Amb n →L[ℝ] ℝ :=
  (innerSL ℝ).comp (planeGenerator a)

private def rotationCoeff (Q : E → I → Amb n) (c : I × RotPlane n) (p : E) : E →L[ℝ] ℝ :=
  (normalComponent c.2 (Q p c.1)).comp (fderiv ℝ (fun q => Q q c.1) p)

private theorem derivative_tangent (f : E → Amb n) {p : E} (hf : DifferentiableAt ℝ f p)
    (hunit : ∀ᶠ q in nhds p, ‖f q‖ = 1) (u : E) :
    inner ℝ (f p) (fderiv ℝ f p u) = 0 := by
  have he : (fun _ : E => (1 : ℝ)) =ᶠ[nhds p] fun q => ‖f q‖ ^ 2 :=
    hunit.mono fun q h => by simp [h]
  have hz := (hf.hasFDerivAt.norm_sq.congr_of_eventuallyEq he).unique
    (hasFDerivAt_const (1 : ℝ) p)
  have h := congrArg (fun L : E →L[ℝ] ℝ => L u) hz
  simp only [two_nsmul, add_apply, comp_apply, innerSL_apply_apply, zero_apply] at h
  linarith

private theorem pullback_derivative (Q : E → I → Amb n) (F : (I → Amb n) → ℝ)
    {p : E} (hQ : DifferentiableAt ℝ Q p) (hF : DifferentiableAt ℝ F (Q p))
    (hu : ∀ᶠ q in nhds p, ∀ i, ‖Q q i‖ = 1) :
    fderiv ℝ (F ∘ Q) p = ∑ c : I × RotPlane n, (rotationCoeff Q c p).smulRight
      (rotDeriv c.1 (planeGenerator c.2) F (Q p)) := by
  let z : Config I n := fun i => ⟨Q p i, mem_sphere_zero_iff_norm.mpr (hu.self_of_nhds i)⟩
  have hf (i : I) : HasFDerivAt (fun q => Q q i) ((proj i).comp (fderiv ℝ Q p)) p :=
    (proj i : (I → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp p hQ.hasFDerivAt
  ext u
  rw [(hF.hasFDerivAt.comp p hQ.hasFDerivAt).fderiv]
  have hrep (i : I) :
      (∑ a : RotPlane n, rotationCoeff Q (i, a) p u • planeGenerator a (Q p i)) =
        fderiv ℝ Q p u i := by
    have h := (SphereCalculus.proof.{0} n (z i)).1 (fderiv ℝ (fun q => Q q i) p u)
    change (∑ a : RotPlane n, rotationCoeff Q (i, a) p u • planeGenerator a (Q p i)) =
      fderiv ℝ (fun q => Q q i) p u -
        inner ℝ (Q p i) (fderiv ℝ (fun q => Q q i) p u) • Q p i at h
    rw [derivative_tangent _ (hf i).differentiableAt (hu.mono fun q hq => hq i) u, zero_smul,
      sub_zero, (hf i).fderiv] at h
    exact h
  have hsplit : (∑ c : I × RotPlane n, rotationCoeff Q c p u •
      siteGenerator c.1 (planeGenerator c.2) (Q p)) = fderiv ℝ Q p u := by
    funext i
    rw [Fintype.sum_prod_type, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply]
    calc
      _ = ∑ j : I, Pi.single j (∑ a : RotPlane n,
          rotationCoeff Q (j, a) p u • planeGenerator a (Q p j)) i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [siteGenerator, h]
      _ = _ := by simp [hrep, Finset.sum_pi_single]
  change fderiv ℝ F (Q p) (fderiv ℝ Q p u) = _
  rw [← hsplit, map_sum]
  simp only [sum_apply, smulRight_apply, map_smul, rotDeriv]

omit [Fintype I] [DecidableEq I] in
private theorem coefficient_jets (Q : E → I → Amb n) (c : I × RotPlane n)
    {p : E} {r : ℕ} {A g : ℝ}
    (hQ : JetAt (r + 1) (fun q => Q q c.1) p A)
    (hD : ∀ j ≤ r, ‖iteratedFDeriv ℝ (j + 1) (fun q => Q q c.1) p‖ ≤ g * A) :
    JetAt r (rotationCoeff Q c) p (2 ^ r * A * (g * A)) := by
  have h₁ : JetAt r (fun q => Q q c.1) p A :=
    ⟨hQ.smooth.of_le (by exact_mod_cast Nat.le_succ r), fun k hk => hQ.norm_le k (by omega)⟩
  have hnorm : ‖normalComponent c.2‖ ≤ 1 :=
    ((innerSL ℝ).opNorm_comp_le (planeGenerator c.2)).trans
      (by
        have he : ‖(innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
        simpa only [one_mul] using
          (mul_le_mul he (unit_plane c.2).2 (norm_nonneg _) zero_le_one))
  have ha := (h₁.map (normalComponent c.2)).mono (mul_le_of_le_one_left h₁.nonneg hnorm)
  have hd : JetAt r (fderiv ℝ (fun q => Q q c.1)) p (g * A) := by
    refine ⟨ContDiffAt.fderiv_right_succ (by exact_mod_cast hQ.smooth), fun j hj => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hD j hj
  exact (ha.bilinear hd (compL ℝ E (Amb n) ℝ)).mono (by
    calc
      _ ≤ 2 ^ r * 1 * A * (g * A) := by
        gcongr
        · exact hd.nonneg
        · exact h₁.nonneg
        · exact norm_compL_le ℝ E (Amb n) ℝ
      _ = _ := by ring)

private theorem smooth_word (F : (I → Amb n) → ℝ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) (w : LocWord I n) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons c w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator c.1 c.2).contDiff

/-- The small scale on every positive-order chart derivative neutralizes the
inverse scale assigned to each rotation letter. -/
theorem scaled_rotation_pullback (Q : E → I → Amb n) (F : (I → Amb n) → ℝ)
    {p : E} (r : ℕ) {A g B : ℝ} (hA : 1 ≤ A) (hg : 0 < g) (hB : 0 ≤ B)
    (hQ : ∀ i, JetAt r (fun q => Q q i) p A)
    (hD : ∀ i j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j (fun q => Q q i) p‖ ≤ g * A)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hunit : ∀ᶠ q in nhds p, ∀ i, ‖Q q i‖ = 1)
    (hword : ∀ w : LocWord I n, w.IsUnit → w.length ≤ r →
      ‖rotWord w F (Q p)‖ ≤ B / g ^ w.length) :
    let N := 1 + (Fintype.card (I × RotPlane n) : ℝ) * (2 ^ r) ^ 2 * A ^ 2
    JetAt r (F ∘ Q) p (B * N ^ r) := by
  intro N
  let M := (Fintype.card (I × RotPlane n) : ℝ)
  have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hcd : ContDiffAt ℝ r Q p := contDiffAt_pi.mpr fun i => (hQ i).smooth
  have H (k : ℕ) (w : LocWord I n) (hw : w.IsUnit) (hk : k + w.length ≤ r) :
      ‖iteratedFDeriv ℝ k (rotWord w F ∘ Q) p‖ ≤ B * N ^ k / g ^ w.length := by
    induction k using Nat.strong_induction_on generalizing w with
    | h k ih =>
      cases k with
      | zero => simpa [norm_iteratedFDeriv_zero] using hword w hw (by omega)
      | succ k =>
        let R := rotWord w F
        let J := fun (c : I × RotPlane n) q => rotDeriv c.1 (planeGenerator c.2) R (Q q)
        have hR := smooth_word F hF w
        have hE : fderiv ℝ (R ∘ Q) =ᶠ[nhds p] fun q =>
            ∑ c : I × RotPlane n, J c q • rotationCoeff Q c q := by
          have hcd' : ContDiffAt ℝ (k + 1 : ℕ) Q p :=
            hcd.of_le (by exact_mod_cast (show k + 1 ≤ r by omega))
          filter_upwards [hcd'.eventually (by simp), hunit.eventually_nhds] with q hq hu
          rw [pullback_derivative Q R (hq.differentiableAt (by simp))
            (hR.differentiable (by simp) _) hu]
          refine Finset.sum_congr rfl fun c _ => ?_
          ext u
          simp [J, mul_comm]
        let Z := B * N ^ k / g ^ (w.length + 1)
        have hZ : 0 ≤ Z := by positivity
        have hJ c : JetAt k (J c) p Z := by
          let w' := (c.1, planeGenerator c.2) :: w
          have hw' : LocWord.IsUnit w' := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact unit_plane c.2
            · exact hw a ha
          have hJcd : ContDiffAt ℝ k (J c) p :=
            ((smooth_word F hF w').of_le (by simp)).contDiffAt.comp p
              (hcd.of_le (by exact_mod_cast (show k ≤ r by omega)))
          refine ⟨hJcd, fun j hj => ?_⟩
          exact (ih j (by omega) w' hw' (by simp [w']; omega)).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hN hj) hB) (by positivity))
        have hC c := coefficient_jets Q c
          (show JetAt (k + 1) (fun q => Q q c.1) p A from
            ⟨(hQ c.1).smooth.of_le (by exact_mod_cast (show k + 1 ≤ r by omega)),
              fun j hj => (hQ c.1).norm_le j (by omega)⟩)
          (fun j hj => hD c.1 (j + 1) (by omega) (by omega))
        have hsum := JetAt.sum Finset.univ fun c _ => (hJ c).smul_fun (hC c)
        change ‖iteratedFDeriv ℝ (k + 1) (R ∘ Q) p‖ ≤ _
        rw [← norm_iteratedFDeriv_fderiv, (hE.iteratedFDeriv ℝ k).eq_of_nhds]
        refine (hsum.norm_le k le_rfl).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hk' : k ≤ r := by omega
        have hpow : (2 : ℝ) ^ k ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hk'
        calc
          _ ≤ M * (2 ^ r * Z * (2 ^ r * A * (g * A))) := by
            dsimp only [M]
            gcongr
          _ = (M * (2 ^ r) ^ 2 * A ^ 2) * (B * N ^ k / g ^ w.length) := by
            dsimp [Z]
            rw [pow_succ g]
            field_simp
          _ ≤ N * (B * N ^ k / g ^ w.length) := by
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
          _ = _ := by rw [pow_succ]; ring
  refine ⟨(hF.of_le (by simp)).contDiffAt.comp p hcd, fun j hj => ?_⟩
  have h := H j [] (by simp [LocWord.IsUnit]) (by simpa using hj)
  simp only [rotWord, List.length_nil, pow_zero, div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hj) hB)

end

end SigmaModel.LiftFlatScore
