module

public import SigmaModel.Proofs.Mob.Radial.ReferenceTest
public import SigmaModel.Proofs.Spin.Contraction.Alignment
public import SigmaModel.Proofs.Spin.Contraction.Centering
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import SigmaModel.Defs.FormCalc.Basic

/-!
# Initial aligned subtraction
L5243. The aligned value is a multiple of the harmonic, and removing it
against a normalized reference gives a centered test.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinContraction SpinPredictionBounds CostAngleChord SpinGrouped
open scoped ENNReal

theorem tensorOne_equiv {S : Finset Lattice} {n : ℕ} (hn : 2 ≤ n)
    (W : (S → Amb n) → Amb n)
    (h : ∀ q : Config S n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
      W (ambientConfig (rotConfig g q)) = g (W (ambientConfig q))) :
    SpinEquivariant (degreeOneIso n ∘ W) := by
  constructor
  · intro q
    constructor
    · intro σ I
      have he : I ∘ σ = I := funext fun a => congrArg I (Subsingleton.elim (σ a) a)
      rw [he]
    · intro a b hab
      exact (hab (Subsingleton.elim _ _)).elim
  · intro g q
    change degreeOneIso n (W (ambientConfig (rotConfig g q))) =
      tensorRot g (degreeOneIso n (W (ambientConfig q)))
    rw [h]
    let v := W (ambientConfig q)
    change degreeOneIso n (g v) = tensorRotationIsometry g (degreeOneIso n v)
    by_cases hv : v = 0
    · simp [hv]
    · let e : Sph n := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩
      have he : ‖v‖ • (e : Amb n) = v := by
        change ‖v‖ • (‖v‖⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      obtain ⟨P, c, hP⟩ := Harmonics.proof n 1 hn
      have hr : harmonic 1 (rotSpin g e : Amb n) =
          tensorRot g (harmonic 1 (e : Amb n)) := by
        rw [← (HarmonicDefs.proof n 1 P c hP).2 (rotSpin g e),
          ← (HarmonicDefs.proof n 1 P c hP).2 e]
        exact Harmonics.harmonic_rotate P c hP g e
      have hr' : degreeOneIso n (g (e : Amb n)) =
          tensorRotationIsometry g (degreeOneIso n (e : Amb n)) := by
        rw [harmonic_one_eq, harmonic_one_eq] at hr
        exact hr
      calc
        _ = degreeOneIso n (g (‖v‖ • (e : Amb n))) := by rw [he]
        _ = tensorRotationIsometry g (degreeOneIso n (‖v‖ • (e : Amb n))) := by
          simp only [map_smul, hr']
        _ = _ := by rw [he]

theorem cOne_comp_iso {S : Finset Lattice} {n : ℕ}
    (W : (S → Amb n) → Amb n) (h : SpinCOne W) :
    SpinCOne (degreeOneIso n ∘ W) := by
  obtain ⟨U,hU,hW,hq⟩ := h
  exact ⟨U,hU,(degreeOneIso n).toContinuousLinearEquiv.contDiff.comp_contDiffOn hW,hq⟩

/-- The first centered remainder, with a direct bound in terms of tangent velocities. -/
theorem initial_centered {S : Finset Lattice} {n l : ℕ} {b J A M D : ℝ} {Dref : S → ℝ}
    (hn : 2 ≤ n) (hM : 0 ≤ M) (hD : 0 ≤ D) (o : S)
    (W : (S → Amb n) → Tensor n l) (V : ReferenceTest (n := n) (l := l) A Dref)
    (hW : SpinCOne W) (heW : SpinEquivariant W)
    (hbW : ∀ q : Config S n, ‖W (ambientConfig q)‖ ≤ M)
    (hdW : ∀ q : Config S n, spinGood b 3 q → ∀ u, SpinVelocity o b q u →
      ‖fderiv ℝ W (ambientConfig q) u‖ ≤ D)
    (D' : ℝ) (hD' : 0 ≤ D')
    (hdV : ∀ q : Config S n, spinGood b 3 q → ∀ u, SpinVelocity o b q u →
      ‖fderiv ℝ V.val (ambientConfig q) u‖ ≤ D') :
    ∃ a : ℝ, |a| ≤ M ∧ ∃ R : CenteredTest (n := n) (l := l) o b J (D + M * D'),
      R.val = W - a • V.val := by
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  let a := inner ℝ (harmonic l (e : Amb n)) (W (fun _ => e))
  have ha : |a| ≤ M := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right (norm_harmonic_le _ _) (norm_nonneg _)).trans
      (by
        have h := hbW (fun _ => e)
        change ‖W (fun _ => (e : Amb n))‖ ≤ M at h
        simpa using h)
  have halign := alignment_coefficient hn e (fun v => W (fun _ => v))
    (fun v => heW.1 (fun _ => v)) (fun g v => heW.2 g (fun _ => v))
  let R : (S → Amb n) → Tensor n l := W - a • V.val
  have hR : SpinCOne R := by
    obtain ⟨U,hU,hWU,hq⟩ := hW
    obtain ⟨U',hU',hVU',hq'⟩ := V.smooth
    refine ⟨U ∩ U',hU.inter hU', ?_, fun q => ⟨hq q,hq' q⟩⟩
    change ContDiffOn ℝ 1 (fun q => W q - a • V.val q) _
    exact (hWU.mono Set.inter_subset_left).sub
      ((hVU'.mono Set.inter_subset_right).const_smul a)
  have hnear : SpinTestNear b R := by
    obtain ⟨U,hU,hd,hq⟩ := hR
    exact ⟨U,hU,hd,fun q _ => hq q⟩
  have hder (q : Config S n) (hq : spinGood b 3 q) (u : S → Amb n)
      (hu : SpinVelocity o b q u) :
      ‖fderiv ℝ R (ambientConfig q) u‖ ≤ D + M * D' := by
    rw [show R = W - a • V.val from rfl, fderiv_sub (cOne_diff hW q)
      ((cOne_diff V.smooth q).const_smul a), fderiv_const_smul (cOne_diff V.smooth q),
      sub_apply, smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (hdW q hq u hu)
      (mul_le_mul ha (hdV q hq u hu) (norm_nonneg _) hM)
  obtain ⟨h₆,h₁₀⟩ := spinSemi_from_derivative hn o R hnear (by positivity) hder
  refine ⟨a,ha,⟨R,hnear,?_,?_,h₆,h₁₀⟩,rfl⟩
  · exact equivariant_sub_smul W V.val heW V.equiv a
  · intro v
    dsimp [R]
    rw [halign v, V.aligned, sub_self]

/-- A bound on the specified Parseval frame gives a bound for the site seminorm. -/
theorem siteDeriv_of_frame {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (I → Amb n) → E) (q : Config I n) (D : ℝ) (_hD : 0 ≤ D)
    (h : ∀ a : I × Fin n, ‖fderiv ℝ F (ambientConfig q) (FormCalc.frame q a)‖ ≤ D) :
    ∀ y, spinSiteDeriv F q y ≤ ENNReal.ofReal ((n : ℝ) * D) := by
  intro y
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
  have he : Pi.single y v = ∑ i, v i • FormCalc.frame q (y,i) := by
    classical
    have hv' : ∑ i, v i • tang (q y : Amb n) (basisVec i) = v := by
      simp only [tang, smul_sub, Finset.sum_sub_distrib, smul_smul,
        FormClasses.inner_basisVec]
      have heq : ∑ i, v i * (q y : Amb n) i = 0 := by
        calc
          _ = inner ℝ (q y : Amb n) (∑ i, v i • basisVec i) := by
            simp only [inner_sum, real_inner_smul_right, FormClasses.inner_basisVec]
          _ = 0 := by rw [FormClasses.sum_smul_basisVec, ht]
      rw [← Finset.sum_smul, heq, zero_smul, sub_zero, FormClasses.sum_smul_basisVec]
    ext x
    simp only [FormCalc.frame, FormCalc.ambFrame, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply]
    by_cases hx : x = y
    · subst x
      simp only [ite_true]
      exact congrFun (congrArg WithLp.ofLp hv'.symm) _
    · simp [hx]
  rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      have hcoord : |v i| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ _).trans hv
      exact (mul_le_mul (hcoord) (h (y,i)) (norm_nonneg _) (by positivity)).trans_eq (one_mul D)
    _ = _ := by simp

end SigmaModel.MobRadialBounds
