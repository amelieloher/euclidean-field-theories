module

public import Phi44.Proofs.S7b.Calc.Parameter
public import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Calc.Smooth
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Conditional cumulants differentiated in the coarse field. Each coordinate
derivative inserts the corresponding block average (paper lines 1460–1463 and
1944–1946). -/

open MeasureTheory Filter Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

private theorem clm_expGrowth {X : Type} [Fintype X] (L : (X → ℝ) →L[ℝ] ℝ) :
    HasExpGrowth L := by
  refine ⟨L.continuous, ‖L‖, 1, fun x => ?_⟩
  rw [← Real.norm_eq_abs, one_mul]
  exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.add_one_le_exp ‖x‖]) (norm_nonneg _))

private theorem hessian_add_const {X : Type} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ}
    (hW : ContDiff ℝ 2 W) {c : ℝ} (hH : HessianGE c W) (a : ℝ) :
    HessianGE c (fun x => W x + a) := by
  have hp (i : X) : sitePartial i (fun x => W x + a) = sitePartial i W := by
    funext x
    have hc : fderiv ℝ (fun _ : X → ℝ => a) x = 0 := congrFun (fderiv_const a) x
    rw [sitePartial, fderiv_fun_add (hW.differentiable (by simp) x) (differentiableAt_const a),
      hc, add_zero]
    rfl
  intro x v
  simpa only [hp] using hH x v

private theorem append_cons_reindex {Ω : Type} {l n : ℕ} (F : Fin l → Ω) (Y : Ω) (G : Fin n → Ω) :
    ∃ e : Fin (l + (n + 1)) ≃ Fin ((l + n) + 1),
      Fin.append F (Fin.cons Y G) = fun i => @Fin.cons _ (fun _ => Ω) Y (Fin.append F G) (e i) := by
  let e₀ : Fin ((l + 1) + n) ≃ Fin ((l + 1) + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (finRotate (l + 1)) (Equiv.refl (Fin n))).trans finSumFinEquiv)
  have he (i : Fin ((l + 1) + n)) :
      Fin.append (Fin.snoc F Y) G i = Fin.append (Fin.cons Y F) G (e₀ i) := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    simp only [e₀, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases j <;> simp [Fin.snoc_eq_cons_rotate]
  refine ⟨(finCongr (Nat.succ_add_eq_add_succ l n).symm).trans
    (e₀.trans (finCongr (Nat.add_right_comm l 1 n))), ?_⟩
  funext i
  rw [Fin.append_right_cons, Function.comp_apply, he, Fin.append_cons]
  rfl

section Coarse

variable {b N : ℕ} [NeZero b] [NeZero N]

private noncomputable def coarseTilt (b N : ℕ) [NeZero b] [NeZero N] (x : TorusField (b * N)) :
    TorusField N →L[ℝ] ℝ :=
  ∑ j : TorusSite N, calcBlockCoordinate b N j x • ContinuousLinearMap.proj j

private theorem coarseTilt_apply (x : TorusField (b * N)) (z : TorusField N) :
    coarseTilt b N x z = ∑ j, z j * calcBlockCoordinate b N j x := by
  simp [coarseTilt, _root_.sum_apply, smul_apply, mul_comm]

private theorem coarseTilt_continuous : Continuous (coarseTilt b N) := by
  unfold coarseTilt
  fun_prop

private theorem coarseTilt_bound (x : TorusField (b * N)) :
    ‖coarseTilt b N x‖ ≤
      (∑ j : TorusSite N, ‖calcBlockCoordinate b N j‖ * ‖(ContinuousLinearMap.proj
        (R := ℝ) (φ := fun _ : TorusSite N => ℝ) j)‖) * ‖x‖ := by
  rw [coarseTilt, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((calcBlockCoordinate b N j).le_opNorm x) (norm_nonneg _)

private theorem coarseCumulant_smooth (V : TorusField (b * N) → ℝ)
    (hD : ∀ z : TorusField N, HasGibbsDensity (conditionalPotential b V z))
    (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (conditionalLaw b V (0 : TorusField N)))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i)) :
    ContDiff ℝ ∞ (fun z => jointCumulant (conditionalLaw b V z) F) := by
  have : IsProbabilityMeasure (conditionalLaw b V (0 : TorusField N)) := (hD 0).isProbabilityMeasure
  have h (Q : Finset (Fin l)) :
      ContDiff ℝ ∞ (fun z => ∫ x, ∏ i ∈ Q, F i x ∂conditionalLaw b V z) := by
    have heq : (fun z => ∫ x, ∏ i ∈ Q, F i x ∂conditionalLaw b V z) =
        fun z => ∫ x, ∏ i ∈ Q, F i x ∂((conditionalLaw b V (0 : TorusField N)).tilted
          (fun x => coarseTilt b N x z)) := by
      funext z
      simp only [coarseTilt_apply, calcConditional_tilt V z hD]
    rw [heq]
    exact calcTiltedMoment_smooth hm coarseTilt_continuous
      (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      coarseTilt_bound (calcExpGrowth_prod F hF Q)
  unfold jointCumulant
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_prod fun Q _ => h Q)

private theorem affine_coarsePotential (V : TorusField (b * N) → ℝ)
    (z : TorusField N) (y : TorusSite N) (t : ℝ) :
    let w := z - t • Pi.single y 1
    (fun x => conditionalPotential b V z x + t * calcBlockCoordinate b N y x) =
      fun x => conditionalPotential b V w x + (calcQuadratic z - calcQuadratic w) := by
  dsimp only
  funext x
  rw [calcConditional_expand V z x, calcConditional_expand V (z - t • Pi.single y 1) x]
  have hs : (∑ j, (z - t • (Pi.single y 1 : TorusField N)) j * calcBlockCoordinate b N j x) =
      (∑ j, z j * calcBlockCoordinate b N j x) - t * calcBlockCoordinate b N y x := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib,
      mul_assoc, ← mul_sum]
    congr 1
    simp [Pi.single_apply, ite_mul]
  rw [hs]
  ring

private theorem coarseCumulant_partial
    (h1 : JointCumulant.hasDerivWithinAt_family.Stmt) (h3 : GibbsLaw.ExpMoments.Stmt)
    (V : TorusField (b * N) → ℝ) {c : ℝ} (hc : 0 < c) (hV : HasBoundedHigherDerivs V)
    (hH : ∀ z : TorusField N, HessianGE c (conditionalPotential b V z))
    (hD : ∀ z : TorusField N, HasGibbsDensity (conditionalPotential b V z))
    (l : ℕ) (hl : 1 ≤ l) (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    (hs : ContDiff ℝ ∞ (fun z => jointCumulant (conditionalLaw b V z) F))
    (z : TorusField N) (y : TorusSite N) :
    sitePartial y (fun w => jointCumulant (conditionalLaw b V w) F) z =
      jointCumulant (conditionalLaw b V z) (Fin.cons (calcBlockCoordinate b N y) F) := by
  let e : TorusField N := Pi.single y 1
  let w := fun t : ℝ => z - t • e
  let W := conditionalPotential b V z
  let Y := calcBlockCoordinate b N y
  have hdens (t : ℝ) : gibbsLaw (fun x => W x + t * Y x) = conditionalLaw b V (w t) := by
    rw [affine_coarsePotential V z y t, gibbsLaw, conditionalLaw, gibbsLaw]
    have he : (fun x => -(conditionalPotential b V (w t) x + (calcQuadratic z - calcQuadratic (w t)))) =
        (fun x => -conditionalPotential b V (w t) x + (calcQuadratic (w t) - calcQuadratic z)) := by
      funext x
      ring
    change volume.tilted _ = _
    rw [he]
    exact calcTilt_add_const volume (hD (w t)).1 _
  have hY : ContDiff ℝ 2 (fun x => Y x) := Y.contDiff
  have hHa (t : ℝ) : HessianGE c (fun x => W x + t * Y x) := by
    rw [affine_coarsePotential V z y t]
    exact hessian_add_const (calcPotential_smooth V hV (w t)) (hH (w t)) _
  have hd := (jointCumulantDerivParameter_of h1 h3 _ W Y c 0 hc
    (calcPotential_smooth V hV z) hY (clm_expGrowth Y) (Eventually.of_forall hHa) l hl F hF).2.2
  simp_rw [hdens] at hd
  have hw : w 0 = z := by simp [w]
  rw [hw] at hd
  have hpath : HasDerivAt w (-e) 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) z).fun_sub ((hasDerivAt_id (0 : ℝ)).smul_const e)
    simpa only [w, id_eq, one_smul, zero_sub] using hh
  have hdiff : HasFDerivAt (fun z => jointCumulant (conditionalLaw b V z) F)
      (fderiv ℝ (fun z => jointCumulant (conditionalLaw b V z) F) z) (w 0) :=
    hw.symm ▸ (hs.differentiable (by simp) z).hasFDerivAt
  have heq := (hdiff.comp_hasDerivAt 0 hpath).unique hd
  simpa only [sitePartial, e, Y, map_neg, neg_inj] using heq

/-- Smoothness and iterated coordinate derivatives of the conditional cumulant. -/
public theorem jointCumulantDerivCoarse_of (h1 : Phi44.JointCumulant.hasDerivWithinAt_family.Stmt)
    (h2 : Phi44.JointCumulant.reindex.Stmt) (h3 : Phi44.GibbsLaw.ExpMoments.Stmt) :
    Phi44.JointCumulant.DerivCoarse.Stmt := by
  intro b _ N _ V c hc hV hH l hl F hF
  have he (z : TorusField N) :=
    h3 (TorusSite (b * N)) (conditionalPotential b V z) c hc (calcPotential_smooth V hV z) (hH z)
  have hD (z : TorusField N) := (he z).1
  have hm (z : TorusField N) {m : ℕ} (G : Fin m → TorusField (b * N) → ℝ)
      (hG : ∀ i, HasExpGrowth (G i)) : HasJointMoments (conditionalLaw b V z) G :=
    fun Q => calcExpGrowth_integrable (he z).2.2 (calcExpGrowth_prod G hG Q)
  have hs {m : ℕ} (G : Fin m → TorusField (b * N) → ℝ) (hG : ∀ i, HasExpGrowth (G i)) :=
    coarseCumulant_smooth V hD (he 0).2.2 G hG
  let Y := fun y : TorusSite N => (calcBlockCoordinate b N y : TorusField (b * N) → ℝ)
  have hApp {n : ℕ} (ys : Fin n → TorusSite N) (i : Fin (l + n)) :
      HasExpGrowth (Fin.append F (Y ∘ ys) i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact hF j
    · intro j
      rw [Fin.append_right]
      exact clm_expGrowth (calcBlockCoordinate b N (ys j))
  refine ⟨hD, hs F hF, fun n z ys => ⟨hm z _ (hApp ys), ?_⟩⟩
  change derivEntry n (fun z => jointCumulant (conditionalLaw b V z) F) z ys =
    jointCumulant (conditionalLaw b V z) (Fin.append F (Y ∘ ys))
  induction n generalizing z with
  | zero => simp only [derivEntry, iteratedFDeriv_zero_apply, Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id]
  | succ n ih =>
    have hd := (hs F hF).differentiable_iteratedFDeriv (m := n) (n := ∞) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) z
    have hEntry : derivEntry n.succ (fun z => jointCumulant (conditionalLaw b V z) F) z ys =
        sitePartial (ys 0) (fun w => derivEntry n (fun z => jointCumulant (conditionalLaw b V z) F) w
          (Fin.tail ys)) z := hd.iteratedFDeriv_succ_apply_left'
    simp_rw [hEntry, ih]
    let G := Fin.append F (Y ∘ Fin.tail ys)
    have hG : ∀ i, HasExpGrowth (G i) := hApp (Fin.tail ys)
    have hcons : ∀ i, HasExpGrowth (@Fin.cons _ (fun _ => TorusField (b * N) → ℝ) (Y (ys 0)) G i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact clm_expGrowth (calcBlockCoordinate b N (ys 0))
      · exact hG j
    rw [coarseCumulant_partial h1 h3 V hc hV hH hD (l + n) (by omega) G hG (hs G hG)]
    obtain ⟨e, heq⟩ := append_cons_reindex F (Y (ys 0)) (Y ∘ Fin.tail ys)
    have hys : Y ∘ ys = Fin.cons (Y (ys 0)) (Y ∘ Fin.tail ys) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have : IsProbabilityMeasure (conditionalLaw b V z) := (he z).2.1
    rw [hys, heq]
    exact (h2 _ _ _ _ _ e inferInstance (hm z _ hcons)).symm

end Coarse

end Phi44.Proofs
