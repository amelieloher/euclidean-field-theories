module

public import SigmaModel.Proofs.Pin.Inputs.VerticalControl
public import SigmaModel.Proofs.Pin.Inputs.Recenter
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Convert one-step accuracy and column errors into the recentered coefficient bound,
L4623 and L4705–L4707. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory Bg SpinPredictionBounds
open scoped ENNReal

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
local notation "law" => R.law X J

theorem growth_mono (B : ℕ → ℝ) (p C C' : ℝ) (hC : 0 < C) (hle : C ≤ C')
    (hB : ∀ i ≤ k.val, 1 ≤ B i) (hanti : ∀ i ≤ k.val, B k ≤ B i)
    (hG : PinGrowthAt R X B k A p C) : PinGrowthAt R X B k A p C' := by
  intro i hi
  refine (hG i hi).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hr : 1 ≤ B i/B k :=
    (le_div_iff₀ (by linarith [hB k le_rfl])).mpr (by simpa using hanti i hi.le)
  exact mul_le_mul hle (Real.rpow_le_rpow_of_exponent_le hr hle) (by positivity)
    (hC.le.trans hle)

theorem step_error_bound (H : SmoothData (X := X) R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (B : ℕ → ℝ) (p C E V : ℝ) (hp : 1 ≤ p) (hC : 1 ≤ C) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hB : ∀ i ≤ k.val, 1 ≤ B i)
    (hanti : ∀ i j, i ≤ j → j ≤ k.val → B j ≤ B i)
    (hG : PinGrowthAt R X B k A (2*p) C) (i : Fin J) (hi : i.val < k.val)
    [IsProbabilityMeasure law] (hvert : VerticalControl R X i p V)
    (hr : ∀ x S, MemLp (fun q => X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
      (ENNReal.ofReal (2*p)) law)
    (hsum : ∀ x, (∑ S, eLpNorm (fun q =>
      X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
      (ENNReal.ofReal (2*p)) law) ≤ ENNReal.ofReal E) :
    ∀ a, eLpNorm (fun q => R.stepError X k A i q a) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal ((E+V)*C*(B i/B k)^C) := by
  have hw := outgoing_weight_moment A H hA B (2*p) C (by linarith) hC hB hanti hG i hi
  have hBi := hB i hi.le
  have hBk := hB k le_rfl
  have hR : 0 ≤ C*(B i/B k)^C := by positivity
  have hV' := fun x => vertical_control_bound A H hA i hi p V _ hp hR hvert hw x
  have hH' := fun x => horizontal_error_bound A H hA B p C E hp hC hE hB hanti hG
    i hi x (hr x) (hsum x)
  have he := PinTransportError.proof (X.LocHistory J n) (X.Grp i) n law p hp
    (fun q => q i.castSucc) (R.stepError X k A i) (measurable_pi_apply i.castSucc)
    (fun x => ⟨vertical_mem A H hA.2.1 i hi p x,(hH' x).1⟩)
  have hsup : pinSup law p (fun x q => liftAtSite (R.stepError X k A i q) x) ≤
      ENNReal.ofReal ((E+V)*C*(B i/B k)^C) := by
    refine he.2.trans ?_
    have h1 : pinSup law p
        (fun x q => liftAtSite (pinVertical (q i.castSucc) (R.stepError X k A i q)) x) ≤
        ENNReal.ofReal (V*(C*(B i/B k)^C)) := Finset.sup_le fun x _ => hV' x
    have h2 : pinSup law p
        (fun x q => liftGenerator (R.stepError X k A i q) x (q i.castSucc x)) ≤
        ENNReal.ofReal (E*C*(B i/B k)^C) := Finset.sup_le fun x _ => (hH' x).2
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro a
  refine (eLpNorm_mono ((stepError_smooth A H hA.2.1 i hi a).history_memLp law
    (ENNReal.ofReal p)).aestronglyMeasurable
    (fun q => PiLp.norm_apply_le (liftAtSite (R.stepError X k A i q) a.1) a.2)).trans ?_
  exact (le_pinSup law p (fun x q => liftAtSite (R.stepError X k A i q) x) a.1).trans hsup

private theorem step_power {b B Bk a M C K : ℝ}
    (hb : 1 ≤ b) (hB : 1 ≤ Bk) (hanti : Bk ≤ B) (hcomp : B/2 ≤ b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : M+C+3 < a) (hM : 0 < M) :
    K*b^(-a)*C*(B/Bk)^C ≤ (K*C*2^a)*B^(-M-2) := by
  have hb0 : 0 < b := by linarith
  have hB0 : 0 < B := by linarith
  have hk0 : 0 < Bk := by linarith
  have hA : 0 < a := by linarith
  have hb' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < B/2) hcomp (by linarith : -a ≤ 0)
  have hr : (B/Bk)^C ≤ B^C :=
    Real.rpow_le_rpow (by positivity) (div_le_self hB0.le hB) hC
  calc
    _ ≤ K*(B/2)^(-a)*C*B^C := by gcongr
    _ = K*C*2^a*B^(C-a) := by
      rw [Real.div_rpow hB0.le (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul]
      calc
        _ = K*C*2^a*(B^(-a)*B^C) := by ring
        _ = _ := by rw [← Real.rpow_add hB0]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hB.trans hanti) (by linarith)) (by positivity)

theorem recentered_error_bound (H : KernelData R X k φ ρ H₀)
    {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (B : ℕ → ℝ) (β p M a C Kstep Kscore : ℝ)
    (hp : 2 ≤ p) (hM : 0 < M) (hC : 1 ≤ C)
    (ha : M+C+3 < a) (hKstep : 0 ≤ Kstep) (hKscore : 0 ≤ Kscore)
    (hL : 2 ≤ L) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH₀ : 0 ≤ H₀)
    (hB : ∀ i ≤ k.val, 1 ≤ B i)
    (hanti : ∀ i j, i ≤ j → j ≤ k.val → B j ≤ B i)
    (hrem : ∀ i ≤ k.val, IsRemaining n β ((L:ℝ)^i) (B i))
    (hcomp : ∀ i < k.val, B i/2 ≤ R.strength i)
    (hb : ∀ i < k.val, 1 ≤ R.strength i)
    (hlog : ∀ i < k.val, Real.log (R.lift i).strength^26 ≤ B i)
    (hG : PinGrowthAt R X B k A (2*p) C)
    [IsProbabilityMeasure law]
    (hstep : ∀ (i : Fin J), i.val < k.val → ∀ a',
      eLpNorm (fun q => R.stepError X k A i q a') (ENNReal.ofReal p) law ≤
      ENNReal.ofReal (Kstep*(R.strength i)^(-a)*C*(B i/B k)^C))
    (hscore : ∀ (i j : Fin J), i.val < j.val → j.val < k.val → ∀ a',
      eLpNorm (fun q => X.pinScore R.lift R.grid R.strength R.beta i j q a')
        (ENNReal.ofReal (2*p)) law ≤ ENNReal.ofReal (Kscore*(B i)^(-a))) :
    let P := (Fintype.card (RotPlane n):ℝ)
    let D := (P+1)*(1+2*H₀/(1-ρ))
    let V := P*(Kstep*C*2^a+D*(49*P*Kscore*C)/(stiffGamma n L))
    ∀ (i : Fin J), i.val < k.val → ∀ x,
      eLpNorm (fun q => liftAtSite (R.error X k A i q) x) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal (V*B i^(-M)) := by
  intro P D V i hi x
  have hp' : 1 ≤ p := by linarith
  have hBi : 1 ≤ B i := hB i hi.le
  have hBi0 : 0 < B i := by linarith
  have hBk0 : 0 < B k := by linarith [hB k le_rfl]
  have hC0 : 0 ≤ C := by linarith
  have hγ := gamma_pos H.dimension hL
  have hP : 0 ≤ P := by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let E := Kstep*C*2^a*(B i)^(-M-2)
  let W := 49*P*Kscore*C*(B i)^(-M-2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hs a' := (hstep i hi a').trans (ENNReal.ofReal_le_ofReal
    (step_power (hb i hi) (hB k le_rfl) (hanti i k hi.le le_rfl) (hcomp i hi)
      hC0 hKstep ha hM))
  have hc (j : Fin J) (hij : i.val < j.val) (hj : j.val < k.val) (a' : LiftLabel (X.Grp j) n) :
      eLpNorm (fun q => pinInsert (X.pinScore R.lift R.grid R.strength R.beta i j q)
        (R.tensor X k A j q) a') (ENNReal.ofReal p) law ≤ ENNReal.ofReal W := by
    have hBj : 0 < B j := by linarith [hB j hj.le]
    refine (insert_moment A H hA.2.1 i j hij hj p _ _ hp' (by positivity)
      (by positivity) (hscore i j hij hj)
      (growth_tensor_moment A B (2*p) C (fun l hl => by linarith [hB l hl]) hG j hj) a').trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hr : (B j/B k)^C ≤ (B i)^C :=
      Real.rpow_le_rpow (by positivity) ((div_le_self hBj.le (hB k le_rfl)).trans
        (hanti i j hij.le hj.le)) hC0
    calc
      _ ≤ 49*B j*P*(Kscore*B i^(-a))*(C / B j * B i^C) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hlog j hj) (by norm_num)) hP) (by positivity)
        · exact mul_le_mul_of_nonneg_left hr (by positivity)
        · positivity
        · positivity
      _ = 49*P*Kscore*C*B i^(C-a) := by
        have he : B i^(-a)*B i^C = B i^(C-a) := by
          rw [← Real.rpow_add hBi0]
          congr 1
          ring
        rw [← he]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hBi (by linarith)) (by positivity)
  have hl : ((k.val-i.val : ℕ):ℝ) ≤ B i / stiffGamma n L := by
    apply (le_div_iff₀ hγ).mpr
    have h := (remaining_spacing H.dimension hL (hrem i hi.le) (hrem k le_rfl) hi.le
      (hB k le_rfl)).1
    nlinarith [hB k le_rfl]
  let U := Kstep*C*2^a+D*(49*P*Kscore*C)/(stiffGamma n L)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hpow : B i^(-M-2) ≤ B i^(-M) :=
    Real.rpow_le_rpow_of_exponent_le hBi (by linarith)
  have hpow' : B i*B i^(-M-2) ≤ B i^(-M) := by
    nth_rw 1 [← Real.rpow_one (B i)]
    rw [← Real.rpow_add hBi0]
    exact Real.rpow_le_rpow_of_exponent_le hBi (by linarith)
  have hscalar (τ : RotPlane n) :
      eLpNorm (fun q => R.error X k A i q (x,τ)) (ENNReal.ofReal p) law ≤
        ENNReal.ofReal (U*B i^(-M)) := by
    refine (total_error_scalar A H hA.2.1 (by omega) hρ hρ' hH₀ i hi p E W hp' hE hW
      hs hc (x,τ)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change E + ((k.val-i.val : ℕ):ℝ)*(D*W) ≤ _
    calc
      _ ≤ E + (B i / stiffGamma n L)*(D*W) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hl (mul_nonneg hD hW)) _
      _ = (Kstep*C*2^a)*B i^(-M-2) +
          (D*(49*P*Kscore*C)/(stiffGamma n L))*(B i*B i^(-M-2)) := by
        dsimp [E,W]
        ring
      _ ≤ U*B i^(-M) := by
        dsimp only [U]
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity))
          (mul_le_mul_of_nonneg_left hpow' (by positivity))
  refine (site_moment_of_coord (fun q => R.error X k A i q) x (U*B i^(-M)) hp'
    (by positivity) (fun τ =>
      (error_smooth A H.toSmoothData hA.2.1 i hi (x,τ)).history_memLp law _) hscalar).trans_eq ?_
  congr 1
  change P*(U*B i^(-M)) = (P*U)*B i^(-M)
  ring

end SigmaModel.PinInputs

