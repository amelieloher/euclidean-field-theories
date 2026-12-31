module

public import SigmaModel.Proofs.Pin.Inputs.Fibre
public import SigmaModel.Proofs.Pin.Inputs.MomentTools
public import SigmaModel.Proofs.Pin.Inputs.ResidualAlgebra
public import SigmaModel.Proofs.Pin.LocalResidual.Error

/-! Horizontal one-step error, the finite-source Hölder estimate of L4623. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory
open scoped Matrix ENNReal

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)}
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
local notation "law" => R.law X J

theorem weight_smooth (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (i : Fin J)
    (S : PinSource (X.Grp (i.val+1)) n) :
    PinSmooth (fun q => sourceWeight (R.atLevel X k A (i.val+1) (X.pinHistory q)).1
      (R.atLevel X k A (i.val+1) (X.pinHistory q)).2 S) := by
  have h := atLevel_smooth A H hA (i.val+1)
  rcases S with a | ⟨a,b⟩
  · simpa only [sourceWeight] using h.1 a
  · simpa only [sourceWeight] using (h.2.1 a b).div_const 2

private theorem top_weight_bound {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (l : ℕ) (he : l = k.val) (s : PinSource (X.Grp l) n)
    (q : X.LocHistory J n) :
    ‖sourceWeight (R.atLevel X k A l q).1 (R.atLevel X k A l q).2 s‖ ≤ ‖(1:ℝ)‖ := by
  subst l
  rw [(PinTransport.proof X R k A).1 q]
  rcases s with a | ⟨a,b⟩
  · simp only [sourceWeight, norm_one]
    exact (PiLp.norm_apply_le (liftAtSite (A q) a.1) a.2).trans (hA.2.2.1 q a.1).1
  · simp [sourceWeight]

private theorem growth_weight_bounds (B : ℕ → ℝ) (p C : ℝ)
    (hG : PinGrowthAt R X B k A p C) (j : Fin J) (hj : j.val < k.val) :
    pinSup law p (fun x => fun q => liftAtSite (R.atLevel X k A j q).1 x) ≤
      ENNReal.ofReal (C*(B j/B k)^C) ∧
    pinSup law p (fun (xy : X.Grp j × X.Grp j) q =>
      pinBlock (R.atLevel X k A j q).2 xy.1 xy.2) ≤ ENNReal.ofReal (C*(B j/B k)^C) := by
  have h := hG j hj
  constructor
  · exact (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans h)
  · exact (le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans h)

theorem outgoing_weight_moment (H : SmoothData (X := X) R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (B : ℕ → ℝ) (p C : ℝ) (hp : 0 < p) (hC : 1 ≤ C) (hB : ∀ i ≤ k.val, 1 ≤ B i)
    (hanti : ∀ i j, i ≤ j → j ≤ k.val → B j ≤ B i)
    (hG : PinGrowthAt R X B k A p C) (i : Fin J) (hi : i.val < k.val)
    [IsProbabilityMeasure law] :
    pinSup law p (fun S q => sourceWeight (R.atLevel X k A (i.val+1) q).1
      (R.atLevel X k A (i.val+1) q).2 S) ≤ ENNReal.ofReal (C*(B i/B k)^C) := by
  apply Finset.sup_le
  intro s _
  have hm : MemLp (fun q => sourceWeight (R.atLevel X k A (i.val+1) q).1
      (R.atLevel X k A (i.val+1) q).2 s) (ENNReal.ofReal p) law :=
    (weight_smooth A H hA.2.1 i s).history_memLp law _
  by_cases he : i.val+1 = k.val
  · refine (eLpNorm_mono hm.aestronglyMeasurable (top_weight_bound A hA _ he s)).trans ?_
    have hratio : 1 ≤ B i/B k := (le_div_iff₀ (by linarith [hB k le_rfl])).mpr
      (by simpa using hanti i k hi.le le_rfl)
    have hpow := Real.one_le_rpow hratio (by linarith : 0 ≤ C)
    rw [eLpNorm_const _ (by simp [hp]) (IsProbabilityMeasure.ne_zero law)]
    simp only [enorm_one, MeasureTheory.measure_univ, ENNReal.one_rpow, mul_one]
    exact ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le hC hpow)
  · have hik : i.val+1 < k.val := by omega
    let j : Fin J := ⟨i.val+1,by have := k.isLt; omega⟩
    have h := growth_weight_bounds A B p C hG j hik
    have hratio : 0 ≤ B j/B k :=
      div_nonneg (zero_le_one.trans (hB j hik.le)) (zero_le_one.trans (hB k le_rfl))
    have hCj : ENNReal.ofReal (C*(B j/B k)^C) ≤ ENNReal.ofReal (C*(B i/B k)^C) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Real.rpow_le_rpow hratio
        (div_le_div_of_nonneg_right (hanti i j (by change i.val ≤ i.val+1; omega) hik.le)
          (zero_le_one.trans (hB k le_rfl))) (by linarith)
    rcases s with a | ⟨a,b⟩
    · have hh : eLpNorm (fun q => sourceWeight (R.atLevel X k A (i.val+1) q).1
          (R.atLevel X k A (i.val+1) q).2 (.inl a)) (ENNReal.ofReal p) law ≤
          eLpNorm (fun q => liftAtSite (R.atLevel X k A j q).1 a.1)
            (ENNReal.ofReal p) law := by
        apply eLpNorm_mono hm.aestronglyMeasurable
        intro q
        simp only [sourceWeight]
        exact PiLp.norm_apply_le (liftAtSite (R.atLevel X k A j q).1 a.1) a.2
      exact hh.trans ((le_pinSup law p (fun x q =>
        liftAtSite (R.atLevel X k A j q).1 x) a.1).trans (h.1.trans hCj))
    · have hh : eLpNorm (fun q => sourceWeight (R.atLevel X k A (i.val+1) q).1
          (R.atLevel X k A (i.val+1) q).2 (.inr (a,b))) (ENNReal.ofReal p) law ≤
          eLpNorm (fun q => pinBlock (R.atLevel X k A j q).2 a.1 b.1)
            (ENNReal.ofReal p) law := by
        apply eLpNorm_mono hm.aestronglyMeasurable
        intro q
        have hn := PiLp.norm_apply_le (pinBlock (R.atLevel X k A j q).2 a.1 b.1) (a.2,b.2)
        simp only [sourceWeight, Real.norm_eq_abs, abs_div, abs_two]
        exact (div_le_self (abs_nonneg ((R.atLevel X k A j q).2 a b))
          (by norm_num : (1:ℝ) ≤ 2)).trans hn
      exact hh.trans ((le_pinSup law p (fun (xy : X.Grp j × X.Grp j) q =>
        pinBlock (R.atLevel X k A j q).2 xy.1 xy.2) (a.1,b.1)).trans (h.2.trans hCj))

theorem horizontal_error_bound (H : SmoothData (X := X) R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (B : ℕ → ℝ) (p C E : ℝ) (hp : 1 ≤ p) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (hB : ∀ i ≤ k.val, 1 ≤ B i)
    (hanti : ∀ i j, i ≤ j → j ≤ k.val → B j ≤ B i)
    (hG : PinGrowthAt R X B k A (2*p) C) (i : Fin J) (hi : i.val < k.val)
    [IsProbabilityMeasure law] (x : X.Grp i)
    (hr : ∀ S, MemLp (fun q => X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
      (ENNReal.ofReal (2*p)) law)
    (hsum : (∑ S, eLpNorm (fun q => X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
      (ENNReal.ofReal (2*p)) law) ≤ ENNReal.ofReal E) :
    MemLp (fun q => liftGenerator (R.stepError X k A i q) x (q i.castSucc x))
      (ENNReal.ofReal p) law ∧
    eLpNorm (fun q => liftGenerator (R.stepError X k A i q) x (q i.castSucc x))
      (ENNReal.ofReal p) law ≤ ENNReal.ofReal (E*C*(B i/B k)^C) := by
  let h := fun S q => sourceWeight (R.atLevel X k A (i.val+1) q).1
    (R.atLevel X k A (i.val+1) q).2 S
  have hm (S) : MemLp (h S) (ENNReal.ofReal (2*p)) law :=
    (weight_smooth A H hA.2.1 i S).history_memLp law _
  have he := PinLocalError.proof (X.LocHistory J n) (PinSource (X.Grp (i.val+1)) n) n
    law p (ENNReal.ofReal E) hp ENNReal.ofReal_lt_top
    (fun S q => X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x) h hr hm hsum
  simp_rw [residual_action_eq A i hi (H.patch i hi)]
  refine ⟨he.1,he.2.trans ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul hE]
  exact mul_le_mul' le_rfl
    (outgoing_weight_moment A H hA B (2*p) C (by linarith) hC hB hanti hG i hi)

end SigmaModel.PinInputs

