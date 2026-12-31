module

public import SigmaModel.Proofs.Pin.Inputs.ErrorBudget
public import SigmaModel.Proofs.Pin.Inputs.CountReady
public import SigmaModel.Proofs.Pin.Inputs.RangeScales

/-! Fixed-history assembly of the primitive coefficient inputs at L4699–L4707. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory Bg
open scoped ENNReal

variable {n L J : ℕ} [NeZero L] {R : PinRun n L}
variable {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}
local notation "X" => rectChain t w
local notation "law" => R.law X J

theorem history_result (H : KernelData R X k φ ρ H₀)
    {S : Set ((X).Grp k)} (A : (X).LocHistory J n → LiftLabel ((X).Grp k) n → ℝ)
    (hA : PinStart X k S A) (ht : 3 ≤ t 0) (hw : 3 ≤ w 0) (hL : 2 ≤ L)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH₀ : 0 ≤ H₀)
    (B : ℕ → ℝ) (j : ℕ) (hkj : k.val ≤ j)
    (p M a Cr Cp C₂ Cg Klocal Kvert Kscore Ce : ℝ)
    (hp : 2 ≤ p) (hM : 0 < M) (hC₂ : 1 ≤ C₂) (hCg : 0 < Cg)
    (ha : M+C₂+3 < a) (hKl : 0 ≤ Klocal) (hKv : 0 ≤ Kvert) (hKs : 0 ≤ Kscore)
    (hCp : max Cg (23*7*2^13*(Fintype.card (RotPlane n):ℝ)*Cg) ≤ Cp)
    (hCe : 23*(Fintype.card (RotPlane n):ℝ)*((Klocal+Kvert)*C₂*2^a+
      ((Fintype.card (RotPlane n):ℝ)+1)*(1+2*H₀/(1-ρ))*
      (49*(Fintype.card (RotPlane n):ℝ)*Kscore*C₂)/(stiffGamma n L)) ≤ Ce)
    (hB : ∀ i ≤ k.val, 1 < B i)
    (hanti : ∀ i j, i ≤ j → j ≤ k.val → B j ≤ B i)
    (hrem : ∀ i ≤ k.val, IsRemaining n R.beta ((L:ℝ)^i) (B i))
    (hcomp : ∀ i < k.val, B i/2 ≤ R.strength i)
    (hb : ∀ i < k.val, 1 ≤ R.strength i)
    (hlog : ∀ i < k.val, Real.log (R.lift i).strength ≤ 2*(1+Real.log (B i)))
    (hlog26 : ∀ i < k.val, Real.log (R.lift i).strength^26 ≤ B i)
    (hRange : PinRangeAt R X B k A S Cr)
    (hr : Cr*(L:ℝ)^k.val*(1+Real.log (B k))^30 ≤ (L:ℝ)^j)
    (hG : PinGrowthAt R X B k A p Cg)
    (hG₂ : PinGrowthAt R X B k A (2*p) C₂)
    (hvert : ∀ (i : Fin J), i.val < k.val →
      Nonempty (VerticalControl R X i p (Kvert*(R.strength i)^(-a))))
    (hloc : ∀ (i : Fin J), i.val < k.val → ∀ x,
      (∀ S, MemLp (fun q => (X).pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
        (ENNReal.ofReal (2*p)) law) ∧
      (∑ S, eLpNorm (fun q => (X).pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
        (ENNReal.ofReal (2*p)) law) ≤ ENNReal.ofReal (Klocal*(R.strength i)^(-a)))
    (hscore : ∀ (i l : Fin J), i.val < l.val → l.val < k.val → ∀ a',
      eLpNorm (fun q => (X).pinScore R.lift R.grid R.strength R.beta i l q a')
        (ENNReal.ofReal (2*p)) law ≤ ENNReal.ofReal (Kscore*(B i)^(-a))) :
    (∀ (i : Fin J), i.val < k.val → (X).IsLocFuture i.val (R.error X k A i)) ∧
      PinRangeAt R X B k A S Cr ∧ PinFibreReady R k A ∧
      (PinInSquare X R k j S → PinCountReady R X B k A p M Cp Ce Cp j) := by
  let P := (Fintype.card (RotPlane n):ℝ)
  let D := (P+1)*(1+2*H₀/(1-ρ))
  let V := P*((Klocal+Kvert)*C₂*2^a+D*(49*P*Kscore*C₂)/(stiffGamma n L))
  have hγ := SpinPredictionBounds.gamma_pos H.dimension hL
  have hV : 0 ≤ V := by dsimp [V,D,P]; positivity
  obtain ⟨Ag,hAg⟩ := H.steps
  let : IsProbabilityMeasure law :=
    (LocHistoryMarginals.proof n H.dimension R.grid Ag R.strength R.beta J X H.compatible hAg).1
  refine ⟨fun i hi => error_future A H.toSmoothData hA i hi,hRange,
    fibre_ready H.toSmoothData ht hw hA,?_⟩
  intro hSquare
  have hB' (i : ℕ) (hi : i ≤ k.val) : 1 ≤ B i := (hB i hi).le
  have hTensor := fun i hi => growth_tensor_moment A B p Cg
    (fun i hi => by linarith [hB i hi]) hG i hi
  have hstep (i : Fin J) (hi : i.val < k.val) (a' : LiftLabel ((X).Grp i) n) :
      eLpNorm (fun q => R.stepError X k A i q a') (ENNReal.ofReal p) law ≤
      ENNReal.ofReal ((Klocal+Kvert)*(R.strength i)^(-a)*C₂*(B i/B k)^C₂) := by
    obtain ⟨hv⟩ := hvert i hi
    have hb' : 0 < R.strength i := by linarith [hb i hi]
    refine (step_error_bound A H.toSmoothData hA B p C₂ _ _ (by linarith) hC₂
      (by positivity) (by positivity) hB' hanti hG₂ i hi hv
      (fun x => (hloc i hi x).1) (fun x => (hloc i hi x).2) a').trans_eq ?_
    congr 1
    ring
  have hError := recentered_error_bound A H hA B R.beta p M a C₂ (Klocal+Kvert) Kscore
    hp hM hC₂ ha (by positivity) hKs hL hρ hρ' hH₀ hB' hanti hrem hcomp hb hlog26
    hG₂ hstep hscore
  exact count_ready H hL A hA B j hkj p M Cp Ce Cg V hp hCg hV hCp
    (by simpa [V,D,P,mul_assoc] using hCe)
    (fun i hi => ⟨hB i hi,hanti i k hi le_rfl⟩) hlog Cr hRange hr hTensor hError hSquare

end SigmaModel.PinInputs

