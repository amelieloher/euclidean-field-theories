module

public import SigmaModel.Proofs.Pin.Inputs.Counts
public import SigmaModel.Proofs.Pin.Inputs.MomentTools

/-! Assembly of the site counts and coefficient budgets (L4699–L4707). -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory
open scoped ENNReal

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}

private theorem sqrt_count_le {a R : ℝ} (hR : 0 ≤ R) (ha : a ≤ (23*R)^2) :
    Real.sqrt a ≤ 23*R :=
  (Real.sqrt_le_iff.mpr ⟨by positivity,ha⟩)

private theorem tensor_count_le {F G σ u R plane Cp : ℝ}
    (hF : 0 ≤ F) (_hG : 0 ≤ G) (hσ : 1 ≤ σ) (hu : 0 ≤ u) (hR : 0 ≤ R)
    (hplane : 0 ≤ plane) (hFc : F ≤ 529*R^2) (hGc : G ≤ 49*(2*σ)^26)
    (hCp : 23*7*2^13*plane*u ≤ Cp) :
    Real.sqrt (F*G)*plane/Real.sqrt 2*u ≤ Cp*R*σ^30 := by
  have hF' : Real.sqrt F ≤ 23*R := sqrt_count_le hR (by
    calc
      F ≤ 529*R^2 := hFc
      _ = _ := by ring)
  have hG' : Real.sqrt G ≤ 7*(2*σ)^13 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      G ≤ 49*(2*σ)^26 := hGc
      _ = _ := by rw [mul_pow (7:ℝ) ((2*σ)^13), ← pow_mul]; norm_num
  have hsqrt : (1:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hCp' : 0 ≤ Cp := (by positivity : 0 ≤ 23*7*2^13*plane*u).trans hCp
  rw [Real.sqrt_mul hF]
  calc
    _ ≤ Real.sqrt F*Real.sqrt G*plane*u := by
      exact mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) hsqrt) hu
    _ ≤ (23*R)*(7*(2*σ)^13)*plane*u := by gcongr
    _ = (23*7*2^13*plane*u)*R*σ^13 := by rw [mul_pow]; ring
    _ ≤ Cp*R*σ^13 := by gcongr
    _ ≤ Cp*R*σ^30 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ (by decide))
      (by positivity)

theorem count_ready (H : KernelData R X k φ ρ H₀) (hL : 2 ≤ L)
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    {S : Set (X.Grp k)} (hA : PinStart X k S A) (B : ℕ → ℝ) (j : ℕ) (hkj : k.val ≤ j)
    (p M Cp Ce C V : ℝ) (_hp : 2 ≤ p) (hC : 0 < C) (hV : 0 ≤ V)
    (hCp : max C (23*7*2^13*(Fintype.card (Bg.RotPlane n):ℝ)*C) ≤ Cp)
    (hCe : 23*V ≤ Ce)
    (hB : ∀ i ≤ k.val, 1 < B i ∧ B k ≤ B i)
    (hlog : ∀ i < k.val, Real.log (R.lift i).strength ≤ 2*(1+Real.log (B i)))
    (Cr : ℝ) (hRange : PinRangeAt R X B k A S Cr)
    (hr : Cr*(L:ℝ)^k.val*(1+Real.log (B k))^30 ≤ (L:ℝ)^j)
    (hTensor : ∀ (i : Fin J), i.val < k.val → ∀ x y,
      eLpNorm (fun q => pinBlock (R.tensor X k A i q) x y)
        (ENNReal.ofReal p) (R.law X J) ≤ ENNReal.ofReal (C / B i * (B i/B k)^C))
    (hError : ∀ (i : Fin J), i.val < k.val → ∀ x,
      eLpNorm (fun q => liftAtSite (R.error X k A i q) x)
        (ENNReal.ofReal p) (R.law X J) ≤ ENNReal.ofReal (V*B i^(-M)))
    (hSquare : PinInSquare X R k j S) :
    PinCountReady R X B k A p M Cp Ce Cp j := by
  classical
  obtain ⟨Ag,hAg⟩ := H.steps
  let : IsProbabilityMeasure (R.law X J) :=
    (LocHistoryMarginals.proof n H.dimension R.grid Ag R.strength R.beta J X H.compatible hAg).1
  intro i hi
  have hBi := hB i hi.le
  have hBk := (hB k le_rfl).1
  let r := Cr*(L:ℝ)^k.val*(1+Real.log (B k))^30
  obtain ⟨F,hF,hFC⟩ := collar_site_count H hL (hi.le.trans hkj) i.isLt.le hSquare r hr
  obtain ⟨G,hGC,hG⟩ := partner_count H hi A
  refine ⟨hBi.2,hBk, ?_,?_,F,G,C,V,hC.le,hV,?_,?_,?_,?_,?_,hError i hi⟩
  · intro a b
    exact (tensor_smooth A H.toSmoothData hA.2.1 i hi a b).history_memLp (R.law X J) _
  · intro a
    exact (error_smooth A H.toSmoothData hA.2.1 i hi a).history_memLp (R.law X J) _
  · have hloc : 1 ≤ 1+Real.log (B i) := by linarith [Real.log_nonneg hBi.1.le]
    have hGc : ((Finset.univ.sup (fun x => (G x).card) : ℕ) : ℝ) ≤
        49*(2*(1+Real.log (B i)))^26 := by
      have h : ∀ x, ((G x).card:ℝ) ≤ 49*(2*(1+Real.log (B i)))^26 := by
        intro x
        refine (hGC x).trans ?_
        have hs : 0 ≤ Real.log (R.lift i).strength := Real.log_nonneg (H.strength i hi).le
        gcongr
        exact hlog i hi
      have he : ∀ x, (G x).card ≤ ⌊49*(2*(1+Real.log (B i)))^26⌋₊ := by
        intro x
        exact (Nat.le_floor_iff (by positivity)).mpr (h x)
      have hh : Finset.univ.sup (fun x => (G x).card) ≤
          ⌊49*(2*(1+Real.log (B i)))^26⌋₊ := Finset.sup_le fun x _ => he x
      exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
    exact tensor_count_le (by positivity) (by positivity) hloc hC.le (by positivity)
      (by positivity) hFC hGc ((le_max_right ..).trans hCp)
  · have hFs := sqrt_count_le (by positivity) (show (F.card:ℝ) ≤
        (23*((L:ℝ)^j/(L:ℝ)^i.val))^2 from hFC.trans_eq (by ring))
    calc
      _ ≤ 23*((L:ℝ)^j/(L:ℝ)^i.val)*V := mul_le_mul_of_nonneg_right hFs hV
      _ = 23*V*((L:ℝ)^j/(L:ℝ)^i.val) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCe (by positivity)
  · intro x y hxy q a b
    rcases hxy with hx | hy
    · exact ((hRange q).1 i hi).2 (x,a) (y,b) (Or.inl fun hx' => hx (by
        change x ∈ (↑F : Set (X.Grp i))
        rw [hF]
        exact hx'))
    · exact hG x y hy q a b
  · intro x hx q a
    exact ((hRange q).1 i hi).1 (x,a) (fun hx' => hx (by
      change x ∈ (↑F : Set (X.Grp i))
      rw [hF]
      exact hx'))
  · intro x y
    refine (hTensor i hi x y).trans (ENNReal.ofReal_le_ofReal ?_)
    have hratio : 1 ≤ B i/B k := (le_div_iff₀ (by linarith : 0 < B k)).mpr
      (by simpa using hBi.2)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio
      ((le_max_left ..).trans hCp)) (div_nonneg hC.le (by linarith only [hBi.1]))

end SigmaModel.PinInputs
