module

public import SigmaModel.Proofs.Step.WindowRetained.CommonRotationBounds
public import SigmaModel.Proofs.Step.WindowRetained.CommonFormalTail
public import SigmaModel.Proofs.Step.WindowRetained.NearWindowSum
public import SigmaModel.Proofs.Step.WindowRetained.CalmPolynomialSums
public import SigmaModel.Proofs.Step.WindowRetained.CalmOrderBudget
public import SigmaModel.Proofs.Step.LowExpansion.FinalScales

/-! Common-pole approximation through the retained orders on the calm event,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux FormalBoundsEstimates

theorem calm_common_approx (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K J : ℝ) (s : ℕ) (_P : PlaneInputs n X₀ K),
      1 ≤ K → X₀.IsLarge s J → 108000 ≤ s →
      1000*(K+2) ≤ J → 4*(3:ℝ)^8 ≤ J → 100*(C*K)^6 ≤ J →
      9*C^12000*K ≤ J → ExponentCoefficientBounds n X₀ K →
      RetainedFormalData n K X₀ →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ),
        Periods.plane.ball X₀.M' Y ⊆ B →
        wide X₀.g Periods.plane X₀.M 21 {o} ⊆ Periods.plane.ball X₀.M' Y →
        Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
        ∀ L : Finset (Leg Lattice Lattice),
        (∀ a ∉ L, (X₀.M':ℝ)/2 ≤ legDistance (X₀.shortIn n) o a) →
        let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
        let A := (rotationPrefactor C K+100*C^12000*K+6)*X₀.big^162000450
        Periods.plane.SmoothLe 8 X₀.u' Y E
          (fun V => commonFactor Y B Z o 0 V+commonFactor Y B Z o 1 V-
            windowFormalValue Y B Z o L 6 V) (4*A*X₀.eps^6) ∧
        Periods.plane.SmoothLe 8 X₀.u' Y E
          (fun V => commonFactor Y B Z o 0 V-windowFormalValue Y B Z o L 4 V)
          (6*A*X₀.eps^4) ∧
        Periods.plane.SmoothLe 8 X₀.u' Y E (commonFactor Y B Z o 0) (7*A*X₀.eps^2) ∧
        Periods.plane.SmoothLe 8 X₀.u' Y E (windowFormalValue Y B Z o L 4) (A*X₀.eps^2) := by
  obtain ⟨Cr,hCr,hrot⟩ := uniform_rotation_bounds n
  obtain ⟨Ct,hCt,htail⟩ := common_formal_tail n
  obtain ⟨Ch,hCh,hhead⟩ := common_formal_head n
  obtain ⟨Cw,hCw,hwindow⟩ := near_window_sum n
  obtain ⟨Cp,hCp,hpoly⟩ := calm_polynomial_sums n
  let C := max (max Cr Ct) (max Ch (max Cw Cp))
  have hCrC : Cr ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCtC : Ct ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hChC : Ch ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCwC : Cw ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCpC : Cp ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 1 ≤ C := hCr.trans hCrC
  refine ⟨C,hC,?_⟩
  intro X₀ K J s P hK hX hs hJ hJ' hJr hJw hcoef hformal Y o B Z hB ho hZ L hL E A
  obtain ⟨q,c,B₀,N,hq,hc,hB₀,hN,hF⟩ := hformal
  have he := hX.normal.eps_pos
  have he₁ := (eps_properties X₀ hX.normal.strength).2.1
  have hbig := hX.normal.big
  have hJ₀ : 1000*K ≤ J := by linarith
  have hAr : 0 ≤ rotationPrefactor C K := by unfold rotationPrefactor; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : ∀ k ≤ 6, rotationPrefactor Cr K*X₀.eps^k*X₀.big^162000450 ≤ A*X₀.eps^k := by
    intro k _hk
    calc
      _ ≤ rotationPrefactor C K*X₀.eps^k*X₀.big^162000450 := by
        unfold rotationPrefactor
        gcongr
      _ ≤ A*X₀.eps^k := by
        dsimp only [A]
        rw [mul_right_comm (rotationPrefactor C K)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ 100*C^12000*K by positivity])
            (pow_nonneg (zero_le_one.trans hbig) _)) (pow_nonneg he.le _)
  have hBgt (D : ℝ) (hD : 1 ≤ D) (hDC : D ≤ C) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 100*K)
      (k : ℕ) : a*D^12000*X₀.big^108000*X₀.eps^k ≤ A*X₀.eps^k := by
    calc
      _ ≤ (100*K)*C^12000*X₀.big^162000450*X₀.eps^k := by gcongr; omega
      _ ≤ _ := by
        dsimp only [A]
        rw [mul_right_comm (100:ℝ) K]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hAr])
            (pow_nonneg (zero_le_one.trans hbig) _)) (pow_nonneg he.le _)
  have hr := hrot X₀ K J s P hK hX (by omega) hJ hJ'
      ((show 100*(Cr*K)^6 ≤ 100*(C*K)^6 by gcongr).trans hJr) Y o B ho hB Z hZ
  have h₆ := smoothLe_mono_real hr.1
    ((rotation_tail_budget X₀ hK hCr hX hJ₀ (by omega) (m := 162000450) le_rfl
      (r := 6) le_rfl).trans (hR 6 le_rfl))
  have h₄ := smoothLe_mono_real hr.2
    ((rotation_tail_budget X₀ hK hCr hX hJ₀ (by omega) (m := 162000450) le_rfl
      (r := 4) (by decide)).trans (hR 4 (by decide)))
  have ht := smoothLe_mono_real
    (htail X₀ K J s P hK hX (by omega) hJ₀ hJ' Y o B Z hZ)
    (hBgt Ct hCt hCtC 72 (by norm_num) (by linarith) 6)
  have hh := hhead X₀ K J s hK hX (by omega) hJ₀ hJ' hcoef Y o B Z hZ
  have hh' : Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V => commonFormalValue Y B Z o 8 V-fullFormalValue Y B Z o 6 V)
      (A*X₀.eps^6) := by
    apply smoothLe_mono_real (Tools.smoothLe_congr_test
      (hX.ratioU.1.trans_le hX.ratioU.2.1) hh (fun V _ => by
        rw [show (8:ℕ) = 6+2 by decide,common_formal_shift Y B Z o 6 V he.ne']
        ring))
    calc
      _ = 18*Ch^12000*X₀.big^108000*X₀.eps^6 := by
        rw [mul_pow,← pow_mul,show (9*12000:ℕ)=108000 by decide,← mul_assoc]
      _ ≤ _ := hBgt Ch hCh hChC 18 (by norm_num) (by linarith) 6
  have hw := smoothLe_mono_real
    (hwindow X₀ K J s hK hX hs (by linarith)
      ((show 9*Cw^12000*K ≤ 9*C^12000*K by gcongr).trans hJw) hJ'
      q c B₀ N hq hN hF Y o B Z hZ L hL)
    (show 6*X₀.eps^6 ≤ A*X₀.eps^6 by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg he.le _)
      dsimp [A]
      exact (by linarith [show 0 ≤ 100*C^12000*K by positivity] :
        6 ≤ rotationPrefactor C K+100*C^12000*K+6).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbig)))
  have hp := hpoly X₀ K J s hK hX (by omega) hJ₀ hJ' hcoef Y o B Z hZ L
  have hp₄ := smoothLe_mono_real hp.1 (by
    calc
      _ = (36*K)*Cp^12000*X₀.big^108000*X₀.eps^2 := by rw [mul_pow,← pow_mul]; ring
      _ ≤ _ := hBgt Cp hCp hCpC _ (by positivity) (by linarith) 2)
  have hp₆ := smoothLe_mono_real hp.2 (by
    calc
      _ = (18*K)*Cp^12000*X₀.big^108000*X₀.eps^4 := by rw [mul_pow,← pow_mul]; ring
      _ ≤ _ := hBgt Cp hCp hCpC _ (by positivity) (by linarith) 4)
  obtain ⟨h₁,h₂,h₃⟩ := calm_order_budget _ _ _ _ _ _ _ A X₀.eps hA he.le he₁
    h₆ ht hh' hw h₄ hp₆ hp₄
  exact ⟨h₁,h₂,h₃,hp₄⟩

end SigmaModel.WindowRetained.CommonRead
