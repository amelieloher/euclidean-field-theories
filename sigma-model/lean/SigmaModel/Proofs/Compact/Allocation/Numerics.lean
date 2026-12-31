module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scale choices for CompactAllocationCoefficients (P2:L1132–1143)
-/

public section

open Filter

namespace SigmaModel.Compact.AllocationProof

theorem small_neg_power {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X, x ^ (-a) ≤ ε := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds hε))
  exact ⟨max 1 X, le_max_left _ _, fun x hx => (hX x ((le_max_right _ _).trans hx)).le⟩

theorem fine_scale {C K A : ℝ} (hC : 0 < C) (hK : 0 < K) (hA : 0 < A) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ L ≥ X,
      let R := K * L ^ (-9/10 : ℝ)
      A * R ≤ 1/4 ∧ C * R ^ (3/2 : ℝ) * (R * (L+1)^2) ≤ 1/8 := by
  let ε := min (1/(4*A*K)) (1/(32*C*K^(5/2 : ℝ)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨X,hX,hsmall⟩ := small_neg_power (a := 1/4) (by norm_num) hε
  refine ⟨X,hX,?_⟩
  intro L hL
  have hL₁ := hX.trans hL
  have hLpos : 0 < L := by linarith
  have hp := hsmall L hL
  rw [show (-(1/4) : ℝ) = -1/4 by ring] at hp
  have hp₁ : L^(-1/4 : ℝ) ≤ 1/(4*A*K) := hp.trans (min_le_left _ _)
  have hp₂ : L^(-1/4 : ℝ) ≤ 1/(32*C*K^(5/2 : ℝ)) := hp.trans (min_le_right _ _)
  have hq : L^(-9/10 : ℝ) ≤ L^(-1/4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have h₁ := (le_div_iff₀ (show 0 < 4*A*K by positivity)).mp (hq.trans hp₁)
  have h₂ := (le_div_iff₀ (show 0 < 32*C*K^(5/2 : ℝ) by positivity)).mp hp₂
  dsimp only
  refine ⟨by nlinarith only [h₁], ?_⟩
  let R := K * L ^ (-9/10 : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  change C * R ^ (3/2 : ℝ) * (R * (L+1)^2) ≤ _
  calc
    _ ≤ C * R ^ (3/2 : ℝ) * (R * (4*L^2)) := by
      gcongr
      nlinarith
    _ = 4*C*K^(5/2 : ℝ)*L^(-1/4 : ℝ) := by
      -- Combine the positive powers of R before substituting its definition.
      rw [show C * R ^ (3/2 : ℝ) * (R * (4*L^2)) =
        4*C*(R^(3/2 : ℝ)*R)*L^2 by ring]
      have hRpow : R^(3/2 : ℝ)*R = R^(5/2 : ℝ) := by
        rw [show (5/2 : ℝ) = 3/2+1 by norm_num, Real.rpow_add hR, Real.rpow_one]
      rw [hRpow]
      have he : R ^ (5/2 : ℝ) = K^(5/2 : ℝ)*L^(-9/4 : ℝ) := by
        dsimp [R]
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg hLpos.le _), ← Real.rpow_mul hLpos.le]
        norm_num
      rw [he]
      have hl : L^(-9/4 : ℝ)*L^2 = L^(-1/4 : ℝ) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
        norm_num
      calc
        _ = 4*C*K^(5/2 : ℝ)*(L^(-9/4 : ℝ)*L^2) := by ring
        _ = _ := by rw [hl]
    _ ≤ _ := by nlinarith only [h₂]

theorem local_scales {C A N D E : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hN : 0 < N) (hD : 0 < D) (hE : 0 < E) :
    ∃ h₀ k₀ : ℝ, 0 < h₀ ∧ 0 < k₀ ∧
      ∀ h k : ℝ, h₀ ≤ h → 0 < k → k ≤ k₀ →
      1 ≤ h ∧ A * (N + Real.sqrt k * D) ≤ Real.sqrt h / 2 ∧
      A * Real.sqrt k * D ≤ 1/4 ∧
      C * h ^ (-1/4 : ℝ) * N ^ (3/2 : ℝ) * N ≤ 1/8 ∧
      C * k ^ (1/4 : ℝ) * D ^ (3/2 : ℝ) * E ≤ 1/2 := by
  obtain ⟨H,hH,hbig⟩ := small_neg_power (a := 1/4) (by norm_num)
    (ε := 1/(8*C*N^(3/2 : ℝ)*N)) (by positivity)
  let h₀ := max H ((2*A*(N+D))^2)
  let k₀ := min 1 (min ((1/(4*A*D))^2) ((1/(2*C*D^(3/2 : ℝ)*E))^4))
  have hk₀ : 0 < k₀ := by dsimp [k₀]; positivity
  refine ⟨h₀,k₀,by dsimp [h₀]; linarith [le_max_left H ((2*A*(N+D))^2)],hk₀,?_⟩
  intro h k hh hk hkle
  have hhH : H ≤ h := (le_max_left _ _).trans hh
  have hhsq : (2*A*(N+D))^2 ≤ h := (le_max_right _ _).trans hh
  have hk1 : k ≤ 1 := hkle.trans (min_le_left _ _)
  have hk2 : k ≤ (1/(4*A*D))^2 := hkle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk4 : k ≤ (1/(2*C*D^(3/2 : ℝ)*E))^4 :=
    hkle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs1 := Real.sqrt_le_sqrt hk1
  rw [Real.sqrt_one] at hs1
  have hs2 := Real.sqrt_le_sqrt hk2
  rw [Real.sqrt_sq (by positivity)] at hs2
  have hs3 := Real.sqrt_le_sqrt hhsq
  rw [Real.sqrt_sq (by positivity)] at hs3
  have hkpow := Real.rpow_le_rpow hk.le hk4 (by norm_num : 0 ≤ (1/4 : ℝ))
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at hkpow
  rw [show ((4 : ℕ) : ℝ) * (1/4) = 1 by norm_num, Real.rpow_one] at hkpow
  have hhpow := hbig h hhH
  rw [show (-(1/4) : ℝ) = -1/4 by ring] at hhpow
  have hb := (le_div_iff₀ (show 0 < 8*C*N^(3/2 : ℝ)*N by positivity)).mp hhpow
  have hs := (le_div_iff₀ (show 0 < 4*A*D by positivity)).mp hs2
  have hkp := (le_div_iff₀ (show 0 < 2*C*D^(3/2 : ℝ)*E by positivity)).mp hkpow
  refine ⟨hH.trans hhH, ?_, by nlinarith only [hs], by nlinarith only [hb],
    by nlinarith only [hkp]⟩
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 hD.le) hA.le]

end SigmaModel.Compact.AllocationProof

