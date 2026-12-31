module

public import SigmaModel.Proofs.Count.TransferCover.StepAbsolute

/-! Fixed-depth scale constants and bounds (L7055–L7062). -/

public section

namespace SigmaModel.CountTransferCover

private theorem choose_upper (B C Ke u E Kr Km Xbig h₀ c₀ d : ℝ) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ B ≤ A ∧ C ≤ A ∧ Ke ≤ A ∧ (u ^ 2)⁻¹ ≤ A ∧
      E ≤ A ∧ |Kr| * E ≤ A ∧ |Km| * E * Xbig ^ m ≤ A ∧
      5 * h₀ / 2 ≤ A ∧ 4 / h₀ ≤ A ∧ |c₀| ≤ A ∧ |d * u| ≤ A := by
  classical
  let S : Finset ℝ := {1, B, C, Ke, (u ^ 2)⁻¹, E, |Kr| * E,
    |Km| * E * Xbig ^ m, 5 * h₀ / 2, 4 / h₀, |c₀|, |d * u|}
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  let A := S.max' hS
  have hle (x : ℝ) (hx : x ∈ S) : x ≤ A := Finset.le_max' _ _ hx
  refine ⟨A, hle 1 (by simp [S]), hle B (by simp [S]), hle C (by simp [S]),
    hle Ke (by simp [S]), hle (u ^ 2)⁻¹ (by simp [S]), hle E (by simp [S]),
    hle (|Kr| * E) (by simp [S]), hle (|Km| * E * Xbig ^ m) (by simp [S]),
    hle (5 * h₀ / 2) (by simp [S]), hle (4 / h₀) (by simp [S]),
    hle |c₀| (by simp [S]), hle |d * u| (by simp [S])⟩

private theorem choose_caps (h₀ u p Xbig c₀ d B C Ke Kr Km : ℝ)
    (m : ℕ) (hh : 0 < h₀) (hu : 0 < u) (hbig : 0 ≤ Xbig) :
    ∃ A : ℝ, 1 ≤ A ∧ B ≤ A ∧ C ≤ A ∧ Ke ≤ A ∧
      ∀ X : StepData, h₀ / 2 ≤ X.b → X.b ≤ 2 * h₀ → X.u' = u → X.p = p →
        X.big = Xbig → X.S.c₀ = c₀ → X.S.dStar = d → StepCaps X A Kr Km m := by
  classical
  let E : ℝ := (√(h₀ / 2))⁻¹ ^ (1 / 4 : ℝ)
  obtain ⟨A, hA, hB, hC, hKe, hInv, hEA, hKr, hKm, hbA, hbInv, hcA, hdA⟩ :=
    choose_upper B C Ke u E Kr Km Xbig h₀ c₀ d m
  refine ⟨A, hA, hB, hC, hKe, ?_⟩
  intro X hb hb' hXu hXp hXbig hc hd
  have hb0 : 0 < X.b := by linarith
  have hmin : 0 < h₀ / 2 := by linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he : X.eps ^ (1 / 4 : ℝ) ≤ E := by
    unfold E StepData.eps
    have hi : (√X.b)⁻¹ ≤ (√(h₀ / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 hmin) (Real.sqrt_le_sqrt hb)
    exact Real.rpow_le_rpow (inv_nonneg.mpr (Real.sqrt_nonneg X.b)) hi (by norm_num)
  have he0 : 0 ≤ X.eps ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg X.b)) _
  have hZ : Real.exp (-√X.p) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hcover : X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p) ≤ E := by
    calc
      _ ≤ X.eps ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hZ he0
      _ ≤ E := by rwa [mul_one]
  have hA0 : 0 < A := by linarith
  have hlow : A⁻¹ ≤ X.b / 2 := by
    have h₁ : 4 / h₀ ≤ A := hbInv
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hA0).2
    have hprod := mul_le_mul_of_nonneg_right h₁ hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at hprod
    nlinarith [mul_le_mul_of_nonneg_left hb hA0.le]
  refine ⟨by rwa [hXu], ?_, he.trans hEA,
    hcover.trans hEA, ?_, ?_, hb0, ?_, hlow, ?_, ?_⟩
  · rw [hXu]
    exact hInv
  · rw [hXbig]
    have hm := mul_le_mul (le_abs_self Km) he he0 (abs_nonneg Km)
    exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hbig _)).trans hKm
  · have hh' := mul_le_mul (le_abs_self Kr) hcover
      (mul_nonneg he0 (Real.exp_nonneg _)) (abs_nonneg Kr)
    rw [← mul_assoc] at hh'
    exact hh'.trans hKr
  · exact (by linarith : 5 * X.b / 4 ≤ 5 * h₀ / 2).trans hbA
  · rw [hc]
    exact hcA
  · rw [hd, hXu]
    exact hdA

theorem fixed_depth_caps {n L j : ℕ} {H P Dlog : ℝ} {Cl : StepClass} {φ : ℝ → ℝ}
    {T V : CountTower} (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : 1 < H) (hj : 1 ≤ j)
    (hT : T.IsRegular .plus φ n L Cl) (hV : V.IsRegular .minus φ n L Cl)
    (Kr Km Ke C : ℝ) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ Cl.B ≤ A ∧ C ≤ A ∧ Ke ≤ A ∧
      ∀ i b W Kc, let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      s.InRange i b → ∀ F : CountTower, F = T ∨ F = V →
      StepCaps (F.stepData Cl s i b W Kc) A Kr Km m := by
  let h₀ := stepH n L H j
  let u := stepU n L H P (j - 1)
  let p := stepP n L H P j
  let Xbig := 1 + (stepM n L H j : ℝ) + p
  have h₀1 : 1 < h₀ := stepH_gt_one hn hL hH j
  have h₀0 : 0 < h₀ := by linarith
  have hp : 0 ≤ p := Real.rpow_nonneg (Real.log_nonneg h₀1.le) _
  have hu : 0 < u := stepU_pos (by omega) (by omega) hH P _
  have hbig : 0 ≤ Xbig := by dsimp [Xbig]; positivity
  obtain ⟨A, hA, hB, hC, hKe, hcaps⟩ :=
    choose_caps h₀ u p Xbig Cl.c₀ Cl.d Cl.B C Ke Kr Km m h₀0 hu hbig
  refine ⟨A, hA, hB, hC, hKe, ?_⟩
  intro i b W Kc s hb F hF
  have hc : F.formal.c₀ = Cl.c₀ := by
    rcases hF with rfl | rfl
    · exact hT.2.2.2.c₀_eq
    · exact hV.2.2.2.c₀_eq
  have hi : i + j - i = j := by omega
  have hi' : i + j - (i + 1) = j - 1 := by omega
  have hb' : h₀ / 2 ≤ b ∧ b ≤ 2 * h₀ := by
    simpa [s, StepScales.InRange, StepScales.h, h₀, hi] using hb
  have hM : s.M i = stepM n L H j := by simp [s, StepScales.M, hi]
  have hP : s.p i = p := by simp [s, StepScales.p, hi, p]
  have hU : s.u (i + 1) = u := by simp [s, StepScales.u, hi', u]
  exact hcaps _ hb'.1 hb'.2 hU hP
    (by change 1 + (s.M i : ℝ) + s.p i = Xbig; rw [hM, hP]) hc rfl

end SigmaModel.CountTransferCover


