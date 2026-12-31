module

public import SigmaModel.Proofs.Mob.Closeness.Input
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness

/-!
# Smooth direction closeness

MobDirectionCloseness, L5274 and L5284–L5307. The radial estimate gives an
arbitrarily accurate scalar multiple of the normalized parent mean. A high
moment of the length defect controls the error from smoothing. The inverse
power barrier absorbs the Lipschitz costs of all selected steps.
-/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel

open MobClose MobTelescope

noncomputable section

theorem MobDirectionCloseness.proof_of (hRadial : MobRadial.Stmt) :
    MobDirectionCloseness.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lr, hLr, rad⟩ := hRadial n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, mean⟩ :=
    MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Lr Lm, hLr.trans (le_max_left ..), ?_⟩
  intro L _ hL hdy K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by
    have := hLr.trans ((le_max_left Lr Lm).trans hL)
    omega
  obtain ⟨Hr, hHr, rad⟩ := rad L ((le_max_left ..).trans hL) hdy
    K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hm, hHm, mean⟩ := mean L ((le_max_right ..).trans hL) hdy
    K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max Hr Hm, hHr.trans (le_max_left ..), fun H hH => ?_⟩
  let γ := stiffGamma n L
  have hγ : 0 < γ := SpinPredictionBounds.gamma_pos hn hL₂
  refine ⟨4 * γ + 1, by positivity, ?_⟩
  intro c hcγ ρ hρ p M hp hM
  have hc : 0 < c := by linarith
  let R := ⌈max M ((6 * c + 2) / γ)⌉₊ + 2
  have hR₀ : (max M ((6 * c + 2) / γ)) ≤ (R : ℝ) := by
    dsimp [R]
    push_cast
    linarith [Nat.le_ceil (max M ((6 * c + 2) / γ))]
  have hRM : M ≤ (R : ℝ) := (le_max_left ..).trans hR₀
  have hR : 6 * c + 2 ≤ R * γ :=
    (div_le_iff₀ hγ).mp ((le_max_right ..).trans hR₀)
  have hR2 : 2 ≤ R := by dsimp [R]; omega
  have hR2' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  let r : ℝ := 3 * (R + 1 : ℝ)
  have hr : 2 ≤ p * r := by
    have hr1 : 1 ≤ r := by dsimp [r]; linarith
    exact hp.trans (by simpa using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ p by linarith))
  obtain ⟨gap, Ca, hgap, hCa, α, hα, rad⟩ := rad H ((le_max_left ..).trans hH)
    _ _ (normalization_test n) (R + 1 : ℝ) (by linarith)
  obtain ⟨CR, PR, hCR, hPR, rad⟩ := rad p hp
  obtain ⟨CM, PM, hCM, hPM, mean⟩ := mean H ((le_max_right ..).trans hH) (p * r) hr
  let F₀ := 2 * CR + 2 * (CM / c) ^ r
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀]; positivity
  obtain ⟨T, hT, hthreshold⟩ := step_threshold hc hCa hgap
  refine ⟨2 * F₀, max PR PM, by positivity, hPR.trans_le (le_max_left ..), ?_⟩
  intro Pper hPper
  obtain ⟨BR, hBR, rad⟩ := rad Pper ((le_max_left ..).trans hPper)
  obtain ⟨BM, hBM, mean⟩ := mean Pper ((le_max_right ..).trans hPper)
  let Bmin := max BR (max BM (max T (2 * γ * Pper / Real.log L)))
  refine ⟨Bmin, hBR.trans_le (le_max_left ..), ?_⟩
  intro β b B Y s setup j hBj t w _ _ win a
  have hjN := win.1
  have hβ : 0 < β := by linarith [setup.beta_ge, setup.h_large]
  have hrem (i : ℕ) (hi : i ≤ j) : IsRemaining n β ((L : ℝ) ^ i) (B i) :=
    (setup.strength i (hi.trans hjN)).2.1
  have hanti (i k : ℕ) (hik : i ≤ k) (hk : k ≤ j) : B k ≤ B i :=
    SpinPredictionBounds.remaining_anti hn hL₂ (hrem i (hik.trans hk)) (hrem k hk) hik
  have hBi (i : ℕ) (hi : i ≤ j) : Bmin ≤ B i := hBj.trans (hanti i j hi le_rfl)
  have hBRi (i : ℕ) (hi : i ≤ j) : BR ≤ B i := (le_max_left ..).trans (hBi i hi)
  have hBMi (i : ℕ) (hi : i ≤ j) : BM ≤ B i :=
    ((le_max_left BM _).trans (le_max_right BR _)).trans (hBi i hi)
  have hTi (i : ℕ) (hi : i ≤ j) : T ≤ B i :=
    ((le_max_left T _).trans ((le_max_right BM _).trans (le_max_right BR _))).trans (hBi i hi)
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hlarge : 2 * γ * Pper ≤ B j * Real.log L :=
    (div_le_iff₀ hlogL).mp (((le_max_right T _).trans
      ((le_max_right BM _).trans (le_max_right BR _))).trans hBj)
  have hwin (i : ℕ) (hi : i ≤ j) : MobRectWindow L s.N i t w (B i) Pper :=
    window_down hn hL₂ hrem (by linarith [hBRi j le_rfl])
      (by linarith [hPR, le_max_left PR PM]) hlarge win i hi
  have data : CellData n L t w ρ c B j := by
    refine ⟨hL₂, hρ, hc, ?_, hanti, ?_⟩
    · intro i hi
      exact ⟨hBR.trans_le (hBRi i hi), (hthreshold _ (hTi i hi)).1⟩
    · intro i hi
      have hw := hwin i hi
      exact ⟨by linarith [hw.2.2.2.1], hw.2.2.2.2.1⟩
  let μ := torusLaw β t w n
  have hlocal (i : ℕ) (hi : i ≤ j) (hi0 : i ≠ 0) (a' : Site t w) :
      eLpNorm (fun q => mobNormalize ρ c (B i) (cellV (L := L) B i a' q) - cellE L i a' q)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (F₀ * (B i)⁻¹ ^ (R + 1)) := by
    have ht := hthreshold _ (hTi i hi)
    apply local_from_radial data hn (by linarith : 1 ≤ p) hi hi0 hrem hβ hcγ
      (α β) (by rw [hα]; simp) R hgap hCM hCR hCa ht.2.1 ht.2.2
    · intro a''
      exact (mean β b B Y setup i (hBMi i hi) t w (hwin i hi) a'').1
    · intro k hk0 hgap'
      have hk : k ≤ i := (next_lt B hi0).le
      obtain ⟨ha, hb⟩ := rad β b B Y setup k i hk (hi.trans hjN) (hBRi i hi) hgap'
      refine ⟨by simpa using ha, fun a'' => hb t w (hwin i hi) a''⟩
  have hspace (i k : ℕ) (hik : i ≤ k) (hk : k ≤ j) :
      γ * (k - i : ℕ) ≤ B i - B k :=
    (SpinPredictionBounds.remaining_spacing hn hL₂ (hrem i (hik.trans hk)) (hrem k hk)
      hik (data.scale k hk).1.le).1
  have hf := recursion_bound data (by linarith : 1 ≤ p) hγ R hR hspace F₀ hF₀ hlocal
    j le_rfl a
  have hjb := (data.scale j le_rfl).1
  change eLpNorm (fun q => cellY (L := L) ρ c B j a q - meanDir q (square a (L ^ j)))
    _ μ ≤ _
  simp_rw [← lifted_dir a _ (data.width j le_rfl).1 (data.width j le_rfl).2]
  refine hf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [← inv_pow_rpow (show 0 < B j by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hjb.le (by linarith)

end
end SigmaModel
