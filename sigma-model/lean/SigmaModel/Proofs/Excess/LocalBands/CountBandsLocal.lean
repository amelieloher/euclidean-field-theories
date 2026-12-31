module

public import SigmaModel.Proofs.Excess.LocalBands.Comparison

/-! CountBandsLocal.Stmt, L7326–L7327 and L7342–L7343. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace CountLocalBands

private theorem exp_compare {r c d x y : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hcd : c ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-(d * y / r)) ≤ Real.exp (-(c * x / r)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hxy hc).trans
      (mul_le_mul_of_nonneg_right hcd (hx.trans hxy))) hr.le

private theorem absorb_errors {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ENNReal.ofReal (A * K) + 3 * (ENNReal.ofReal (B * K) + ENNReal.ofReal (B * K)) =
      ENNReal.ofReal ((A + 6 * B) * K) := by
  rw [← ENNReal.ofReal_add (mul_nonneg hB hK) (mul_nonneg hB hK)]
  have h : 0 ≤ B * K + B * K := add_nonneg (mul_nonneg hB hK) (mul_nonneg hB hK)
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
    ← ENNReal.ofReal_add (mul_nonneg hA hK) (mul_nonneg (by norm_num) h)]
  congr 1
  ring

end CountLocalBands

open CountLocalBands in
theorem CountBandsLocal.proof_of (hCyclic : CountBandsCyclic.Stmt)
    (hSides : CountSides.Stmt) : CountBandsLocal.Stmt := by
  classical
  intro n hn
  obtain ⟨A, d, βA, hA, hd, hβA, hc⟩ := hCyclic n hn
  obtain ⟨B, e, βB, hB, he, hβB, hp⟩ := hSides n hn
  let C := A + 6 * B
  let c := min d e
  have hC : 0 < C := by dsimp [C]; positivity
  have hrate : 0 < c := lt_min hd he
  refine ⟨C, c, max βA βB, hC, hrate, lt_of_lt_of_le hβA (le_max_left _ _), ?_⟩
  intro β hβ R s b _ hR hRs hscale hsb hbR o S T hsub hsep
  let r := rBeta n β
  have hr : 0 < r := Real.exp_pos _
  have hsreal : 0 < (s : ℝ) := (mul_pos hC hr).trans_le hscale
  have hs : 0 < s := by exact_mod_cast hsreal
  have hb : 0 < b := hs.trans_le hsb
  let M := 6 * b
  have hM3 : 3 ≤ M := by dsimp [M]; omega
  have hMR : M ≤ R := by dsimp [M]; omega
  have hMs : 2 * s ≤ M := by dsimp [M]; omega
  have : NeZero M := ⟨by omega⟩
  have hAcut : A * r ≤ (s : ℝ) :=
    (mul_le_mul_of_nonneg_right (show A ≤ C by dsimp [C]; linarith) hr.le).trans hscale
  have hBcut : B * r ≤ (s : ℝ) :=
    (mul_le_mul_of_nonneg_right (show B ≤ C by dsimp [C]; linarith) hr.le).trans hscale
  have hsr : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show s ≤ R by omega)
  have hsm : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show s ≤ M by omega)
  obtain ⟨μ, _, hμ⟩ := hp β ((le_max_right _ _).trans hβ)
  have hμR := hμ R hR (hBcut.trans hsr) (liftCorner o) b (by omega)
  have hμM := hμ M hM3 (hBcut.trans hsm) (liftCorner o) b (by dsimp [M]; omega)
  have hsepM := separated_lift o S T (M := M) (by dsimp [M]; omega) hMR hs hsub hsep
  have hband := hc β ((le_max_left _ _).trans hβ) M s hM3 hMs hAcut _ _ hsepM
  let δR := B * Real.exp (-(e * R / r))
  let δM := B * Real.exp (-(e * M / r))
  have hδR : 0 ≤ δR := by dsimp [δR]; positivity
  have hδM : 0 ≤ δM := by dsimp [δM]; positivity
  have hcomp := compare_bands (by omega : 0 < n) β o S T (by omega : b ≤ R)
    hsub μ hδR hδM hμR hμM
  let root := Real.sqrt ((M : ℝ) / s)
  have hroot : 1 ≤ root := by
    dsimp [root]
    apply Real.le_sqrt_of_sq_le
    simpa using (le_div_iff₀ hsreal).2 (by simpa using hsm)
  have hroot0 : 0 ≤ root := zero_le_one.trans hroot
  let E := Real.exp (-(c * s / r))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let K := root * E
  have hK : 0 ≤ K := mul_nonneg hroot0 hE
  have hEK : E ≤ K := by
    dsimp [K]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hroot hE
  have hRerr : δR ≤ B * K :=
    mul_le_mul_of_nonneg_left
      ((exp_compare hr hrate.le (min_le_right _ _) hsreal.le hsr).trans hEK) hB.le
  have hMerr : δM ≤ B * K :=
    mul_le_mul_of_nonneg_left
      ((exp_compare hr hrate.le (min_le_right _ _) hsreal.le hsm).trans hEK) hB.le
  have hcycErr : A * root * Real.exp (-(d * s / r)) ≤ A * K := by
    rw [show A * K = A * root * E by dsimp [K]; ring]
    exact mul_le_mul_of_nonneg_left
      (exp_compare hr hrate.le (min_le_left _ _) hsreal.le le_rfl) (mul_nonneg hA.le hroot0)
  calc
    _ ≤ countBandTV (n := n) β (S.image (toTorus M ∘ squareLift o))
          (T.image (toTorus M ∘ squareLift o)) +
          3 * (ENNReal.ofReal δR + ENNReal.ofReal δM) := hcomp
    _ ≤ ENNReal.ofReal (A * K) + 3 * (ENNReal.ofReal (B * K) + ENNReal.ofReal (B * K)) :=
      add_le_add (hband.trans (ENNReal.ofReal_le_ofReal hcycErr))
        (mul_le_mul_of_nonneg_left
          (add_le_add (ENNReal.ofReal_le_ofReal hRerr) (ENNReal.ofReal_le_ofReal hMerr))
          (by positivity))
    _ = ENNReal.ofReal (C * K) := absorb_errors hA.le hB.le hK
    _ = _ := by simp only [C, K, root, M, Nat.cast_mul, Nat.cast_ofNat, E, r]; ring_nf

end SigmaModel
