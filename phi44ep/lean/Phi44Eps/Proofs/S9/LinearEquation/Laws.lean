module

public import Phi44Eps.Proofs.S9.LinearEquation.Orders
public import Phi44Eps.Proofs.S9.Transfer.LogZControl
public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S9.Transfer.LawBounds
import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Derivatives.Small
import Phi44Eps.Proofs.S9.Derivatives.Source
import Phi44Eps.Proofs.S9.Derivatives.Norms
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The two laws at the lengths of the interval

Paper `paper/phi44eps.tex`, line 3160 and Propositions 9.3 and 9.4. In situation (a) every length `r ∈ [R₀,R₁)` is good in the sense of `IsGoodLength`, the cumulants of the two laws have the bounds of Propositions 9.3 and 9.4 (`HasCumulants`), the larger
coupling is in `(0, g_w]`, and the norms of the forms are at most a constant (`exists_laws`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ}

private theorem configDiam_smul {m : ℕ} {M : ℝ} (hM : 0 < M) (x : Fin m → Space) : configDiam (fun i => M • x i) = M * configDiam x := by
  refine le_antisymm (configDiam_le (mul_nonneg hM.le (configDiam_nonneg x)) fun i j => ?_) ?_
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hM.le]
    exact mul_le_mul_of_nonneg_left (dist_le_configDiam x i j) hM.le
  · rw [← le_div_iff₀' hM]
    refine configDiam_le (div_nonneg (configDiam_nonneg _) hM.le) fun i j => ?_
    rw [le_div_iff₀' hM]
    have h := dist_le_configDiam (fun i => M • x i) i j
    rwa [← smul_sub, norm_smul, Real.norm_of_nonneg hM.le] at h

/-- The bounds of Propositions 9.3 and 9.4 for the two laws at the length `r`, in units of `N_i r`. -/
structure HasCumulants (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (r K c : ℝ) : Prop where
  pos : 0 < c
  nonneg : 0 ≤ K
  coupling_nonneg : 0 ≤ coupling ε N g lam r
  bounds : ∀ i, ∃ (C : ℝ) (Cl cl : ℕ → ℝ), Transfer.LawBounds ε (g i) (lam i) C Cl cl {N i * r}
  mean : ∀ i h, IsSource h → ∀ (x : Space) (q : Fin 1 → Field), IsUnitProbe ε (N i * r) ((N i * r) • x) (q 0) → |lawJet ε N g lam i r 1 h q| ≤ K * sourceAmplitude ε (N i * r) ((N i * r) • x) h
  decay : ∀ i h, IsSource h → ∀ n, 2 ≤ n → n ≤ 10 → ∀ (x : Fin n → Space) (q : Fin n → Field), (∀ j, IsUnitProbe ε (N i * r) ((N i * r) • x j) (q j)) → |lawJet ε N g lam i r n h q| ≤ K * Real.exp (-(c * configDiam x))
  small : ∀ i h, IsSource h → ∀ k, 3 ≤ k + 1 → k + 1 ≤ 9 → ∀ (x : Fin (k + 1) → Space) (q : Fin (k + 1) → Field), (∀ j, IsUnitProbe ε (N i * r) ((N i * r) • x j) (q j)) →
    |lawJet ε N g lam i r (k + 1) h q| ≤ K * coupling ε N g lam r ^ ((k + 1 + 1) / 2 - 1) * (1 + sourceAmplitude ε (N i * r) ((N i * r) • x 0) h) ^ 40 * ((1 + configDiam x) ^ 800)⁻¹

private theorem exists_rate {cl : ℕ → ℝ} (h : ∀ l, 0 < cl l) (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ l ≤ n, c ≤ cl l := by
  induction n with
  | zero => exact ⟨cl 0, h 0, fun l hl => by rw [Nat.le_zero.1 hl]⟩
  | succ n ih =>
    obtain ⟨c, hc, h1⟩ := ih
    refine ⟨min c (cl (n + 1)), lt_min hc (h _), fun l hl => ?_⟩
    rcases Nat.le_succ_iff.1 hl with h2 | rfl
    · exact (min_le_left _ _).trans (h1 l h2)
    · exact min_le_right _ _

/-- **The two laws on `[R₀,R₁)`.** -/
theorem exists_laws : ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ (K X : ℝ), ForStaticConstants Cw fun S => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (R₀ : ℝ) (R₁ : ℝ≥0∞), IsTwoLawSituation S ε N g lam R₀ R₁ →
      0 < R₀ ∧ ∀ r, R₀ ≤ r → ENNReal.ofReal r < R₁ → IsGoodLength ε N g lam r ∧ HasCumulants ε N g lam r K c ∧ coupling ε N g lam r ≤ S.gw ∧ ∀ l, 1 ≤ l → l ≤ 8 → norms ε N g lam O l r ≤ ENNReal.ofReal X := by
  filter_upwards [Transfer.exists_lawBounds, higherDerivativesSmall, runningWNorms, Derivatives.exists_weakData] with Cw ⟨C, Cl, cl, k1⟩ ⟨CN, k2⟩ ⟨CW, k3⟩ ⟨cW, hcW, CW', Cnk, k4⟩
  by_cases hcl : ∀ l, 0 < cl l
  swap
  · refine ⟨1, one_pos, 0, 0, k1.mono ?_⟩
    rintro S - ⟨hS, ε₁, hε₁, k1⟩
    refine ⟨ε₁, hε₁, fun ε h0 h1 N g lam O R₀ R₁ T => ?_⟩
    have hR₀ : 0 < R₀ := pos_of_mul_pos_right (one_pos.trans_le (hS.trans (T.start 0))) (zero_le_one.trans (T.one_le 0))
    refine ⟨hR₀, fun r hr hr1 => absurd ?_ hcl⟩
    exact ((k1 ε h0 h1).2 (g 0) (lam 0) (T.param 0) ∅ (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h.elim).pos
  obtain ⟨c, hc, hcle⟩ := exists_rate hcl 10
  set B : ℝ := 27 * CW' * (2 + cW⁻¹) with hB
  let K : ℝ := |B| + ∑ l ∈ range 11, |Cl l| + |CN 800|
  have hK0 : 0 ≤ K := by positivity
  have hKC : B ≤ K := (le_abs_self B).trans ((le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hKl (n : ℕ) (hn : n ≤ 10) : Cl n ≤ K :=
    (le_abs_self _).trans ((single_le_sum (f := fun l => |Cl l|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))).trans ((le_add_of_nonneg_left (abs_nonneg B)).trans (le_add_of_nonneg_right (abs_nonneg _))))
  have hKN : CN 800 ≤ K := (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  let Y : ℝ := 9 ^ 8 * 9 ^ (40 * 8) * (|CW| + |CW|)
  refine ⟨c, hc, K, Y, ((((k1.and k2).and k3).and k4).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_⟩
  rintro S - ⟨⟨⟨⟨⟨hS, ε₁, hε₁, k1⟩, ε₂, hε₂, k2⟩, ε₃, hε₃, k3⟩, ε₄, hε₄, k4⟩, -, hgw, -⟩
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, fun ε h0 hε N g lam O R₀ R₁ T => ?_⟩
  have e1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε < ε₃ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε < ε₄ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hR₀ : 0 < R₀ := pos_of_mul_pos_right (one_pos.trans_le (hS.trans (T.start 0))) (zero_le_one.trans (T.one_le 0))
  have hN (i : Fin 2) : 0 < N i := one_pos.trans_le (T.one_le i)
  refine ⟨hR₀, fun r hr hr1 => ?_⟩
  have hr0 := hR₀.trans_le hr
  have hstar (i : Fin 2) : S.Rstar ≤ N i * r := (T.start i).trans (mul_le_mul_of_nonneg_left hr (hN i).le)
  have hM (i : Fin 2) : 1 ≤ N i * r := hS.trans (hstar i)
  have hM0 (i : Fin 2) : 0 < N i * r := one_pos.trans_le (hM i)
  have hweak (i : Fin 2) : WeakOn S ε (g i) (lam i) (Set.Icc S.Rstar (N i * r)) := fun u hu => by
    refine T.weak i u ⟨hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans_lt ?_⟩
    rw [ENNReal.ofReal_mul (hN i).le]
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (hN i)).ne' ENNReal.ofReal_ne_top).2 hr1
  have hself (i : Fin 2) := hweak i (N i * r) ⟨hstar i, le_rfl⟩
  obtain ⟨hε5, k1⟩ := k1 ε h0 e1
  have b1 (i : Fin 2) := (k1 (g i) (lam i) (T.param i) _ (hweak i) (fun u hu => Set.Icc_subset_Icc_right hu.2) fun u hu => hu.1).subset (Set.singleton_subset_iff.2 (⟨hstar i, le_rfl⟩ : N i * r ∈ Set.Icc S.Rstar (N i * r)))
  have b3 (i : Fin 2) := k3 ε h0 e3 (g i) (lam i) (T.param i) _ (hstar i) (hweak i)
  have b5 (i : Fin 2) := k4 ε h0 e4 (g i) (lam i) (T.param i) _ (hstar i) (hweak i)
  have b4 (i : Fin 2) : 0 < runningCoupling ε (g i) (lam i) (N i * r) := (b5 i).coupling_pos
  have hjet (i : Fin 2) := logZIsLocalJet ε hε5 (g i) (lam i) (N i * r) (T.param i) (hM0 i) (hself i).chi_lt_top
  have hcoup (i : Fin 2) : runningCoupling ε (g i) (lam i) (N i * r) ≤ coupling ε N g lam r := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hnorm (i : Fin 2) (l : ℕ) (hl : 1 ≤ l) (hl9 : l ≤ 9) : jetNorm ε (N i * r) (lawJet ε N g lam i r) l ≤ ENNReal.ofReal |CW| := by
    rcases Nat.lt_or_ge l 3 with h | h
    · exact ((b3 i).1 l ⟨hl, by omega⟩).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    · refine ((b3 i).2 l ⟨h, hl9⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 := pow_le_one₀ (n := (l + 1) / 2 - 1) (b4 i).le ((hself i).coupling.trans hgw.2)
      exact (mul_le_mul_of_nonneg_right (le_abs_self CW) (pow_nonneg (b4 i).le _)).trans (mul_le_of_le_one_right (abs_nonneg _) h2)
  have hgood : IsGoodLength ε N g lam r := ⟨hr0, hN, hM, fun i => (hjet i).2.1, fun i => (hjet i).2.2, fun i l hl hl9 => (hnorm i l hl hl9).trans_lt ENNReal.ofReal_lt_top⟩
  have hamp (i : Fin 2) (h : Field) (x : Space) : 0 ≤ sourceAmplitude ε (N i * r) x h := Real.iSup_nonneg fun z => by
    have := hM0 i
    positivity
  refine ⟨hgood, ⟨hc, hK0, (b4 0).le.trans (hcoup 0), fun i => ⟨C, Cl, cl, b1 i⟩, fun i h hh x q hq => ?_, fun i h hh n hn hn10 x q hq => ?_, fun i h hh k hk hk9 x q hq => ?_⟩, max_le (hself 0).coupling (hself 1).coupling, fun l hl hl8 => ?_⟩
  · have h2 : lawJet ε N g lam i r 1 h q = ∫ φ, fieldPairing (q 0) φ ∂cutLaw ε (g i) (lam i) (N i * r) h := jointCumulant_fin_one _ _
    rw [h2]
    exact ((b5 i).toDecaying.mean_bound hcW hh hq).trans (mul_le_mul_of_nonneg_right hKC (hamp i h _))
  · refine ((b1 i).higher _ rfl h hh n hn _ _ hq).trans ?_
    have h3 := configDiam_nonneg x
    rw [configDiam_smul (hM0 i), mul_left_comm, mul_div_cancel_left₀ _ (hM0 i).ne']
    exact mul_le_mul (hKl n hn10) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hcle n hn10) h3))) (Real.exp_pos _).le hK0
  · have h1 := (k2 ε h0 e2 (g i) (lam i) (T.param i) _ (hstar i) (hweak i) h hh).2 k 800 hk hk9 _ _ hq
    rw [configDiam_smul (hM0 i), mul_div_cancel_left₀ _ (hM0 i).ne', div_eq_mul_inv] at h1
    refine h1.trans ?_
    have h3 := configDiam_nonneg x
    have h4 := hamp i h ((N i * r) • x 0)
    have h5 := (b4 i).le
    gcongr
    exact hcoup i
  · refine (formNorm_le_jetNorms O hgood hl).trans ?_
    calc _ ≤ ENNReal.ofReal (9 ^ 8 * 9 ^ (40 * 8)) * (ENNReal.ofReal |CW| + ENNReal.ofReal |CW|) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (add_le_add (hnorm 0 l hl (by omega)) (hnorm 1 l hl (by omega)))
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hl8) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      _ = _ := by rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]

end Phi44Eps.Proofs.LinearEq
