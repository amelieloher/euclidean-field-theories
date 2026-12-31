module

public import Phi44.Proofs.S12.Transfers.VarianceChain
public import Phi44.Proofs.S12.Transfers.NativeUnweighted
public import Phi44.Proofs.S12.Transfers.Poincare

/-!
# Variance bound at every field

The geometric sum of the Brascamp–Lieb bounds along the observation
chain in Proposition 12.3, paper lines 4092–4096.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.Transfers

private theorem weak_poincare_lintegral (hBL : BrascampLieb.Stmt)
    {I : Type} [Fintype I] [DecidableEq I] {W : (I → ℝ) → ℝ} {a : ℝ} (ha : 0 < a)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE a W)
    {F : (I → ℝ) → ℂ} {G : (I → ℝ) → I → ℂ} (hF : IsWeakGrad (gibbsLaw W) F G) :
    (∫⁻ ψ, ‖F ψ - ∫ η, F η ∂gibbsLaw W‖ₑ ^ 2 ∂gibbsLaw W) ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ ψ, vectorSq (G ψ) ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let : IsProbabilityMeasure μ := (hBL I W a ha hW hH).1.isProbabilityMeasure
  have h := weak_poincare hBL ha hW hH hF
  rw [lintegral_centered_sq μ hF.1]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  simp only [vectorSq]
  congr 1
  have hInt (i : I) := (hF.2.1 i).integrable_norm_pow (p := 2) (by decide)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _),
    lintegral_finsetSum' _ (fun i _ => (hF.2.1 i).aestronglyMeasurable.aemeasurable.enorm.pow_const _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hInt i) (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun ψ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem weak_poincare_cast (hBL : BrascampLieb.Stmt)
    {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    {W : TorusField N → ℝ} {a : ℝ} (ha : 0 < a)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE a W)
    {F : TorusField N' → ℂ} {G : TorusField N' → TorusSite N' → ℂ}
    (hF : IsWeakGrad ((gibbsLaw W).map (castField h)) F G) :
    (∫⁻ ψ, ‖F ψ - ∫ η, F η ∂((gibbsLaw W).map (castField h))‖ₑ ^ 2
      ∂((gibbsLaw W).map (castField h))) ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ ψ, vectorSq (G ψ) ∂((gibbsLaw W).map (castField h)) := by
  subst N'
  simp only [show castField (rfl : N = N) = id from rfl, Measure.map_id] at hF ⊢
  exact weak_poincare_lintegral hBL ha hW hH hF

private theorem hessianGE_mono {I : Type} [Fintype I] [DecidableEq I]
    {a b : ℝ} {W : (I → ℝ) → ℝ} (h : a ≤ b) (hW : HessianGE b W) : HessianGE a W :=
  fun φ v => (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hW φ v)

variable (Ch : ObservationChain)
  (hDom : ∀ e d (h : e + (d + 1) ≤ Ch.M + 1) φ,
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e)

include hDom in
private theorem step_weakGrad (i : ℕ) (hi : i ≤ Ch.M) (z : TorusField (Ch.extSide (i + 1)))
    {F : TorusField (Ch.extSide i) → ℂ} {G : TorusField (Ch.extSide i) → TorusSite (Ch.extSide i) → ℂ}
    (hF : IsWeakGrad (Ch.extLaw i) F G) : IsWeakGrad (Ch.stepLaw i hi z) F G := by
  obtain ⟨K, hK, hle⟩ := (hDom i 0 (by omega) z).2
  change (Ch.stepLaw i hi z).bind Measure.dirac ≤ K • Ch.extLaw i at hle
  rw [Measure.bind_dirac] at hle
  exact ⟨hF.1.of_measure_le_smul hK.ne hle, fun x => (hF.2.1 x).of_measure_le_smul hK.ne hle, hF.2.2⟩

private theorem ell_succ (n : ℕ) (hn : 0 < n) :
    Ch.extEll (n + 1) = (Ch.b : ℝ) * Ch.extEll n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [ObservationChain.extEll, ObservationChain.extEll, pow_succ, mul_comm]

private theorem scale_sum (hb : 2 ≤ Ch.b) (e d : ℕ) :
    (∑ j ∈ Finset.range d, (Ch.extEll (e + j) / Ch.extEll e) ^ 2) ≤
      2 * (Ch.extEll (e + d) / Ch.extEll e) ^ 2 := by
  induction d with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ d ih =>
    rw [Finset.sum_range_succ]
    by_cases h : e + d = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
      norm_num [ObservationChain.extEll]
    have hn : 0 < e + d := Nat.pos_of_ne_zero h
    have hb' : (2 : ℝ) ≤ Ch.b := by exact_mod_cast hb
    let r := Ch.extEll (e + d) / Ch.extEll e
    have hh : Ch.extEll (e + (d + 1)) / Ch.extEll e = (Ch.b : ℝ) * r := by
      rw [← Nat.add_assoc, ell_succ Ch _ hn, mul_div_assoc]
    rw [hh, mul_pow]
    have hx : (3 : ℝ) ≤ 2 * (Ch.b : ℝ) ^ 2 := by nlinarith
    calc
      _ ≤ 2 * r ^ 2 + r ^ 2 := add_le_add_left ih (r ^ 2)
      _ = 3 * r ^ 2 := by ring
      _ ≤ (2 * (Ch.b : ℝ) ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = _ := mul_assoc _ _ _

private theorem step_poincare_lintegral (hBL : BrascampLieb.Stmt)
    (hSpin : SpinPotential.Regular.Stmt) (hg : 0 < Ch.g) (hm : 63 ≤ 64 + Ch.mass)
    {a : ℝ} (ha : 0 < a)
    (hStep : ∀ j (hj : j < Ch.M) (z : TorusField (Ch.side (j + 1))),
      ContDiff ℝ 2 (conditionalPotential Ch.b (Ch.stepEnergy j hj) z) ∧
      HessianGE a (conditionalPotential Ch.b (Ch.stepEnergy j hj) z))
    (i : ℕ) (hi : i ≤ Ch.M) (z : TorusField (Ch.extSide (i + 1)))
    {f : TorusField (Ch.extSide i) → ℂ} {G : TorusField (Ch.extSide i) → TorusSite (Ch.extSide i) → ℂ}
    (hf : IsWeakGrad (Ch.stepLaw i hi z) f G) :
    (∫⁻ ψ, ‖f ψ - ∫ η, f η ∂Ch.stepLaw i hi z‖ₑ ^ 2 ∂Ch.stepLaw i hi z) ≤
      ENNReal.ofReal (min 63 a)⁻¹ * ∫⁻ ψ, vectorSq (G ψ) ∂Ch.stepLaw i hi z := by
  have hA : 0 < min 63 a := lt_min (by norm_num) ha
  cases i with
  | zero =>
    change IsWeakGrad (spinConditionalLaw (Ch.side 0) Ch.mass Ch.g z) _ _ at hf
    obtain ⟨hreg, hconv⟩ := hSpin (Ch.side 0) Ch.mass Ch.g hg z
    exact weak_poincare_lintegral hBL hA (hreg.contDiff.of_le (by simp))
      (hessianGE_mono ((min_le_left 63 a).trans hm) hconv) hf
  | succ j =>
    have hj : j < Ch.M := Nat.lt_of_succ_le hi
    obtain ⟨hV, hconv⟩ := hStep j hj z
    exact weak_poincare_cast hBL (Ch.side_step j hj).symm hA hV
      (hessianGE_mono (min_le_right 63 a) hconv) hf

include hDom in
/-- The variance part of (T2) follows from the unweighted transfer estimates
for all prefixes and the curvature bounds of the one-step laws. -/
public theorem variance_transfer (hBL : BrascampLieb.Stmt) (hSpin : SpinPotential.Regular.Stmt)
    (hg : 0 < Ch.g) (hm : 63 ≤ 64 + Ch.mass) {a K : ℝ} (ha : 0 < a) (hK₀ : 0 ≤ K) (hb : 2 ≤ Ch.b)
    (hStep : ∀ j (hj : j < Ch.M) (z : TorusField (Ch.side (j + 1))),
      ContDiff ℝ 2 (conditionalPotential Ch.b (Ch.stepEnergy j hj) z) ∧
      HessianGE a (conditionalPotential Ch.b (Ch.stepEnergy j hj) z))
    (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
    (e : ℕ) {F : TorusField (Ch.extSide e) → ℂ}
    {GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ} (hF : IsWeakGrad (Ch.extLaw e) F GF)
    (GFup : (d : ℕ) → e + d ≤ Ch.M + 1 → TorusField (Ch.extSide (e + d)) → TorusSite (Ch.extSide (e + d)) → ℂ)
    (hGrad : ∀ d (h : e + d ≤ Ch.M + 1),
      IsWeakGrad (Ch.extLaw (e + d)) (Ch.condExpUp e d h F) (GFup d h))
    (hGradSq : ∀ d (h : e + d ≤ Ch.M + 1) ψ,
      vectorSq (GFup d h ψ) ≤ ENNReal.ofReal (K * (Ch.extEll (e + d) / Ch.extEll e) ^ 2) *
        Ch.condSqUp e d h (fun η => vectorSq (GF η)) ψ)
    (d : ℕ) (h : e + d ≤ Ch.M + 1) (φ : TorusField (Ch.extSide (e + d))) :
    Ch.condVarUp e d h F φ ≤
      ENNReal.ofReal ((2 * ((min 63 a)⁻¹ * K)) * (Ch.extEll (e + d) / Ch.extEll e) ^ 2) *
        Ch.condSqUp e d h (fun ψ => vectorSq (GF ψ)) φ := by
  let A := min 63 a
  have hA : 0 < A := lt_min (by norm_num) ha
  have ham : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
  let c (n : ℕ) := ENNReal.ofReal (A⁻¹ * K * (Ch.extEll (e + n) / Ch.extEll e) ^ 2)
  have hc : ∀ n, c n ≠ (∞ : ℝ≥0∞) := fun _ => ENNReal.ofReal_ne_top
  have hlink (n : ℕ) (hn : e + (n + 1) ≤ Ch.M + 1) (z : TorusField (Ch.extSide (e + (n + 1)))) :
      varianceLink Ch e n hn F z ≤ c n * Ch.condSqUp e (n + 1) hn (fun ψ => vectorSq (GF ψ)) z := by
    let i := e + n
    have hi : i ≤ Ch.M := by dsimp [i]; omega
    let μ := Ch.stepLaw i hi z
    let f := Ch.condExpUp e n (by omega) F
    have hf : IsWeakGrad μ f (GFup n (by omega)) := step_weakGrad Ch hDom i hi z (hGrad n (by omega))
    have hP : (∫⁻ ψ, ‖f ψ - ∫ η, f η ∂μ‖ₑ ^ 2 ∂μ) ≤
        ENNReal.ofReal A⁻¹ * ∫⁻ ψ, vectorSq (GFup n (by omega) ψ) ∂μ := by
      exact step_poincare_lintegral Ch hBL hSpin hg hm ha hStep i hi z hf
    refine hP.trans ((mul_le_mul_right (lintegral_mono (hGradSq n (by omega))) _).trans_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul ham,
      ObservationChain.condSqUp]
    congr 2
    exact (mul_assoc _ _ _).symm
  refine (variance_bound Ch hK hDom e hF.1 _ c hc hlink d h φ).trans ?_
  apply mul_le_mul_left
  dsimp only [c]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (mul_nonneg ham hK₀) (sq_nonneg _)),
    ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  change A⁻¹ * K * (∑ j ∈ Finset.range d, (Ch.extEll (e + j) / Ch.extEll e) ^ 2) ≤ _
  calc
    _ ≤ (A⁻¹ * K) * (2 * (Ch.extEll (e + d) / Ch.extEll e) ^ 2) :=
      mul_le_mul_of_nonneg_left (scale_sum Ch hb e d) (mul_nonneg ham hK₀)
    _ = _ := by dsimp only [A]; ring

end Phi44.Proofs.Transfers
