module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Bg.Gauss.Jets.Exponential
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform derivative envelopes on a fixed chart (DensityTransferBound, L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open Filter Set Bg ContinuousLinearMap
open scoped Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {P E W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness near a compact family of base points gives common partial-jet bounds. -/
theorem compact_partial_jet (r : ℕ) (K : Set E) (hK : IsCompact K) (f : P × E → W)
    (hf : ∀ w ∈ K, ContDiffAt ℝ r f (0,w)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ z in nhds (0 : P), ∀ w ∈ K,
      PointJet r (fun t => f (t,w)) z B := by
  have he := hK.eventually_forall_of_forall_eventually
    (P := fun z w => ContDiffAt ℝ r f (z,w))
    (fun w hw => (hf w hw).eventually (by simp))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  let S := Metric.closedBall (0 : P) (δ / 2) ×ˢ K
  have hS : IsCompact S := (isCompact_closedBall _ _).prod hK
  have hs (p : P × E) (hp : p ∈ S) : ContDiffAt ℝ r f p :=
    hd ((Metric.mem_closedBall.mp hp.1).trans_lt (by linarith)) p.2 hp.2
  obtain ⟨B, hB, hb⟩ := LiftFlatScore.JetAt.compact hS hs
  refine ⟨B, hB, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self
    (by linarith : (0 : ℝ) < δ / 2))] with z hz w hw
  let L : P →L[ℝ] P × E := (ContinuousLinearMap.id ℝ P).prod 0
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change max ‖v‖ ‖(0 : E)‖ ≤ 1 * ‖v‖
    simp
  have hz' : PointJet r f (((0 : P),w) + L z) B := by
    have heq : ((0 : P),w) + L z = (z,w) := by simp [L]
    rw [heq]
    exact hb _ ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le, hw⟩
  have h := LiftFlatScore.JetAt.affine L ((0 : P), w) hz'
  rw [max_eq_left hL, one_pow, mul_one] at h
  simpa [L] using h

/-- A fixed polynomial is absorbed by a loss of half of a positive Gaussian rate. -/
theorem polynomial_gauss (r : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ r * Real.exp (-a * t) ≤ C * Real.exp (-(a / 2) * t) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop r (b := a / 2) (by linarith)).bound
      (by norm_num : (0 : ℝ) < 1))
  let g := fun t : ℝ => (1 + t) ^ r * Real.exp (-(a / 2) * t)
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (f := g) (K := Icc 0 (max 1 R)) hg.continuousOn
  refine ⟨max ((2 : ℝ) ^ r) C, (pow_pos (by norm_num) _).trans_le (le_max_left _ _),
    fun t ht => ?_⟩
  have hbound : g t ≤ max ((2 : ℝ) ^ r) C := by
    by_cases htR : t ≤ max 1 R
    · exact (hC (mem_image_of_mem _ ⟨ht, htR⟩)).trans (le_max_right _ _)
    · have ht₁ : 1 ≤ t := (le_max_left _ _).trans (le_of_not_ge htR)
      have hh := hR t ((le_max_right _ _).trans (le_of_not_ge htR))
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hh
      have hg' : g t ≤ (2 : ℝ) ^ r := calc
        _ ≤ (2 * t) ^ r * Real.exp (-(a / 2) * t) := by
          dsimp [g]
          gcongr
          linarith
        _ ≤ (2 : ℝ) ^ r * Real.exp (a / 2 * t) * Real.exp (-(a / 2) * t) := by
          rw [mul_pow]
          gcongr
        _ = _ := by rw [mul_assoc, ← Real.exp_add, show a / 2 * t + -(a / 2) * t = 0 by ring,
          Real.exp_zero, mul_one]
      exact hg'.trans (le_max_left _ _)
  calc
    _ = g t * Real.exp (-(a / 2) * t) := by unfold g; rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le


omit [ProperSpace P] in
/-- Gaussian decay and a polynomial log-density jet imply one integrable
majorant for all derivatives of a transported test. -/
theorem gaussian_jet_majorant {W Ω : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (r : ℕ) (U : Set P)
    (f : P → Ω → W) (g : P → Ω → ℝ) (s : Ω → ℝ)
    (a C K : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (_hK : 0 ≤ K)
    (hG : MeasureTheory.Integrable (fun q => Real.exp (-(a / 2) * s q)) μ)
    (hs : ∀ q, 0 ≤ s q)
    (hf : ∀ z ∈ U, ∀ q, PointJet r (f · q) z K)
    (hg : ∀ z ∈ U, ∀ q, ContDiffAt ℝ r (g · q) z ∧
      jetNorm r (fun y => g y q - g z q) z ≤ C * (1 + s q) ∧
      g z q ≤ C - a * s q) :
    ∃ M : Ω → ℝ, MeasureTheory.Integrable M μ ∧
      ∀ z ∈ U, ∀ q, ContDiffAt ℝ r (fun t => Real.exp (g t q) • f t q) z ∧
        ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun t => Real.exp (g t q) • f t q) z‖ ≤ M q := by
  obtain ⟨D, hD, hExp⟩ := JetNormExp.proof r
  obtain ⟨B, hB, hPoly⟩ := polynomial_gauss r ha
  let H := D * Real.exp C * (1 + C) ^ r * B
  let M := fun q => r.factorial * (H * ((r + 1 : ℝ) * K)) * Real.exp (-(a / 2) * s q)
  refine ⟨M, hG.const_mul _, ?_⟩
  intro z hz q
  have hf' := hf z hz q
  obtain ⟨hg', hgb, hgv⟩ := hg z hz q
  have hExp' : jetNorm r (fun t => Real.exp (g t q)) z ≤
      H * Real.exp (-(a / 2) * s q) := by
    have h := hExp (g · q) z hg'
    have hcenter : 1 + jetNorm r (fun y => g y q - g z q) z ≤ (1 + C) * (1 + s q) := by
      nlinarith [hs q, mul_nonneg hC (hs q)]
    have hp := pow_le_pow_left₀ (by linarith [JetNormNonneg.proof r (fun y => g y q - g z q) z])
      hcenter r
    have he : Real.exp (g z q) ≤ Real.exp C * Real.exp (-a * s q) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ _ := h
      _ ≤ D * (Real.exp C * Real.exp (-a * s q)) * ((1 + C) * (1 + s q)) ^ r := by
        gcongr
        exact pow_nonneg (by linarith [JetNormNonneg.proof r (fun y => g y q - g z q) z]) _
      _ = (D * Real.exp C * (1 + C) ^ r) * ((1 + s q) ^ r * Real.exp (-a * s q)) := by
        rw [mul_pow]
        ring
      _ ≤ _ := by
        dsimp only [H]
        rw [mul_assoc (D * Real.exp C * (1 + C) ^ r)]
        exact mul_le_mul_of_nonneg_left (hPoly (s q) (hs q)) (by positivity)
  have hfJ : jetNorm r (f · q) z ≤ (r + 1 : ℝ) * K := by
    unfold jetNorm jetNormOver
    calc
      _ ≤ ∑ _ ∈ Finset.range (r + 1), K := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
          (hf'.norm_le _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
      _ = _ := by simp
  let L : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := opNorm_lsmul_le
  have hprod := JetNormBilinear.proof L r (fun t => Real.exp (g t q)) (f · q) z
    hg'.exp hf'.smooth
  refine ⟨hg'.exp.smul hf'.smooth, fun k hk => ?_⟩
  apply (ChartEstimates.derivativeLeJet hk (fun t => Real.exp (g t q) • f t q) z).trans
  change (r.factorial : ℝ) * jetNorm r (fun t => L (Real.exp (g t q)) (f t q)) z ≤ _
  have hn := mul_nonneg (JetNormNonneg.proof r (fun t => Real.exp (g t q)) z)
    (JetNormNonneg.proof r (f · q) z)
  calc
    _ ≤ r.factorial * (jetNorm r (fun t => Real.exp (g t q)) z * jetNorm r (f · q) z) :=
      mul_le_mul_of_nonneg_left (hprod.trans (mul_le_of_le_one_left hn hL)) (by positivity)
    _ ≤ r.factorial * ((H * Real.exp (-(a / 2) * s q)) * ((r + 1 : ℝ) * K)) := by
      gcongr
      exact JetNormNonneg.proof r (f · q) z
    _ = _ := by dsimp [M]; ring


omit [ProperSpace P] in
/-- Continuity of the finitely many derivatives gives a local common jet budget. -/
theorem eventually_pointJet {r : ℕ} {f : P → W} {x : P}
    (hf : ContDiffAt ℝ r f x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ y in nhds x, PointJet r f y B := by
  let B := 1 + ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ j f x‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have he (j : Fin (r + 1)) : ∀ᶠ y in nhds x, ‖iteratedFDeriv ℝ (j : ℕ) f y‖ ≤ B := by
    have hj : (j : ℕ) ≤ r := Nat.le_of_lt_succ j.isLt
    have hv : ‖iteratedFDeriv ℝ (j : ℕ) f x‖ < B := by
      have h := Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k f x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr j.isLt)
      dsimp [B]
      linarith
    have hh : ∀ᶠ y in nhds x, ‖iteratedFDeriv ℝ (j : ℕ) f y‖ < B :=
      (hf.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm (Iio_mem_nhds hv)
    exact hh.mono fun _ h => h.le
  refine ⟨B, hB, ?_⟩
  filter_upwards [hf.eventually (by simp), Filter.eventually_all.mpr he] with y hy h
  refine ⟨hy, fun j hj => ?_⟩
  exact h ⟨j, Nat.lt_succ_of_le hj⟩

omit [ProperSpace P] in
/-- Uniform local jet budgets for finitely many smooth maps. -/
theorem eventually_family_pointJet {ι : Type} [Fintype ι] {r : ℕ}
    (f : ι → P → W) (x : P) (hf : ∀ i, ContDiffAt ℝ r (f i) x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ y in nhds x, ∀ i, PointJet r (f i) y B := by
  classical
  choose b hb h using fun i => eventually_pointJet (hf i)
  let B := 1 + ∑ i, b i
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hb i).trans' zero_le_one)
  refine ⟨B, hB, ?_⟩
  filter_upwards [Filter.eventually_all.mpr h] with y hy i
  exact (hy i).mono ((Finset.single_le_sum (f := b) (fun i _ => (hb i).trans' zero_le_one)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

end SigmaModel.DensityTransferBound
