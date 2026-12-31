module

public import SigmaModel.Proofs.Drift.MapFolding.TimeCovarianceCoarse
public import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.OneStep.FoldTimePath
import SigmaModel.Proofs.Drift.Schur.Input
public import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Uniform scalar time bounds

L2430. The quadratic precision has two bounded nonconstant
coefficients. Differentiating its inverse has period-independent cost.
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Operator ENNReal Topology

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapRegularity

private theorem folded_coefficient_bound {d : ℕ} {h B a : ℝ}
    (hh : 0 < h) (hB : 0 ≤ B) (ha : a < h / 4)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hN : driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B)
    {X : Type} [AddCommGroup X] [Fintype X] (P : Periods X) (j : Fin 3) :
    let D := (B * latticeExpSum (h / 4)) * latticeExpSum (h / 4 - a)
    MatrixKernelBound P.dist a (Matrix.of (foldKernel P.lift P.proj (T.K j))) D D := by
  intro D
  obtain ⟨k, hk, hs, _, hsym⟩ := hT.1 j
  have hb : driftStripNorm (T.K j 0) h ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hN
    unfold driftSeriesNorm
    simp only [Pi.zero_apply, sub_zero]
    exact (Finset.single_le_sum (f := fun i : Fin 3 => driftStripNorm (T.K i 0) h)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
  have hk₀ : T.K j 0 = k := by rw [hk]; funext x; simp [convKer]
  rw [hk₀] at hb
  have he := DriftSchur.stripKernelDecay hh hB hs
    (FreeStep.even_of_turn (fun z => (hsym z).1)) hb
  have hC (x y : Lattice) : |T.K j x y| ≤ B * Real.exp (-(h / 2) * euclNorm (y - x)) := by
    rw [hk]
    exact (he (y - x)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (FreeStep.euclNorm_le_latticeSize _) (by linarith))) hB)
  have hfold : ∀ x y, |foldKernel P.lift P.proj (T.K j) x y| ≤
      (B * latticeExpSum (h / 4)) * Real.exp (-(h / 4) * P.dist x y) := by
    intro x y
    simpa only [show h / 2 / 2 = h / 4 by ring] using
      folded_exp_entry P (half_pos hh) hB (T.K j) hC x y
  exact quotient_kernel_bound P ha (mul_nonneg hB (latticeExpSum_nonneg _)) hfold

theorem finite_time_scalar_bounds {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε cs A B : ℝ} (hh : 0 < h) (hcs : 0 < cs)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hscale : cs / (4 * L) < h / 4)
    (hscalar : ∀ κ, IsDriftScalar F h ε κ →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
      ∀ x y, |C x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-(cs / L) * euclNorm (y - x)))
    (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (T : DriftSeries d Lattice), IsDriftJetLocal h T →
      driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B →
      ∀ (u : ℝ), |u| ≤ 1 →
      (∀ᶠ t in 𝓝 u, ∃ κ, (T.eval t).K = convKer κ ∧ IsDriftScalar F h ε κ) →
      ∀ (s : ℕ) [NeZero s],
      let g := ordinaryGrid φ L
      let P := Periods.square (L * s) (L * s)
      let Q := Periods.square s s
      let Qm := driftAverageMatrix g P Q
      let C (t : ℝ) : Matrix _ _ ℝ := (Matrix.of ((T.eval t).fold P).K + Qmᵀ * Qm)⁻¹
      let R (t : ℝ) := C t * Qmᵀ
      let S (t : ℝ) : Matrix _ _ ℝ := 1 - Qm * R t
      let site := ObsEnergy.blockSiteEquiv hg.lawful (ObsFold.square_coarse φ L s)
      (∀ᶠ t in 𝓝 u, (C t).PosSemidef) ∧
      (∀ x y, ContDiffAt ℝ n (fun t => C t x y) u) ∧
      (∀ x y, ContDiffAt ℝ n (fun t => R t x y) u) ∧
      (∀ x y, ContDiffAt ℝ n (fun t => S t x y) u) ∧
      (∀ j ≤ n, ∀ x y k l, |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
        M * Real.exp (-(cs / 4) * Q.dist x y)) ∧
      (∀ j ≤ n, ∀ x y k, |iteratedDeriv j (fun t => R t (site (x,k)) y) u| ≤
        M * Real.exp (-(cs / 4) * Q.dist x y)) ∧
      ∀ j ≤ n, ∀ x y, |iteratedDeriv j (fun t => S t x y) u| ≤
        (1 + M) * Real.exp (-(cs / 4) * Q.dist x y) := by
  classical
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  let a := cs / (4 * L)
  let b := cs / (2 * L)
  have ha : 0 < a := by positivity
  have hab : a < b := by
    dsimp [a, b]
    rw [show 4 * (L : ℝ) = (2 * L) * 2 by ring, ← div_div]
    exact half_lt_self (by positivity)
  let R₀ := A * (L : ℝ) ^ 2 * latticeExpSum (cs / L / 2)
  let M₀ := R₀ * latticeExpSum (b - a)
  let D := (B * latticeExpSum (h / 4)) * latticeExpSum (h / 4 - a)
  have hR₀ : 0 ≤ R₀ := mul_nonneg (by positivity) (latticeExpSum_nonneg _)
  have hM₀ : 0 ≤ M₀ := mul_nonneg hR₀ (latticeExpSum_nonneg _)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hB (latticeExpSum_nonneg _))
    (latticeExpSum_nonneg _)
  obtain ⟨K, hK, hKjet⟩ := time_inverse_kernel_bound hM₀
    (show 0 ≤ 3 * D by positivity) n
  let g := ordinaryGrid φ L
  refine ⟨max 1 (K * Real.exp (4 * a * g.side)), le_max_left _ _, ?_⟩
  intro T hT hN u hu hlocal s _ g' P Q Qm C R S site
  have hco := ObsFold.square_coarse φ L s
  let H (t : ℝ) : Matrix (Site (L * s) (L * s)) (Site (L * s) (L * s)) ℝ :=
    Matrix.of ((T.eval t).fold P).K + Qmᵀ * Qm
  let H₀ : Matrix _ _ ℝ := Matrix.of (foldKernel P.lift P.proj (T.K 0)) + Qmᵀ * Qm
  let H₁ : Matrix _ _ ℝ := Matrix.of (foldKernel P.lift P.proj (T.K 1))
  let H₂ : Matrix _ _ ℝ := Matrix.of (foldKernel P.lift P.proj (T.K 2))
  have he : H = fun t => H₀ + t • H₁ + t ^ 2 • H₂ := by
    funext t x y
    simp only [H, H₀, H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, DriftMapOneStepBounds.fold_eval_K hh hT,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one]
    ring
  have hHs : ContDiffAt ℝ n H u := he ▸ time_precision_smooth H₀ H₁ H₂ u n
  have hvalid : ∀ᶠ t in 𝓝 u, IsUnit (H t) ∧ (C t).PosSemidef ∧
      ∀ x y, |C t x y| ≤ R₀ * Real.exp (-b * P.dist x y) := by
    filter_upwards [hlocal] with t ht
    obtain ⟨κ, hk, hκ⟩ := ht
    obtain ⟨hn, Cp, hCp, hCb⟩ := hscalar κ hκ
    have hs := finite_scalar_setup hg hh (show 0 < cs / L by positivity)
      (show 0 ≤ A * (L : ℝ)^2 by positivity) hκ hn Cp hCp hCb P Q hco
    simpa only [H, C, DriftTensors.fold, hk, R₀, b,
      show cs / (L : ℝ) / 2 = cs / (2 * L) by ring] using hs
  have hunit := hvalid.mono fun t ht => ht.1
  have hPSD := hvalid.mono fun t ht => ht.2.1
  have hbound : MatrixKernelBound P.dist a ((H u)⁻¹ : Matrix _ _ ℝ) M₀ M₀ :=
    quotient_kernel_bound P hab hR₀ hvalid.self_of_nhds.2.2
  have h₁ := folded_coefficient_bound hh hB hscale T hT hN P (1 : Fin 3)
  have h₂ := folded_coefficient_bound hh hB hscale T hT hN P (2 : Fin 3)
  obtain ⟨_, _, hm⟩ := TorusSiteDist.proof
  have hjet := hKjet P.dist ha.le (hm _ P).nonneg (hm _ P).triangle H u hHs hunit hbound
    (fun j hj _ => by rw [he]; exact time_precision_jet_bound P.dist hD H₀ H₁ H₂ h₁ h₂ hu j hj)
  have hCs : ContDiffAt ℝ n C u := time_inverse_smooth H u n hHs hunit.self_of_nhds
  have hs := coarse_covariance_time_jets hg P Q hco C u n ha.le hK hCs hjet
  have hrate : a * (ordinaryGrid φ L).side = cs / 4 := by
    change cs / (4 * (L : ℝ)) * L = cs / 4
    field_simp
  exact ⟨hPSD, by simpa only [hrate] using hs⟩

end SigmaModel.DriftMapFold
