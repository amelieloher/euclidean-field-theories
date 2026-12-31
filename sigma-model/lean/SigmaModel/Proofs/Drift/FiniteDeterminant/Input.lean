module

public import SigmaModel.Proofs.Drift.Schur.Input
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Kinetic insertions for DriftFiniteDeterminant

L2238–2241 and L2315. The uniform strip norm bounds the weighted
row and column sums of both kinetic coefficients.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftFiniteDet

open FreeStep ObsTorus

theorem weaken_rate {a b M : ℝ} (hab : a ≤ b) {K : Lattice → Lattice → ℝ}
    (hK : KernelLe (fun x y => euclNorm (x - y)) b K M M) :
    KernelLe (fun x y => euclNorm (x - y)) a K M M := by
  have bound {f l : Lattice → ℝ} (hl : ∀ x, 0 ≤ l x)
      (hf : Summable (fun x => Real.exp (b * l x) * ‖f x‖) ∧
        (∑' x, Real.exp (b * l x) * ‖f x‖) ≤ M) :
      Summable (fun x => Real.exp (a * l x) * ‖f x‖) ∧
        (∑' x, Real.exp (a * l x) * ‖f x‖) ≤ M := by
    have hle (x : Lattice) : Real.exp (a * l x) * ‖f x‖ ≤
        Real.exp (b * l x) * ‖f x‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (hl x)))
        (norm_nonneg _)
    have hs := hf.1.of_nonneg_of_le (fun _ => by positivity) hle
    exact ⟨hs, (hs.tsum_le_tsum hle hf.1).trans hf.2⟩
  exact ⟨fun x => bound (fun y => euclNorm_nonneg (x-y)) (hK.1 x),
    fun y => bound (fun x => euclNorm_nonneg (x-y)) (hK.2 y)⟩

private theorem norm_sub_comm (x y : Lattice) : euclNorm (x - y) = euclNorm (y - x) := by
  rw [← neg_sub, euclNorm_neg]

private theorem conv_weighted {h : ℝ} (hh : 0 < h) {κ : Lattice → ℝ}
    {M : ℝ} (hm : Summable (fun x => |κ x| * Real.exp (h / 4 * latticeSize x)) ∧
      (∑' x, |κ x| * Real.exp (h / 4 * latticeSize x)) ≤ M) :
    KernelLe (fun x y => euclNorm (x - y)) (h / 4) (convKer κ) M M := by
  let f (z : Lattice) := Real.exp (h / 4 * euclNorm z) * ‖κ z‖
  have hle (z : Lattice) : f z ≤ |κ z| * Real.exp (h / 4 * latticeSize z) := by
    dsimp only [f]
    rw [Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (euclNorm_le_latticeSize z) (by positivity))) (abs_nonneg _)
  have hf : Summable f := hm.1.of_nonneg_of_le (fun _ => by positivity) hle
  have hf' : ∑' z, f z ≤ M := (hf.tsum_le_tsum hle hm.1).trans hm.2
  constructor
  · intro x
    let e := Equiv.subRight x
    have he (y : Lattice) : f (e y) =
        Real.exp (h / 4 * euclNorm (x - y)) * ‖convKer κ x y‖ := by
      simp only [f, e, Equiv.subRight_apply, convKer, norm_sub_comm]
    simpa only [Function.comp_def, he] using
      And.intro (e.summable_iff.mpr hf) ((e.tsum_eq f).le.trans hf')
  · intro y
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : f (e x) =
        Real.exp (h / 4 * euclNorm (x - y)) * ‖convKer κ x y‖ := by
      change f (y - x) = _
      simp only [f, convKer, norm_sub_comm]
    simpa only [Function.comp_def, he] using
      And.intro (e.summable_iff.mpr hf) ((e.tsum_eq f).le.trans hf')

theorem uniform_kinetic {h B : ℝ} (hh : 0 < h) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {d : ℕ} (T : DriftSeries d Lattice),
      IsDriftJetLocal h T → driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B →
      ∀ j, KernelLe (fun x y => euclNorm (x - y)) (h / 4) (T.K j) M M := by
  obtain ⟨N, hN, hmoment⟩ := DriftSchur.stripMomentBound hh 0
  refine ⟨N * B, mul_pos hN hB, fun T hT hNorm j => ?_⟩
  obtain ⟨κ, hk, hs, _, ht⟩ := hT.1 j
  have heven (x : Lattice) : κ (-x) = κ x := by
    have he : quarterTurn (quarterTurn x) = -x := by
      funext a
      fin_cases a <;> simp [quarterTurn]
    rw [← he, (ht _).1, (ht _).1]
  have hb : driftStripNorm (T.K j 0) h ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hNorm
    unfold driftSeriesNorm
    simp only [Pi.zero_apply, sub_zero]
    exact (Finset.single_le_sum (f := fun i : Fin 3 => driftStripNorm (T.K i 0) h)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
  have hrow : T.K j 0 = κ := by rw [hk]; funext x; simp [convKer]
  rw [hrow] at hb
  have hm := hmoment hB.le hs heven hb
  rw [hk]
  exact conv_weighted hh
    (by simpa only [pow_zero, one_mul] using hm)

end SigmaModel.DriftFiniteDet
