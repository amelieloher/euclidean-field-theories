module

public import SigmaModel.Proofs.Cost.PathMoments.Uniform
public import SigmaModel.Proofs.Cost.PathLength.StepMoment

/-!
# Applying the truncated moment estimates to a history path (L5062–L5072)
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Classical

namespace SigmaModel.CostPathMoments

open CostPathLength CostPathLength.HistoryPath FormCalc

/-- Inputs for each selected step: the angular estimate and the ratio of its two stiffnesses. -/
structure AngularSteps {n J : ℕ} {X : TorusChain} (W : HistoryPath X n J)
    (m Cang : ℝ) : Prop where
  large : ∀ k ≤ W.m, 1 ≤ W.B k
  ratio : ∀ k ≤ W.m,
    let l := costNextLevel W.B k
    1 / 2 ≤ W.B k / W.B l ∧ W.B k / W.B l ≤ 1 ∧ W.B l ≤ 2 * W.B k
  error : ∀ (l h : ℕ) (hJ : l + h ≤ J), l + h ≤ W.m →
    l = costNextLevel W.B (l + h) →
    ∀ x : X.Grp 0, eLpNorm (W.cellError l h hJ x) (ENNReal.ofReal m) W.μ ≤
      ENNReal.ofReal (Cang * W.B (l + h) ^ (-(2 / 3 : ℝ)))

theorem path_moment_bound {n J : ℕ} {X : TorusChain} (W : HistoryPath X n J)
    [IsProbabilityMeasure W.μ] (E : Matrix (Fin n) (Fin n) ℝ) (he : E.transpose = -E)
    (hE : soNormSq E ≤ 1) {p Cs Cang Csum : ℝ} (hp : 2 ≤ p)
    (hCs : 0 ≤ Cs) (hCang : 0 ≤ Cang) (hCsum : 0 ≤ Csum)
    (hspeed : ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      ∀ (e : Sph n) (v : ι → Sph n) (α : ℝ), 1 / 2 ≤ α → α ≤ 1 →
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A → horizontalPart e A = A →
      (Fintype.card ι : ℝ)⁻¹ *
        (∑ x, (Real.sqrt (soNormSq (horizontalPart (v x) A)) / Real.sqrt α) ^ p)
        ≤ (Real.sqrt (soNormSq A)) ^ p * (1 + Cs * directionError e v α))
    (hsum : (W.levels.map (fun l => W.B l ^ (-(1 / 2 : ℝ)))).sum ≤ Csum)
    (data : AngularSteps W (3 * p + 3) Cang) (i : ℕ) (hi : i < W.levels.length) :
    costSpatialMoment W.μ p W.Q (W.size E i) +
      costSpatialMoment W.μ p W.Q (discardedSize W E i) ≤
        ENNReal.ofReal (3 * ((1 + (Cs * Cang) ^ (3 * p + 3)) * Real.exp Csum) ^ p⁻¹) := by
  let Cerr := Cs * Cang
  have hCerr : 0 ≤ Cerr := by dsimp [Cerr]; positivity
  have hstep (i : ℕ) (hi : i + 1 < W.levels.length) :
      spatialPower W.μ p W.Q (W.size E (i + 1)) ≤
        (1 + W.B (W.k i) ^ (-(1 / 2 : ℝ))) * spatialPower W.μ p W.Q (W.size E i) +
          Cerr ^ (3 * p + 3) * (W.B (W.k i))⁻¹ := by
    let l := W.k (i + 1)
    let k := W.k i
    let h := k - l
    have hk : k ≤ W.m := W.k_le (by omega : i < W.levels.length)
    have hl : l = costNextLevel W.B k := (level_succ hi).1
    have hlk : l ≤ k := hl ▸ Nat.sub_le ..
    have heq : l + h = k := by dsimp [h]; omega
    have hJ : l + h ≤ J := heq ▸ hk.trans W.m_le
    have hrat := data.ratio k hk
    rw [← hl] at hrat
    have herror := data.error l h hJ (heq ▸ hk) (heq ▸ hl)
    let d := fun x ω => Cs * W.cellError l h hJ x ω
    have herror' (x : X.Grp 0) :
        eLpNorm (d x) (ENNReal.ofReal (3 * p + 3)) W.μ ≤
          ENNReal.ofReal (Cerr * W.B k ^ (-(2 / 3 : ℝ))) := by
      change eLpNorm (Cs • W.cellError l h hJ x) _ W.μ ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hCs, mul_assoc, ENNReal.ofReal_mul hCs]
      gcongr
      simpa only [Cerr, heq] using herror x
    have hpt := power_step W E he (by linarith : 0 < p) hCs hspeed hi rfl heq hJ
      (heq ▸ hrat.1) (heq ▸ hrat.2.1)
    exact spatialPower_step (by linarith : 0 < p) (data.large k hk) hCerr W.Q_ne
      (W.size E i) (W.size E (i + 1)) d
      (fun x _ => W.size_continuous E i x) (fun x _ => W.size_continuous E (i + 1) x)
      (fun x _ => continuous_const.mul (W.cellError_continuous l h hJ x))
      (fun x _ => size_nonneg W E i x)
      (fun x _ => size_bound W E he hE (by omega : i < W.levels.length) (data.large _ le_rfl) x)
      (fun x _ ω => mul_nonneg hCs (W.cellError_nonneg l h hJ x ω))
      (fun x _ => herror' x) hpt
  have hM := retained_power_bound W E he hE hp hCerr data.large hsum hstep
  have hratio' (i : ℕ) (hi : i + 1 < W.levels.length) :
      W.B (W.k (i + 1)) ≤ 2 * W.B (W.k i) := by
    change W.B (level W.B W.m (i + 1)) ≤ 2 * W.B (W.k i)
    rw [(level_succ hi).1]
    exact (data.ratio _ (W.k_le (by omega : i < W.levels.length))).2.2
  have hK : 1 ≤ (1 + Cerr ^ (3 * p + 3)) * Real.exp Csum :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.rpow_nonneg hCerr (3 * p + 3)])
      (Real.one_le_exp_iff.mpr hCsum)
  exact pair_moment_bound W E he hE (by linarith : 0 < p) hK hM hratio' i hi

end SigmaModel.CostPathMoments
