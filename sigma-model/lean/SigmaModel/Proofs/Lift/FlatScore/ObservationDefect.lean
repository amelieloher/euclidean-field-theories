module

public import SigmaModel.Proofs.Lift.FlatScore.ChartData
public import SigmaModel.Proofs.Lift.FlatScore.KineticDefect
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean
public import SigmaModel.Proofs.Lift.FlatScore.CostJets
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# The observation part of the clipped perturbation

All children share their parent pole, so the normalized mean branch of L3892
subtracts the squared averaged tangent of L3896–L3898.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def frozenCost (e : Sph n) : ℝ :=
  ∑ _ : Coarse D, (-Real.log (LocDerivative.noiseScale D.strength e) - D.strength)

def costQuadratic (y : Fine D → Amb n) : ℝ :=
  (∑ j, ‖∑ x, D.chart.avg j x • y x‖ ^ 2) / 2

theorem cost_residual_jets (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n L : ℕ} [NeZero L] (D : LiftStepData n L)
      {φ : ℝ → ℝ} {Ag : ℕ → ℝ}, D.grid = ordinaryGrid φ L →
      D.grid.IsRegular Ag → 0 < n → ∀ (e : Sph n) (p : D.CommonCoords),
      1 ≤ Real.log D.strength → 1 ≤ D.strength →
      |scale D| ≤ 1 / 16 → coherent D e p →
      (∀ x, JetAt 5 (modelTangent D e x) p A ∧ JetAt 5 (modelHeight D e x) p A) →
      JetAt 5 (fun u => D.chart.cost (D.commonRead e u).1 (D.commonRead e u).2 -
        frozenCost D e - costQuadratic D (clippedTangent D e u)) p
        (4 * (L : ℝ) ^ 2 * C * D.strength⁻¹ * Real.log D.strength ^ 320) := by
  classical
  let B : ℝ := 2 ^ (5 : ℕ) * A * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hA
  have hAB : A ≤ B := le_mul_of_one_le_left (zero_le_one.trans hA)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA)
  obtain ⟨C, hC, hCost⟩ := normalized_cost_jets 5 B hB
  refine ⟨C, hC, ?_⟩
  intro n L _ D φ Ag hg hreg hn e p hs hb ht hc hfields
  let X := liftAux L D.strength
  let T := X.per 0
  let U := X.per 1
  let g := D.grid
  let R := radius D
  let t := scale D
  let site := fun (j : Coarse D) k => T.siteOf g U j k
  let y := modelTangent D e
  let d := modelHeight D e
  let h := fun j q => ∑ k ∈ g.block, g.weight k * d (site j k) q
  let z := fun j q => ∑ k ∈ g.block, g.weight k • y (site j k) q
  let v := fun q j => (D.commonRead e q).2 j
  let qin := fun q => (D.commonRead e q).1
  have hpos : 0 < D.strength := zero_lt_one.trans_le hb
  have hs₀ : 0 < Real.log D.strength := zero_lt_one.trans_le hs
  have hcoarse : T.IsCoarse g U := by
    rw [show g = ordinaryGrid φ L from hg]
    let w := liftAuxSide D.strength
    let C := fun l m => Periods.IsCoarse (ordinaryGrid φ L) (Periods.square l l)
      (Periods.square m m)
    change C (towerSide L w 1 0) (towerSide L w 1 1)
    rw [show towerSide L w 1 0 = L * w by simp [towerSide],
      show towerSide L w 1 1 = w by simp [towerSide]]
    exact ObsFold.square_coarse φ L w
  have hw k : 0 ≤ g.weight k := LocDerivative.weight_nonneg hreg k
  have hsum : ∑ k ∈ g.block, g.weight k = 1 := LocDerivative.weight_sum hreg
  have hH j : JetAt 5 (h j) p A := by
    have hh := JetAt.sum g.block (fun k _ => (hfields (site j k)).2.smul (g.weight k))
    simpa only [Real.norm_of_nonneg (hw _), smul_eq_mul, ← Finset.sum_mul, hsum, one_mul] using hh
  have hZ j : JetAt 5 (z j) p A := by
    have hh := JetAt.sum g.block (fun k _ => (hfields (site j k)).1.smul (g.weight k))
    have hs' : ∑ k ∈ g.block, ‖g.weight k‖ * A = A := by
      simp only [Real.norm_of_nonneg (hw _), ← Finset.sum_mul, hsum, one_mul]
    exact hh.mono hs'.le
  have hE u (hu : coherent D e u) (j : Coarse D) :
      let m := g.mean (fun k => (qin u (site j k) : Amb n))
      m = (1 + t ^ 2 * h j u) • (v u j : Amb n) + t • z j u ∧
      inner ℝ (v u j : Amb n) (z j u) = 0 ∧ 3 / 4 ≤ 1 + t ^ 2 * h j u := by
    intro m
    have hsite k (hk : k ∈ g.block) : D.chart.parent (site j k) = j :=
      blockOf_siteOf hreg.lawful T U hcoarse j hk
    have hP k (hk : k ∈ g.block) :
        modelParent D e (D.chart.parent (site j k)) u = (v u j : Amb n) := by
      rw [hsite k hk]
      exact (modelParent_eq D hs₀ (hu j).le).symm
    have ht' (i : Fine D) : |t| * ‖inputClip D e i u‖ ≤ 1 / 8 := by
      refine (mul_le_mul ht (norm_unitClip_le _) (norm_nonneg _) (by norm_num)).trans_eq ?_
      norm_num
    have hQ k (hk : k ∈ g.block) :
        (qin u (site j k) : Amb n) = (v u j : Amb n) + t • y (site j k) u +
          (t ^ 2 * d (site j k) u) • (v u j : Amb n) := by
      rw [← hP k hk]
      exact commonRead_model D hs₀ (hu _) ((ht' _).trans (by norm_num))
    have hT k (hk : k ∈ g.block) : inner ℝ (v u j : Amb n) (y (site j k) u) = 0 := by
      rw [← hP k hk]
      exact normalized_tangent_orthogonal D hs₀ hu _
    have hm : m = (1 + t ^ 2 * h j u) • (v u j : Amb n) + t • z j u := by
      change (∑ k ∈ g.block, g.weight k • (qin u (site j k) : Amb n)) = _
      rw [Finset.sum_congr rfl fun k hk => congrArg (g.weight k • ·) (hQ k hk)]
      simp only [smul_add, Finset.sum_add_distrib]
      have hlin : (∑ k ∈ g.block, g.weight k • t • y (site j k) u) = t • z j u := by
        simp_rw [smul_smul, mul_comm (g.weight _) t, ← smul_smul, ← Finset.smul_sum, z]
      have hquad : (∑ k ∈ g.block, g.weight k • (t ^ 2 * d (site j k) u) • (v u j : Amb n)) =
          (t ^ 2 * h j u) • (v u j : Amb n) := by
        simp_rw [smul_smul, mul_left_comm (g.weight _) (t ^ 2),
          ← Finset.sum_smul, ← Finset.mul_sum, h]
      rw [hlin, hquad, ← Finset.sum_smul, hsum, one_smul, add_smul, one_smul]
      abel
    have hZ' : inner ℝ (v u j : Amb n) (z j u) = 0 := by
      unfold z
      rw [inner_sum]
      refine Finset.sum_eq_zero fun k hk => by rw [real_inner_smul_right, hT k hk, mul_zero]
    refine ⟨hm, hZ', ?_⟩
    have hh (i : Fine D) : 3 / 4 ≤ 1 + t ^ 2 * d i u := by
      have hz := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (ht' i) 2
      rw [mul_pow, sq_abs] at hz
      have hh' : 0 ≤ 1 - t ^ 2 * ‖inputClip D e i u‖ ^ 2 := by linarith
      change 3 / 4 ≤ 1 + t ^ 2 * heightCorrection t (inputClip D e i u)
      rw [← height_eq t (inputClip D e i u) hh']
      exact (Real.le_sqrt (by norm_num) hh').2 (by linarith)
    have hrad : (∑ k ∈ g.block, g.weight k * (3 / 4 : ℝ)) ≤
        ∑ k ∈ g.block, g.weight k * (1 + t ^ 2 * d (site j k) u) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hh _) (hw k)
    calc
      _ = ∑ k ∈ g.block, g.weight k * (3 / 4 : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := hrad
      _ = _ := by simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum,
        mul_left_comm (g.weight _) (t ^ 2), ← Finset.mul_sum, h]
  have hF j : JetAt 5 (fun q => costRemainder (t, h j q, ‖z j q‖ ^ 2)) p C := by
    have hNorm := (hZ j).inner (hZ j)
    rw [show (fun q => inner ℝ (z j q) (z j q)) = fun q => ‖z j q‖ ^ 2 from
      funext fun _ => real_inner_self_eq_norm_sq _] at hNorm
    exact hCost (h j) (fun q => ‖z j q‖ ^ 2) (ht.trans (by norm_num))
      ((hH j).mono hAB) hNorm (by positivity) ((hE p hc j).2.2.trans' (by norm_num))
  have hsum' := JetAt.sum Finset.univ (fun j _ => hF j)
  have heq : (fun u => D.chart.cost (qin u) (D.commonRead e u).2 - frozenCost D e -
      costQuadratic D (clippedTangent D e u)) =ᶠ[nhds p]
    fun u => (D.strength * t ^ 4) * ∑ j, costRemainder (t, h j u, ‖z j u‖ ^ 2) := by
    filter_upwards [coherent_at D hc] with u hu
    have hm j : 3 / 4 ≤ ‖g.mean (fun k => (qin u (site j k) : Amb n))‖ := by
      obtain ⟨he, ho, h₁⟩ := hE u hu j
      have hinner := real_inner_le_norm (v u j : Amb n)
        (g.mean (fun k => (qin u (site j k) : Amb n)))
      have h₂ : ‖(v u j : Amb n)‖ = 1 := by simp
      have h₃ : inner ℝ (v u j : Amb n) (g.mean (fun k => (qin u (site j k) : Amb n))) =
          1 + t ^ 2 * h j u := by
        rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, h₂, ho]
        ring
      rw [h₃, h₂, one_mul] at hinner
      exact h₁.trans hinner
    have havg j :
        (∑ i, D.chart.avg j i • clippedTangent D e u i) = R • z j u := by
      rw [show (∑ i, D.chart.avg j i • clippedTangent D e u i) =
          g.mean (fun k => clippedTangent D e u (site j k)) from
        weightedMean_eq hreg.lawful T U j _]
      unfold StepGrid.mean z
      have hclip k : clippedTangent D e u (site j k) = R • y (site j k) u :=
        modelTangent_eq D hs₀ (hu _)
      simp_rw [hclip, smul_smul, mul_comm (g.weight _) R, ← smul_smul, ← Finset.smul_sum]
    change -Real.log (X.locTransition (fun _ => g) (fun _ => D.strength) 0 (qin u) (v u)) -
      frozenCost D e - costQuadratic D (clippedTangent D e u) = _
    rw [cost_mean hn X D.strength e (qin u) (v u) hm]
    unfold frozenCost costQuadratic
    rw [add_sub_cancel_left]
    simp only [havg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hscale : R ^ 2 = D.strength * t ^ 2 := by
      change R ^ 2 = D.strength * (spinNoise D.strength * R) ^ 2
      rw [mul_pow, spinNoise_sq hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hscale, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨he, ho, hh⟩ := hE u hu j
    have h := cost_defect_eq (v u j : Amb n) (z j u) t (h j u) (by simp) ho
      (lt_of_lt_of_le (by norm_num) hh)
    change D.strength * (1 - inner ℝ (v u j : Amb n)
      (LocDerivative.meanDir (g.mean (fun k => (qin u (site j k) : Amb n))))) -
      D.strength * t ^ 2 * ‖z j u‖ ^ 2 / 2 = _
    rw [LocDerivative.meanDir, he]
    linear_combination D.strength * h
  have hfinal := (hsum'.smul (D.strength * t ^ 4)).congr heq
  refine hfinal.mono ?_
  rw [Real.norm_of_nonneg (by positivity), show t = spinNoise D.strength * R from rfl,
    scaled_cost_units hpos]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (blocks_card_bound L hs)
    (zero_le_one.trans hC)) (by positivity)).trans_eq ?_
  dsimp [R, radius]
  ring_nf

end

end SigmaModel.LiftFlatScore
