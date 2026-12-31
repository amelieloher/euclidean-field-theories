module

public import SigmaModel.Proofs.Mob.Matrix.Square
public import SigmaModel.Statements.Mob.Residual
public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero
public import SigmaModel.Proofs.Model.Literal.RotCostQuadratic

/-!
# MobMatrix
e.mob.matrix, L5364–L5377. The exterior trace and two direction discrepancies
bound the normalized rotation cost for all nonnegative penalties at once.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel

open MobMatrix

theorem MobMatrix.proof : MobMatrix.Stmt := by
  intro n hn
  let d : ℝ := (n : ℝ) - 1
  let m : ℝ := (planes n).card
  let k : ℝ := m ^ 2 + 1
  have hd : 0 ≤ d := by
    dsimp [d]
    exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨d * m + 3 * k, by positivity, ?_⟩
  intro R L _ _ hR j hfit ρ c β B a h p δ hβ hB hh hp hδ hdir htrace
  let s := L ^ j
  let Q := square a s
  let t := B j / β
  let y := mobDirection (n := n) (L := L) ρ c B j
  let μ := torusLaw β R R n
  have hs : 0 < s := pow_pos (NeZero.pos L) _
  have ht : 0 < t := div_pos hB hβ
  obtain ⟨hy, heq, h1, h2⟩ := hdir
  obtain ⟨G, hGm, hGext, hGnorm, hG⟩ := htrace
  let f := directionError a y t
  let X (η : Config (Site R R) n) := ∫ q, f (glue Q q η) ∂condLaw β Q η
  obtain ⟨hf, hf₀, hfn⟩ := directionError_bound a y hy t β p δ (by linarith) hδ h1 h2
  obtain ⟨hXm, hXext, hXnorm, hX₀⟩ := discrepancy_average (show 0 < n by omega)
    β Q p (3 * δ) (by linarith) f hf hf₀ hfn
  let E (η : Config (Site R R) n) := d * m * G η + k * X η
  have hEnorm : eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((d * m + 3 * k) * δ) := by
    change eLpNorm ((d * m) • G + k • X) (ENNReal.ofReal p) μ ≤ _
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by linarith))).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg (mul_nonneg hd hm),
      Real.enorm_of_nonneg hk]
    calc
      _ ≤ ENNReal.ofReal (d * m) * ENNReal.ofReal δ +
          ENNReal.ofReal k * ENNReal.ofReal (3 * δ) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hd hm), ← ENNReal.ofReal_mul hk,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  refine ⟨E, (measurable_const.mul hGm).add (measurable_const.mul hXm),
    fun η η' he => by
      have hx : X η = X η' := hXext η η' he
      simp only [E, hGext η η' he, hx],
    hEnorm, ?_⟩
  have hright : (square (a + ((s : ZMod R), 0)) s).Nonempty := by
    apply Finset.card_pos.mp
    rw [(SquareGeometry.proof R s _ (by omega : s ≤ R)).1]
    positivity
  have hunit := MeanSpinNonzero.proof n (by omega) β R _ hright
  filter_upwards [hG, hunit] with η hGη he
  have hG₀ : 0 ≤ G η := hGη.1
  have htr := hGη.2
  have hXn : 0 ≤ X η := hX₀ η
  refine ⟨add_nonneg (by positivity) (by positivity), ?_⟩
  intro w hw hww A hA
  have htrace' := square_trace_bound hn hs (by omega : s ≤ R) β a η ht hw hww htr
  obtain ⟨K, hK, hcost⟩ := (RotCostQuadratic.proof n hn β hβ).2 R R Q η w hw
  have hlow (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
      ‖Matrix.toEuclideanLin A (mobRightDir a s η)‖ ^ 2 - X η * soNormSq A ≤
        K A A / t := by
    rw [← hcost]
    exact square_direction_lower (show 0 < n by omega) hs hfit β a y hy heq η he.2 ht hw A hA
  have htraceK : (∑ p ∈ planes n, K (planeGen p.1 p.2) (planeGen p.1 p.2) / t) -
      ((n : ℝ) - 1) ≤ d * G η := by
    simp_rw [← hcost]
    rw [← Finset.sum_div]
    exact htrace'
  have hcmp := skew_comparison K hK (mobRightDir a s η) he.2 hXn
    (mul_nonneg hd hG₀) hlow htraceK A hA
  rw [← hcost] at hcmp
  change |rotCost (condLaw β Q η) w A / t -
    ‖Matrix.toEuclideanLin A (mobRightDir a s η)‖ ^ 2| ≤ E η * soNormSq A
  refine hcmp.trans_eq ?_
  dsimp only [E, k, m]
  push_cast
  ring

end SigmaModel
