module

public import SigmaModel.Statements.Lift.Moments
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Uniform weighted counting of the near offsets, L4096–L4104. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftOffsetNear

theorem offset_radius_nonneg (X : TorusChain) (i h : ℕ) (z : Fin h → X.Grp (i + 1)) :
    0 ≤ X.liftOffsetRadius i z := by
  unfold TorusChain.liftOffsetRadius
  exact NNReal.coe_nonneg _

theorem offset_dist_le_radius (X : TorusChain) (i h : ℕ) (z : Fin h → X.Grp (i + 1))
    (j : Fin h) : (X.per (i + 1)).dist 0 (z j) ≤ X.liftOffsetRadius i z := by
  unfold TorusChain.liftOffsetRadius
  rw [← Real.coe_toNNReal _ (Tools.dist_nonneg _ _ _)]
  exact_mod_cast Finset.le_sup (f := fun k => ((X.per (i + 1)).dist 0 (z k)).toNNReal)
    (Finset.mem_univ j)

theorem near_card (X : TorusChain) (i h : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    let S := Finset.univ.filter (fun z : Fin h → X.Grp (i + 1) => X.liftOffsetRadius i z ≤ R)
    (S.card : ℝ) ≤ (5 * R) ^ (2 * h) := by
  classical
  intro S
  let k := ⌊2 * R⌋₊
  let B := Finset.univ.filter (fun y : X.Grp (i + 1) => (X.per (i + 1)).graphDist 0 y ≤ k)
  have he (z : S) (j : Fin h) : z.val j ∈ B := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    have hz := (Finset.mem_filter.mp z.property).2
    exact (Tools.graphDist_le_two_dist _ 0 _).trans
      (mul_le_mul_of_nonneg_left ((offset_dist_le_radius X i h z.val j).trans hz) (by norm_num))
  let f (z : S) : Fin h → B := fun j => ⟨z.val j, he z j⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun hxy j)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcard
  have hB : (B.card : ℝ) ≤ (5 * R) ^ 2 := by
    have hb := Tools.graphBall_card_le (X.per (i + 1)) 0 k
    have hk : (k : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
    calc
      _ ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hb
      _ ≤ _ := by push_cast; gcongr; linarith
  calc
    _ ≤ (B.card : ℝ) ^ h := by exact_mod_cast hcard
    _ ≤ ((5 * R) ^ 2) ^ h := by gcongr
    _ = _ := by rw [← pow_mul]

/-- A uniform bound for the tensor components gives the weighted near sum. -/
theorem near_norm_bound {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n)
    (τ : Bg.RotPlane n) (h : ℕ) (p R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hb : ∀ (Y : X.Grp (i.val + 1)) (z : Fin h → X.Grp (i.val + 1)),
      X.liftOffsetRadius i z ≤ R →
      eLpNorm (fun q : X.LocHistory J n => X.liftOffsetTensor g b β i U τ Y
        (fun j => Y + z j) (q i.castSucc) (q i.succ))
        (ENNReal.ofReal p) (X.locHistoryLaw g b β J) ≤ ENNReal.ofReal ε) :
    X.liftOffsetNormOn g b β i U τ h p (fun z => X.liftOffsetRadius i z ≤ R) ≤
      ENNReal.ofReal (4 * 5 ^ (2 * h) * R ^ (2 * h + 2) * ε) := by
  classical
  unfold TorusChain.liftOffsetNormOn
  let S := Finset.univ.filter (fun z : Fin h → X.Grp (i.val + 1) => X.liftOffsetRadius i z ≤ R)
  have hc : (S.card : ℝ) ≤ (5 * R) ^ (2 * h) := near_card X (i.val) h R hR
  calc
    _ ≤ ∑ z ∈ S, ENNReal.ofReal (4 * R ^ 2 * ε) := by
      apply Finset.sum_le_sum
      intro z hz
      have hrad := (Finset.mem_filter.mp hz).2
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * R ^ 2)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (iSup_le fun Y => hb Y z hrad)
      have hnon := offset_radius_nonneg X i h z
      calc
        _ ≤ (2 * R) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    _ = ENNReal.ofReal ((S.card : ℝ) * (4 * R ^ 2 * ε)) := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (show 0 ≤ (S.card : ℝ) by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (5 * R) ^ (2 * h) * (4 * R ^ 2 * ε) := by gcongr
        _ = _ := by rw [mul_pow, pow_add]; ring

end SigmaModel.LiftOffsetNear
