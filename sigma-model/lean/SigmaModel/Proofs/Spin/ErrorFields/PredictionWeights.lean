module

public import SigmaModel.Proofs.Spin.Contraction.FoldedRows
public import SigmaModel.Proofs.Spin.Contraction.WindowRows
public import SigmaModel.Proofs.Spin.Prediction.UniformRows

/-!
# Absolute weighted predictor rows for the Gaussian mean (L3582).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open SpinContraction DriftHighPrediction

theorem prediction_weight_budget (A : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ → ℝ) (r : ℕ)
      (g : StepGrid) (_hg : g = ordinaryGrid φ L)
      (κ : Lattice → ℝ) (P : Lattice → Lattice → ℝ)
      (O : StepOps Lattice Lattice) (c₀ c B : ℝ) (ε ε' : EdgeCoef),
      O.IsRegularStep g A F c₀ c B κ P ε ε' →
      ∀ o : Lattice, ∀ x : (spinAux L r).Grp 0,
      let X := spinAux L r
      let Q := X.per 1
      let T := X.per 0
      ∑ y, |(O.fold T Q).pred x y| * Q.dist 0 y ≤
        C * (1+T.dist x (inputLabel g o o))^2 := by
  obtain ⟨a,M,L₀,ha,hM,hpred⟩ := prediction_index_rows Prediction.proof A F
  refine ⟨L₀,?_⟩
  intro L _ hL
  let B₀ := 2*M*latticeExpSum (a/2)*Real.exp (4*a)
  let C := B₀*(4/(a/4)^2+50)*latticeExpSum (a/4)
  have hB₀ : 0 ≤ B₀ := by
    dsimp [B₀]
    exact mul_nonneg (mul_nonneg (by positivity) (latticeExpSum_pos (half_pos ha)).le)
      (Real.exp_nonneg _)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg hB₀ (by positivity)) (latticeExpSum_pos (by positivity : 0<a/4)).le
  refine ⟨C,hC,?_⟩
  intro φ r g hg κ P O c₀ c B ε ε' hO o x X Q T
  have hreg := hO.grid
  have hgl := hreg.lawful
  have hgside : g.side = L := by rw [hg]; rfl
  obtain ⟨hp,hd⟩ := hpred g hreg (hgside ▸ hL) κ P hO.form hO.cov
  have hs : Summable fun z => |κ z| := by
    apply summable_of_sum_le (fun z => abs_nonneg (κ z))
    intro S
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hO.form.decay S)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  have hc : T.IsCoarse g Q := by rw [hg]; exact auxiliary_coarse φ L r
  have hfold := (folded_rows hgl T Q hc (prediction_translate hreg hs hO.cov) ha hM hp hd).1
  let y₀ := T.blockOf g Q x
  let s := 1+Q.dist y₀ 0
  have hdist := blockOf_dist hgl hc x (inputLabel g o o)
  have he : T.blockOf g Q (inputLabel g o o) = 0 := by
    rw [hg]
    exact inputLabel_block (r := r) (hg ▸ hgl) o
  rw [he,hgside] at hdist
  have hL₁ : 1 ≤ (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hD := DriftHighPrediction.dist_nonneg T x (inputLabel g o o)
  have hs' : s ≤ 5*(1+T.dist x (inputLabel g o o)) := by
    have hh := div_le_self hD hL₁
    dsimp [s,y₀]
    linarith
  have hw (y : X.Grp 1) : ‖Q.dist 0 y‖ ≤ (Q.dist y₀ y+s)^2 := by
    have ht := DriftHighPrediction.dist_triangle Q 0 y₀ y
    rw [DriftHighPrediction.dist_symm Q 0 y₀] at ht
    rw [Real.norm_of_nonneg (DriftHighPrediction.dist_nonneg Q 0 y)]
    dsimp [s]
    nlinarith [DriftHighPrediction.dist_nonneg Q y₀ y, DriftHighPrediction.dist_nonneg Q y₀ 0,
      sq_nonneg (Q.dist y₀ y + Q.dist y₀ 0)]
  have h := weighted_prediction_row (E := ℝ) Q y₀ (half_pos ha) hB₀
    (fun y => |(O.fold T Q).pred x y|) (fun y => Q.dist 0 y)
    (fun y => by simpa [abs_abs,hO.step.2.1,B₀,y₀,StepOps.fold] using hfold x y) hw
  have hn : 0 ≤ ∑ y, |(O.fold T Q).pred x y| * Q.dist 0 y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (DriftHighPrediction.dist_nonneg Q 0 y)
  simp only [smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hn] at h
  have hs₀ : 0 ≤ s := by dsimp [s]; linarith [DriftHighPrediction.dist_nonneg Q y₀ 0]
  have hsq := pow_le_pow_left₀ hs₀ hs' 2
  have hr : 1 ≤ (1+T.dist x (inputLabel g o o))^2 := one_le_pow₀ (by linarith)
  have he' : 4/(a/2/2)^2+2*s^2 ≤ (4/(a/4)^2+50)*
      (1+T.dist x (inputLabel g o o))^2 := by
    have := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4/(a/4)^2 by positivity)
    rw [show a/2/2 = a/4 by ring]
    nlinarith only [hsq,this]
  refine h.trans ?_
  dsimp [C]
  have ha4 : a/2/2 = a/4 := by ring
  rw [ha4] at he' ⊢
  calc
    _ ≤ B₀*((4/(a/4)^2+50)*(1+T.dist x (inputLabel g o o))^2)*latticeExpSum (a/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' hB₀)
        (latticeExpSum_pos (by positivity)).le
    _ = _ := by ring

end SigmaModel.SpinErrorFieldsBounds

