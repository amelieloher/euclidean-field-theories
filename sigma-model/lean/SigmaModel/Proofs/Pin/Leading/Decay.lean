module

public import SigmaModel.Proofs.Pin.Small.CovarianceDecay
public import SigmaModel.Proofs.Lift.InverseSource.PolynomialData
public import SigmaModel.Proofs.Lift.Velocity.Columns

/-! PinTensorLeading, the diameter estimates of L4495–L4515. -/

public section

namespace SigmaModel.PinLeading

open Bg LiftInverseSource LiftVelocity LiftFlatScore
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem diameter_symm (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (x y : (liftAux L D.strength).Grp 0) :
    D.pinDiameter S x y = D.pinDiameter S y x := by
  cases S with
  | inl a =>
    simp only [LiftStepData.pinDiameter, Tools.dist_symm _ x y]
    rw [max_comm ((liftAux L D.strength).liftParentDist D.grid 0 x a.1)]
  | inr p =>
    rcases p with ⟨a,b⟩
    simp only [LiftStepData.pinDiameter, Tools.dist_symm _ x y]
    rw [max_comm ((liftAux L D.strength).liftParentDist D.grid 0 x a.1),
      max_comm ((liftAux L D.strength).liftParentDist D.grid 0 x b.1)]

theorem diameter_nonneg (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (x y : (liftAux L D.strength).Grp 0) : 0 ≤ D.pinDiameter S x y := by
  have h := Tools.dist_nonneg ((liftAux L D.strength).per 0) x y
  cases S <;> simp only [LiftStepData.pinDiameter] <;> grind

theorem diameter_triangle {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (x y z : (liftAux L D.strength).Grp 0) :
    D.pinDiameter S x y ≤ ((liftAux L D.strength).per 0).dist x z +
      D.pinDiameter S z y := by
  let X := liftAux L D.strength
  let t := (X.per 0).dist x z
  have ht : 0 ≤ t := Tools.dist_nonneg _ _ _
  have hdist : (X.per 0).dist x y ≤ t + (X.per 0).dist z y :=
    Tools.dist_triangle _ _ _ _
  have hY (Y : X.Grp 1) :
      max (X.liftParentDist D.grid 0 x Y) (X.liftParentDist D.grid 0 y Y) ≤
        t + max (X.liftParentDist D.grid 0 z Y) (X.liftParentDist D.grid 0 y Y) := by
    apply max_le
    · exact (Tools.parentDist_triangle X D.grid 0 (auxiliary_compatible D hg) x z Y).trans
        (add_le_add_right (le_max_left _ _) t)
    · linarith [le_max_right (X.liftParentDist D.grid 0 z Y)
        (X.liftParentDist D.grid 0 y Y)]
  cases S with
  | inl a =>
    change max _ _ ≤ t + max _ _
    exact max_le (hdist.trans (add_le_add_right (le_max_left _ _) t))
      ((hY a.1).trans (add_le_add_right (le_max_right _ _) t))
  | inr p =>
    rcases p with ⟨a,b⟩
    change max (max _ (max _ _)) _ ≤ t + max (max _ (max _ _)) _
    apply max_le
    · apply max_le
      · exact hdist.trans (add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) t)
      · apply max_le
        · exact (hY a.1).trans
            (add_le_add_right ((le_max_left _ _).trans
              ((le_max_right _ _).trans (le_max_left _ _))) t)
        · exact (hY b.1).trans
            (add_le_add_right ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_left _ _))) t)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_left ht)

theorem flat_covariance_decay (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ)
    (F : FormClass) (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ a K b₀ : ℝ, 0 < a ∧ 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.grid = ordinaryGrid φ L →
      D.grid.IsRegular A → IsForm F D.form → D.grid.IsCovariance D.form D.covariance →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e : Sph n, (flatCovariance D e C).PosDef ∧
        KernelLe (fun i j : D.InputCoord => ((liftAux L D.strength).per 0).dist i.1 j.1)
          a (flatCovariance D e C) K K := by
  obtain ⟨_, _, a₀, K₀, b₀, _, _, ha₀, hK₀, hb₀, hchart⟩ :=
    LiftChart.proof n hn φ A F L hL
  obtain ⟨a, K, _, ha, hK, _, hCov⟩ :=
    LiftGaussianCovBounds.proof c C a₀ K₀ (16 * n + 1) hc hcC ha₀ hK₀ (by positivity)
  refine ⟨a, K, b₀, ha, hK, hb₀, ?_⟩
  intro D hb hg hreg hf hfree hspec e
  let X := liftAux L D.strength
  have hs : 1 ≤ Real.log D.strength := (Real.le_log_iff_exp_le
    ((Real.exp_pos _).trans (hb₀.trans_le hb))).mpr (hb₀.le.trans hb)
  obtain ⟨_, _, hprec⟩ := hchart D hb hg hreg hf hfree
  obtain ⟨hP, hker, _⟩ := hCov (fun i j : D.InputCoord => (X.per 0).dist i.1 j.1)
    (D.chart.precision (fun _ => e))
    (fun i j => ⟨Tools.dist_nonneg _ _ _, Tools.dist_symm _ _ _⟩)
    (fun i => le_antisymm
      ((ObsTorus.dist_le (X.per 0) (z := 0) (by simp)).trans_eq (by simp [euclNorm]))
      (Tools.dist_nonneg _ _ _))
    (fun i j k => Tools.dist_triangle _ _ _ _)
    (fun i r => (coord_ball_count (X.per 0) n i r).trans (by gcongr; linarith))
    (hspec _) (hprec _).2 (Real.log D.strength) hs
  exact ⟨hP,hker⟩

/-- The leading common-frame wedge inherits the source diameter bound. -/
theorem leading_decay {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (P M : Matrix D.InputCoord D.InputCoord ℝ) (a C₁ C₂ : ℝ)
    (ha : 0 ≤ a) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hP : P.PosDef)
    (hker : KernelLe
      (fun i j : D.InputCoord => ((liftAux L D.strength).per 0).dist i.1 j.1) a P C₁ C₁)
    (hM : ∀ i j, |M i j| ≤ C₂ * Real.exp (-a * D.pinDiameter S i.1 j.1))
    (i j : D.InputCoord) :
    |((P * Mᵀ) i j - (M * P) i j) / 2| ≤
      C₁ * C₂ * Real.exp (-a * D.pinDiameter S i.1 j.1) := by
  apply PinCovarianceDecay.proof _ _ _ P M a C₁ C₂ ha h₁ h₂
  · simpa using hP.isHermitian.eq
  · exact fun x y => diameter_symm D S x.1 y.1
  · exact fun x y z => diameter_triangle D hg S x.1 y.1 z.1
  · intro x
    simpa only [tsum_fintype, Real.norm_eq_abs] using (hker.1 x).2
  · exact hM

end

end SigmaModel.PinLeading
