module

public import SigmaModel.Proofs.Compact.Minimum.UniformCore
public import SigmaModel.Proofs.Compact.Minimum.InverseTransfer
public import SigmaModel.Statements.Geom.Implicit

/-!
# Choice of uniform small radius, P2:L1049–1051.

The inverse constants are chosen before the radius and period; the
perturbation and force constraints are then enforced by decreasing the radius.
-/

public section

open scoped Matrix ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

theorem uniform_minimum (hPartition : CompactGridPartition.Stmt)
    (hCov : CompactCovariance.Stmt) (hDomain : CompactCoordinateDomain.Stmt)
    (hForce : CompactMinimumForce.Stmt) (hInv : WeightedHessianInverse.Stmt)
    (hRoot : ImplicitBallRoot.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (cstar Cstar csp : ℝ) (hcstar : 0 < cstar) (hCstar : 0 < Cstar) (hcsp : 0 < csp) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ C rate : ℝ, 0 < C → 0 < rate →
      ∃ D M c τ₀ : ℝ, 0 < D ∧ 0 < M ∧ 0 < c ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
        ∀ g : Grid, g.Legal → g.L = L → ∀ I : Incoming g n,
        IsRegularEnergy τ C rate I.U → IsScalarHessian I.U I.K →
          IsQuadratic cstar Cstar csp I.K → g.PredictionBound φ I.K cstar Cstar →
        Nonempty (MinimumGridData g φ b τ I (τ / (128 * n)) (D * τ ^ 3) M c) := by
  obtain ⟨B, _, Lp, _, hP⟩ := hPartition φ hφ
  obtain ⟨Ld, hLd, hDom⟩ := hDomain n hn φ hφ cstar Cstar hcstar hCstar
  let L₀ := max Lp Ld
  refine ⟨L₀, hLd.trans (le_max_right _ _), ?_⟩
  intro L hL C rate hC hrate
  have hLp : Lp ≤ L := (le_max_left _ _).trans hL
  have hLd' : Ld ≤ L := (le_max_right _ _).trans hL
  obtain ⟨τd, hτd, _, hd⟩ := hDom L hLd'
  obtain ⟨α, Bc, cc, hα, _, _, hcov⟩ := hCov φ hφ cstar Cstar csp
    hcstar hCstar hcsp L (hLd.trans hLd')
  obtain ⟨Df, η, τf, hDf, hη, hτf, _, hf⟩ := hForce n hn φ hφ cstar Cstar csp
    hcstar hCstar hcsp L (hLd.trans hLd') C rate hC hrate
  let a := min (2 * csp) η
  let γ := min α 1
  have ha : 0 < a := lt_min (by positivity) hη
  have hγ : 0 < γ := lt_min hα (by norm_num)
  let κ := massBound n L
  have hκ (a : ℝ) (ha : 0 < a) : 1 ≤ κ a := massBound_ge_one n L ha
  obtain ⟨εi, c, M, hεi, hc, hM, hi⟩ := hInv (Cstar + 2) a γ (κ (a / 4))
    (by positivity) ha hγ (by have := hκ (a / 4) (by positivity); linarith)
  let N := M * κ c
  have hN : 0 < N := mul_pos hM (by have := hκ c hc; linarith)
  have hκa : 0 < κ a := by have := hκ a ha; linarith
  let ε := min εi (min (γ / (4 * κ a)) (1 / (4 * N * κ a)))
  have hε : 0 < ε := lt_min hεi (lt_min (by positivity) (by positivity))
  have hεi' : ε ≤ εi := min_le_left _ _
  have hεγ : ε * κ a < γ := by
    have h : ε ≤ γ / (4 * κ a) := (min_le_right εi _).trans (min_le_left _ _)
    have hk : 0 < κ a := by have := hκ a ha; linarith
    have h' := (le_div_iff₀ (show 0 < 4 * κ a by positivity)).mp h
    nlinarith
  have hεN : ε * κ a ≤ 1 / (2 * N) := by
    have h : ε ≤ 1 / (4 * N * κ a) := (min_le_right εi _).trans (min_le_right _ _)
    have hk : 0 < κ a := by have := hκ a ha; linarith
    apply (le_div_iff₀ (by positivity : 0 < 2 * N)).mpr
    have h' := (le_div_iff₀ (show 0 < 4 * N * κ a by positivity)).mp h
    nlinarith
  let τe := Real.sqrt (ε / (2 * Df))
  let τr := Real.sqrt (1 / (512 * (n : ℝ) * N * Df))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hτe : 0 < τe := Real.sqrt_pos.mpr (by positivity)
  have hτr : 0 < τr := Real.sqrt_pos.mpr (by positivity)
  let τ₀ := min (1 / 2) (min τd (min τf (min τe τr)))
  have hτ₀ : 0 < τ₀ := lt_min (by norm_num) (lt_min hτd (lt_min hτf (lt_min hτe hτr)))
  have hτ₀' : τ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨2 * N * Df, M, c, τ₀, by positivity, hM, hc, hτ₀, hτ₀', ?_⟩
  intro τ hτ hτle b hb g hg hgL I hU hScalar hQ hPred
  have hτd' := hτle.trans ((min_le_right _ _).trans (min_le_left τd _))
  have hτf' := hτle.trans ((min_le_right _ _).trans
    ((min_le_right τd _).trans (min_le_left τf _)))
  have hτe' := hτle.trans ((min_le_right _ _).trans
    ((min_le_right τd _).trans ((min_le_right τf _).trans (min_le_left τe τr))))
  have hτr' := hτle.trans ((min_le_right _ _).trans
    ((min_le_right τd _).trans ((min_le_right τf _).trans (min_le_right τe τr))))
  have hbpos : 0 < b := (inv_pos.mpr (sq_pos_of_pos hτ)).trans_le hb
  have hb' : b⁻¹ ≤ τ ^ 2 := (inv_le_comm₀ (sq_pos_of_pos hτ) hbpos).mp hb
  have hpert : Df * (τ ^ 2 + b⁻¹) ≤ ε := by
    have h := pow_le_pow_left₀ hτ.le hτe' 2
    rw [show τe ^ 2 = ε / (2 * Df) from Real.sq_sqrt (by positivity)] at h
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * Df)).mp h
    nlinarith [mul_le_mul_of_nonneg_left hb' hDf.le]
  let r := τ / (128 * n)
  have hr : 0 < r := by positivity
  have hsmall : Df * τ ^ 3 ≤ r / (4 * N) := by
    have h := pow_le_pow_left₀ hτ.le hτr' 2
    rw [show τr ^ 2 = 1 / (512 * (n : ℝ) * N * Df) from Real.sq_sqrt (by positivity)] at h
    have hh := (le_div_iff₀ (by positivity : 0 < 512 * (n : ℝ) * N * Df)).mp h
    dsimp [r]
    apply (le_div_iff₀ (by positivity : 0 < 4 * N)).mpr
    apply (le_div_iff₀ (by positivity : 0 < 128 * (n : ℝ))).mpr
    calc
      _ = τ * (τ ^ 2 * (512 * (n : ℝ) * N * Df)) := by ring
      _ ≤ τ := by nlinarith [mul_le_mul_of_nonneg_left hh hτ.le]
  have hrad : (n : ℝ) * (2 * r) ≤ τ / 32 := by
    dsimp [r]
    have he : (n : ℝ) * (2 * (τ / (128 * (n : ℝ)))) = τ / 64 := by
      field_simp; ring
    rw [he]
    linarith
  obtain ⟨hindex, _, hsum, hQpos, hstep⟩ := hP g hg (hgL ▸ hLp)
  have hblock (Y : g.Y) : (g.block Y).card ≤ (L + 1) ^ 2 := by
    rw [← hgL]
    exact block_card_le g hindex Y
  obtain ⟨hcoerc, _, _, _, hAP, hPsum⟩ := hcov g I.K hg hgL hQ
  have hdom := hd τ hτ hτd' g I.K hg hgL hPred hPsum
  let w (x y : g.X) := ε * Real.exp (-a * siteDist (g.index x) (g.index y))
  have hw (x y : g.X) : 0 ≤ w x y := by dsimp [w]; positivity
  have hws (x y : g.X) : w x y = w y x := by
    dsimp [w]
    rw [Bg.PathGeometry.dist_comm]
  have hrow (i : g.X × Fin n) : ∑ j : g.X × Fin n, w i.1 j.1 ≤ ε * κ a := by
    simp only [w, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hε.le
    simp only [Bg.PathGeometry.dist_comm (g.index i.1)]
    exact fine_massBound g n L hblock ha _
  let A := g.A φ I.K
  have hA : A.IsSymm := A_symm g φ I.K hQ.1
  have hAdec : ∀ x y, |A x y| ≤ (Cstar + 1) *
      Real.exp (-a * siteDist (g.index x) (g.index y)) :=
    A_decay g φ I.K hCstar.le ha.le (min_le_left _ _) hQ.2.2.2
      (fun Y x => (hQpos Y x).1) hsum (index_dist_le g hstep)
  have hcoerc' (v : g.X → ℝ) : γ * ∑ x, v x ^ 2 ≤ quadratic A v :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hcoerc v)
  have hinv (T : Config g.X n) (B : Matrix (g.X × Fin n) (g.X × Fin n) ℝ)
      (hB : ∀ i j, |B i j - referenceHessian T A i j| ≤ w i.1 j.1) :
      IsUnit B ∧ ∀ i j, |B⁻¹ i j| ≤ M *
        Real.exp (-c * siteDist (g.index i.1) (g.index j.1)) := by
    apply grid_weighted_inverse g n (Cstar + 2) a γ (κ (a / 4)) εi M c hi
      (referenceHessian T A) B (referenceHessian_symm T A hA)
    · intro v
      have h := referenceHessian_lower T A hcoerc' v
      rw [min_eq_left (min_le_right α 1)] at h
      exact h
    · intro i j
      rw [show Cstar + 2 = (Cstar + 1) + 1 by ring]
      exact reference_decay g T A hAdec i j
    · intro i
      simp only [Bg.PathGeometry.dist_comm (g.index i.1)]
      exact fine_massBound g n L hblock (by positivity) _
    · intro i j
      exact (hB i j).trans (mul_le_mul_of_nonneg_right hεi' (Real.exp_nonneg _))
  have hinvrow (i : g.X × Fin n) : ∑ j : g.X × Fin n, M *
      Real.exp (-c * siteDist (g.index i.1) (g.index j.1)) ≤ N := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hM.le
    simp only [Bg.PathGeometry.dist_comm (g.index i.1)]
    exact fine_massBound g n L hblock hc _
  have hF' := hf τ hτ hτf' b hb g I hg hgL hU hScalar hQ hPred hPsum hAP hdom
  have hF (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) (T : Config g.X n)
      (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x) := hF' V hV T hT
  have hτlt := hτle.trans_lt hτ₀'
  have h := minimumGridData_of_inverse hRoot g φ b τ I hτ hτlt hU.1 hdom A hA
    γ r N (ε * κ a) (Df * τ ^ 3) M c (min_le_right α 1) hr hN hεγ hεN
    (by positivity) hrad hsmall hcoerc' w hw hws hrow
    (fun V hV T hT => ⟨(hF V hV T hT).1, fun z hz x y v u hv hu =>
      ((hF V hV T hT).2 z hz x y v u hv hu).trans
        (mul_le_mul hpert (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right (2 * csp) η))
            (by positivity))) (Real.exp_nonneg _) hε.le)⟩)
    hinv hinvrow
  convert h using 2; ring

end

end SigmaModel.CompactMinimumTools
