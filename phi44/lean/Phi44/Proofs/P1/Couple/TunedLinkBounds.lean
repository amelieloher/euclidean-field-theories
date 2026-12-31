module

public import Phi44.Proofs.P1.Couple.TunedCurvature
public import Phi44.Proofs.P1.Couple.TunedScore
public import Phi44.Proofs.P1.Couple.LevelBlock
public import Phi44.Proofs.P1.Couple.LevelPrecision
import Phi44.Proofs.P1.Couple.NativeBlockBound

/-! Uniformly bounded residual covariance and admissible relative energy
at the tuned levels, paper lines 3312 and 3320–3322. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Filter
open scoped ENNReal ContDiff Topology

/-- At each tuned level, the data needed in the backward coupling. -/
public structure CouplingLevelBounds {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (M m : ℕ) (C σ : ℝ) : Prop where
  regular :
    let N := D.levSide M m
    let H := flowEnergy D.b D.Q M (T.lam M) g m
    let μ := levelLaw D.b D.Q M (T.lam M) g m
    let V := fun φ => H φ - 1 / 2 * (φ ⬝ᵥ ((covariance_secondMoments μ)⁻¹ *ᵥ φ))
    ContDiff ℝ ∞ V ∧ (∃ k : ℝ, HessianGE (-k) V) ∧ (∀ i, MemLp (sitePartial i V) 2 μ) ∧
      ∀ u : TorusField N, ∑ x, u x ^ 2 = 1 →
        (∫⁻ φ, ENNReal.ofReal ((∑ x, u x * sitePartial x V φ) ^ 2) ∂μ) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (5 * C * T.coup M m)
  terminal : m = M →
    FormLE (covariance_secondMoments (levelLaw D.b D.Q M (T.lam M) g m))
      (σ • (1 : Matrix (TorusSite (levelSide D.Q D.b M m)) (TorusSite (levelSide D.Q D.b M m)) ℝ))
  block : ∀ hm : m + 1 ≤ M,
    let S := covariance_secondMoments (levelLaw D.b D.Q M (T.lam M) g m)
    let A := couplingLevelBlock D.b D.Q M m hm
    FormLE (S⁻¹ + Aᵀ * A)⁻¹ (σ • (1 : Matrix (TorusSite (levelSide D.Q D.b M m)) (TorusSite (levelSide D.Q D.b M m)) ℝ))

/-- The gap condition on the (S4) error ensures the same admissibility
bounds on the actual Gaussian residuals, including the terminal residual. -/
public theorem coupling_tuned_level_bounds (hChain : LevelLawChain.Stmt)
    (hRef : GaussianReference.Stmt) (hPlane : GaussianReference.planeWave.Stmt)
    (hAlias : GaussianReference.alias.Stmt)
    {D : TunedSetup} (hb : 3 ≤ D.b) (ho : Odd D.b) (hQ : Even D.Q) (hθ : D.θ ≤ 1)
    {g : ℝ} (hg : 0 < g) (T : TunedFlow D g) {M : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hExp : CouplingTunedExports T M C)
    {c : ℝ} (hc : 0 < c)
    (hRefLower : ∀ m ≤ M, let N := D.levSide M m
      let t := schedAt D.b M D.θ m
      FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) _ ℝ)))
        (refCov D.b m N (T.nu M m) t)⁻¹)
    (m : ℕ) (hm : m ≤ M)
    {c₀ E : ℝ} (hc₀ : 0 ≤ c₀)
    (hReg : IsRegularEnergy (flowEnergy D.b D.Q M (T.lam M) g m))
    (hν : T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : schedAt D.b M D.θ m ∈ Set.Ioc 0 D.θ)
    (hγ : T.coup M m ∈ Set.Icc 0 1)
    (hH : ∀ φ : TorusField (D.levSide M m),
      let N := D.levSide M m
      let t := schedAt D.b M D.θ m
      FormLE (c₀ • (-laplacian N + t • (1 : Matrix (TorusSite N) _ ℝ)) -
        E • (1 : Matrix (TorusSite N) _ ℝ)) (hessian (flowEnergy D.b D.Q M (T.lam M) g m) φ))
    (hErr : C * (T.coup M m) ^ 2 ≤
      min (min c (1 / 2) * ((D.b : ℝ) ^ 2)⁻¹) (c * D.θ) / 2)
    (σ : ℝ) (hσblock : ((min c (1 / 2) * ((D.b : ℝ) ^ 2)⁻¹) / 2)⁻¹ ≤ σ)
    (hσterminal : ((c * D.θ) / 2)⁻¹ ≤ σ) :
    CouplingLevelBounds T M m C σ := by
  let N := D.levSide M m
  let t := schedAt D.b M D.θ m
  let H := flowEnergy D.b D.Q M (T.lam M) g m
  let μ := levelLaw D.b D.Q M (T.lam M) g m
  let R := (refCov D.b m N (T.nu M m) t)⁻¹
  let P := (covariance_secondMoments μ)⁻¹
  let γ := T.coup M m
  have hP : P.PosDef := (coupling_level_secondMoments_posDef hChain hg hExp.moments m hm).inv
  have hErr' : FormLE (R - (C * γ ^ 2) • (1 : Matrix (TorusSite N) _ ℝ)) P :=
    coupling_level_precision_comparison hChain hPlane hAlias hRef hg hb ho hQ hExp.moments m hm hν
      ⟨ht.1, ht.2.trans hθ⟩ (fun j => ⟨(hExp.levelWave m hm j).1, (hExp.levelWave m hm j).2.2.2.1⟩)
  obtain ⟨hs, hL, hScore⟩ := coupling_tuned_level_score hChain hPlane ho hg T hC hExp m hm hReg hν hγ
  have hk := coupling_relative_curvature P hP.isHermitian.isSymm.eq hReg.1
    (coupling_level_hessian_lower hReg.1 hc₀ ht.1.le hH)
  have hForm {a : ℝ} (hle : a ≤ σ) :
      FormLE (a • (1 : Matrix (TorusSite N) _ ℝ)) (σ • (1 : Matrix (TorusSite N) _ ℝ)) := by
    intro w
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine ⟨⟨hs, hk, hL, hScore⟩, ?_, ?_⟩
  · intro hmM
    have htM : t = D.θ := by simp [t, hmM, schedAt]
    have hε := hErr.trans (div_le_div_of_nonneg_right
      (min_le_right (min c (1 / 2) * ((D.b : ℝ) ^ 2)⁻¹) (c * D.θ)) (by norm_num))
    rw [← htM] at hε hσterminal
    have h := coupling_terminal_covariance_bound P R hP hc ht.1 (hRefLower m hm) hErr' hε
    have he : P⁻¹ = covariance_secondMoments μ :=
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (coupling_level_secondMoments_posDef hChain hg hExp.moments m hm).isUnit)
    rw [he] at h
    exact fun w => (h w).trans (hForm hσterminal w)
  · intro hi
    have hε := hErr.trans (div_le_div_of_nonneg_right
      (min_le_left (min c (1 / 2) * ((D.b : ℝ) ^ 2)⁻¹) (c * D.θ)) (by norm_num))
    have h := coupling_native_block_covariance_bound (levelSide_succ D.Q D.b M m hi)
      ho P R hP hc ht.1.le (hRefLower m hm) hErr' hε
    exact fun w => (h w).trans (hForm hσblock w)

end Phi44.Proofs
