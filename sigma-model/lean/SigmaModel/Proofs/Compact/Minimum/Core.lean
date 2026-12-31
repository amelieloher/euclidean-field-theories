module

public import SigmaModel.Proofs.Compact.Minimum.FixedMin
public import SigmaModel.Statements.Compact.MinimumForce

/-!
# Minimum at a fixed coarse parameter, P2:L1049–1051.

This packages the critical scalar coordinate, its associated spin field,
and the unique minimum on the moving tangent ball.
-/

public section

open scoped ENat Matrix

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ}

/-- The data of the conditional minimum, including the interior critical coordinate. -/
structure MinimumCore (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ) (I : Incoming g n)
    (V : Config g.Y n) (r E : ℝ) where
  T : Config g.X n
  pole_eq : ∀ x, (T x : Amb n) = g.T φ I.K V x
  z : g.X × Fin n → ℝ
  root_ball : z ∈ Metric.ball 0 r
  root_bound : ‖z‖ ≤ E
  root_critical : fderiv ℝ (fixedEnergy T (g.W φ b I.U V)) z = 0
  root_strict : ∀ w : g.X × Fin n → ℝ, (∀ x, ‖tangentArray T w x‖ ≤ τ / 32) →
    w ≠ z → fixedEnergy T (g.W φ b I.U V) z < fixedEnergy T (g.W φ b I.U V) w
  root_unique_critical : ∀ w ∈ Metric.closedBall 0 r,
    scalarForce (fixedEnergy T (g.W φ b I.U V)) w = 0 → w = z
  normal_zero : z = embedTangent T (tangentArray T z)
  tangent_bound : ∀ x, ‖tangentArray T z x‖ ≤ τ / 32
  S : Config g.X n
  graph_eq : ∀ x, (S x : Amb n) = movingChart (tangentArray T z) x
  minimum : g.IsMinimum φ b τ I.K I.U V S
  unique_minimum : ∀ S', g.IsMinimum φ b τ I.K I.U V S' → S' = S

theorem minimumCore_exists (hRoot : ImplicitBallRoot.Stmt)
    (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ) (I : Incoming g n) (V : Config g.Y n)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hV : V ∈ chart (8 * τ))
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension I.U)
      (ambientChart (chart τ)))
    (hdomain : g.CoordinateDomain (n := n) φ I.K τ)
    (T : Config g.X n) (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (r N γ ε D : ℝ) (hr : 0 < r) (hN : 0 < N)
    (hε : ε < γ) (hεN : ε ≤ 1 / (2 * N)) (hD : 0 ≤ D)
    (hrad : n * (2 * r) ≤ τ / 32) (hsmall : D ≤ r / (4 * N))
    (A : Matrix g.X g.X ℝ) (hA : A.IsSymm)
    (hunit : IsUnit (referenceHessian T A))
    (hcoerc : ∀ v, γ * ∑ x, v x ^ 2 ≤ quadratic A v)
    (hγ : γ ≤ 1) (hinv : ∀ x, ∑ y, |(referenceHessian T A)⁻¹ x y| ≤ N)
    (w : g.X → g.X → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hws : ∀ x y, w x y = w y x)
    (hrow : ∀ xi : g.X × Fin n, ∑ yj : g.X × Fin n, w xi.1 yj.1 ≤ ε)
    (hforce : ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
      |fderiv ℝ (g.W φ b I.U V) 0 (Pi.single x v)| ≤ D)
    (hhess : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) →
      ∀ x y (v : Bg.SpinTangent (T x)) (u : Bg.SpinTangent (T y)),
      ‖v‖ ≤ 1 → ‖u‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 (g.W φ b I.U V) z ![Pi.single x v, Pi.single y u] -
        A x y * inner ℝ (v : Amb n) (u : Amb n)| ≤ w x y) :
    Nonempty (MinimumCore g φ b τ I V r (2 * N * D)) := by
  let W := g.W φ b I.U V (T := T)
  let s := {z : g.X × Fin n → ℝ | ∀ x, ‖tangentArray T z x‖ ≤ τ / 32}
  have hs : Convex ℝ s := tangentDomain_convex T _ (by positivity)
  have hWs (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W z := by
    obtain ⟨q, hq, hc, hm⟩ := (hdomain V hV).2 T hT z hz
    apply tangentEnergy_smooth g φ b τ I.U V T hU z
      (fun x => (hz x).trans_lt (by linarith)) q hq
    · intro e
      exact (hc e).trans (by linarith)
    · intro Y hzero
      have h := hm Y
      rw [hzero, norm_zero] at h
      norm_num at h
  have hball : Metric.ball 0 (2 * r) ⊆ s := by
    intro z hz x
    have hnorm : ‖z‖ ≤ 2 * r := by
      simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le
    exact (tangentArray_norm_le T z x).trans
      ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans hrad)
  have hF : ‖scalarForce (fixedEnergy T W) 0‖ ≤ D :=
    fixedForce_bound T W hD ((hWs 0 (fun x => by simp; positivity)).of_le (by simp)) hforce
  have hcoerc' : ∀ v, γ * ∑ x, v x ^ 2 ≤ quadratic (referenceHessian T A) v := by
    simpa only [min_eq_left hγ] using referenceHessian_lower T A hcoerc
  obtain ⟨z, hz, hcrit, hnorm, hmin, huniqRoot⟩ :=
    critical_minimum hRoot s hs r N γ ε hr hN hε hεN hball (fixedEnergy T W)
      (fun z hz => fixedEnergy_smooth T W z (hWs _ hz)) (referenceHessian T A)
      (referenceHessian_symm T A hA) hunit hcoerc' hinv (fun xi yj => w xi.1 yj.1)
      (fun xi yj => hw _ _) (fun xi yj => hws _ _) hrow
      (fun z hz xi yj => fixedHessian_bound T W A z
        ((hWs _ hz).of_le (by simp)) w (hhess _ hz) xi yj) (hF.trans hsmall)
  have hzs : z ∈ s := hball (Metric.mem_ball.mpr
    ((Metric.mem_ball.mp hz).trans (by linarith)))
  obtain ⟨hnormal, htangent⟩ := minimum_from_fixed T W (τ / 32) z hzs hmin
  obtain ⟨S, hS, _, _⟩ := (hdomain V hV).2 T hT (tangentArray T z) hzs
  have hminimum : g.IsMinimum φ b τ I.K I.U V S := by
    refine ⟨T, hT, tangentArray T z, hzs, hS, ?_⟩
    intro v hv
    by_cases he : v = tangentArray T z
    · rw [he]
    · exact (htangent v hv he).le
  have huniq : ∀ S', g.IsMinimum φ b τ I.K I.U V S' → S' = S := by
    intro S' h
    obtain ⟨T', hT', v, hv, hS', hmin'⟩ := h
    have he : T' = T := funext fun x => Subtype.ext ((hT' x).trans (hT x).symm)
    subst T'
    have hv' : v = tangentArray T z := by
      by_contra hn
      exact (not_lt_of_ge (hmin' _ hzs)) (htangent v hv hn)
    subst v
    exact funext fun x => Subtype.ext ((hS' x).trans (hS x).symm)
  exact ⟨⟨T, hT, z, hz, hnorm.trans (mul_le_mul_of_nonneg_left hF (by positivity)),
    hcrit, hmin, huniqRoot, hnormal, hzs, S, hS, hminimum, huniq⟩⟩

end

end SigmaModel.CompactMinimumTools
