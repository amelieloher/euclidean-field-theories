module

public import SigmaModel.Proofs.JoinCont.Port.Two.PathSupport
public import SigmaModel.Proofs.JoinCont.Port.Two.TargetIsometry
public import SigmaModel.Statements.JoinCont.Assembly
public import SigmaModel.Statements.JoinCont.Escape
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # `JoinContContract`
Escape to a regular chart value, cut and round the isolated profiles, and delete them
(P2:L4094–4154, C3–C4).

-/

public section

open Set

namespace SigmaModel

namespace JoinContContract

open JoinContExteriorStages (widen_homotopy)

/-- Contract inside the collar and bound the number of deleted round profiles. -/
theorem proof_of (h1 : JoinContInteriorEscape.Stmt) (h2 : JoinContCutLinear.Stmt)
    (h3 : JoinContRoundLinear.Stmt) (h4 : JoinContDeleteFamily.Stmt) : JoinContContract.Stmt := by
  intro ψ hψ R r α D hr hrR hα hD v c hv ⟨d, hd, hdr, hcol⟩
  obtain ⟨O, hO⟩ : ∃ O : Amb 3 ≃ₗᵢ[ℝ] Amb 3, O (c : Amb 3) = joinNorth := by
    refine ⟨(Submodule.span ℝ {(c : Amb 3) - joinNorth})ᗮ.reflection, ?_⟩
    exact Submodule.reflection_sub (by simp [joinNorth])
  set u : JoinContField := fun x => O (v x) with hu
  have huR : JoinContRegular R u := regular_isometry O hv
  have hucol : ∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → u x = joinNorth :=
    ⟨d, hd, fun x hx => by simp [hu, hcol x hx, hO]⟩
  have huE : joinContEnergy u (joinContDisk R) = joinContEnergy v (joinContDisk R) :=
    energy_isometry O v _
  obtain ⟨K, η₁, hK, hreg, hη₁, -, h1⟩ := h1 R r (α / 4) hr hrR (by positivity) u huR hucol
  obtain ⟨M, C, Q₀, hC, hQ₀, h2⟩ :=
    h2 ψ hψ R r (α / 4) hr hrR (by positivity) u huR hucol K hK hreg
  obtain ⟨C', hC', h3⟩ := h3 ψ hψ C hC
  set Q := Q₀ + C * D + 4 * C' * M / α with hQ
  have n1 : 0 ≤ 4 * C' * M / α := by positivity
  have n2 : 1 ≤ C * D := by nlinarith
  have hQC : C * D ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQ2 : C' * M / Q ^ 2 ≤ α / 4 := by
    have : 4 * C' * M / α ≤ Q ^ 2 := by nlinarith
    rw [div_le_iff₀ hα] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨η₀, hη₀, h2⟩ := h2 Q (by linarith)
  have hη : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  obtain ⟨y, hy, p, hp, hpE⟩ := h1 _ hη (min_le_right _ _)
  obtain ⟨m, z, A, w, q, hmM, hA, hw, hq⟩ := h2 _ hη (min_le_left _ _) y hy
  obtain ⟨hwR, hwE, hweq, -⟩ := joinContHomotopyCalculus _ _ _ _ _ _ hq
  obtain ⟨w', t, D', O', q', -, hround, hq'⟩ :=
    h3 R r Q _ hr hrR (by nlinarith) hη m z A hA w hwR hw
  obtain ⟨hw'R, hw'E, hw'eq, -⟩ := joinContHomotopyCalculus _ _ _ _ _ _ hq'
  have hround' : JoinContRoundFamily ψ r D w' z t D' O' := by
    refine ⟨fun i => ?_, hround.2⟩
    obtain ⟨a, b, c, e⟩ := hround.1 i
    exact ⟨a, b, le_trans ((le_div_iff₀ (by linarith)).2 (by linarith)) c, e⟩
  obtain ⟨hchain, hcount⟩ := h4 ψ hψ R r D hr hrR hD m z t D' O' w' hw'R hround'
  have hmM' : C' * m / Q ^ 2 ≤ α / 4 := by
    refine le_trans ?_ hQ2
    have : (m:ℝ) ≤ M := by exact_mod_cast hmM
    gcongr
  have hflat : joinFlattenInterior w' r joinNorth = joinFlattenInterior u r joinNorth := by
    funext x
    by_cases h : ‖x‖ < r
    · simp [joinFlattenInterior, h]
    · have hx : x ∈ (Metric.ball (0:E2) r)ᶜ := by simpa using h
      simp only [joinFlattenInterior, ite_eq_right h]
      rw [hw'eq hx, hweq hx, (joinContHomotopyCalculus _ _ _ _ _ _ hp).2.2.1 hx]
  rw [hflat] at hchain
  have rb : Metric.ball (0:E2) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hrR.le
  have total : JoinContChain ψ D R (Metric.ball 0 r) (joinContEnergy u (joinContDisk R) + α)
      (0 + 0 + 0 + m) u (joinFlattenInterior u r joinNorth) := by
    refine .trans (.trans (.trans (.hom p (widen_homotopy hp Subset.rfl ?_))
      (.hom q (widen_homotopy hq Subset.rfl ?_))) (.hom q' (widen_homotopy hq' Subset.rfl ?_)))
      (widenChain joinContHomotopyCalculus hchain Subset.rfl rb ?_) <;> linarith
  refine ⟨m, ?_, ?_⟩
  · have := chain_isometry O.symm total
    rw [huE] at this
    convert this using 1
    · simp
    · funext x; simp [hu]
    · funext x
      by_cases h : ‖x‖ < r <;> simp [joinFlattenInterior, h, hu, ← hO]
  · have hmono := joinCont_energy_mono (ρ := R) (T := joinContDisk R) (by linarith) hw'R
      (Metric.closedBall_subset_closedBall hrR.le) Subset.rfl
    refine hcount.trans (hmono.trans ?_)
    rw [← huE]; linarith

end JoinContContract
end SigmaModel
