module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Defs.S9.TunedFlow

/-! Common tuned-flow parameters and the field-uniform curvature bounds
used for the link forces at paper line 3322. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped Topology

/-- The window and (S1) bounds can be used at the same tuned data, with
constants selected before the small coupling and the depth. -/
public theorem coupling_tuned_curvature (hTune : TunedMass.Stmt) (hBounds : BoundsAtEveryField.Stmt) :
    TunedSetup.Eventually fun D => 3 ≤ D.b ∧ Even D.Q ∧ D.θ ≤ 1 ∧
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ E > (0 : ℝ), ∃ K > (0 : ℝ),
        ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ m ≤ M,
          let N := D.levSide M m
          let H := flowEnergy D.b D.Q M (T.lam M) g m
          let t := schedAt D.b M D.θ m
          let γ := T.coup M m
          IsRegularEnergy H ∧ T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ t ∈ Set.Ioc 0 D.θ ∧
          0 < γ ∧ γ ≤ K / (g⁻¹ + m) ∧
          ∀ φ : TorusField N,
            FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
              (E * γ) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (hessian H φ) ∧
            FormLE (hessian H φ) (C • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) := by
  obtain ⟨c, hc, hBounds⟩ := hBounds
  unfold TunedMass.Stmt at hTune
  obtain ⟨ϱ, hTune, hBounds⟩ := (hTune.and hBounds).exists
  unfold TunedSetup.Eventually
  filter_upwards [hTune, hBounds] with κ hTune hBounds
  obtain ⟨δ, hTune, hBounds⟩ := (hTune.and hBounds).exists
  obtain ⟨Λ, hTune, hBounds⟩ := (hTune.and hBounds).exists
  obtain ⟨ϱ', hTune, C₀, hC₀, hBounds⟩ := (hTune.and hBounds).exists
  filter_upwards [hTune, eventually_ge_atTop (3 : ℕ)] with b hTune hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hTune hodd, hBounds b hb hodd,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ hTune hBounds hθ
  obtain ⟨Λ', hTune, hBounds⟩ := (hTune.and hBounds).exists
  obtain ⟨ς, hTune, _, _, hBounds, _⟩ := (hTune.and hBounds).exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K₀, _, _, K, hK, hTune⟩ := (hTune Q hratio).exists
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune] with K' hTune
  refine ⟨hb, hratio.2.2.1, hθ.2, c, hc, C₀, hC₀, C₀ * K, mul_pos hC₀ hK, K, hK, ?_⟩
  filter_upwards [hTune] with g hTune
  intro T M hM m hm
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨α, β, hα, hβ, hUniq, hInfo⟩ := (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hCoords⟩ := hUniq.exists_isFlowCoords
  obtain ⟨rem', hTCoords⟩ := T.isFlowCoords M hM
  have hl : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
  have hEq : (ν m (T.lam M), rem m (T.lam M), gm m (T.lam M)) =
      (T.nu M m, rem' m (T.lam M), T.coup M m) :=
    (hUniq m hm _ hl).unique (hCoords m hm _ hl) (hTCoords m hm _ (Set.mem_singleton _))
  have hν := congrArg Prod.fst hEq
  have hgm := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hEq
  dsimp only at hν hgm
  have hi := hInfo ν rem gm hCoords
  have hwin := (hi.1 m hm).2.2.2 (T.lam M) hl
  obtain ⟨hb₀, hzero, _, _, hcoup, _⟩ := hi.2.2.2.2 m hm
  have hAdm := hwin.2.1
  have hγ := hwin.2.2.2.2.1
  rw [hν, hgm] at hb₀
  rw [hν, hgm] at hzero
  rw [hgm] at hcoup hγ hAdm
  have hN : Even (levelSide Q b M m) := hratio.2.2.1.mul_right _
  refine ⟨hAdm.2.1, hb₀.1, hb₀.2.1, hγ, hcoup, fun φ => ?_⟩
  have hh := hBounds (levelSide Q b M m) hN m _ _ hAdm (T.nu M m) hb₀.1
    (schedAt b M θ m) hb₀.2.1 (K * T.coup M m) (mul_nonneg hK.le hγ.le) hzero φ
  exact ⟨(mul_assoc C₀ K (T.coup M m)).symm ▸ hh.1, hh.2.1⟩

end Phi44.Proofs
