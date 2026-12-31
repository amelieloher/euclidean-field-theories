module

public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow

/-! The tuned tori satisfy the moment and wave estimates of (S3) and
(S4), used at paper lines 3318–3322. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Only the moment and wave parts of the exports are used for coupling. -/
public structure CouplingTunedExports {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (M : ℕ) (C : ℝ) : Prop where
  moments : SubGaussianMoments D.b D.Q M C (T.lam M) g M
  spinWave : ∀ p : TorusSite (D.side M),
    MemLp (wave p) 2 (T.gibbs M) ∧ 0 < sqNorm (T.gibbs M) (wave p) ∧
    sqNorm (T.gibbs M) (perpPart (T.gibbs M) (wave p)
      (generator (gibbsEnergy (D.side M) (T.lam M) g) (wave p))) ≤ ENNReal.ofReal ((C * g) ^ 2)
  levelWave : ∀ m ≤ M, ∀ j : TorusSite (D.levSide M m),
    let μ := levelLaw D.b D.Q M (T.lam M) g m
    let H := flowEnergy D.b D.Q M (T.lam M) g m
    let ν := T.nu M m
    let t := schedAt D.b M D.θ m
    let γ := T.coup M m
    let W := wickCube D.b m (D.levSide M m) ν t j
    MemLp (wave j) 2 μ ∧ 0 < sqNorm μ (wave j) ∧
    sqNorm μ (perpPart μ (wave j) (fun φ => generator H (wave j) φ + (↑(ν ^ 2 * γ) : ℂ) * W φ)) ≤
      ENNReal.ofReal ((C * γ ^ 2) ^ 2) ∧
    ‖(((sqNorm μ (wave j)).toReal)⁻¹ : ℂ) - (convSymbol (refCov D.b m (D.levSide M m) ν t) j)⁻¹‖ ≤
      C * γ ^ 2 ∧ sqNorm μ (perpPart μ (wave j) W) ≤ ENNReal.ofReal (C ^ 2)

/-- Choose the constants of (S3) and (S4) before the bare coupling and
depth, and restrict to the last stop. -/
public theorem coupling_tuned_exports (hExports : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → CouplingTunedExports T M C := by
  obtain ⟨_, _, hExports⟩ := hExports
  obtain ⟨ϱ', hExports⟩ := hExports.exists
  unfold TunedSetup.Eventually
  filter_upwards with κ
  filter_upwards [hExports, eventually_ge_atTop (3 : ℕ)] with b hb hb₃
  intro hb₀ ho
  let : NeZero b := ⟨hb₀.ne'⟩
  filter_upwards [hb ho] with θ hθ
  intro Q hQ hr
  let : NeZero Q := ⟨hQ.ne'⟩
  filter_upwards [hθ Q hr] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hK'⟩ := hK'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hK'] with g hg
  intro T M hM
  let s := Stop.last b θ M hM hb₃ ho hr.1
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  have hh (m : ℕ) (hm : m ≤ M) := hg M s (T.lam M) (T.isTunedMass M hM)
    (fun j _ => T.nu M j) r (fun j _ => T.coup M j) hr m hm
  obtain ⟨_, _, hMom, _, hSpin, _⟩ := hh 0 (Nat.zero_le _)
  refine ⟨hMom, fun p => ⟨(hSpin p).1, (hSpin p).2.1, (hSpin p).2.2.1⟩, ?_⟩
  exact fun m hm => (hh m hm).2.2.2.1

end Phi44.Proofs
