module

public import SigmaModel.Proofs.Step.OrbitDomination.Field
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-! Smoothness and integrability of each moved error, MovedOrbitSupport (L1820–L1823). -/

public section

namespace SigmaModel.OrbitSupport

open MeasureTheory

private theorem rotate_zero {G : Type} {m n : ℕ} (A : Fin m → G → Skew n)
    (V : Config G n) : rotateSpins A 0 V = V := by
  funext y
  apply Subtype.ext
  rw [ObsJets.rotateSpins_ambient, ← TransferSmooth.rotationParam,
    TransferSmooth.rotationParam_zero]
  rfl

/-- Local Gaussian domination gives an integrable section and a smooth parameter integral. -/
theorem moved_integrable_smooth {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) {r : ℕ} {A₀ : ℕ → ℝ}
    (hg : X.g.IsRegular A₀) (hco : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u) (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (E : Finset (EdgeOf G)) (f : Config G n → 𝕜) (N : ℝ)
    (hf : X.T.IsTermAt r X.u x Q E f N) (V : Config G' n)
    (m : ℕ) (A : Fin m → G' → Skew n) :
    Integrable (X.movedIntegrand x Q E f V) (X.noise n (X.regionOf x Q) ∅) ∧
      ContDiffAt ℝ r
        (fun z : Fin m → ℝ => X.moved x Q E f Set.univ (rotateSpins A z V)) 0 := by
  let μ := X.noise n (X.regionOf x Q) ∅
  let F := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
  obtain ⟨ε, hε, N', hN, hm, hs⟩ :=
    OrbitDomination.moved_domination X x Q hg hco hu hK hcap E f N hf V m A
  have h0 : (0 : Fin m → ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have h := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) μ r (Metric.ball 0 ε) F N'
    Metric.isOpen_ball hN
    (fun z hz j hj => hm z (by simpa [Metric.mem_ball, dist_zero_right] using hz) j hj)
    (hs.mono fun Z hZ => ⟨hZ.1, fun z hz j hj =>
      hZ.2 z (by simpa [Metric.mem_ball, dist_zero_right] using hz) j hj⟩)
  have hi := ((h.2 0 h0).1 0 (Nat.zero_le _)).1
  have hzero : Integrable (F 0) μ := by
    have heval := ((ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 0 => (Fin m → ℝ)) 𝕜) (fun i => Fin.elim0 i)).integrable_comp hi
    simpa only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_zero_apply] using heval
  refine ⟨?_, ?_⟩
  · simpa only [F, rotate_zero] using hzero
  · simpa only [StepOn.moved_eq_integral, Measure.restrict_univ, F] using
      h.1.contDiffAt (Metric.isOpen_ball.mem_nhds h0)

end SigmaModel.OrbitSupport
