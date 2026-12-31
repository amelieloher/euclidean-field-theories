module

public import YMFlow.Lib.Laplace.RQ5
public import YMFlow.Lib.Laplace.RY1

/-!
# Laplace's method at one value of the parameter

Freezing the parameter at `B₀` (the phase `φ(·, B₀)`, the centre `c(B₀)`, the amplitude `A(·, B₀, ·)`) keeps the
hypotheses `LapSetup` when `|B₀| ≤ r₁`, so `LapSetup.region` applies at `B₀` with any region `R'` around
`c(B₀)`. By the convexity in `LapSetup`, `c(B₀)` is the only critical point of `φ(·, B₀)` in `K`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Laplace (hasFDerivAt_frozen pd1_frozen)

open YMFlow.Lib.Laplace Metric Set Filter Topology

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem pd2_frozen {φ : E × P → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (B₀ : P) (x : E × P) :
    pd2 (fun x : E × P => φ (x.1, B₀)) x = pd2 φ (x.1, B₀) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have e : pd1 (fun x : E × P => φ (x.1, B₀)) = fun x => pd1 φ (x.1, B₀) := funext (pd1_frozen hd B₀)
  have hp : Differentiable ℝ (pd1 φ) := (contDiff_pd1 hφ).differentiable (by simp)
  have h := ((hp (x.1, B₀)).hasFDerivAt).comp x (hasFDerivAt_frozen B₀ x)
  unfold pd2
  rw [e, show (fun x : E × P => pd1 φ (x.1, B₀)) = pd1 φ ∘ fun x : E × P => (x.1, B₀) from rfl, h.fderiv]
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by simp

variable {ι : Type} [Fintype ι] [FiniteDimensional ℝ P]
  {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι}
  {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)} {r₀ r₁ ρ lam : ℝ}

omit [FiniteDimensional ℝ P] in
/-- **The setup frozen at `B₀`.** -/
theorem lapSetup_frozen (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B₀ : P} (hB₀ : B₀ ∈ closedBall (0 : P) r₁) :
    LapSetup (fun x : EuclideanSpace ℝ ι × P => φ (x.1, B₀)) (fun _ : P => c B₀)
      (fun x : EuclideanSpace ℝ ι × P × ℝ => A (x.1, B₀, x.2.2)) R Kc r₀ r₁ ρ lam where
  hφ := h.hφ.comp (contDiff_fst.prodMk contDiff_const)
  hc := contDiff_const
  hA := by
    have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ ι × P × ℝ => (x.1, B₀, x.2.2)) := by fun_prop
    exact h.hA.comp hm
  hAe y B s := h.hAe y B₀ s
  hr₀ := h.hr₀
  hr := h.hr
  hρ := h.hρ
  hlam := h.hlam
  hR := h.hR
  hRK := h.hRK
  hKc := h.hKc
  hKcv := h.hKcv
  crit B _ := by
    rw [pd1_frozen (h.hφ.differentiable (by simp))]
    exact h.crit B₀ hB₀
  conv B _ y hy v := by
    rw [pd2_frozen h.hφ]
    exact h.conv B₀ hB₀ y hy v
  hball _ _ := h.hball B₀ hB₀
  pos _ _ := h.pos B₀ hB₀

/-- **The region bound at one value `B₀` of the parameter.** -/
theorem lapSetup_region_at (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B₀ : P} (hB₀ : B₀ ∈ closedBall (0 : P) r₁)
    {R' : Set (EuclideanSpace ℝ ι)} (hR' : MeasurableSet R') (hR'R : R' ⊆ R) {ρ' : ℝ} (hρ' : 0 < ρ')
    (hb : closedBall (c B₀) ρ' ⊆ R') :
    ∃ s₁ C : ℝ, 0 < s₁ ∧ ∀ s ∈ Ioc 0 s₁,
      0 < lapI φ A R' B₀ s ∧ |Real.log (lapI φ A R' B₀ s) - Real.log (lapI φ A R B₀ s)| ≤ C * s ^ 6 := by
  obtain ⟨s₁, C, hs₁, hbd⟩ := (lapSetup_frozen h hB₀).region hR' hR'R hρ' h.hr₀.le
    (r := 0) (fun _ _ => hb)
  exact ⟨s₁, C, hs₁, fun s hs => hbd 0 (mem_closedBall_self le_rfl) s hs⟩

end YMFlow.M3.Proofs.VacuumGraphs
