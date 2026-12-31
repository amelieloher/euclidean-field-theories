module

public import YMFlow.M3.Proofs.VacuumGraphs.NearData
public import YMFlow.M3.Proofs.VacuumGraphs.HessPhi
public import YMFlow.M3.Proofs.VacuumGraphs.LapDataOf
public import YMFlow.M3.Proofs.VacuumGraphs.VSmooth
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Critical.XN1
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Laplace data at a critical point

At a critical point `U` with a positive second derivative, the exponent `f_N`, the amplitude `u_E` and `w_E` in the
free coordinates satisfy `LapData` on small regions, and `coefLap` is the graph sum (`critData`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og jfld)
open YMFlow.Lib.Laplace (Comp IntLab dMat kMat lfld wT)

open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {TT : Type}

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj)

theorem quad_eq {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ p, ∑ p', x p * M p p' * x p' := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The plaquettes of `e^X U` stay small near `X = 0`. -/
theorem eventually_small_hol (hN : 0 < N) (U : Field (Torus L) (SU N)) {a δ : ℝ} (ha : 4 * a < δ)
    (hU : ∀ e, absSU (U e) ≤ a) :
    ∀ᶠ X in 𝓝 (0 : Field (Torus L) (Lie N)), ∀ p, absSU (hol (expMul X U) p) ≤ δ := by
  filter_upwards [Metric.ball_mem_nhds (0 : Field (Torus L) (Lie N)) (by linarith : 0 < δ / 4 - a)] with X hX p
  have h := YMFlow.Lib.Resolvent.absSU_hol_le hN (expMul X U) (a := δ / 4) (fun e => ?_) p
  · linarith
  · have h1 := YMFlow.Lib.Resolvent.absSU_mul hN (expSU (X e)) (U e)
    have h2 := (YMFlow.Lib.SUChart.absSU_expSU_le hN (X e)).trans (norm_le_pi_norm X e)
    rw [mem_ball_zero_iff] at hX
    exact h1.trans (by linarith [hU e])

variable {Lc : ℕ+} {U : Field (Torus (K.fineSide Lc)) (SU N)} {tg : GaugeTarget (Torus (K.fineSide Lc)) N TT}
  {G : GaugeKernels (Torus (K.fineSide Lc)) N TT}

/-- `Φ(e^{Π_𝔨 j t}U, V) = Φ(e^{j w(t)}U, V)` near `0`. -/
theorem phi_inv_near (V : Field (Torus Lc) (SU N)) {a : ℝ} (ha : 4 * a < K.δ₀) (hUa : ∀ e, absSU (U e) ≤ a)
    {Λ : Field (Torus (K.fineSide Lc)) (Lie N) →
      (IntLab K.b (K.fineSide Lc) N → ℝ) × (FreeLinkT K.b (K.fineSide Lc) N → ℝ)}
    (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) (hΛ0 : Λ 0 = 0) (hΛi : ∀ᶠ X in 𝓝 0, Xi U K.b (Λ X) = X) :
    ∀ᶠ t in 𝓝 (0 : FreeLinkT K.b (K.fineSide Lc) N → ℝ),
      torusPhi K W0 (expMul (lfld K.b tg G U t) U) V =
        torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N (wT U tg G Λ t)) U) V := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hl : Tendsto (lfld K.b tg G U) (𝓝 0) (𝓝 0) :=
    (lfld K.b tg G U).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)
  filter_upwards [expMul_jfld_wT (tg := tg) (G := G) hΛ hΛ0 hΛi,
    hl.eventually (eventually_small_hol hN U ha hUa)] with t h1 h2
  rw [h1, torusPhi_gaugeAct K W0 _ (fun x hx => gT_coarse t hx) _ h2]

/-- All vertex functions are smooth at `0`. -/
theorem contDiffAt_vertexFn (H : HaarChart N) (hUO : ∀ e, U e ∈ Og N)
    (hUs : ‖(fun e => logSU (U e) : Field (Torus (K.fineSide Lc)) (Lie N))‖ ≤ K.δ₀ / 4)
    (B : Field (Torus Lc) (Lie N)) [Fintype (Comp tg)] (σ : IntLab K.b (K.fineSide Lc) N ≃ Comp tg)
    (hr : (kMat tg G U * dMat K.b U 0) * invMat K.b tg G U = 1) (κ : VKind) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vertexFnT K W0 W1 W2 H (expField B) U tg G κ) 0 := by
  cases κ with
  | phi => exact contDiffAt_phi_expMul H K W0 U hUO hUs B
  | w1 => exact contDiffAt_onTorus_expMul H W1.toLocalTerms U hUO
  | w2 => exact contDiffAt_onTorus_expMul H W2.toLocalTerms U hUO
  | logh => exact contDiffAt_logh H
  | logdet => exact contDiffAt_negLogDet U tg G σ hr

/-- **The Laplace data at a critical point.** -/
theorem critData (H : HaarChart N) (hU : ∀ e, inTreeT K.b e → U e = 1) (hUO : ∀ e, U e ∈ Og N)
    (hUs : ‖(fun e => logSU (U e) : Field (Torus (K.fineSide Lc)) (Lie N))‖ ≤ K.δ₀ / 4)
    (B : Field (Torus Lc) (Lie N)) {a : ℝ} (ha : 4 * a < K.δ₀) (hUa : ∀ e, absSU (U e) ≤ a)
    (hcrit : ∀ e, ¬ inTreeT K.b e → ∀ X : Lie N,
      HasDerivAt (fun s : ℝ => torusPhi K W0 (expMul (s • atLink e X) U) (expField B)) 0 0)
    {cH : ℝ} (hcH : 0 < cH) (hH : _root_.YMFlow.M2.HessGeT (critHessT K W0 (expField B) U) cH)
    [Fintype (Comp tg)] (σ : IntLab K.b (K.fineSide Lc) N ≃ Comp tg)
    (hr : (kMat tg G U * dMat K.b U 0) * invMat K.b tg G U = 1) :
    (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      LapData (fN K W0 W1 W2 H (expField B) U tg G) (uE K W0 W1 W2 H (expField B) U tg G)
        (wE K W0 W1 W2 H (expField B) U tg G) (RE ρ)) ∧
    coefLap (fN K W0 W1 W2 H (expField B) U tg G) (uE K W0 W1 W2 H (expField B) U tg G)
      (wE K W0 W1 W2 H (expField B) U tg G) =
        graphSumT K W0 W1 W2 H (expField B) U tg G 2 le_rfl := by
  have hs := contDiffAt_vertexFn K W0 W1 W2 (tg := tg) (G := G) H hUO hUs B σ hr
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hM : (critHessT K W0 (expField B) U).PosDef :=
    YMFlow.Lib.Critical.critHessT_posDef K W0 _ _ ((hs .phi).of_le h2le) hcH hH
  obtain ⟨Λ, hΛ, hΛ0, hΛi⟩ := exists_inv_Xi (Lc := Lc) U (b := K.b) rfl hU
  have ht := tcoef_one_two (tg := tg) (G := G) (Lc := Lc) (b := K.b) rfl hU hΛ hΛ0 hΛi (hs .phi) hcrit
    (phi_inv_near K W0 (expField B) ha hUa hΛ hΛ0 hΛi)
  have ht2 : ∀ y, tcoef (vertexFnT K W0 W1 W2 H (expField B) U tg G .phi ∘ lE K.b tg G U) 2 y =
      1 / 2 * (y.ofLp ⬝ᵥ critHessT K W0 (expField B) U *ᵥ y.ofLp) := fun y => by
    rw [ht.2 y, quad_eq, one_div]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    rw [mul_right_comm]
    rfl
  refine ⟨?_, coefLap_eq_graphSumT hs hM ht2⟩
  have hv : ∀ κ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (vertexFnT K W0 W1 W2 H (expField B) U tg G κ ∘ lE K.b tg G U) 0 := fun κ =>
    contDiffAt_vf_lE K W0 W1 W2 H (expField B) U tg G (hs κ)
  have hsub : ∀ k : ℕ, k ≠ 0 → ∀ y, tcoef (fN K W0 W1 W2 H (expField B) U tg G) k y =
      tcoef (vertexFnT K W0 W1 W2 H (expField B) U tg G .phi ∘ lE K.b tg G U) k y := fun k hk y =>
    tcoef_sub_const (vertexFnT K W0 W1 W2 H (expField B) U tg G .phi ∘ lE K.b tg G U) _ hk
      ((hv .phi).of_le (WithTop.coe_le_coe.2 le_top)) y
  refine lapData_of ((hv .phi).sub contDiffAt_const) (((hv .w1).add (hv .logh)).add (hv .logdet)) (hv .w2)
    ?_ (fun y => by rw [hsub 1 one_ne_zero, ht.1]) (c₂ := cH / 2) (by positivity) fun y => ?_
  · simp [fN]
  · rw [hsub 2 two_ne_zero, ht2, quad_eq, EuclideanSpace.norm_sq_eq]
    have := hH y.ofLp
    simp only [Real.norm_eq_abs, sq_abs]
    linarith

end YMFlow.M3.Proofs.VacuumGraphs
