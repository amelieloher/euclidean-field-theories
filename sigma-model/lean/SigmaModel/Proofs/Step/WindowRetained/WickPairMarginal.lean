module

public import SigmaModel.Proofs.Step.WindowRetained.WickCarrier
public import SigmaModel.Proofs.Step.WindowRetained.WindowEval
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceSum

/-! Each individual ordered pair has its Wick covariance in the common
finite carrier, LowWindowRetainedBound, L2040–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset

variable {A G G' Ω : Type} [Fintype A] [DecidableEq A]
  [AddCommGroup G] [AddCommGroup G'] [MeasurableSpace Ω]

theorem retained_pair_marginal (hP : FormalWindowPolynomial.Stmt)
    (I : FormalInput G G') (J : Finset (Leg G G'))
    (f : A → G) (hf : Function.Injective f)
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (hC : (Matrix.of fun a b : A => I.ops.cov (f a) (f b)).PosSemidef)
    (e : Amb I.n) (v : G' → Amb I.n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (μ : Measure Ω) (L : Ω → (A × Fin I.n → ℝ)) (hL : Measurable L)
    (hμ : μ.map L = Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => I.ops.cov (f a) (f b)) (1 : Matrix (Fin I.n) (Fin I.n) ℝ)))
    (W : Ω → G → Amb I.n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => L z (a, i)))
    (Y o : G') (j k : ℕ) (hj : j ≤ 5) (hk : k ≤ 5) :
    let F := (I.term j Y).inWindow J
    let H := (I.term k o).inWindow J
    integralCovariance μ (fun z => F.eval (legValue e v (W z)))
      (fun z => H.eval (legValue e v (W z))) =
      (gramCov I.n I.ops.cov F H).eval (legValue e v 0) := by
  classical
  intro F H
  let W' : (A × Fin I.n → ℝ) → G → Amb I.n := fun z x =>
    if hx : x ∈ Set.range f then WithLp.toLp 2 (fun i => z (Classical.choose hx,i)) else 0
  have hW' : ∀ z a, W' z (f a) = WithLp.toLp 2 (fun i => z (a,i)) := by
    intro z a
    unfold W'
    rw [dite_eq_left (show f a ∈ Set.range f from ⟨a,rfl⟩)]
    rw [hf (Classical.choose_spec (show f a ∈ Set.range f from ⟨a,rfl⟩))]
  have hread (P : Gram G G') (z : Ω) : (P.inWindow J).eval (legValue e v (W z)) =
      (P.inWindow J).eval (legValue e v (W' (L z))) := by
    apply eval_window_congr
    intro a ha
    cases a with
    | pole | out => rfl
    | noise x =>
      obtain ⟨a,rfl⟩ := hJ x ha
      exact (hW z a).trans (hW' (L z) a).symm
  obtain ⟨p,hp⟩ := retained_polynomial_family hP I J f hf hJ
  let F' := fun z => F.eval (legValue e v (W' z))
  let H' := fun z => H.eval (legValue e v (W' z))
  have hf' : Integrable F' (μ.map L) := by
    rw [hμ]
    dsimp [F',F]
    rw [← hp Y j hj]
    exact (finite_noise_mean f hf I.ops.cov hC e v he hv (p Y j) W' hW').1
  have hh' : Integrable H' (μ.map L) := by
    rw [hμ]
    dsimp [H',H]
    rw [← hp o k hk]
    exact (finite_noise_mean f hf I.ops.cov hC e v he hv (p o k) W' hW').1
  have hprod : Integrable (fun z => F' z * H' z) (μ.map L) := by
    rw [hμ]
    dsimp [F',H',F,H]
    simp_rw [← hp Y j hj,← hp o k hk]
    exact (finite_noise_cov f hf I.ops.cov hC e v he hv (p Y j) (p o k) W' hW').1
  unfold integralCovariance
  simp_rw [show ∀ z, F.eval (legValue e v (W z)) = F' (L z) from hread _,
    show ∀ z, H.eval (legValue e v (W z)) = H' (L z) from hread _]
  rw [← integral_map hL.aemeasurable hprod.aestronglyMeasurable,
    ← integral_map hL.aemeasurable hf'.aestronglyMeasurable,
    ← integral_map hL.aemeasurable hh'.aestronglyMeasurable,hμ]
  dsimp [F',H',F,H]
  simp_rw [← hp Y j hj,← hp o k hk]
  exact (finite_noise_cov f hf I.ops.cov hC e v he hv (p Y j) (p o k) W' hW').2

end SigmaModel.WindowRetained
