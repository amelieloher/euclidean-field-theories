module

public import SigmaModel.Proofs.Step.WindowRetained.WickCarrier
public import SigmaModel.Proofs.Step.WindowRetained.WindowEval

/-! Transport the exact retained Wick identity through a finite Gaussian marginal,
LowWindowRetainedBound, L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset

variable {A G G' Ω : Type} [Fintype A] [DecidableEq A]
  [AddCommGroup G] [AddCommGroup G'] [MeasurableSpace Ω]

/-- The exact Wick evaluation holds in any ambient law with the stipulated marginal
and the same readout of the retained noise sites. -/
theorem retained_wick_marginal (hP : FormalWindowPolynomial.Stmt)
    (I : FormalInput G G') (J : Finset (Leg G G')) (B : Finset G') (Y : G')
    (f : A → G) (hf : Function.Injective f)
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (hC : (Matrix.of fun a b : A => I.ops.cov (f a) (f b)).PosSemidef)
    (e : Amb I.n) (v : G' → Amb I.n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (μ : Measure Ω) (L : Ω → (A × Fin I.n → ℝ)) (hL : Measurable L)
    (hμ : μ.map L = Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => I.ops.cov (f a) (f b)) (1 : Matrix (Fin I.n) (Fin I.n) ℝ)))
    (W : Ω → G → Amb I.n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => L z (a, i))) :
    let F := fun o k z => ((I.term k o).inWindow J).eval (legValue e v (W z))
    (∀ o k, k ≤ 5 → Integrable (F o k) μ) ∧
    (∀ o o' k k', k ≤ 5 → k' ≤ 5 → Integrable (fun z => F o k z * F o' k' z) μ) ∧
    ∀ j ≤ 5, (I.windowMoment J B Y j).eval (legValue e v 0) =
      -(∫ z, F Y j z ∂μ) - (1 / 2 : ℝ) * ∑ Z ∈ B, ∑ a ∈ antidiagonal j,
        ((∫ z, F Y a.1 z * F Z a.2 z ∂μ) -
          (∫ z, F Y a.1 z ∂μ) * (∫ z, F Z a.2 z ∂μ)) := by
  classical
  let W' : (A × Fin I.n → ℝ) → G → Amb I.n := fun z x =>
    if hx : x ∈ Set.range f then WithLp.toLp 2 (fun i => z (Classical.choose hx, i))
    else 0
  have hW' : ∀ z a, W' z (f a) = WithLp.toLp 2 (fun i => z (a, i)) := by
    intro z a
    unfold W'
    rw [dite_eq_left (show f a ∈ Set.range f from ⟨a, rfl⟩)]
    have he := hf (Classical.choose_spec (show f a ∈ Set.range f from ⟨a, rfl⟩))
    rw [he]
  let F' := fun o k z => ((I.term k o).inWindow J).eval (legValue e v (W' z))
  let F := fun o k z => ((I.term k o).inWindow J).eval (legValue e v (W z))
  have hF (o : G') (k : ℕ) (z : Ω) : F o k z = F' o k (L z) := by
    apply eval_window_congr
    intro a ha
    cases a with
    | pole | out => rfl
    | noise x =>
      obtain ⟨a, rfl⟩ := hJ x ha
      exact (hW z a).trans (hW' (L z) a).symm
  obtain ⟨hi, hip, hw⟩ := retained_wick_carrier hP I J B Y f hf hJ hC e v he hv W' hW'
  have hi' (o : G') (k : ℕ) (hk : k ≤ 5) : Integrable (F' o k) (μ.map L) := by
    rw [hμ]
    exact hi o k hk
  have hip' (o o' : G') (k k' : ℕ) (hk : k ≤ 5) (hk' : k' ≤ 5) :
      Integrable (fun z => F' o k z * F' o' k' z) (μ.map L) := by
    rw [hμ]
    exact hip o o' k k' hk hk'
  have hmean (o : G') (k : ℕ) (hk : k ≤ 5) :
      (∫ z, F o k z ∂μ) = ∫ z, F' o k z ∂μ.map L := by
    simp_rw [hF]
    exact (integral_map hL.aemeasurable (hi' o k hk).aestronglyMeasurable).symm
  have hprod (o o' : G') (k k' : ℕ) (hk : k ≤ 5) (hk' : k' ≤ 5) :
      (∫ z, F o k z * F o' k' z ∂μ) = ∫ z, F' o k z * F' o' k' z ∂μ.map L := by
    simp_rw [hF]
    exact (integral_map hL.aemeasurable (hip' o o' k k' hk hk').aestronglyMeasurable).symm
  change (∀ o k, k ≤ 5 → Integrable (F o k) μ) ∧
    (∀ o o' k k', k ≤ 5 → k' ≤ 5 → Integrable (fun z => F o k z * F o' k' z) μ) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro o k hk
    have he : F o k = F' o k ∘ L := funext (hF o k)
    rw [he]
    exact (hi' o k hk).comp_measurable hL
  · intro o o' k k' hk hk'
    have he : (fun z => F o k z * F o' k' z) =
        (fun z => F' o k z * F' o' k' z) ∘ L := by
      funext z
      simp only [Function.comp_apply, hF]
    rw [he]
    exact (hip' o o' k k' hk hk').comp_measurable hL
  · intro j hj
    rw [hw j hj]
    change _ = -(∫ z, F Y j z ∂μ) - (1 / 2 : ℝ) * _
    rw [hmean Y j hj, hμ]
    congr 1
    congr 1
    apply sum_congr rfl
    intro Z _
    apply sum_congr rfl
    intro a ha
    have hs := mem_antidiagonal.mp ha
    rw [hprod Y Z a.1 a.2 (by omega) (by omega), hmean Y a.1 (by omega),
      hmean Z a.2 (by omega), hμ]

end SigmaModel.WindowRetained
