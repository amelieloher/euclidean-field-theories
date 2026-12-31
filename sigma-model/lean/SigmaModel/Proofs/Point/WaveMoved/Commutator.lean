module

public import SigmaModel.Proofs.Point.WaveMoved.Pairing

/-! The bounded change of the partial-gradient adjoint under an exterior turn (L7429). -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SigmaModel.WaveMoved

open Bg FormCalc

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "V" => RangeState μ
local notation "pair" => WithLp.toLp 2

/-- The density perturbation uses the reverse rotation in the original integration variable. -/
@[expose] def reverseDelta (g : Amb n ≃ₗᵢ[ℝ] Amb n) : Amb n →L[ℝ] Amb n :=
  g.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ _

private theorem sum_incident (I : Finset (Site t w)) (y : Site t w)
    (f : Site t w → ℂ) :
    ∑ x ∈ I, (incidentCount y x : ℂ) * f x =
      ∑ k : Fin 2 × Bool, if neighbour y k ∈ I then f (neighbour y k) else 0 := by
  classical
  unfold incidentCount
  push_cast
  simp only [Finset.sum_mul, Finset.sum_comm (s := I)]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ x ∈ I, if neighbour y k = x then f x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : neighbour y k = x <;> simp [h]
    _ = _ := by rw [Finset.sum_ite_eq]

private theorem sourceMap_count (I : Finset (Site t w)) (y : Site t w)
    (A : Amb n →L[ℝ] Amb n) (a : FormL2 μ) :
    sourceMap I y A a =ᵐ[μ] fun q =>
      ∑ x ∈ I, (incidentCount y x : ℂ) *
        ⟪complexify (spinProj (q x) (A (q y))), a (q, x)⟫_ℂ := by
  filter_upwards [sourceMap_ae I y A a] with q hq
  exact hq.trans (sum_incident I y (fun x =>
    ⟪complexify (spinProj (q x) (A (q y))), a (q, x)⟫_ℂ)).symm

private def weightedTurn (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (F : LocalFun (Site t w) n) :=
  mulTest (densityTest β y g) (turnTest F y g.symm)

private theorem weightedTurn_val (β : ℝ) (y : Site t w)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (F : LocalFun (Site t w) n) (q : Ω) :
    (weightedTurn β y g F).val q =
      (Real.exp (logRatio β y g q) : ℂ) * F.val (turn y g.symm q) := by
  rw [weightedTurn, mulTest_val, densityTest_val, turnTest_val]

private theorem weightedTurn_grad (β : ℝ) (y : Site t w)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (F : LocalFun (Site t w) n) (q : Ω)
    {x : Site t w} (hx : x ≠ y) :
    (weightedTurn β y g F).grad q x =
      (Real.exp (logRatio β y g q) : ℂ) • F.grad (turn y g.symm q) x +
      ((Real.exp (logRatio β y g q) * β * incidentCount y x : ℝ) : ℂ) •
        F.val (turn y g.symm q) • complexify (spinProj (q x) (reverseDelta g (q y))) := by
  rw [weightedTurn, mulTest_grad, densityTest_val, turnTest_val, turnTest_grad _ _ _ _ hx]
  ext i
  have hdelta : reverseDelta g (q y : Amb n) =
      g.symm (q y : Amb n) - (q y : Amb n) := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, densityTest_grad β y g q hx,
    complexify, hdelta]
  push_cast
  ring

private theorem weighted_slice {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (f : FunL2 μ) (d a : FormL2 μ) (F : LocalFun (Site t w) n)
    (hf : f =ᵐ[μ] F.val)
    (hd : ∀ x ∈ I, ∀ᵐ q ∂μ, d (q, x) = F.grad q x)
    {x : Site t w} (hx : x ∈ I) :
    let r (q : Ω) := Real.exp (logRatio β y g q)
    let b (q : Ω) := r q •
      ⟪f (turn y g.symm q), ((β * incidentCount y x : ℝ) : ℂ) *
        ⟪complexify (spinProj (q x) (reverseDelta g (q y))), a (q, x)⟫_ℂ⟫_ℂ
    Integrable b μ ∧
      ⟪FreeHeat.slice x (corePair I (weightedTurn β y g F)).snd, FreeHeat.slice x a⟫_ℂ =
        ⟪FreeHeat.slice x d, FreeHeat.slice x (pullForm L y g a)⟫_ℂ + ∫ q, b q ∂μ := by
  dsimp only
  let r (q : Ω) := Real.exp (logRatio β y g q)
  let b (q : Ω) := r q •
    ⟪f (turn y g.symm q), ((β * incidentCount y x : ℝ) : ℂ) *
      ⟪complexify (spinProj (q x) (reverseDelta g (q y))), a (q, x)⟫_ℂ⟫_ℂ
  let v (q : Ω) := r q • ⟪d (turn y g.symm q, x), a (q, x)⟫_ℂ
  let d' := FreeHeat.slice (μ := μ) x (corePair I (weightedTurn β y g F)).snd
  let a' := FreeHeat.slice x a
  have hpair := slice_pull_inner L y x g d a
  change Integrable v μ ∧ _ = ∫ q, v q ∂μ at hpair
  have he : (fun q => ⟪d' q, a' q⟫_ℂ) =ᵐ[μ] fun q => v q + b q := by
    have hh := (slice_quasi (μ := μ) x).ae_eq_comp
      (corePair_form (μ := μ) I (weightedTurn β y g F))
    filter_upwards [FreeHeat.slice_ae x (corePair I (weightedTurn β y g F)).snd,
      FreeHeat.slice_ae x a, hh, (turn_quasi L y g.symm).ae_eq_comp hf,
      (turn_quasi L y g.symm).ae (hd x hx)] with q h₁ h₂ h₃ h₄ h₅
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    simp only [Function.comp_apply, hx, ite_true] at h₃ h₄
    change ⟪d' q, a' q⟫_ℂ = _
    rw [show d' q = _ from h₁, show a' q = _ from h₂, h₃, weightedTurn_grad _ _ _ _ _ hxy]
    change d (turn y g.symm q, x) = F.grad (turn y g.symm q) x at h₅
    rw [← h₅, ← h₄, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [v, b, r, Complex.real_smul, RCLike.inner_apply,
      Complex.conj_ofReal, map_mul, Complex.ofReal_mul]
    ring
  have hsum := (L2.integrable_inner (𝕜 := ℂ) d' a').congr he
  have hb : Integrable b μ := by
    apply (hsum.sub hpair.1).congr
    exact Filter.Eventually.of_forall fun q => by simp
  refine ⟨hb, ?_⟩
  rw [L2.inner_def, integral_congr_ae he, integral_add hpair.1 hb, hpair.2]


private theorem weighted_scalar {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (f z : FunL2 μ) (F : LocalFun (Site t w) n) (hf : f =ᵐ[μ] F.val) :
    ⟪(corePair I (weightedTurn β y g F)).fst, z⟫_ℂ = ⟪f, pullScalar L y g z⟫_ℂ := by
  rw [L2.inner_def, pullScalar_inner]
  apply integral_congr_ae
  filter_upwards [corePair_scalar (μ := μ) I (weightedTurn β y g F),
    (turn_quasi L y g.symm).ae_eq_comp hf] with q h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁, weightedTurn_val, ← h₂]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.real_smul]
  ring

/-- The scalar drift change on forms, including the temperature factor. -/
@[expose] def driftChange (β : ℝ) (I : Finset (Site t w)) (y : Site t w)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) : FormL2 μ →L[ℂ] FunL2 μ :=
  (β : ℂ) • sourceMap I y (reverseDelta g)

private theorem weighted_form {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (f : FunL2 μ) (d a : FormL2 μ) (F : LocalFun (Site t w) n)
    (hf : f =ᵐ[μ] F.val)
    (hd : d =ᵐ[μ.prod Measure.count] fun z => if z.2 ∈ I then F.grad z.1 z.2 else 0) :
    ⟪(corePair I (weightedTurn β y g F)).snd, a⟫_ℂ =
      ⟪d, pullForm L y g a⟫_ℂ +
        ⟪f, pullScalar L y g (driftChange β I y g a)⟫_ℂ := by
  have hdin (x : Site t w) (hx : x ∈ I) :
      ∀ᵐ q ∂μ, d (q, x) = F.grad q x := by
    filter_upwards [(slice_quasi (μ := μ) x).ae_eq_comp hd] with q hq
    simpa [Function.comp_apply, hx] using hq
  have hdout (x : Site t w) (hx : x ∉ I) : ∀ᵐ q ∂μ, d (q, x) = 0 := by
    filter_upwards [(slice_quasi (μ := μ) x).ae_eq_comp hd] with q hq
    simpa [Function.comp_apply, hx] using hq
  let b (x : Site t w) (q : Ω) := Real.exp (logRatio β y g q) •
      ⟪f (turn y g.symm q), ((β * incidentCount y x : ℝ) : ℂ) *
        ⟪complexify (spinProj (q x) (reverseDelta g (q y))), a (q, x)⟫_ℂ⟫_ℂ
  have hslice (x : Site t w) (hx : x ∈ I) := weighted_slice L I hy g f d a F hf hdin hx
  rw [form_inner_finite I _ a (corePair_off I (weightedTurn β y g F)),
    form_inner_finite I d _ hdout, pullScalar_inner]
  calc
    _ = ∑ x ∈ I, (⟪FreeHeat.slice x d, FreeHeat.slice x (pullForm L y g a)⟫_ℂ +
        ∫ q, b x q ∂μ) := Finset.sum_congr rfl fun x hx => (hslice x hx).2
    _ = _ := by
      rw [Finset.sum_add_distrib, ← integral_finsetSum I (fun x hx => (hslice x hx).1)]
      congr 1
      apply integral_congr_ae
      filter_upwards [sourceMap_count I y (reverseDelta g) a,
        Lp.coeFn_smul (β : ℂ) (sourceMap I y (reverseDelta g) a)] with q h₁ h₂
      have he : driftChange β I y g a q =
          (β : ℂ) * ∑ x ∈ I, (incidentCount y x : ℂ) *
            ⟪complexify (spinProj (q x) (reverseDelta g (q y))), a (q, x)⟫_ℂ := by
        change ((β : ℂ) • sourceMap I y (reverseDelta g) a : FunL2 μ) q = _
        rw [h₂, Pi.smul_apply, smul_eq_mul, h₁]
      rw [he]
      simp only [Complex.real_smul, RCLike.inner_apply, mul_assoc, ← Finset.mul_sum,
        Complex.ofReal_mul]
      rw [Finset.sum_mul]
      simp only [mul_assoc]

private theorem adjoint_core {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    {a : FormL2 μ} {z : FunL2 μ} (ha : GraphAdjoint (partialGraph μ (I : Set _)) a z)
    (f : FunL2 μ) (d : FormL2 μ) (F : LocalFun (Site t w) n)
    (hf : f =ᵐ[μ] F.val)
    (hd : d =ᵐ[μ.prod Measure.count] fun z => if z.2 ∈ I then F.grad z.1 z.2 else 0) :
    ⟪f, pullScalar L y g z⟫_ℂ =
      ⟪d, pullForm L y g a⟫_ℂ + ⟪f, pullScalar L y g (driftChange β I y g a)⟫_ℂ := by
  have h := ha _ (corePair_mem I (weightedTurn β y g F))
  have he := congrArg (starRingEnd ℂ) h
  rw [inner_conj_symm, inner_conj_symm] at he
  rw [weighted_scalar L I y g f z F hf, weighted_form L I hy g f d a F hf hd] at he
  exact he

/-- Weak adjoint commutator on the entire closed graph, by continuity from smooth tests. -/
theorem adjoint_turn {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    {a : FormL2 μ} {z : FunL2 μ} (ha : GraphAdjoint (partialGraph μ (I : Set _)) a z)
    (p : V) (hp : p ∈ partialGraph μ (I : Set _)) :
    ⟪p.fst, pullScalar L y g z⟫_ℂ =
      ⟪p.snd, pullForm L y g a⟫_ℂ +
        ⟪p.fst, pullScalar L y g (driftChange β I y g a)⟫_ℂ := by
  let P := pullScalar L y g
  let Q := pullForm L y g
  let b := P (driftChange β I y g a)
  let M : V →L[ℂ] ℂ :=
    (innerSL ℂ (P z)).comp (WithLp.fstL 2 ℂ _ _) -
      (innerSL ℂ (Q a)).comp (WithLp.sndL 2 ℂ _ _) -
      (innerSL ℂ b).comp (WithLp.fstL 2 ℂ _ _)
  have hle : partialGraph μ (I : Set (Site t w)) ≤ M.toLinearMap.ker := by
    rw [partialGraph]
    apply Submodule.topologicalClosure_minimal _ ?_ M.isClosed_ker
    apply Submodule.span_le.mpr
    rintro v ⟨F, hf, hd⟩
    have hd' : v.snd =ᵐ[μ.prod Measure.count] fun z =>
        if z.2 ∈ I then F.grad z.1 z.2 else 0 := by
      filter_upwards [hd] with q hq
      by_cases h : q.2 ∈ I <;> simpa [h] using hq
    have h := adjoint_core L I hy g ha v.fst v.snd F hf hd'
    have he := congrArg (starRingEnd ℂ) h
    simp only [map_add, inner_conj_symm] at he
    change ⟪P z, v.fst⟫_ℂ - ⟪Q a, v.snd⟫_ℂ - ⟪b, v.fst⟫_ℂ = 0
    linear_combination he
  have h := hle hp
  change ⟪P z, p.fst⟫_ℂ - ⟪Q a, p.snd⟫_ℂ - ⟪b, p.fst⟫_ℂ = 0 at h
  have he := congrArg (starRingEnd ℂ) h
  simp only [map_sub, inner_conj_symm, map_zero] at he
  linear_combination he

end

end SigmaModel.WaveMoved
