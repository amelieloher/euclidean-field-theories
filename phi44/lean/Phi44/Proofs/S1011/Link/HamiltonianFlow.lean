module

public import Phi44.Proofs.S1011.Link.Growth
import Phi44.Proofs.S1011.Link.Flow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Pi

/-!
# Global forward Hamiltonian trajectories

Add a sufficiently large position square to the conserved Hamiltonian. This
gives a coercive Lyapunov function whose derivative is bounded by a constant
times the function itself. The ordinary differential equation can therefore
be solved on any fixed finite forward interval.
-/

public section

open MeasureTheory Set Metric
open scoped Matrix ContDiff NNReal

namespace Phi44.Proofs.Link

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem norm_sq_le_sum_sq (x : X → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have hn : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hn, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  simpa only [Real.sq_sqrt hn] using
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hx

omit [DecidableEq X] in
private theorem abs_dotProduct_le (x p : X → ℝ) :
    |x ⬝ᵥ p| ≤ (Fintype.card X : ℝ) * ‖x‖ * ‖p‖ := by
  unfold dotProduct
  calc
    _ ≤ ∑ i, |x i * p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : X, ‖x‖ * ‖p‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm p i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private noncomputable def phaseEquiv (X : Type*) [Fintype X] :
    ((X → ℝ) × (X → ℝ)) ≃L[ℝ] (X ⊕ X → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow X X ℝ ℝ).symm.toContinuousLinearEquiv

private abbrev Phase (X : Type*) := (X → ℝ) × (X → ℝ)

private noncomputable def phaseForce (L : Matrix X X ℝ) (W : (X → ℝ) → ℝ)
    (z : Phase X) : Phase X :=
  (mulVecCLM L z.2, -mulVecCLM L (coordinateGradient W z.1))

private noncomputable def lyapunov (W : (X → ℝ) → ℝ) (C : ℝ) (z : Phase X) : ℝ :=
  W z.1 + (∑ i, z.2 i ^ 2) / 2 + (C + 1) * (∑ i, z.1 i ^ 2) + C

private noncomputable def lyapunovRate (L : Matrix X X ℝ) (C : ℝ) : ℝ :=
  2 * (C + 1) * (Fintype.card X : ℝ) * ‖mulVecCLM L‖

omit [DecidableEq X] in
private theorem differentiable_lyapunov (W : (X → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) (C : ℝ) :
    Differentiable ℝ (lyapunov W C) := by
  unfold lyapunov
  have hW' := (hW.differentiable (by simp)).comp
    (differentiable_fst : Differentiable ℝ (Prod.fst : Phase X → (X → ℝ)))
  have coord (i : X) : Differentiable ℝ (fun x : X → ℝ => x i) :=
    (ContinuousLinearMap.proj i : (X → ℝ) →L[ℝ] ℝ).differentiable
  have h₁ : Differentiable ℝ (fun z : Phase X => ∑ i, z.1 i ^ 2) :=
    Differentiable.fun_sum fun i _ =>
      ((coord i).comp (differentiable_fst : Differentiable ℝ (Prod.fst : Phase X → (X → ℝ)))).pow 2
  have h₂ : Differentiable ℝ (fun z : Phase X => ∑ i, z.2 i ^ 2) :=
    Differentiable.fun_sum fun i _ =>
      ((coord i).comp (differentiable_snd : Differentiable ℝ (Prod.snd : Phase X → (X → ℝ)))).pow 2
  have h₂' : Differentiable ℝ (fun z : Phase X => (∑ i, z.2 i ^ 2) / 2) := by
    simpa only [div_eq_mul_inv] using h₂.mul_const ((2 : ℝ)⁻¹)
  exact ((hW'.add h₂').add (h₁.const_mul (C + 1))).add_const C

omit [DecidableEq X] in
private theorem lyapunov_lower (W : (X → ℝ) → ℝ) (C : ℝ)
    (hlower : ∀ x, -C * (1 + ∑ i, x i ^ 2) ≤ W x) (z : Phase X) :
    ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 / 2 ≤ lyapunov W C z := by
  have h₁ := norm_sq_le_sum_sq z.1
  have h₂ := norm_sq_le_sum_sq z.2
  have h₃ := hlower z.1
  unfold lyapunov
  linarith only [h₁, h₂, h₃]

private theorem hasDerivAt_lyapunov {W : (X → ℝ) → ℝ} {C : ℝ} {L : Matrix X X ℝ}
    (hL : L.IsSymm) {l : ℝ → Phase X} {t : ℝ}
    (hw : DifferentiableAt ℝ W (l t).1)
    (hx : HasDerivAt (fun s => (l s).1) (L *ᵥ (l t).2) t)
    (hp : HasDerivAt (fun s => (l s).2) (-(L *ᵥ coordinateGradient W (l t).1)) t) :
    HasDerivAt (fun s => lyapunov W C (l s))
      ((2 * (C + 1)) * ((L *ᵥ (l t).2) ⬝ᵥ (l t).1)) t := by
  have hH := hasDerivAt_hamiltonian_zero (x := fun s => (l s).1)
    (p := fun s => (l s).2) (t := t) hL hw hx hp
  have hsq := hasDerivAt_quadratic (M := (1 : Matrix X X ℝ)) Matrix.isSymm_one hx
  simp only [Matrix.one_mulVec] at hsq
  have hcompound := (hH.add (hsq.const_mul (2 * (C + 1)))).add_const C
  have he : (fun s => lyapunov W C (l s)) =
      (fun s => W (l s).1 + (∑ i, (l s).2 i ^ 2) / 2 +
        (2 * (C + 1)) * (1 / 2 * ((l s).1 ⬝ᵥ (l s).1)) + C) := by
    funext s
    unfold lyapunov dotProduct
    simp only [pow_two]
    ring
  rw [he]
  simpa only [Pi.add_apply, zero_add] using hcompound

private theorem lyapunov_deriv_eq (L : Matrix X X ℝ) (hL : L.IsSymm)
    (W : (X → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) (C : ℝ) (z : Phase X) :
    fderiv ℝ (lyapunov W C) z (phaseForce L W z) =
      (2 * (C + 1)) * ((L *ᵥ z.2) ⬝ᵥ z.1) := by
  let l (s : ℝ) : Phase X := z + s • phaseForce L W z
  have hd : HasDerivAt l (phaseForce L W z) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (phaseForce L W z)).const_add z
  have h0 : l 0 = z := by simp [l]
  have hw : DifferentiableAt ℝ W (l 0).1 := hW.differentiable (by simp) _
  have hx : HasDerivAt (fun s => (l s).1) (L *ᵥ (l 0).2) 0 := by
    simpa only [h0, phaseForce, mulVecCLM_apply, Function.comp_def, ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hp : HasDerivAt (fun s => (l s).2)
      (-(L *ᵥ coordinateGradient W (l 0).1)) 0 := by
    simpa only [h0, phaseForce, mulVecCLM_apply, Function.comp_def, ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hqq := hasDerivAt_lyapunov (C := C) hL hw hx hp
  have hChain := (differentiable_lyapunov W hW C (l 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := hChain.unique hqq
  simpa only [h0] using hh

private theorem lyapunov_deriv_le (L : Matrix X X ℝ) (hL : L.IsSymm)
    (W : (X → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ x, -C * (1 + ∑ i, x i ^ 2) ≤ W x) (z : Phase X) :
    fderiv ℝ (lyapunov W C) z (phaseForce L W z) ≤ lyapunovRate L C * lyapunov W C z := by
  rw [lyapunov_deriv_eq L hL W hW C z]
  let A := mulVecCLM L
  let K := lyapunovRate L C
  have hK : 0 ≤ K := by unfold K lyapunovRate; positivity
  have hb : (L *ᵥ z.2) ⬝ᵥ z.1 ≤
      (Fintype.card X : ℝ) * ‖z.1‖ * (‖A‖ * ‖z.2‖) := by
    rw [dotProduct_comm, ← mulVecCLM_apply]
    exact (le_abs_self _).trans ((abs_dotProduct_le _ _).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity)))
  have hh : ‖z.1‖ * ‖z.2‖ ≤ lyapunov W C z := by
    have ha := sq_nonneg (‖z.1‖ - ‖z.2‖)
    linarith only [ha, sq_nonneg ‖z.1‖, lyapunov_lower W C hlower z]
  calc
    _ ≤ (2 * (C + 1)) * ((Fintype.card X : ℝ) * ‖z.1‖ * (‖A‖ * ‖z.2‖)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K * (‖z.1‖ * ‖z.2‖) := by unfold K lyapunovRate A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hK

/-- Canonical Hamiltonian existence for a smooth potential with a quadratic lower bound. -/
theorem exists_hamiltonian_flow (L : Matrix X X ℝ) (hL : L.IsSymm)
    (W : (X → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ x, -C * (1 + ∑ i, x i ^ 2) ≤ W x) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : (((X → ℝ) × (X → ℝ)) × ℝ) → (X → ℝ) × (X → ℝ),
      ∀ z, α (z, 0) = z ∧ ∀ t ∈ Icc 0 T,
        HasDerivAt (fun s => α (z, s))
          (L *ᵥ (α (z, t)).2, -(L *ᵥ coordinateGradient W (α (z, t)).1)) t := by
  let E := Phase X
  let A := mulVecCLM L
  let f := phaseForce L W
  let Q := lyapunov W C
  let K := lyapunovRate L C
  have hf : ContDiff ℝ 1 f := by
    unfold f phaseForce
    have hG := (contDiff_coordinateGradient hW).comp
      (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Phase X → (X → ℝ)))
    exact (A.contDiff.comp contDiff_snd).prodMk (A.contDiff.comp hG).neg
  have hQ : Differentiable ℝ Q := differentiable_lyapunov W hW C
  have hq := lyapunov_lower W C hlower
  have hpos (z : Phase X) : 0 ≤ Q z :=
    (by positivity : 0 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 / 2).trans (hq z)
  have hK : 0 ≤ K := by unfold K lyapunovRate; positivity
  have hctrl := lyapunov_deriv_le L hL W hW hC hlower
  let e := phaseEquiv X
  let g (y : X ⊕ X → ℝ) := e (f (e.symm y))
  let P (y : X ⊕ X → ℝ) := Q (e.symm y)
  have hg : ContDiff ℝ 1 g :=
    e.toContinuousLinearMap.contDiff.comp (hf.comp e.symm.toContinuousLinearMap.contDiff)
  have hP : Differentiable ℝ P := hQ.comp e.symm.toContinuousLinearMap.differentiable
  have hb (B : ℝ) : ∃ R ≥ 0, ∀ y, P y ≤ B → y ∈ closedBall 0 R := by
    let R := Real.sqrt (2 * max B 0)
    refine ⟨‖e.toContinuousLinearMap‖ * R, by unfold R; positivity, fun y hy => ?_⟩
    rw [mem_closedBall_iff_norm, sub_zero]
    have hh := hq (e.symm y)
    change _ ≤ P y at hh
    have hr : ‖e.symm y‖ ≤ R := by
      rw [Prod.norm_def, max_le_iff]
      have hR : R ^ 2 = 2 * max B 0 := Real.sq_sqrt (by positivity)
      refine ⟨(sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_,
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩ <;>
        rw [hR] <;> linarith only [hh, hy, le_max_left B 0, le_max_right B 0,
          sq_nonneg ‖(e.symm y).1‖, sq_nonneg ‖(e.symm y).2‖]
    calc
      ‖y‖ = ‖e.toContinuousLinearMap (e.symm y)‖ := by simp
      _ ≤ _ := (e.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hc (y : X ⊕ X → ℝ) : fderiv ℝ P y (g y) ≤ K * P y := by
    have hp := (hQ (e.symm y)).hasFDerivAt.comp y e.symm.toContinuousLinearMap.hasFDerivAt
    change HasFDerivAt P _ y at hp
    rw [hp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ Q (e.symm y) (e.symm (e (f (e.symm y)))) ≤ _
    rw [e.symm_apply_apply]
    exact hctrl _
  obtain ⟨β, hβ, _⟩ := exists_continuous_flow_of_lyapunov hg hP (fun y => hpos (e.symm y))
    hb hK hc hT
  let α (p : E × ℝ) : E := e.symm (β (e p.1, p.2))
  refine ⟨α, fun z => ⟨?_, fun t ht => ?_⟩⟩
  · simp only [α, (hβ (e z)).1, e.symm_apply_apply]
  · have H := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hβ (e z)).2 t ht)
    change HasDerivAt (fun s => α (z, s)) (e.symm (e (f (α (z, t))))) t at H
    simpa only [e.symm_apply_apply, f, phaseForce, mulVecCLM_apply] using H

end Phi44.Proofs.Link
