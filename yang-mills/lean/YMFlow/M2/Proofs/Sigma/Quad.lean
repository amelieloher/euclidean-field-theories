module

public import YMFlow.M2.Statements.Common
public import YMFlow.Lib.OneStep.OneStep06

/-!
# x.sigma, helper: the covariance of the quadratic parts of the plaquette

`v̄_{m,0} = quadCov m ρ(U(p)) ρ(U(p)) = ½ dim(Lie) γ_m(0)²` (05:122-127, (e.covleading) with (e.sigma)):
the Hessian of `ρ(U(p))` at the flat field is `t_e t_f δ_ab` with `t_e = (curl 1_e)(p)`
(`Lib.OneStep.derivX_wil_two`), and the Wick sum of `quadCov` factorises.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Sigma

open YMFlow YMFlow.Lib.OneStep

variable {N : ℕ} {ε : ℝ}

/-- The Hessian of `ρ(U(p))` at the flat field, `p` the plaquette at the origin in the plane `e_1, e_2`. -/
private theorem quadCoeff_plaq {e f : Link ℤ} (he : e ∈ M2.plaqSupport) (hf : f ∈ M2.plaqSupport)
    (a b : LieIdx N) :
    quadCoeff (plaqRhoZ (N := N)) M2.plaqSupport e f a b =
      curl (unitField e) (plaqJ 0) * curl (unitField f) (plaqJ 0) * (if a = b then 1 else 0) := by
  unfold quadCoeff
  rw [dif_pos he, dif_pos hf]
  have h := derivX_wil_two (N := N) (plaqJ 0) (Pi.single ⟨e, he⟩ (lieBasis N a))
    (Pi.single ⟨f, hf⟩ (lieBasis N b))
  rw [Sv_Tp_single, Sv_Tp_single, real_inner_smul_left, real_inner_smul_right,
    (lieBasis N).inner_eq_ite] at h
  rw [← mul_assoc] at h
  exact h

/-- The sign of the `s`-th link of `p` in `curl`. -/
private theorem curl_unitField_links (s : Fin 4) :
    curl (unitField ((plaqJ 0).links s)) (plaqJ 0) = plaqSign s := by
  have hinj : ∀ i j : Fin 4, (plaqJ 0).links i = (plaqJ 0).links j ↔ i = j := by decide
  rw [curl_unitField_eq]
  fin_cases s <;> simp [plaqSign, hinj]

/-- A sum over the four links of `p`. -/
private theorem sum_plaqSupport (g : Link ℤ → ℝ) :
    ∑ e ∈ M2.plaqSupport, g e = ∑ s : Fin 4, g ((plaqJ 0).links s) := by
  unfold M2.plaqSupport
  rw [Finset.sum_image]
  intro x _ y _ hxy
  revert x y
  decide

/-- `Σ_{e,f} t_e Γ(e,f) t_f = (curl a)(p)` covariance, `curlCov Γ p p`. -/
private theorem sum_t_t (Γ : Kern) :
    ∑ e ∈ M2.plaqSupport, ∑ f ∈ M2.plaqSupport,
      curl (unitField e) (plaqJ 0) * Γ e f * curl (unitField f) (plaqJ 0) = curlCov Γ (plaqJ 0) (plaqJ 0) := by
  rw [sum_plaqSupport]
  unfold curlCov
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_plaqSupport]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [curl_unitField_links, curl_unitField_links]
  ring

/-- `Σ_{a,b} δ_ab δ_ba = dim(Lie)`. -/
private theorem sum_delta (x : ℝ) :
    ∑ a : LieIdx N, ∑ b : LieIdx N, (if a = b then (1 : ℝ) else 0) * (if b = a then 1 else 0) * x =
      (Module.finrank ℝ (Lie N) : ℝ) * x := by
  simp

/-- **`v̄_{m,0}` of the plaquette**: `quadCov m ρ(U(p)) ρ(U(p)) = ½ dim(Lie) γ_m(0)²`. -/
theorem quadCov_plaq (K : Construction N ε) (m : ℕ) :
    K.quadCov m plaqRhoZ plaqRhoZ M2.plaqSupport M2.plaqSupport =
      (Module.finrank ℝ (Lie N) : ℝ) / 2 * gammaM K.params m 0 ^ 2 := by
  set Γ := covKernel (Kseq K.params m).transInv with hΓ
  set t : Link ℤ → ℝ := fun e => curl (unitField e) (plaqJ 0) with ht
  set d : ℝ := (Module.finrank ℝ (Lie N) : ℝ) with hd
  have hS : ∑ e ∈ M2.plaqSupport, ∑ f ∈ M2.plaqSupport, t e * Γ e f * t f = gammaM K.params m 0 :=
    sum_t_t Γ
  have hS' : ∑ e ∈ M2.plaqSupport, ∑ h ∈ M2.plaqSupport, t h * Γ h e * t e = gammaM K.params m 0 := by
    rw [Finset.sum_comm]; exact hS
  unfold Construction.quadCov
  rw [← hΓ]
  have step : ∀ e ∈ M2.plaqSupport, ∀ f ∈ M2.plaqSupport, ∀ g ∈ M2.plaqSupport, ∀ h ∈ M2.plaqSupport,
      ∑ a : LieIdx N, ∑ b : LieIdx N, quadCoeff (plaqRhoZ (N := N)) M2.plaqSupport e f a b * Γ f g *
        quadCoeff (plaqRhoZ (N := N)) M2.plaqSupport g h b a * Γ h e =
      d * ((t f * Γ f g * t g) * (t h * Γ h e * t e)) := by
    intro e he f hf g hg h hh
    simp_rw [quadCoeff_plaq he hf, quadCoeff_plaq hg hh]
    rw [← sum_delta]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [ht]
    ring
  rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl
    fun g hg => Finset.sum_congr rfl fun h hh => step e he f hf g hg h hh]
  rw [Finset.sum_comm]
  have inner : ∀ f g : Link ℤ, ∑ e ∈ M2.plaqSupport, ∑ h ∈ M2.plaqSupport,
      d * ((t f * Γ f g * t g) * (t h * Γ h e * t e)) =
      d * (t f * Γ f g * t g) * gammaM K.params m 0 := by
    intro f g
    rw [← hS', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  have hswap : ∀ f ∈ M2.plaqSupport, ∑ e ∈ M2.plaqSupport, ∑ g ∈ M2.plaqSupport,
      ∑ h ∈ M2.plaqSupport, d * ((t f * Γ f g * t g) * (t h * Γ h e * t e)) =
      d * (∑ g ∈ M2.plaqSupport, t f * Γ f g * t g) * gammaM K.params m 0 := by
    intro f _
    rw [Finset.sum_comm]
    simp_rw [inner]
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hswap, ← Finset.sum_mul, ← Finset.mul_sum, hS]
  ring

end YMFlow.M2.Proofs.Sigma
