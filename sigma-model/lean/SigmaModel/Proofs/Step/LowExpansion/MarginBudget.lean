module

public import SigmaModel.Proofs.Step.Orbit.PlaneRegular
public import SigmaModel.Proofs.Step.LowExpansion.NoiseBounds
public import SigmaModel.Proofs.Exp.SquareTangent.Jets

/-! The margin input specialized to calm plane samples (L2026, L2057). -/

public section

namespace SigmaModel.LowExpansionAux

theorem calm_mono {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn ℝ n G G') (B : Finset G') {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') :
    X.calm B K' ⊆ X.calm B K := by
  intro Z hZ x
  exact (hZ x).trans (div_le_div_of_nonneg_left (sq_nonneg _) hK hKK)

theorem calm_tangent_norm {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn ℝ n G G') (B : Finset G') {K : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ X.p)
    (V : Config G' n) (Z : X.free B ∅ × Fin n → ℝ)
    (hZ : Z ∈ X.calm B (K^2)) (x : X.free B ∅) :
    ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ≤ K⁻¹ * X.p := by
  have hz := hZ x
  have he : ‖(WithLp.toLp 2 fun i => Z (x,i) : Amb n)‖^2 = ∑ i, Z (x,i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [← he] at hz
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hK0.le) hp)).mp
    (hz.trans_eq (by rw [mul_pow,div_eq_mul_inv,inv_pow,mul_comm]))
  exact (ExpSquareTangent.norm_tang_le (X.parent V x) _).trans h

/-- Calm samples meet the incoming fine bond cutoffs, on every complete local output window. -/
@[expose] def PlaneMarginBudget (n : ℕ) (X₀ : StepData) (K : ℝ) : Prop :=
  let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0,0,0⟩
  0 < X₀.M → 0 ≤ X₀.p → ∀ B V Z o,
    wide X.g X.T' X.M 1 {o} ⊆ B →
    X.IsGood ⟨B,∅,V,fun x => X.parent V x⟩ (wide X.g X.T' X.M 1 {o}) →
    Z ∈ X.calm B K → ∀ e,
      endWeight X.g X.T X.T' e o ≠ 0 →
        ‖X.T.diff (X.calmState B V Z).q e‖ < X.u/8

theorem PlaneMarginBudget.mono {n : ℕ} {X₀ : StepData} {K K' : ℝ}
    (h : PlaneMarginBudget n X₀ K) (hK : 1 ≤ K) (hKK : K ≤ K') :
    PlaneMarginBudget n X₀ K' := by
  intro hM hp B V Z o hB hgood hZ
  exact h hM hp B V Z o hB hgood
    (calm_mono (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B
      (zero_lt_one.trans_le hK) hKK hZ)

theorem uniform_plane_margin (hMargin : Margins.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => PlaneMarginBudget n X K := by
  obtain ⟨m,L₀,P₀,h⟩ := hMargin n Cl hn hCl
  refine ⟨m,L₀,P₀,fun L hL σ a => ?_⟩
  obtain ⟨W₀,hW₀,h⟩ := h L hL σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,h⟩ := h W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨K,hK,h⟩ := h Kc hKc
  refine ⟨K^2,one_le_pow₀ hK,fun P hP => ?_⟩
  obtain ⟨H₀,h⟩ := h P hP
  refine ⟨H₀,fun H hH k hk X₀ hX => ?_⟩
  intro hM hp B V Z o hB hgood hZ
  let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  have hReg := Orbit.onPlane_zero_regular (𝕜 := ℝ) (n := n) X₀ (r := 0)
    (by decide) hM K true
  have hlocal := h H hH k hk X₀ hX ℝ Lattice Lattice X 0 0 0 rfl hReg
  have hh := hlocal B ∅ V (fun x => X.parent V x) Z o 1 hB hgood
    (by simp [StepOn.Near,IsNear]) zero_le_one le_rfl
    (fun x _ => calm_tangent_norm X B hK hp V Z hZ x)
  simpa [StepOn.calmState] using hh.1

end SigmaModel.LowExpansionAux
