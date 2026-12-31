module

public import SigmaModel.Proofs.Step.NominalFold.PolyBudget
public import SigmaModel.Proofs.Step.NominalFold.ScaleInput
public import SigmaModel.Proofs.Step.Nominal.FormalBudget
public import SigmaModel.Proofs.Step.Nominal.PolyAssembly
public import SigmaModel.Proofs.Step.Nominal.Scales

/-! The tested polynomial budget at nominal strength, L2086–L2095. -/

public section

namespace SigmaModel.NominalFold

open Nominal

private theorem formal_poly_input (n : ℕ) (Cl : StepClass) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X =>
      CoefBound (X.formalOut n).poly (fun _ _ => K⁻¹) K ∧
        (X.sym = Finset.univ ∨ X.sym = turnCodes) := by
  obtain ⟨m,L₀,P₀,h⟩ := Nominal.formal_budget n Cl hCl
  refine ⟨m,L₀,P₀,fun L hL σ a => ?_⟩
  obtain ⟨W₀,hW₀,h⟩ := h L hL σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,h⟩ := h W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨K,hK,h⟩ := h Kc hKc
  refine ⟨K,hK,fun P hP => ?_⟩
  obtain ⟨H₀,h⟩ := h P hP
  exact ⟨H₀,fun H hH k hk X hX => ⟨(h H hH k hk X hX).1,hX.sym⟩⟩

private theorem poly_close_strength (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (hf : IsFrame e v) (B : 𝕜),
        ‖B - (X.b : 𝕜)‖ ≤ X.b / 4 →
        let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
        (R.polyRaw B).IsLocal Periods.plane 8 X.u' ∧
          (R.polyRaw B).NormLe Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m) := by
  have hP (K : ℝ) := poly_type_bounds n s (max 1 K)⁻¹ hs
    (inv_pos.mpr (zero_lt_one.trans_le (le_max_left 1 K)))
  choose CP hCP hP using hP
  let J (K : ℝ) := nominalThreshold s Cl.c (CP K) K
  let F (K : ℝ) := 1 + 5 * 12288 * CP K * K
  refine Uniformly.step largeStepInput hn (formal_poly_input n Cl hCl)
    (fun _ => 4) (fun _ => 6) (fun _ K => J K) (fun _ K => F K) ?_ ?_
  · intro _ K hK
    dsimp [F]
    have hCP₀ : 0 ≤ CP K := zero_le_one.trans (hCP K)
    have hprod := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 * 12288) hCP₀)
      (zero_le_one.trans hK)
    linarith
  · intro m K X hK hX hInput 𝕜 _ e v hf B hB
    let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
    have hu : R.u = X.u' := rfl
    have hM : R.M = X.M' := rfl
    have hRpoly : R.poly = (X.formalOut n).poly := rfl
    obtain ⟨ha,hsym⟩ := hInput
    have hCPK := hCP K
    have hscale := nominal_scales X hs hCl.c_pos hCPK hK (le_max_right 1 (J K)) hX
    have hA : 0 ≤ K := zero_le_one.trans hK
    have hC : 0 ≤ CP K * K := mul_nonneg (zero_le_one.trans hCPK) hA
    have hpoly p hp := hP K 𝕜 R K X.u' X.M' hA hscale.u_pos hscale.u_le
      hscale.M_pos (by simpa [max_eq_right hK] using hscale.poly_load)
      hsym (by simpa only [hRpoly, max_eq_right hK] using ha) p hp
    have hp : PolyTested R s (CP K * K) K⁻¹ := by
      constructor
      · exact fun p hp => (hpoly p hp).1
      · intro p hp
        simpa only [hu, hM] using (hpoly p hp).2.1
      · intro p hp
        simpa only [hu, hM, max_eq_right hK] using (hpoly p hp).2.2
    obtain ⟨hl,hN⟩ := poly_at_strength R hC hp hX hu B hB
    refine ⟨hl,hN.mono_budget ?_⟩
    dsimp [F]
    rw [show 5 * 12288 * (CP K * K) = 5 * 12288 * CP K * K by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
      (pow_nonneg (zero_le_one.trans hX.normal.big) _)

/-- Only the tested polynomial norm is needed for nominal regularity. -/
theorem poly_tested_uniform (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (hf : IsFrame e v),
        let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
        let P := R.polyRaw ((X.b : 𝕜) + (X.increment n : 𝕜))
        P.IsLocal Periods.plane 8 X.u' ∧
          P.NormLe Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m) := by
  have hn₂ : 2 ≤ n := by omega
  have hD := nominalStrengthDomain StepIncrementBound.proof largeStepInput n Cl hn hCl
  have hBoth := Uniformly.and hn₂ hD (poly_close_strength n Cl s hn hCl hs)
    (fun _ _ _ _ _ _ _ _ _ h => h) (by
      intro m m' K K' X hx hm hk hkk h 𝕜 _ e v hf B hB
      obtain ⟨hl, hb⟩ := h 𝕜 e v hf B hB
      exact ⟨hl, hb.mono_budget (growth_budget hx hm hk hkk)⟩)
  refine Uniformly.mono hn₂ hBoth ?_
  intro m K X _ _ h 𝕜 _ e v hf
  apply h.2 𝕜 e v hf
  simpa only [add_sub_cancel_left, RCLike.norm_ofReal] using h.1

end SigmaModel.NominalFold
