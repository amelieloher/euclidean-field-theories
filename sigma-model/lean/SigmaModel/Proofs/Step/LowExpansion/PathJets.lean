module

public import SigmaModel.Proofs.Step.LowExpansion.JetPowers
public import SigmaModel.Proofs.Step.LowExpansion.PathValues

/-! Ordinary joint derivatives in the Taylor parameter and the output rotations (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open LiftFlatScore

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n r : ℕ}

/-- One choice of base controls the bounded-domain compositions used by the numerator. -/
structure ParameterCompositions (r : ℕ) (R : ℝ) : Prop where
  two : 2 ≤ R
  binom : (2 : ℝ) ^ r ≤ R
  sqrt : ∀ {f : E → ℝ} {x : E} {a : ℕ},
    LiftFlatScore.JetAt r f x (R ^ a) → f x ∈ Set.Icc (1 / 2 : ℝ) 2 →
    LiftFlatScore.JetAt r (fun z => Real.sqrt (f z)) x (R ^ (a * r + 1))
  normalize : ∀ {f : E → Amb n} {x : E} {a : ℕ},
    LiftFlatScore.JetAt r f x (R ^ a) → ‖f x‖ ∈ Set.Icc (1 / 2 : ℝ) 2 →
    LiftFlatScore.JetAt r (fun z => ‖f z‖⁻¹ • f z) x (R ^ (a * (2 * r + 1) + 1))
  log : ∀ {f : E → ℝ} {x : E} {a : ℕ},
    LiftFlatScore.JetAt r f x (R ^ a) → f x ∈ Set.Icc (1 / 2 : ℝ) 2 →
    LiftFlatScore.JetAt r (fun z => Real.log (f z)) x (R ^ (a * r + 1))

theorem parameter_compositions (n r : ℕ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ R ≥ C, @ParameterCompositions E _ _ n r R := by
  obtain ⟨Cs, hs, hsqrt⟩ := Tools.jetAt_sqrt r
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) (fun _ h => by linarith [h.1])
  obtain ⟨Cn, hn, hnorm⟩ := Tools.jetAt_normalize_annulus r
    (a := (1 / 2 : ℝ)) (b := 2) (by norm_num)
  obtain ⟨Cl, hl, hlog⟩ := Tools.jetAt_log r
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) (fun _ h => by linarith [h.1])
  let C := max 2 (max (2 ^ r) (max Cs (max Cn Cl)))
  refine ⟨C, le_max_left _ _, fun R hR => ?_⟩
  have htwo : 2 ≤ R := (le_max_left _ _).trans hR
  have hbin : (2 : ℝ) ^ r ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hsR : Cs ≤ R := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hnR : Cn ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hR)))
  have hlR : Cl ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hR)))
  refine ⟨htwo,hbin,?_,?_,?_⟩
  · intro f x a hf hfx
    have hh := hsqrt hf hfx
    rw [max_eq_right (one_le_pow₀ (by linarith : 1 ≤ R)), ← pow_mul] at hh
    exact hh.mono (by rw [pow_succ, mul_comm]; gcongr)
  · intro f x a hf hfx
    have hh := hnorm hf hfx.1 hfx.2
    rw [max_eq_right (one_le_pow₀ (by linarith : 1 ≤ R)), ← pow_mul] at hh
    exact hh.mono (by rw [pow_succ, mul_comm]; gcongr)
  · intro f x a hf hfx
    have hh := hlog hf hfx
    rw [max_eq_right (one_le_pow₀ (by linarith : 1 ≤ R)), ← pow_mul] at hh
    exact hh.mono (by rw [pow_succ, mul_comm]; gcongr)

namespace FormalInput

variable (I : SigmaModel.FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
    (x : E) (R : ℝ)

/-- All data for the pointwise joint jet along the segment. -/
structure ParameterData : Prop where
  stencil : FiniteFieldStencils I
  mass : StencilMass I R
  composition : @ParameterCompositions E _ _ n r R
  time : LiftFlatScore.JetAt r τ x R
  legs : ∀ a, LiftFlatScore.JetAt r (fun z => φ z a) x R
  values : PathValues I (φ x) (τ x)

variable (D : ParameterData (r := r) I φ τ x R)

include D in
theorem out_jet (Y : X') :
    LiftFlatScore.JetAt r (fun z => pathOut (φ z) Y (τ z)) x (R ^ (8*r+4)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have htime : LiftFlatScore.JetAt r τ x (R ^ 1) := by simpa using D.time
  have hleg (a : Leg X X') : LiftFlatScore.JetAt r (fun z => φ z a) x (R ^ 1) := by
    simpa using D.legs a
  have hs := jet_pow_mul htime htime hR D.composition.binom
  have hv := jet_pow_inner (hleg (Leg.out Y)) (hleg (Leg.out Y)) hR D.composition.binom
  have harg := jet_pow_mul hs hv hR D.composition.binom
  have h1 : LiftFlatScore.JetAt r (fun _ : E => (1 : ℝ)) x (R ^ 0) := by
    simpa using (LiftFlatScore.JetAt.const r (1 : ℝ) x)
  have hrad := jet_pow_sub h1 harg D.composition.two
  have hrad' : LiftFlatScore.JetAt r
      (fun z => 1 - (τ z)^2 * inner ℝ (φ z (Leg.out Y)) (φ z (Leg.out Y))) x (R ^ 8) := by
    rw [show (8 : ℕ) = max 0 (1+1+1+(1+1+1)+1)+1 by decide]
    simpa only [pow_two] using hrad
  have hsq := D.composition.sqrt hrad' (D.values.out_rad Y)
  have h := jet_pow_add (jet_pow_smul hsq (hleg Leg.pole) hR D.composition.binom)
    (jet_pow_smul htime (hleg (Leg.out Y)) hR D.composition.binom) D.composition.two
  apply jet_pow_mono h hR
  omega

include D in
theorem ref_jet (i : X) :
    LiftFlatScore.JetAt r (fun z => pathRef I (φ z) i (τ z)) x (R ^ (8*r+4)) :=
  out_jet I φ τ x R D (I.parent i)

include D in
theorem dual_jet (f : RowOf X') :
    LiftFlatScore.JetAt r (fun z => pathDual I (φ z) f (τ z)) x (R ^ (8*r+5)) := by
  simpa only [pathDual, pathApply] using jet_pow_kernel I.rows' D.stencil.rows' f _
    (D.mass.rows' f) (out_jet I φ τ x R D) (by linarith [D.composition.two])

include D in
theorem carry_jet (h : RowOf X ⊕ X') :
    LiftFlatScore.JetAt r (fun z => pathCarry I (φ z) h (τ z)) x (R ^ (8*r+6)) := by
  simpa only [pathCarry, pathApply] using jet_pow_kernel I.ops.isoM D.stencil.isoM h _
    (D.mass.isoM h) (dual_jet I φ τ x R D) (by linarith [D.composition.two])

include D in
theorem offset_jet (h : RowOf X ⊕ X') :
    LiftFlatScore.JetAt r (fun z => pathOffset I (φ z) h (τ z)) x (R ^ (8*r+7)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hc := carry_jet I φ τ x R D h
  cases h with
  | inl h =>
    have hf := jet_pow_kernel I.rows D.stencil.rows h _
      (D.mass.rows h) (ref_jet I φ τ x R D) hR
    have hh := jet_pow_sub hf hc D.composition.two
    apply jet_pow_mono hh hR
    omega
  | inr Y =>
    have h := jet_pow_sub (out_jet I φ τ x R D Y) (out_jet I φ τ x R D Y) D.composition.two
    have hh := jet_pow_sub h hc D.composition.two
    apply jet_pow_mono hh hR
    omega

include D in
theorem mean_jet (i : X) :
    LiftFlatScore.JetAt r (fun z => pathMean I (φ z) i (τ z)) x (R ^ (40*r+31)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have h₁ (j : X) := jet_pow_kernel (kerT I.full) D.stencil.fullT j _
    (D.mass.fullT j) (offset_jet I φ τ x R D) hR
  have h₂ (j : X) := jet_pow_tang (ref_jet I φ τ x R D j) (h₁ j)
    D.composition.two D.composition.binom
  have h₃ := jet_pow_kernel I.ops.cov D.stencil.cov i _ (D.mass.cov i) h₂ hR
  have h₄ := jet_pow_tang (ref_jet I φ τ x R D i) h₃ D.composition.two D.composition.binom
  have hh := h₄.smul (-1)
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul, neg_one_smul] at hh
  apply jet_pow_mono hh hR
  omega

include D in
theorem chart_jet (i : X) :
    LiftFlatScore.JetAt r (fun z => pathChart I (φ z) i (τ z)) x (R ^ (40*r+32)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have htime : LiftFlatScore.JetAt r τ x (R ^ 1) := by simpa using D.time
  have hnoise : LiftFlatScore.JetAt r (fun z => φ z (Leg.noise i)) x (R ^ 1) := by
    simpa using D.legs (Leg.noise i)
  have ht := jet_pow_tang (ref_jet I φ τ x R D i) hnoise
    D.composition.two D.composition.binom
  have hh := jet_pow_add (mean_jet I φ τ x R D i)
    (jet_pow_smul htime ht hR D.composition.binom) D.composition.two
  apply jet_pow_mono hh hR
  omega

include D in
/-- One fixed polynomial degree for the derivatives of the fine spin. -/
theorem fineSpin_jet (i : X) :
    LiftFlatScore.JetAt r (fun z => pathFineSpin I (φ z) i (τ z)) x
      (R ^ ((80*r+66)*r+48*r+71)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hc := chart_jet I φ τ x R D i
  have hn := jet_pow_inner hc hc hR D.composition.binom
  have h1 : LiftFlatScore.JetAt r (fun _ : E => (1 : ℝ)) x (R ^ 0) := by
    simpa using (LiftFlatScore.JetAt.const r (1 : ℝ) x)
  have harg := jet_pow_sub h1 hn D.composition.two
  have harg' : LiftFlatScore.JetAt r
      (fun z => 1 - inner ℝ (pathChart I (φ z) i (τ z))
        (pathChart I (φ z) i (τ z))) x (R ^ (80*r+66)) := jet_pow_mono harg hR (by omega)
  have hsq := D.composition.sqrt harg' (D.values.chart_rad i)
  have hf := jet_pow_smul hsq (ref_jet I φ τ x R D i) hR D.composition.binom
  have hh := jet_pow_add hf hc D.composition.two
  apply jet_pow_mono hh hR
  omega

include D in
theorem blockMean_jet (Y : X') :
    LiftFlatScore.JetAt r (fun z => pathBlockMean I (φ z) Y (τ z)) x
      (R ^ ((80*r+66)*r+48*r+72)) := by
  exact jet_pow_kernel I.ops.avg D.stencil.avg Y _ (D.mass.avg Y)
    (fineSpin_jet I φ τ x R D) (by linarith [D.composition.two])

include D in
theorem blockDir_jet (Y : X') :
    LiftFlatScore.JetAt r (fun z => pathBlockDir I (φ z) Y (τ z)) x
      (R ^ (((80*r+66)*r+48*r+72)*(2*r+1)+1)) := by
  have h := D.composition.normalize (blockMean_jet I φ τ x R D Y) (D.values.mean_norm Y)
  apply h.congr
  filter_upwards [] with z
  simp [pathBlockDir]

end FormalInput

end SigmaModel.LowExpansionAux


