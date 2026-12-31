module

public import SigmaModel.Proofs.Step.LowExpansion.PathJets
public import SigmaModel.Proofs.Step.LowExpansion.MatrixTaylor
public import SigmaModel.Proofs.Step.LowExpansion.MajorantJets

/-! Parameter derivatives of the area, affine and physical squares, cross and normal terms
of the numerator (L1916–L1920, L2038). -/

public section

namespace SigmaModel.LowExpansionAux.FormalInput

open LiftFlatScore

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
  (x : E) (R : ℝ) (D : ParameterData (r := 16) I φ τ x R)

include D in
theorem physical_jet (h : RowOf X ⊕ X') :
    LiftFlatScore.JetAt 16 (fun z => pathPhysical I (φ z) h (τ z)) x (R ^ 1000002) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hc := jet_pow_mono (carry_jet I φ τ x R D h) hR (by decide : 8*16+6 ≤ 1000000)
  cases h with
  | inl r =>
    have hf (i : X) := jet_pow_mono (fineSpin_jet I φ τ x R D i) hR
      (by decide : (80*16+66)*16+48*16+71 ≤ 1000000)
    have hr := jet_pow_kernel I.rows D.stencil.rows r _ (D.mass.rows r) hf hR
    exact jet_pow_sub hr hc D.composition.two
  | inr Y =>
    have ho := jet_pow_mono (out_jet I φ τ x R D Y) hR (by decide : 8*16+4 ≤ 1000000)
    have hn := jet_pow_mono (blockDir_jet I φ τ x R D Y) hR
      (by decide : ((80*16+66)*16+48*16+72)*(2*16+1)+1 ≤ 1000000)
    exact jet_pow_sub (jet_pow_sub ho hn D.composition.two) hc D.composition.two

include D in
theorem cross_jet (f : RowOf X') :
    LiftFlatScore.JetAt 16 (fun z => pathCross I (φ z) f (τ z)) x (R ^ 2000004) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hd := jet_pow_mono (dual_jet I φ τ x R D f) hR (by decide : 8*16+5 ≤ 1000000)
  have h (h : RowOf X ⊕ X') : LiftFlatScore.JetAt 16
      (fun z => h.elim (pathApply I.rows (pathFineSpin I (φ z)))
        (fun Y => pathOut (φ z) Y - pathBlockDir I (φ z) Y) (τ z)) x (R ^ 1000001) := by
    cases h with
    | inl r =>
      exact jet_pow_kernel I.rows D.stencil.rows r _ (D.mass.rows r)
        (fun i => jet_pow_mono (fineSpin_jet I φ τ x R D i) hR
          (by decide : (80*16+66)*16+48*16+71 ≤ 1000000)) hR
    | inr Y =>
      exact jet_pow_sub (jet_pow_mono (out_jet I φ τ x R D Y) hR (by decide :
        8*16+4 ≤ 1000000)) (jet_pow_mono (blockDir_jet I φ τ x R D Y) hR
        (by decide : ((80*16+66)*16+48*16+72)*(2*16+1)+1 ≤ 1000000)) D.composition.two
  have hc := jet_pow_kernel (kerT I.ops.isoM) D.stencil.isoMT f _ (D.mass.isoMT f) h hR
  exact jet_pow_inner hd (jet_pow_sub hc hd D.composition.two) hR D.composition.binom

include D in
theorem normal_jet (h : RowOf X' ⊕ X') :
    LiftFlatScore.JetAt 16 (fun z => pathNormal I (φ z) h (τ z)) x (R ^ 2000003) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hd (f : RowOf X') := jet_pow_mono (dual_jet I φ τ x R D f) hR
    (by decide : 8*16+5 ≤ 1000000)
  have hn := jet_pow_kernel I.ops.isoN D.stencil.isoN h _ (D.mass.isoN h) hd hR
  have hh := (jet_pow_inner hn hn hR D.composition.binom).smul (1/2)
  apply hh.mono
  rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

include D in
theorem defect_jet (f : RowOf X') :
    LiftFlatScore.JetAt 16 (fun z => pathDefect I (φ z) f (τ z)) x (R ^ 2000004) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hd (r : RowOf X') := jet_pow_mono (dual_jet I φ τ x R D r) hR
    (by decide : 8*16+5 ≤ 1000000)
  have hc := jet_pow_kernel (kerT I.ops.isoM) D.stencil.isoMT f _ (D.mass.isoMT f)
    (fun h => jet_pow_mono (carry_jet I φ τ x R D h) hR (by decide : 8*16+6 ≤ 1000000)) hR
  have hn := jet_pow_kernel (kerT I.ops.isoN) D.stencil.isoNT f _ (D.mass.isoNT f)
    (fun h => jet_pow_kernel I.ops.isoN D.stencil.isoN h _ (D.mass.isoN h) hd hR) hR
  have hh := (jet_pow_inner (hd f)
    (jet_pow_sub (jet_pow_sub (hd f) hc D.composition.two) hn D.composition.two)
    hR D.composition.binom).smul (1/2)
  apply hh.mono
  rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

include D in
theorem squares_jet (h : RowOf X ⊕ X') :
    LiftFlatScore.JetAt 16 (fun z => pathSquares I (φ z) h (τ z)) x (R ^ 2000007) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hp := physical_jet I φ τ x R D h
  have ho := jet_pow_mono (offset_jet I φ τ x R D h) hR (by decide : 8*16+7 ≤ 1000000)
  have ha := jet_pow_add (jet_pow_kernel I.full D.stencil.full h _ (D.mass.full h)
    (fun i => jet_pow_mono (chart_jet I φ τ x R D i) hR
      (by decide : 40*16+32 ≤ 1000000)) hR) ho D.composition.two
  have hr := jet_pow_add (jet_pow_kernel I.full D.stencil.full h _ (D.mass.full h)
    (fun i => jet_pow_mono (mean_jet I φ τ x R D i) hR
      (by decide : 40*16+31 ≤ 1000000)) hR) ho D.composition.two
  exact jet_pow_add (jet_pow_sub (jet_pow_inner hp hp hR D.composition.binom)
    (jet_pow_inner ha ha hR D.composition.binom) D.composition.two)
    (jet_pow_inner hr hr hR D.composition.binom) D.composition.two

include D in
theorem area_jet (i : X) :
    LiftFlatScore.JetAt 16 (fun z => pathArea I (φ z) i (τ z)) x (R ^ 21537) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hc := chart_jet I φ τ x R D i
  have hn := jet_pow_inner hc hc hR D.composition.binom
  have h1 : LiftFlatScore.JetAt 16 (fun _ : E => (1 : ℝ)) x (R ^ 0) := by
    simpa using (LiftFlatScore.JetAt.const 16 (1 : ℝ) x)
  have harg := jet_pow_sub h1 hn D.composition.two
  have hlog := D.composition.log harg (D.values.chart_rad i)
  have h := hlog.smul (-1/2)
  have he : (fun z => pathArea I (φ z) i (τ z)) = fun z =>
      (-1/2 : ℝ) • Real.log (1 - inner ℝ (pathChart I (φ z) i (τ z))
        (pathChart I (φ z) i (τ z))) := by
    funext z
    unfold pathArea halfLog
    change -Real.log _ / 2 = (-1/2 : ℝ) * _
    ring
  rw [he]
  apply h.mono
  rw [Real.norm_eq_abs, abs_of_nonpos (by norm_num : (-1:ℝ)/2 ≤ 0)]
  norm_num
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

end SigmaModel.LowExpansionAux.FormalInput
