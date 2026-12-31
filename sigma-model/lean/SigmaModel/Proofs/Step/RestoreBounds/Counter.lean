module

public import SigmaModel.Proofs.Step.RestoreBounds.StarGeometry
public import SigmaModel.Proofs.Step.RestoreBounds.Correction

/-! Decomposition and bound of the nominal-minus-counter family, L2121–L2131. -/

public section

namespace SigmaModel.RestoreBoundsAux

open Classical Tools

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

/-- Regularity inputs to normalization at a fixed bulk step. -/
structure CounterInput (r : ℕ) (s : ℝ) (d c : 𝕜) (Ce eps : ℝ) : Prop where
  order : 2 ≤ r ∧ r ≤ 8
  threshold : 0 < R.u ∧ 256 * R.u ≤ 1
  radius : 0 < R.M
  decay : 0 ≤ s
  sym : R.sym = Finset.univ ∨ R.sym = turnCodes
  raw : StarLocal R r R.raw
  raw_budget : ∃ N, R.raw.NormLe Periods.plane r R.M R.u s N
  nominal : (R.nominal d c).IsLocal Periods.plane r R.u
  nominal_budget : ∃ N, (R.nominal d c).NormLe Periods.plane r R.M R.u s N
  energy : R.energyRaw.IsLocal Periods.plane r R.u
  energy_budget : R.energyRaw.NormLe Periods.plane r R.M R.u s (Ce * R.u ^ 2)
  poly : (R.polyRaw ((R.b : 𝕜) + c)).IsLocal Periods.plane r R.u
  new_poly : (R.polyRaw R.strength).IsLocal Periods.plane r R.u
  poly_difference : (R.polyRaw ((R.b : 𝕜) + c) - R.polyRaw R.strength).NormLe
    Periods.plane r R.M R.u s (eps * R.u ^ 2 * ‖R.shift - c‖)
  energy_constant : 0 ≤ Ce
  noise : 0 ≤ eps ∧ eps ≤ 1

/-- With the nominal tests subtracted, the remaining terms are the affine correction of the
raw error, the strength change times the normalized energy, and the prefactor differences. -/
theorem counter_difference {r : ℕ} {s Ce eps : ℝ} {d c : 𝕜}
    (h : CounterInput R r s d c Ce eps) :
    R.nominal d c - R.counter =
      (R.polyRaw ((R.b : 𝕜) + c) - R.polyRaw R.strength) -
        (affineTerms R (R.raw - R.nominal d c) -
          fun Y P E q => (R.shift - c) *
            (affineTerms R R.energyRaw Y P E q - R.energyRaw Y P E q)) := by
  funext Y P E q
  have hvalue := (nominal_tests R h.order.1 h.threshold.1 h.sym d c h.energy
    h.poly 0 Y P E).1
  have hslope (μ : Fin 2) :
      R.testSlope μ Y (R.raw Y P E - R.nominal d c Y P E) =
        R.testSlope μ Y (R.raw Y P E) - c * R.testSlope μ Y (R.energyRaw Y P E) := by
    rw [testSlope_sub R μ Y _ _
      (affine_smooth R h.raw.local_term h.threshold.1 h.order.1 μ Y P E)
      (affine_smooth R h.nominal h.threshold.1 h.order.1 μ Y P E),
      (nominal_tests R h.order.1 h.threshold.1 h.sym d c h.energy h.poly μ Y P E).2]
  have hv : R.testValue (R.raw Y P E - R.nominal d c Y P E) =
      R.testValue (R.raw Y P E) - R.testValue (R.nominal d c Y P E) := rfl
  simp only [Pi.sub_apply, affineTerms, hslope, hv, hvalue, energy_testValue, Fin.sum_univ_two]
  simp only [Restoration.nominal, Restoration.counter, Restoration.slopeRest, Fin.sum_univ_two]
  ring

/-- The constant of the gathered counter correction. -/
@[expose] noncomputable def correctionConstant (C Ce s : ℝ) : ℝ :=
  (1 + 2*C) + (1 + Real.exp (2*s)) * (1 + ((1 + 2*C) + 1)*Ce)

/-- Absolute budgets on the counter difference before gathering, and its small budget after
gathering. -/
theorem counter_budget {r : ℕ} {s Ce eps C R₀ : ℝ} {d c : 𝕜}
    (h : CounterInput R r s d c Ce eps) (hC : 1 ≤ C)
    (hAxis : ∀ (𝕜 : Type) [RCLike 𝕜] (μ : Fin 2) (Y : Lattice)
      (E : Finset (EdgeOf Lattice)) (u : ℝ), 0 ≤ u → 256*u ≤ 1 →
      (Y, μ) ∈ E → (Y - unitStep μ, μ) ∈ E →
      Periods.plane.JetLe 8 u Y E (fun q : Config Lattice n => (axisSquare μ Y q : 𝕜))
        (C * u ^ 2))
    [Nonempty (Sph n)] (hR₀ : 0 ≤ R₀)
    (hG : ((R.raw - R.nominal d c).gather Periods.plane R.M).NormLe
      Periods.plane r R.M R.u s R₀)
    (hShift : R.u ^ 2 * ‖R.shift - c‖ ≤ R₀) :
    ∃ N, (R.nominal d c - R.counter).IsRegular Periods.plane r R.M R.u s N ∧
      ((R.nominal d c - R.counter).gather Periods.plane R.M).IsRegular
        Periods.plane r R.M R.u s (correctionConstant C Ce s * R₀) := by
  let A := 1 + 2*C
  let F := R.raw - R.nominal d c
  let E := affineTerms R R.energyRaw - R.energyRaw
  let P := R.polyRaw ((R.b : 𝕜) + c) - R.polyRaw R.strength
  let B : TermFamily 𝕜 n Lattice := fun Y P X q => (R.shift - c) * E Y P X q
  have hE : StarLocal R r R.energyRaw := ⟨h.energy, energy_star R⟩
  have hN : StarLocal R r (R.nominal d c) := ⟨h.nominal, nominal_star R h.radius d c⟩
  have hF : StarLocal R r F := StarLocal.sub R h.raw hN
  have hEL := (affine_local R hE).sub h.energy
  have hPL := h.poly.sub h.new_poly
  have hFA := affine_local R hF
  obtain ⟨Nraw, hraw⟩ := h.raw_budget
  obtain ⟨Nnom, hnom⟩ := h.nominal_budget
  have hFbound := hraw.sub_of_smooth hnom h.raw.local_term.smooth h.nominal.smooth
  have extract {H : TermFamily 𝕜 n Lattice} {N : ℝ} (hL : StarLocal R r H)
      (hB : H.NormLe Periods.plane r R.M R.u s N) :=
    affine_budget R hC hAxis h.order.1 h.order.2 h.threshold.1 h.threshold.2 hL hB
  have hFAb := extract hF hFbound
  have hEb := (extract hE h.energy_budget).sub_of_smooth h.energy_budget
    (affine_local R hE).smooth h.energy.smooth
  obtain ⟨hBL, hBb⟩ := TermFamily.const_mul_tested hEL hEb (R.shift - c)
  have hBsmall : B.NormLe Periods.plane r R.M R.u s (((A+1)*Ce)*R₀) := by
    apply hBb.mono_budget
    calc
      _ = ((A+1)*Ce) * (R.u ^ 2 * ‖R.shift - c‖) := by dsimp [A]; ring
      _ ≤ _ := by
        have hCe := h.energy_constant
        apply mul_le_mul_of_nonneg_left hShift
        dsimp [A]
        positivity
  have hPsmall : P.NormLe Periods.plane r R.M R.u s R₀ := by
    apply h.poly_difference.mono_budget
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hShift h.noise.1).trans
      (mul_le_of_le_one_left hR₀ h.noise.2)
  have hHL : (P - (affineTerms R F - B)).IsLocal Periods.plane r R.u :=
    hPL.sub (hFA.sub hBL)
  have hHb := hPsmall.sub_of_smooth (hFAb.sub_of_smooth hBsmall hFA.smooth hBL.smooth)
    hPL.smooth (hFA.sub hBL).smooth
  have hFAg : ((affineTerms R F).gather Periods.plane R.M).NormLe
      Periods.plane r R.M R.u s (A*R₀) := by
    rw [affine_gather R hF.local_term h.order.1 h.threshold.1]
    exact extract (StarLocal.gather R hF h.radius) hG
  have hPg := CountTransfer.gather_normLe h.threshold.1 h.decay hPsmall hPL.smooth
  have hBg := CountTransfer.gather_normLe h.threshold.1 h.decay hBsmall hBL.smooth
  have hPgL := hPL.gather h.radius
  have hBgL := hBL.gather h.radius
  have hFAgL := hFA.gather h.radius
  have hHg := hPg.sub_of_smooth
    (hFAg.sub_of_smooth hBg hFAgL.smooth hBgL.smooth)
    hPgL.smooth (hFAgL.sub hBgL).smooth
  rw [counter_difference R h]
  refine ⟨_, (TermFamily.isRegular_iff _).mpr ⟨h.radius, hHL, hHb⟩, ?_⟩
  apply (TermFamily.isRegular_iff _).mpr
  refine ⟨h.radius, hHL.gather h.radius, ?_⟩
  change ((P - (affineTerms R F - B)).gather Periods.plane R.M).NormLe
    Periods.plane r R.M R.u s _
  rw [CountTransfer.gather_sub Periods.plane R.M P (affineTerms R F - B),
    CountTransfer.gather_sub Periods.plane R.M (affineTerms R F) B]
  convert hHg using 1
  unfold correctionConstant
  dsimp [A]
  ring

end SigmaModel.RestoreBoundsAux
