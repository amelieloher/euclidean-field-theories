module

public import SigmaModel.Proofs.Step.RestoreBounds.Counter
public import SigmaModel.Proofs.Step.FoldTerm.Proof

/-! Counterterm locality for restoration (L2116–L2127). -/

public section

namespace SigmaModel.StepRestoration

open Classical RestoreBoundsAux

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

/-- Express the counterterms by the separate aligned and affine corrections. -/
theorem counter_eq :
    R.counter = affineTerms R R.raw -
      (fun Y P E q => R.shift * affineTerms R R.energyRaw Y P E q) +
      (fun Y P E q => R.shift * R.energyRaw Y P E q) + R.polyRaw R.strength := by
  funext Y P E q
  simp only [Pi.add_apply, Pi.sub_apply, Restoration.counter, Restoration.slopeRest,
    affineTerms, energy_testValue, zero_add, Fin.sum_univ_two]
  ring

/-- The counterterm family inherits an absolute anchored budget from its raw data. -/
theorem counter_regular {r : ℕ} {s A B D : ℝ}
    (hr : 2 ≤ r) (hr8 : r ≤ 8) (hu : 0 < R.u) (hu1 : 256 * R.u ≤ 1)
    (hM : 0 < R.M)
    (hraw : StarLocal R r R.raw) (hrawB : R.raw.NormLe Periods.plane r R.M R.u s A)
    (henergy : R.energyRaw.IsLocal Periods.plane r R.u)
    (henergyB : R.energyRaw.NormLe Periods.plane r R.M R.u s B)
    (hpoly : (R.polyRaw R.strength).IsLocal Periods.plane r R.u)
    (hpolyB : (R.polyRaw R.strength).NormLe Periods.plane r R.M R.u s D) :
    ∃ N, R.counter.IsRegular Periods.plane r R.M R.u s N := by
  obtain ⟨C, hC, hAxis⟩ := axis_jet_bound n
  have he : StarLocal R r R.energyRaw := ⟨henergy, energy_star R⟩
  have ha := affine_local R hraw
  have hab := affine_budget R hC hAxis hr hr8 hu hu1 hraw hrawB
  have hb := affine_local R he
  have hbb := affine_budget R hC hAxis hr hr8 hu hu1 he henergyB
  obtain ⟨hl₁, hb₁⟩ := TermFamily.const_mul_tested hb hbb R.shift
  obtain ⟨hl₂, hb₂⟩ := TermFamily.const_mul_tested henergy henergyB R.shift
  have hc := ha.sub hl₁
  have hcb := hab.sub_of_smooth hb₁ ha.smooth hl₁.smooth
  have hd := TermFamily.addTestedBounds ⟨hc, hcb⟩ ⟨hl₂, hb₂⟩
  have hh := TermFamily.addTestedBounds hd ⟨hpoly, hpolyB⟩
  rw [counter_eq]
  exact ⟨_, (TermFamily.isRegular_iff _).mpr ⟨hM, hh.1, hh.2⟩⟩

/-- Once the counterterm budget is available, folding and gathering preserve locality. -/
theorem smoothOn_local [Nonempty (Sph n)] {G : Type} [AddCommGroup G]
    (T : Periods G) {F : TermFamily 𝕜 n G} {r : ℕ} {s N : ℝ}
    (hu : 0 < R.u) (hs : 0 ≤ s) (hF : F.IsLocal T r R.u)
    (hc : R.counter.IsRegular Periods.plane r R.M R.u s N) :
    (R.smoothOn T F).IsLocal T r R.u := by
  have hfold := (FoldTermBound.proof 𝕜 n G T r R.M R.u s N R.counter hu hs hc).1
  exact (hF.sub ((TermFamily.isRegular_iff _).mp hfold).2.1).gather hc.scale_pos

end SigmaModel.StepRestoration
