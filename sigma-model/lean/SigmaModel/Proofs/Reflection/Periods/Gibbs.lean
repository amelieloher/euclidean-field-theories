module

public import SigmaModel.Statements.Reflection.Periods
public import SigmaModel.Defs.Reflection.PeriodLemmas

/-! `PeriodNormalisation` (L204–L208, L6644, L7108) and
`PeriodSquareSymmetry` (L6944, L7110, L7295). -/

public section

open MeasureTheory

namespace SigmaModel

theorem PeriodNormalisation.proof : PeriodNormalisation.Stmt := by
  intro n hn β G _ _ π
  have henergy : Continuous fun q : Config G n => -periodEnergy π β q := by
    unfold periodEnergy
    fun_prop
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif G n) := by
    unfold productUnif
    infer_instance
  have hweight := Real.continuous_exp.comp henergy
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hweight.continuousOn
  have hintegrable : Integrable (fun q => Real.exp (-periodEnergy π β q))
      (productUnif G n) :=
    Integrable.of_bound hweight.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => hC q (Set.mem_univ q))
  exact ⟨hintegrable, integral_exp_pos hintegrable, isProbabilityMeasure_gibbs hn henergy⟩

theorem PeriodSquareSymmetry.proof : PeriodSquareSymmetry.Stmt := by
  intro n _ β Γ _ e σ he Γ' E hfin
  let _ := Fintype.ofFinite (Bg.Lattice ⧸ Γ)
  let _ := Fintype.ofFinite (Bg.Lattice ⧸ Γ')
  have htransport := period_congr (QuotientAddGroup.mk' Γ)
    ((QuotientAddGroup.mk' Γ').comp e.toAddMonoidHom) E (fun _ => rfl) n β
  have henergy (q : Config (Bg.Lattice ⧸ Γ') n) :=
    periodEnergy_signed (QuotientAddGroup.mk' Γ') e.toAddMonoidHom σ he β q
  constructor
  · have hpartition := htransport.1
    unfold periodPartition at hpartition
    simp only [henergy] at hpartition
    exact hpartition.symm
  · have hlaw := htransport.2
    unfold periodLaw at hlaw
    simp only [henergy] at hlaw
    exact hlaw

end SigmaModel
