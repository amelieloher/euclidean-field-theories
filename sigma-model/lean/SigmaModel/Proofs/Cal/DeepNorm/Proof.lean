module

public import SigmaModel.Statements.Cal.ProductSteps
public import SigmaModel.Statements.Cal.Bonds
public import SigmaModel.Proofs.Cal.DeepNorm.General

/-!
# `CalDeepNorm`, P2:L5089–5096
The reference experiment is the reverse run from the end, whose bonds are controlled by
`CalBonds` once the depth is logarithmic in the strength. The restart at the level itself, from
the law of the field there, is the experiment again, so `CalScalarRelative` applies to it.
Since the field has unit length, the second moment of the block spin relative to the product is
close to one.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

/-- Restarting at a level from the law of the field at that level gives the experiment. -/
private theorem CalDeepNorm.restart_map {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {r : Rules} {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1)) :
    E.restart i (E.P.map (Run.v i)) = E.P := by
  have hlaw : E.P.map (fun z => (z.v i, z)) = (E.P.map (Run.v i)) ⊗ₘ E.givenV i :=
    hE.2.2.2.2.2.1.2.2.1 i
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have : IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1 i
  have hv : Measurable (Run.v (s := s) (ref := true) i) := by
    unfold Run.v
    fun_prop
  have h := congrArg Measure.snd hlaw
  rw [Measure.snd_compProd] at h
  have hm : Measurable (fun z : Run s true => (z.v i, z)) := hv.prodMk measurable_id
  have h2 : (E.P.map (fun z => (z.v i, z))).snd = E.P :=
    (Measure.map_map measurable_snd hm).trans Measure.map_id
  exact h.symm.trans h2

/-- `CalDeepNorm` from the bond bounds and the relative scalar estimate, P2:L5089–5096. -/
theorem CalDeepNorm.proof_of (bonds : CalBonds.Stmt) (relative : CalScalarRelative.Stmt) :
    CalDeepNorm.Stmt := by
  unfold CalBonds.Stmt at bonds
  unfold CalScalarRelative.Stmt at relative
  unfold CalDeepNorm.Stmt
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and bonds relative)
  rintro r - ⟨⟨H₁, hH₁, bonds⟩, H₂, -, relative⟩
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), fun b₀ Cz hb₀ hCz => ?_⟩
  choose Cb hCb hbonds using bonds
  let Cp : ℝ≥0 → ℝ := fun q => if hq : 1 ≤ q then Cb q hq + 2 else 1
  have hCp : ∀ q ≥ 1, 0 < Cp q := fun q hq => by
    simp only [Cp, dite_eq_left (show 1 ≤ q from hq)]
    linarith [hCb q hq]
  obtain ⟨C, hC, relative⟩ := relative b₀ Cz hb₀ hCz Cp hCp 2 one_le_two
  refine ⟨1, C, one_pos, hC, fun s hs D hH E hE z hz i hdeep x => ?_⟩
  have hH₁s : H₁ ≤ s.H := (le_max_left _ _).trans hH
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hv : Measurable (Run.v (s := s) (ref := true) i) := by
    unfold Run.v
    fun_prop
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  have hb : 1 ≤ D.b i.val :=
    (hH₁.trans hH₁s).trans (hclock.2.2.1 i.val (Nat.lt_succ_iff.mp i.isLt))
  have hbpos : 0 < D.b i.val := one_pos.trans_le hb
  have hg : 0 ≤ spinNoise (D.b i.val) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  -- the bonds at level `i` of the run from the end
  have hbond : ∀ q : ℝ≥0, 1 ≤ q →
      bondLp true i hs E.P q ≤ Cp q * spinNoise (D.b i.val) := by
    intro q hq
    have hlast : Measurable (Run.v (s := s) (ref := true) (Fin.last s.J)) := by
      unfold Run.v
      fun_prop
    have hsupp : Supported (E.P.map (Run.v (Fin.last s.J)))
        (levelSupport D r.t true (Fin.last s.J)) :=
      ⟨inferInstance, hE.2.2.2.2.2.2.2.2.1 (Fin.last s.J)⟩
    have h := (hbonds q hq s hs D hH₁s E hE (Fin.last s.J) _ hsupp).1 i (Fin.le_last i)
    rw [CalDeepNorm.restart_map hE] at h
    have h2 := CalDeepNorm.bondLp_le_two (hs := hs) (Fin.last s.J) E.P q
    have h3 : (1/2 : ℝ)^(s.J - i.val) ≤ spinNoise (D.b i.val) :=
      CalDeepNorm.half_pow_le_spinNoise hbpos (by rw [one_mul] at hdeep; exact hdeep)
    have h4 : (1/2 : ℝ)^((Fin.last s.J).val - i.val) * bondLp true (Fin.last s.J) hs E.P q ≤
        spinNoise (D.b i.val) * 2 := by
      refine mul_le_mul h3 h2 ?_ hg
      exact Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
    simp only [Cp, dite_eq_left hq]
    linarith
  -- the restart at level `i`
  have hstart : ControlledStart E r Cp i (E.P.map (Run.v i)) := by
    refine ⟨⟨inferInstance, hE.2.2.2.2.2.2.2.2.1 i⟩, fun q hq => ?_⟩
    rw [CalDeepNorm.restart_map hE]
    exact hbond q hq
  have hrel := relative s hs D ((le_max_right _ _).trans hH) E hE z hz i _ hstart i le_rfl
  rw [CalDeepNorm.restart_map hE] at hrel
  obtain ⟨hmem, hnorm⟩ := hrel x
  have hd : 0 < calProduct s z i := by
    have hβ : 0 < s.β := by
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hs
      linarith
    exact mul_pos (Real.rpow_pos_of_pos hβ _) (Finset.prod_pos fun k _ => (hz k).1)
  have hmeas : Measurable (fun v : Run s true => (v.v i x : Amb s.n)) := by
    unfold Run.v
    fun_prop
  have hclose := CalDeepNorm.abs_euclidLp_sub_one_le E.P one_le_two
    (f := fun v => (calProduct s z i)⁻¹ • v.X hs i x)
    (g := fun v => (v.v i x : Amb s.n)) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simp) hmem
  have hscale : euclidLp E.P 2 (fun v => (calProduct s z i)⁻¹ • v.X hs i x) =
      euclidLp E.P 2 (fun v => v.X hs i x) / calProduct s z i := by
    have h : eLpNorm (fun v => (calProduct s z i)⁻¹ • v.X hs i x) 2 E.P =
        ‖(calProduct s z i)⁻¹‖ₑ * eLpNorm (fun v => v.X hs i x) 2 E.P :=
      eLpNorm_const_smul (calProduct s z i)⁻¹ (fun v => v.X hs i x) 2 E.P
    unfold euclidLp
    rw [ENNReal.coe_ofNat, h, ENNReal.toReal_mul, toReal_enorm,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_div]
  rw [hscale] at hclose
  exact hclose.trans hnorm

end SigmaModel
