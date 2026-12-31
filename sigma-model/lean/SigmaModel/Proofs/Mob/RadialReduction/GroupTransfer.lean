module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupTests
public import SigmaModel.Proofs.Mob.RadialReduction.ShiftedTransfer
public import SigmaModel.Proofs.Mob.RadialReduction.History

/-!
# One observation step for separated tensor groups
L5196–L5218 and L5222–L5236. The deterministic output test is selected
before the period. The enlarged scalar transfer supplies the averaged step
on each compatible period.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

noncomputable section

/-- A local prediction with its auxiliary chart. -/
abbrev LocalPrediction (n l L r R' : ℕ) [NeZero L]
    (g : StepGrid) (o : Lattice) (b : ℝ) :=
  SpinAuxiliary L r n × (spinWindow (g.index o) R' ×
    LocalTest (spinWindow (g.index o) R') n l 1 b)

open Classical in
/-- The geometric and analytic conditions for the local prediction. -/
@[expose] def LocalPrediction.Valid {n l L r R' : ℕ} [NeZero L]
    {g : StepGrid} {o : Lattice} {b : ℝ}
    (P : LocalPrediction n l L r R' g o b) (b' m : ℝ)
    (F : LocalTest (spinWindow o r) n l 1 m) : Prop :=
  (∀ y : (spinAux L r).Grp 1,
    g.index o + ((spinAux L r).per 1).lift y ∈ spinWindow (g.index o) R') ∧
  0 ≤ spinNoise P.1.b ∧ 0 < P.1.σ ∧ spinNoise P.1.b * (2*P.1.σ^20) < 1 ∧
  ∀ q : Config (spinWindow (g.index o) R') n, P.2.2.test (ambientConfig q) =
    if spinGood b' 3 q then
      spinChordCutoff (descendingCutoff 1 2) b' (ambientConfig q) • P.1.predictOn g o P.2.1 F.test q
    else 0

open Classical in
/-- Apply the enlarged transfer to each translated group and average one step.
The field and error bounds may be replaced by common larger budgets. -/
theorem group_transfer_step {I : Type} [DecidableEq I] (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {n L i : ℕ} [NeZero L] (_hn : 3 ≤ n)
      {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
      (_hX : X.IsCompatible g (i+1)) (_hr : ∀ j < i+1, (g j).IsRegular Ag ∧ 0 < b j)
      {o : I → Lattice} {r : ℕ} {B : ℝ} (_hB : 0 ≤ B)
      (_hb : 1 < b (i+1)) (_hbi : 0 < b i)
      (A : Finset (FactorGroup I)) (F : GroupTests o r n B)
      (pred : ∀ C ∈ A, LocalPrediction n C.1.card L (groupRadius (fun _ => 1) r C)
        (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (i+1))) (g i) (o C.2) (b i))
      (_hpred : ∀ C (hC : C ∈ A),
        LocalPrediction.Valid (pred C hC) (b (i+1)) ((C.1.card:ℝ)*B) (F C))
      (F' : GroupTests (fun a => (g i).index (o a)) (spinRadius 1 (b (i+1))) n B)
      (_hF' : ∀ C (hC : C ∈ A) (q : Lattice → Amb n) (J : I → Fin n),
        groupValue F' C q J =
          (pred C hC).2.2.test (fun y => q y.1) (fun j => J (slotEnum C.1 j).1))
      (s : Finset Lattice), 0 < s.card →
      ∀ (z : Lattice → Lattice) (J : I → Fin n) (U E M Cd accuracy T : ℝ),
      0 ≤ U → 0 ≤ E → 0 ≤ M → 0 ≤ Cd → 0 ≤ T →
      (∀ C ∈ A, Cd*spinNoise (b i)^2*
        ((spinWindow (o C.2) (groupRadius (fun _ => 1) r C)).card:ℝ)*
          ((C.1.card:ℝ)*B) ≤ U) →
      (∀ C ∈ A, Cd*(b i)^(-accuracy)*(1+(C.1.card:ℝ)*B)+2*T ≤ E) →
      (∀ C ∈ A, ∀ D ∈ A, C ≠ D → o D.2 ∉ spinWindow (o C.2)
        (10*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D))) →
      (∀ x ∈ s, Set.InjOn (fun y => (X.per i).proj ((g i).mat *ᵥ z x+y))
        (groupSupport A o r)) →
      (∀ x ∈ s, ∀ C (hC : C ∈ A),
        RadiusFieldTransferAt X g b β (i := i)
          (spinWindow (o C.2+(g i).mat *ᵥ z x) (groupRadius (fun _ => 1) r C))
          (spinWindow ((g i).index (o C.2+(g i).mat *ᵥ z x))
            (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (i+1))))
          (o C.2+(g i).mat *ᵥ z x) (pred C hC).1 p Cd accuracy) →
      (∀ x ∈ s, ∀ C ∈ A,
        ((X.spinJoint (n := n) g b β i).map Prod.snd)
          {V | ¬spinGood (b (i+1)) 1 (spinRestrict (X.per (i+1))
            (spinWindow ((g i).index (o C.2)+z x)
              (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (i+1)))) V)}^(p:ℝ)⁻¹ ≤
          ENNReal.ofReal T) →
      (∑ y : X.Grp i, ((s.filter fun x => y ∈ (groupSupport A o r).image
        (fun y => (X.per i).proj ((g i).mat *ᵥ z x+y))).card:ℝ)^2 ≤ (s.card:ℝ)*M^2) →
      eLpNorm (fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
        (s.card:ℝ)⁻¹ * ∑ x ∈ s,
          ((∏ C ∈ A, coordinate_read (X.per i) F C ((g i).mat *ᵥ z x) J
            (ambientConfig q.1)) -
          ∏ C ∈ A, coordinate_read (X.per (i+1)) F' C (z x) J (ambientConfig q.2)))
        (p:ℝ≥0∞) (X.spinJoint g b β i) ≤ ENNReal.ofReal
          (C₀*(Real.sqrt ((A.card:ℝ)*U*(∑ C ∈ A, (C.1.card:ℝ)*B))*M /
            Real.sqrt s.card + (A.card:ℝ)*E)) := by
  classical
  obtain ⟨C₀,hC₀,havg⟩ := average_group_step (I := I) p hp
  refine ⟨C₀,hC₀,?_⟩
  intro n L i _ hn X g b β Ag hX hr o r B hB hb hbi A F pred hpred F' hF'
    s hs z J U E M Cd acc T hU hE hM hCd hT hUb hEb hsep hI hdiv htail hcount
  let μ := X.spinJoint (n := n) g b β i
  let : IsProbabilityMeasure μ := SpinErrorFieldsBounds.joint_probability hn hX hr
  apply havg hB (X.per i) (X.per (i+1)) A F F' μ (X.locBelow g b β i)
    (spin_joint_fubini hn hX hr) s hs (fun x => (g i).mat *ᵥ z x) z J U E M
    hU hE hM hsep hI
  · intro x hx C hC
    let P := pred C hC
    obtain ⟨hgeom,hnoise,hσ,hsmall,hformula⟩ := hpred C hC
    obtain ⟨u,err,hu,he,hw,hf⟩ := shifted_transfer ((hr i (by omega)).1.lawful)
      P.1 (o C.2) (z x) P.2.1 (by positivity) hbi.le (F C) P.2.2 hformula
      hgeom p ((by norm_num : (1:ℝ≥0) ≤ 2).trans hp) hCd hT hb hbi
      hnoise hσ hsmall (hdiv x hx C hC) (htail x hx C hC)
      (fun j => J (slotEnum C.1 j).1)
    refine ⟨u,err,hu,⟨he.1,he.2.trans (ENNReal.ofReal_le_ofReal (hEb C hC))⟩,?_,?_⟩
    · intro v
      have hval := hF' C hC (fun y => (v ((X.per (i+1)).proj (z x+y)) : Amb n)) J
      unfold groupValue at hval
      simp only [coordinate_read, ambientConfig]
      rw [hval]
      simpa only [add_comm] using hw v
    · intro q y
      let S := (spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C)).image
        (fun y => (X.per i).proj ((g i).mat *ᵥ z x+y))
      by_cases hy : y ∈ S
      · rw [ite_eq_left hy]
        exact (hf q.1 q.2 y).2.trans (hUb C hC)
      · rw [ite_eq_right hy]
        have hno : y ∉ (spinWindow (o C.2+(g i).mat *ᵥ z x)
            (6*groupRadius (fun _ => 1) r C)).image (X.per i).proj := by
          intro he
          apply hy
          obtain ⟨v,hv,hve⟩ := Finset.mem_image.mp he
          let w := (windowShift (o C.2) ((g i).mat *ᵥ z x)
            (6*groupRadius (fun _ => 1) r C)).symm ⟨v,hv⟩
          refine Finset.mem_image.mpr ⟨w.1,w.2,?_⟩
          simp only [w,windowShift_symm_val]
          rw [show (g i).mat *ᵥ z x + (v-(g i).mat *ᵥ z x) = v by abel,hve]
        rw [(hf q.1 q.2 y).1 hno,norm_zero]
  · exact hcount

end

end SigmaModel.MobRadialReduction


