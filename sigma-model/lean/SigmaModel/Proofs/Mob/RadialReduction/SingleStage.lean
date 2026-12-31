module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupStage
public import SigmaModel.Proofs.Mob.RadialReduction.ShrinkTelescope

/-! L5220–L5237. The canonical one-window step on all later histories. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

open Classical in
/-- After the groups have merged, use the smaller output test directly.
The same test is read on every period. -/
theorem uniform_single_stage (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C₀ > (0:ℝ), ∀ {n l L i r R' : ℕ} [NeZero L] (_hn : 3 ≤ n)
      (φ : ℝ → ℝ) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (o : Lattice) (B : ℝ) (_hB : 0 ≤ B) (_hb : 1 < b (i+1))
      (_hbi : 0 < b i) (_hbb : b i ≤ B)
      (F : LocalTest (spinWindow o r) n l 1 B)
      (P : LocalPrediction n l L r R' (ordinaryGrid φ L) o (b i))
      (_hpred : LocalPrediction.Valid P (b (i+1)) B F)
      (Cd acc T Q : ℝ), 0 ≤ Cd → 0 ≤ T → 0 ≤ Q →
      ∀ (z : Lattice → Lattice) (periods : Set TuplePeriod),
      (∀ t ∈ periods, i < t.k ∧ t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
        (∀ j < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j) ∧ 0 < t.cells.card) →
      (∀ t ∈ periods, ∀ x ∈ t.cells,
        Set.InjOn (fun y => (t.X.per i).proj ((ordinaryGrid φ L).mat *ᵥ z x+y))
          (spinWindow o r)) →
      (∀ t ∈ periods, ∀ x ∈ t.cells,
        RadiusFieldTransferAt t.X (fun _ => ordinaryGrid φ L) b β (i := i)
          (spinWindow (o+(ordinaryGrid φ L).mat *ᵥ z x) r)
          (spinWindow ((ordinaryGrid φ L).index (o+(ordinaryGrid φ L).mat *ᵥ z x)) R')
          (o+(ordinaryGrid φ L).mat *ᵥ z x) P.1 p Cd acc) →
      (∀ t ∈ periods, ∀ x ∈ t.cells,
        ((t.X.spinJoint (n := n) (fun _ => ordinaryGrid φ L) b β i).map Prod.snd)
          {V | ¬spinGood (b (i+1)) 1 (spinRestrict (t.X.per (i+1))
            (spinWindow ((ordinaryGrid φ L).index o+z x) R') V)}^(p:ℝ)⁻¹ ≤
          ENNReal.ofReal T) →
      (∀ t ∈ periods, ∑ y : t.X.Grp i, ((t.cells.filter fun x =>
        y ∈ (spinWindow o (6*r)).image
          (fun y => (t.X.per i).proj ((ordinaryGrid φ L).mat *ᵥ z x+y))).card:ℝ)^2 ≤
        (t.cells.card:ℝ)*Q^2) →
      ∃ G : LocalTest (spinWindow ((ordinaryGrid φ L).index o) R') n l 1 B,
        ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hik : i < t.k) (J : Fin l → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              (F.test (fun y => q ⟨i,by omega⟩ ((t.X.per i).proj
                  ((ordinaryGrid φ L).mat *ᵥ z x+y.1))) J -
              G.test (fun y => q ⟨i+1,by omega⟩ ((t.X.per (i+1)).proj (z x+y.1))) J))
            (C₀*(Real.sqrt ((Cd*spinNoise (b i)^2*(spinWindow o r).card*B)*B)*Q /
              Real.sqrt t.cells.card + (Cd*(b i)^(-acc)*(1+B)+2*T))) := by
  classical
  obtain ⟨C₀,hC₀,havg⟩ := single_transfer_step p hp
  refine ⟨C₀,hC₀,?_⟩
  intro n l L i r R' _ hn φ b β Ag o B hB hb hbi hbb F P hpred
    Cd acc T Q hCd hT hQ z periods hperiod hI hdiv htail hcount
  let G : LocalTest (spinWindow ((ordinaryGrid φ L).index o) R') n l 1 B :=
    ⟨P.2.2.test,P.2.2.smooth,P.2.2.equivariant,P.2.2.bound,fun q y =>
      (P.2.2.derivative q y).trans (ENNReal.ofReal_le_ofReal hbb)⟩
  refine ⟨G,fun t ht hik J => ?_⟩
  obtain ⟨_,hX,hreg,hcells⟩ := hperiod t ht
  have hX' : t.X.IsCompatible (fun _ => ordinaryGrid φ L) (i+1) :=
    fun j hj => hX j (by omega)
  have hreg' : ∀ j < i+1, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j :=
    fun j hj => hreg j (by omega)
  have hh := havg (L := L) (i := i) (X := t.X) hn hX' hreg' o B hB hb hbi F P hpred
    t.cells hcells z J Cd acc T Q hCd hT hQ (hI t ht) (hdiv t ht) (htail t ht) (hcount t ht)
  let f := fun q : Config (t.X.Grp i) n × Config (t.X.Grp (i+1)) n =>
    (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
      (local_read (t.X.per i) F ((ordinaryGrid φ L).mat *ᵥ z x) J (ambientConfig q.1) -
        local_read (t.X.per (i+1)) P.2.2 (z x) J (ambientConfig q.2))
  have hm : StronglyMeasurable f := by
    apply StronglyMeasurable.const_mul
    refine Finset.stronglyMeasurable_fun_sum _ fun x _ => ?_
    apply StronglyMeasurable.sub
    · exact (SpinPredictionBounds.continuous_config
        (local_read_smooth (t.X.per i) F ((ordinaryGrid φ L).mat *ᵥ z x) J)).stronglyMeasurable
        |>.comp_measurable measurable_fst
    · exact (SpinPredictionBounds.continuous_config
        (local_read_smooth (t.X.per (i+1)) P.2.2 (z x) J)).stronglyMeasurable
        |>.comp_measurable measurable_snd
  exact history_lp_of_joint (β := β) hn hik hX hreg hm hh

end SigmaModel.MobRadialReduction
