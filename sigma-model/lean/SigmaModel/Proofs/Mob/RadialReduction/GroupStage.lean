module

public import SigmaModel.Proofs.Mob.RadialReduction.HistoryTransfer
public import SigmaModel.Proofs.Mob.RadialReduction.GroupTelescope

/-! L5192–L5237. One group prediction and deterministic merger, uniformly over periods. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

/-- The periods over which a canonical tuple is to be averaged. -/
structure TuplePeriod where
  X : TorusChain
  k : ℕ
  cells : Finset Lattice

open Classical in
/-- Choose the next separated state uniformly over an arbitrary family of compatible periods.
The analytic budgets are precisely those of the averaged weak divergence. -/
theorem uniform_group_stage {I : Type} [DecidableEq I] (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C₀ > (0:ℝ), ∀ {n L i : ℕ} [NeZero L] (_hn : 3 ≤ n)
      (φ : ℝ → ℝ) (_hL : 24576 ≤ L) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (s : Finset I) (o : I → Lattice) (r : ℕ) (B : ℝ)
      (_hB : 0 ≤ B) (_hb : 1 < b (i+1)) (_hbi : 0 < b i) (_hbb : b i ≤ B)
      (_hr : r ≤ 1024*spinRadius 1 (b (i+1)))
      (F : GroupState s o r n B)
      (pred : ∀ C ∈ F.1.1, LocalPrediction n C.1.card L (groupRadius (fun _ => 1) r C)
        (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (i+1))) (ordinaryGrid φ L) (o C.2) (b i))
      (_hpred : ∀ C (hC : C ∈ F.1.1),
        LocalPrediction.Valid (pred C hC) (b (i+1)) ((C.1.card:ℝ)*B) (F.1.2 C))
      (U E M Cd acc T : ℝ), 0 ≤ U → 0 ≤ E → 0 ≤ M → 0 ≤ Cd → 0 ≤ T →
      (∀ C ∈ F.1.1, Cd*spinNoise (b i)^2*
        ((spinWindow (o C.2) (groupRadius (fun _ => 1) r C)).card:ℝ)*
          ((C.1.card:ℝ)*B) ≤ U) →
      (∀ C ∈ F.1.1, Cd*(b i)^(-acc)*(1+(C.1.card:ℝ)*B)+2*T ≤ E) →
      ∀ (z : Lattice → Lattice) (periods : Set TuplePeriod),
      (∀ t ∈ periods, i < t.k ∧ t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
        (∀ j < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j) ∧ 0 < t.cells.card) →
      (∀ t ∈ periods, ∀ x ∈ t.cells,
        Set.InjOn (fun y => (t.X.per i).proj ((ordinaryGrid φ L).mat *ᵥ z x+y))
          (groupSupport F.1.1 o r)) →
      (∀ t ∈ periods, ∀ x ∈ t.cells, ∀ C (hC : C ∈ F.1.1),
        RadiusFieldTransferAt t.X (fun _ => ordinaryGrid φ L) b β (i := i)
          (spinWindow (o C.2+(ordinaryGrid φ L).mat *ᵥ z x) (groupRadius (fun _ => 1) r C))
          (spinWindow ((ordinaryGrid φ L).index (o C.2+(ordinaryGrid φ L).mat *ᵥ z x))
            (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (i+1))))
          (o C.2+(ordinaryGrid φ L).mat *ᵥ z x) (pred C hC).1 p Cd acc) →
      (∀ t ∈ periods, ∀ x ∈ t.cells, ∀ C ∈ F.1.1,
        ((t.X.spinJoint (n := n) (fun _ => ordinaryGrid φ L) b β i).map Prod.snd)
          {V | ¬spinGood (b (i+1)) 1 (spinRestrict (t.X.per (i+1))
            (spinWindow ((ordinaryGrid φ L).index (o C.2)+z x)
              (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (i+1)))) V)}^(p:ℝ)⁻¹ ≤
          ENNReal.ofReal T) →
      (∀ t ∈ periods, ∑ y : t.X.Grp i, ((t.cells.filter fun x =>
        y ∈ (groupSupport F.1.1 o r).image
          (fun y => (t.X.per i).proj ((ordinaryGrid φ L).mat *ᵥ z x+y))).card:ℝ)^2 ≤
        (t.cells.card:ℝ)*M^2) →
      ∃ G : GroupState s (fun a => (ordinaryGrid φ L).index (o a)) (spinRadius 1 (b (i+1))) n B,
        ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hik : i < t.k) (J : I → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              (groupProduct F
                (fun y => q ⟨i,by omega⟩ ((t.X.per i).proj
                  ((ordinaryGrid φ L).mat *ᵥ z x+y))) J -
              groupProduct G
                (fun y => q ⟨i+1,by omega⟩ ((t.X.per (i+1)).proj (z x+y))) J))
            (C₀*(Real.sqrt ((F.1.1.card:ℝ)*U*(∑ C ∈ F.1.1, (C.1.card:ℝ)*B))*M /
              Real.sqrt t.cells.card + (F.1.1.card:ℝ)*E)) := by
  classical
  obtain ⟨C₀,hC₀,havg⟩ := group_transfer_step (I := I) p hp
  refine ⟨C₀,hC₀,?_⟩
  intro n L i _ hn φ hL b β Ag s o r B hB hb hbi hbb hr F pred hpred
    U E M Cd acc T hU hE hM hCd hT hUb hEb z periods hperiod hI hdiv htail hcount
  obtain ⟨F',G,hF',hG⟩ := next_state (s := s) (o := o) (r := r) (n := n) (L := L)
    (b := b i) (b' := b (i+1)) hB hbi.le hbb φ hL hr F (fun C hC => (pred C hC).2.2)
  refine ⟨G,fun t ht hik J => ?_⟩
  obtain ⟨_,hX,hreg,hcells⟩ := hperiod t ht
  have hX' : t.X.IsCompatible (fun _ => ordinaryGrid φ L) (i+1) :=
    fun j hj => hX j (by omega)
  have hreg' : ∀ j < i+1, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j :=
    fun j hj => hreg j (by omega)
  have hh := havg (n := n) (L := L) (i := i) (X := t.X)
    hn hX' hreg' hB hb hbi F.1.1 F.1.2 pred hpred F' hF'
    t.cells hcells z J U E M Cd acc T hU hE hM hCd hT hUb hEb F.2.2
    (hI t ht) (hdiv t ht) (htail t ht) (hcount t ht)
  have hm := averaged_group_measurable (t.X.per i) (t.X.per (i+1))
    F.1.1 F.1.2 F' t.cells (fun x => (ordinaryGrid φ L).mat *ᵥ z x) z J
  have hpull := history_lp_of_joint (β := β) hn hik hX hreg hm hh
  convert hpull using 1
  funext q
  apply congrArg ((t.cells.card:ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro x hx
  rw [hG]
  rfl

end SigmaModel.MobRadialReduction
