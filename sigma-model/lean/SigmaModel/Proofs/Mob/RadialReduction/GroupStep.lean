module

public import SigmaModel.Proofs.Mob.RadialReduction.UniformPrediction
public import SigmaModel.Proofs.Mob.RadialReduction.GroupBudget

/-! L5194–L5237. Group prediction with rank-uniform analytic budgets. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

open Classical in
/-- Instantiate the group stage with the uniform chart family and bound its
energy by the original tensor rank. -/
theorem uniform_group_step {I : Type} [DecidableEq I] (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C₀ > (0:ℝ), ∀ {n L u d : ℕ} [NeZero L] (_hn : 3 ≤ n)
      (φ : ℝ → ℝ) (_hL : 24576 ≤ L) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (s : Finset I) (_hs : s.card ≤ d) (o : I → Lattice) (B : ℝ)
      (_hB : 0 ≤ B) (_hb : 1 < b (u+1)) (_hbi : 0 < b u) (_hbb : b u ≤ B)
      (_hr : spinRadius 1 (b u) ≤ 1024*spinRadius 1 (b (u+1)))
      (F : GroupState s o (spinRadius 1 (b u)) n B)
      (U E Q Cd acc T : ℝ), 0 ≤ U → 0 ≤ E → 0 ≤ Q → 0 ≤ Cd → 0 ≤ T →
      ∀ (levels : Finset ℕ) (_hu : u ∈ levels) (periods : Set TuplePeriod),
      UniformPrediction n L φ b β p Cd acc d (24^d) levels periods →
      (∀ C ∈ F.1.1, Cd*spinNoise (b u)^2*
        ((spinWindow (o C.2) (groupRadius (fun _ => 1) (spinRadius 1 (b u)) C)).card:ℝ)*
          ((d:ℝ)*B) ≤ U) →
      Cd*(b u)^(-acc)*(1+(d:ℝ)*B)+2*T ≤ E →
      ∀ (z : Lattice → Lattice),
      (∀ t ∈ periods, u < t.k ∧ t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
        (∀ j < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j) ∧ 0 < t.cells.card) →
      (∀ t ∈ periods, ∀ x ∈ t.cells,
        Set.InjOn (fun y => (t.X.per u).proj ((ordinaryGrid φ L).mat *ᵥ z x+y))
          (groupSupport F.1.1 o (spinRadius 1 (b u)))) →
      (∀ t ∈ periods, ∀ y : Lattice, ∀ a : ℕ, 1 ≤ a → a ≤ 24^d →
        ((t.X.spinJoint (n := n) (fun _ => ordinaryGrid φ L) b β u).map Prod.snd)
          {V | ¬spinGood (b (u+1)) 1 (spinRestrict (t.X.per (u+1))
            (spinWindow y (spinOutputRadius a (b (u+1)))) V)}^(p:ℝ)⁻¹ ≤
          ENNReal.ofReal T) →
      (∀ t ∈ periods, ∑ y : t.X.Grp u, ((t.cells.filter fun x =>
        y ∈ (groupSupport F.1.1 o (spinRadius 1 (b u))).image
          (fun y => (t.X.per u).proj ((ordinaryGrid φ L).mat *ᵥ z x+y))).card:ℝ)^2 ≤
        (t.cells.card:ℝ)*Q^2) →
      ∃ G : GroupState s (fun a => (ordinaryGrid φ L).index (o a)) (spinRadius 1 (b (u+1))) n B,
        ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hik : u < t.k) (J : I → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              (groupProduct F
                (fun y => q ⟨u,by omega⟩ ((t.X.per u).proj
                  ((ordinaryGrid φ L).mat *ᵥ z x+y))) J -
              groupProduct G
                (fun y => q ⟨u+1,by omega⟩ ((t.X.per (u+1)).proj (z x+y))) J))
            (C₀*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*Q /
              Real.sqrt t.cells.card + (d:ℝ)*E)) := by
  classical
  obtain ⟨C₀,hC₀,hstage⟩ := uniform_group_stage (I := I) p hp
  refine ⟨C₀,hC₀,?_⟩
  intro n L u d _ hn φ hL b β Ag s hs o B hB hb hbi hbb hr F
    U E Q Cd acc T hU hE hQ hCd hT levels hu periods hpred hUb hEb z
    hperiod hI htail hcount
  obtain ⟨pred,hpred',hdiv⟩ := uniform_group_predictions hpred hu hs F
  have hcard (C : FactorGroup I) (hC : C ∈ F.1.1) : C.1.card ≤ d :=
    (Finset.card_le_card (F.2.1.subset C hC)).trans hs
  have hc : (F.1.1.card:ℝ) ≤ d := by exact_mod_cast (group_card_le F.2.1).trans hs
  have hsum : (∑ C ∈ F.1.1, (C.1.card:ℝ)*B) ≤ (d:ℝ)*B := by
    rw [← Finset.sum_mul,← Nat.cast_sum,group_card_sum F.2.1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB
  have hU' C (hC : C ∈ F.1.1) :
      Cd*spinNoise (b u)^2*
        ((spinWindow (o C.2) (groupRadius (fun _ => 1) (spinRadius 1 (b u)) C)).card:ℝ)*
          ((C.1.card:ℝ)*B) ≤ U := by
    refine le_trans ?_ (hUb C hC)
    gcongr
    exact_mod_cast hcard C hC
  have hE' C (hC : C ∈ F.1.1) :
      Cd*(b u)^(-acc)*(1+(C.1.card:ℝ)*B)+2*T ≤ E := by
    refine le_trans ?_ hEb
    gcongr
    exact_mod_cast hcard C hC
  obtain ⟨G,hG⟩ := hstage (n := n) (L := L) (i := u) hn φ hL b β Ag s o _ B
    hB hb hbi hbb hr F pred hpred' U E Q Cd acc T hU hE hQ hCd hT hU' hE' z periods
    hperiod hI (fun t ht x _ C hC => hdiv t ht C hC _)
    (fun t ht x _ C hC => htail t ht _ _ (by
      have hh := pow_pos (by decide : 0 < (24:ℕ)) C.1.card
      omega) (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) (hcard C hC))) hcount
  refine ⟨G,fun t ht hik J => ⟨(hG t ht hik J).1,(hG t ht hik J).2.trans ?_⟩⟩
  apply ENNReal.ofReal_le_ofReal
  gcongr

end SigmaModel.MobRadialReduction
