module

public import SigmaModel.Proofs.Mob.RadialReduction.ReferencePrefix
public import SigmaModel.Proofs.Mob.RadialReduction.Admission

/-! L5188–L5191. Admission and margin for the shorter reference rectangle. -/

public section

namespace SigmaModel.MobRadialReduction

private theorem square_long_congr {a b a' b' : ℕ} [NeZero a] [NeZero b]
    [NeZero a'] [NeZero b'] {C : ℝ} (ha : a = a') (hb : b = b')
    (h : (Periods.square a' b').Long C) : (Periods.square a b).Long C := by
  subst a' b'
  exact h

theorem prefix_admission {n L i k : ℕ} [NeZero L] {φ : ℝ → ℝ} {s : StepScales n}
    {A B B' Pper : ℝ} (hik : i ≤ k) (t w : ℕ) [NeZero t] [NeZero w]
    (had : (rectChain (towerSide L t k) (towerSide L w k)).IsAdmitted
      (fun _ => ordinaryGrid φ L) s A k)
    (hwindow : MobRectWindow L s.N k (towerSide L t k 0) (towerSide L w k 0) B Pper)
    (hmargin : LocMargin L s.N i (towerSide L t k 0) (towerSide L w k 0) B' Pper) :
    let t' := L^(k-i)*t
    let w' := L^(k-i)*w
    letI : NeZero t' := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne t)⟩
    letI : NeZero w' := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne w)⟩
    (rectChain (towerSide L t' i) (towerSide L w' i)).IsAdmitted
      (fun _ => ordinaryGrid φ L) s A i ∧
    MobRectWindow L s.N i (towerSide L t' i 0) (towerSide L w' i 0) B' Pper := by
  intro t' w'
  refine ⟨⟨hik.trans had.le,?_,?_⟩,?_⟩
  · exact rectChain_isCompatible φ L _ _ i (fun _ hu => towerSide_eq_mul L t' hu)
      (fun _ hu => towerSide_eq_mul L w' hu)
  · intro u hu
    change (Periods.square (towerSide L t' i u) (towerSide L w' i u)).Long (A*s.M u)
    have hh := had.long u (hu.trans hik)
    change (Periods.square (towerSide L t k u) (towerSide L w k u)).Long (A*s.M u) at hh
    exact square_long_congr (towerSide_prefix_eq L t hu hik) (towerSide_prefix_eq L w hu hik) hh
  · rw [show towerSide L t' i 0 = towerSide L t k 0 from
      towerSide_prefix_eq L t (Nat.zero_le _) hik,
      show towerSide L w' i 0 = towerSide L w k 0 from
      towerSide_prefix_eq L w (Nat.zero_le _) hik]
    exact MobRectWindow.prefix (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) hik hwindow hmargin

end SigmaModel.MobRadialReduction
