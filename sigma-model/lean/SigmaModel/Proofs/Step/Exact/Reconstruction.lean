module

public import SigmaModel.Proofs.Step.Exact.Families
import SigmaModel.Proofs.Step.FormalContraction.FamilyBounds

/-! Coefficient reconstruction after square averaging (L1070–L1072, L1964–L1968). -/

public section

namespace SigmaModel.ExactMatch

open Classical

private noncomputable def pairEquiv (γ : Bool × Bool × Bool) (h : ℕ) :
    Pairs h ≃ Pairs h :=
  let γ' := Classical.choose (sqMap_leftInverse γ)
  let hγ := Classical.choose_spec (sqMap_leftInverse γ)
  ⟨mapPairs γ, mapPairs γ',
    fun _ => funext fun _ => Prod.ext (hγ.1 _) (hγ.1 _),
    fun _ => funext fun _ => Prod.ext (hγ.2 _) (hγ.2 _)⟩

private theorem fiber_sum (F : Gram Lattice Lattice) (h : ℕ) (m : Monomial)
    (hout : MvPowerSeries.coeff m F ≠ 0 →
      ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z)) :
    (∑' r : Pairs h, coefFamily h F r * (if pairMonomial r = m then 1 else 0)) =
      if degree m = h then MvPowerSeries.coeff m F else 0 := by
  let S := (pair_fiber_finite h m).toFinset
  rw [tsum_eq_sum (s := S)]
  · have he (r : Pairs h) (hr : r ∈ S) :
        coefFamily h F r * (if pairMonomial r = m then 1 else 0) =
          MvPowerSeries.coeff m F / (S.card : ℝ) := by
      have hpm : pairMonomial r = m :=
        ((pair_fiber_finite h m).mem_toFinset (a := r)).mp hr
      rw [ite_eq_left hpm, mul_one, coefFamily, hpm,
        Set.ncard_eq_toFinset_card _ (pair_fiber_finite h m)]
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
    by_cases hS : S.Nonempty
    · obtain ⟨r, hr⟩ := hS
      have hpm : pairMonomial r = m :=
        ((pair_fiber_finite h m).mem_toFinset (a := r)).mp hr
      have hm : degree m = h := hpm ▸ degree_pair h r
      have hn : (S.card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr ⟨r,hr⟩
      rw [ite_eq_left hm]
      field_simp
    · have hz : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
      by_cases hd : degree m = h
      · have hf : MvPowerSeries.coeff m F = 0 := by
          by_contra hf
          obtain ⟨r, hr⟩ := pair_fiber_nonempty hd (hout hf)
          exact hS ⟨r, (Set.Finite.mem_toFinset _).mpr hr⟩
        simp [hz, hd, hf]
      · simp [hz, hd]
  · intro r hr
    have hn : pairMonomial r ≠ m := fun he => hr ((Set.Finite.mem_toFinset _).mpr he)
    simp [hn]

private theorem pure_summable (F : Gram Lattice Lattice) (h : ℕ) (m : Monomial) :
    Summable (fun r : Pairs h => coefFamily h F r * (if pairMonomial r = m then 1 else 0)) := by
  apply summable_of_ne_finset_zero (s := (pair_fiber_finite h m).toFinset)
  intro r hr
  have hn : pairMonomial r ≠ m := fun he => hr ((Set.Finite.mem_toFinset _).mpr he)
  simp [hn]

private theorem sum_moved (F : Gram Lattice Lattice) (h : ℕ) (m : Monomial)
    (γ : Bool × Bool × Bool) (hF : Gram.IsMoved (symMap γ) F F) :
    let f := fun r : Pairs h => coefFamily h F r *
      (if pairMonomial (mapPairs γ r) = m then 1 else 0)
    Summable f ∧ (∑' r, f r) =
      ∑' r : Pairs h, coefFamily h F r * (if pairMonomial r = m then 1 else 0) := by
  let f := fun r : Pairs h => coefFamily h F r *
    (if pairMonomial r = m then (1 : ℝ) else 0)
  let e := pairEquiv γ h
  have he (r : Pairs h) : coefFamily h F r *
      (if pairMonomial (mapPairs γ r) = m then 1 else 0) = f (e r) := by
    simp only [f, e, pairEquiv, Equiv.coe_fn_mk, coefFamily_map hF]
  exact ⟨((e.summable_iff.mpr (pure_summable F h m)).congr fun r => (he r).symm),
    (tsum_congr he).trans (e.tsum_eq f)⟩

/-- Recover one homogeneous component, provided its affine compensation sums to zero. -/
theorem polySeries_reconstruct (F : Gram Lattice Lattice) (h : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (hs : sym.Nonempty)
    (hF : ∀ γ ∈ sym, Gram.IsMoved (symMap γ) F F)
    (hout : ∀ m, MvPowerSeries.coeff m F ≠ 0 →
      ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z))
    (haff : h = 1 → HasSum (fun r : Pairs h => coefFamily h F r *
      (∑ i, dispInner (r i).1 (r i).2)) 0) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries sym (coefFamily h F)) =
      if degree m = h then MvPowerSeries.coeff m F else 0 := by
  let f (γ : Bool × Bool × Bool) (r : Pairs h) :=
    coefFamily h F r * (if pairMonomial (mapPairs γ r) = m then (1 : ℝ) else 0)
  let S : Gram Lattice Lattice := (1 / 4 : ℝ) • ∑ i : Fin 2,
    (letter (.out (unitStep i)) (.out (unitStep i)) +
      letter (.out (-unitStep i)) (.out (-unitStep i)))
  let q := fun r : Pairs h => if h = 1 then
    coefFamily h F r * (∑ i, dispInner (r i).1 (r i).2) * MvPowerSeries.coeff m S else 0
  have hq : HasSum q 0 := by
    by_cases hh : h = 1
    · simpa only [q, ite_eq_left hh, zero_mul] using (haff hh).mul_right (MvPowerSeries.coeff m S)
    · simp [q, hh]
  have hsum : ∀ γ ∈ sym, Summable (f γ) := fun γ hγ => (sum_moved F h m γ (hF γ hγ)).1
  have hcoeff (r : Pairs h) :
      MvPowerSeries.coeff m (coefFamily h F r •
      (((sym.card : ℝ)⁻¹) • (∑ γ ∈ sym, ∏ i,
        letter (.out (toLattice (sqMap γ (r i).1))) (.out (toLattice (sqMap γ (r i).2)))) -
        if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • S else 0)) =
      (sym.card : ℝ)⁻¹ * (∑ γ ∈ sym, f γ r) - q r := by
    have hp (γ : Bool × Bool × Bool) :
        MvPowerSeries.coeff m (∏ i, letter
          (.out (toLattice (sqMap γ (r i).1)))
          (.out (toLattice (sqMap γ (r i).2))) : Gram Lattice Lattice) =
          if pairMonomial (mapPairs γ r) = m then 1 else 0 :=
      coeff_pair_prod h (mapPairs γ r) m
    simp only [MvPowerSeries.coeff_smul, map_sub, map_sum, hp, mul_sub, f, q]
    by_cases hh : h = 1
    · simp only [hh, ite_true, MvPowerSeries.coeff_smul]
      rw [← Finset.mul_sum]
      ring
    · simp only [hh, ite_false, map_zero, mul_zero, sub_zero]
      rw [← Finset.mul_sum]
      ring
  change (∑' r : Pairs h, MvPowerSeries.coeff m (coefFamily h F r •
    (((sym.card : ℝ)⁻¹) • (∑ γ ∈ sym, ∏ i,
      letter (.out (toLattice (sqMap γ (r i).1))) (.out (toLattice (sqMap γ (r i).2)))) -
      if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • S else 0))) = _
  rw [tsum_congr hcoeff]
  rw [((summable_sum (s := sym) hsum).mul_left _).tsum_sub hq.summable, hq.tsum_eq,
    sub_zero, tsum_mul_left, Summable.tsum_finsetSum hsum]
  have he (γ : Bool × Bool × Bool) (hγ : γ ∈ sym) :
      ∑' r, f γ r = if degree m = h then MvPowerSeries.coeff m F else 0 := by
    rw [(sum_moved F h m γ (hF γ hγ)).2, fiber_sum F h m (hout m)]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hn : (sym.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  rw [inv_mul_cancel₀ hn, one_mul]

end SigmaModel.ExactMatch
