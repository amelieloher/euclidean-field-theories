module

public import SigmaModel.Proofs.Step.Exact.Families
public import SigmaModel.Proofs.Step.FormalContraction.DotBounds
import SigmaModel.Proofs.Step.FormalContraction.RelativePoly

/-! The quadratic and quartic output energy coefficients (L1934, L1964). -/

public section

namespace SigmaModel.ExactMatch

open Classical FormalContraction

/-- Homogeneity in the external scalar product letters. -/
@[expose] def OuterHom (d : ℕ) (F : Gram Lattice Lattice) : Prop :=
  ∀ m, MvPowerSeries.coeff m F ≠ 0 →
    degree m = d ∧ ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z)

theorem hom_smul {d : ℕ} {F : Gram Lattice Lattice} (hF : OuterHom d F) (a : ℝ) :
    OuterHom d (a • F) := by
  intro m hm
  apply hF m
  intro h
  exact hm (by simp [h])

theorem hom_gramSum {ι : Type*} {d : ℕ} {F : ι → Gram Lattice Lattice}
    (hF : ∀ i, OuterHom d (F i)) : OuterHom d (gramSum F) := by
  intro m hm
  by_contra hn
  apply hm
  rw [coeff_gramSum]
  exact (tsum_congr fun i => by by_contra he; exact hn (hF i m he)).trans tsum_zero

private theorem hom_mul {d e : ℕ} {F G : Gram Lattice Lattice}
    (hF : OuterHom d F) (hG : OuterHom e G) : OuterHom (d+e) (F*G) := by
  intro m hm
  rw [MvPowerSeries.coeff_mul] at hm
  obtain ⟨p, hp, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h₁ := hF p.1 (left_ne_zero_of_mul hn)
  have h₂ := hG p.2 (right_ne_zero_of_mul hn)
  have hpm := Finset.mem_antidiagonal.mp hp
  rw [← hpm]
  refine ⟨by rw [map_add, h₁.1, h₂.1], ?_⟩
  intro s hs
  have h := Finsupp.mem_support_iff.mp hs
  rw [Finsupp.add_apply] at h
  by_cases hzero : p.1 s = 0
  · exact h₂.2 s (Finsupp.mem_support_iff.mpr (by simpa [hzero] using h))
  · exact h₁.2 s (Finsupp.mem_support_iff.mpr hzero)

theorem hom_letter (Y Z : Lattice) :
    OuterHom 1 (letter (.out Y) (.out Z)) := by
  intro m hm
  have he : m = Finsupp.single s(Leg.out (X := Lattice) Y, Leg.out Z) 1 := by
    by_contra hn
    exact hm (by simp [letter, letterPoly, MvPolynomial.coe_X, MvPowerSeries.coeff_X, hn])
  subst m
  refine ⟨by simp [degree], ?_⟩
  intro s hs
  have he := Finsupp.support_single s(Leg.out (X := Lattice) Y, Leg.out Z)
    (show (1 : ℕ) ≠ 0 by decide)
  rw [he, Finset.mem_singleton] at hs
  exact ⟨Y, Z, hs⟩

theorem hom_dotSeries (f g : Lattice → ℝ) : OuterHom 1 (dotSeries f g) :=
  hom_gramSum fun p => hom_smul (hom_letter p.1 p.2) (f p.1 * g p.2)

private theorem spin_explicit (Y : Lattice) (a : Leg Lattice Lattice) :
    outSpin Y a =
      (if a = .pole then
        1 - (formalG : Formal Lattice Lattice)^2 * PowerSeries.C
          ((1/2 : ℝ) • letter (.out Y) (.out Y)) -
        formalG^4 * PowerSeries.C ((1/8 : ℝ) • letter (.out Y) (.out Y)^2) -
        formalG^6 * PowerSeries.C ((1/16 : ℝ) • letter (.out Y) (.out Y)^3)
      else 0) + if a = .out Y then formalG else 0 := by
  classical
  unfold outSpin formalSqrt
  by_cases ha : a = .pole
  · subst a
    simp [legVec]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, map_mul, map_pow]
    ring
  · by_cases hb : a = .out Y
    · subst a
      simp [legVec]
    · simp [legVec, ha, hb, Pi.single_eq_of_ne]

private theorem spin_two (Y : Lattice) (a : Leg Lattice Lattice) :
    PowerSeries.coeff 2 (outSpin Y a) =
      if a = .pole then -(1/2 : ℝ) • letter (.out Y) (.out Y) else 0 := by
  rw [spin_explicit]
  by_cases ha : a = .pole
  · subst a
    simp [formalG]
  · by_cases hb : a = .out Y
    · subst a
      simp [formalG, PowerSeries.coeff_X]
    · simp [ha, hb]

private theorem spin_odd (j : ℕ) (hj : j = 3 ∨ j = 5)
    (Y : Lattice) (a : Leg Lattice Lattice) : PowerSeries.coeff j (outSpin Y a) = 0 := by
  rw [spin_explicit]
  by_cases ha : a = .pole
  · subst a
    rcases hj with rfl | rfl <;> simp [formalG]
  · by_cases hb : a = .out Y
    · subst a
      rcases hj with rfl | rfl <;> simp [formalG, PowerSeries.coeff_X]
    · simp [ha, hb]

private theorem dual_coeff (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (a : Leg Lattice Lattice) (j : ℕ) :
    PowerSeries.coeff j (I.dual r a) =
      gramSum fun Y => I.rows' r Y • PowerSeries.coeff j (outSpin Y a) := by
  simp [FormalInput.dual, kerVec, coeff_formalSum]

private theorem dual_zero (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (hm : ∑' Y, I.rows' r Y = 0) (a : Leg Lattice Lattice) :
    PowerSeries.coeff 0 (I.dual r a) = 0 := by
  have h (Y : Lattice) (b : Leg Lattice Lattice) :
      PowerSeries.coeff 0 (outSpin Y b) = MvPowerSeries.C (if b = .pole then 1 else 0) := by
    rw [outSpin_zero]
    split_ifs <;> simp
  rw [FormalInput.dual, coeff_kerVec_const _ _ _ _ h]
  split_ifs <;> simp [hm]

private theorem dual_first (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (a : Leg Lattice Lattice) :
    PowerSeries.coeff 1 (I.dual r a) = MvPowerSeries.C (outerCoeff I.rows' r a) := by
  rw [FormalInput.dual, kerVec_outer _ kerOne _ _ outSpin_first, ObsFold.kerMul_one_right]

private theorem row_energy_two (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (hm : ∑' Y, I.rows' r Y = 0) :
    PowerSeries.coeff 2 (formalDot (I.dual r) (I.dual r)) = dotSeries (I.rows' r) (I.rows' r) := by
  rw [dot_coeff_two _ _ (dual_zero I r hm) (dual_zero I r hm)]
  simp only [dual_first]
  ext m
  let f (p : Leg Lattice Lattice × Leg Lattice Lattice) :=
    MvPowerSeries.coeff m (MvPowerSeries.C (outerCoeff I.rows' r p.1) *
      MvPowerSeries.C (outerCoeff I.rows' r p.2) * letter p.1 p.2)
  let e : Lattice × Lattice → Leg Lattice Lattice × Leg Lattice Lattice :=
    fun p => (.out p.1,.out p.2)
  have hi : Function.Injective e := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    simpa [e] using he
  have hf : Function.support f ⊆ Set.range e := by
    rintro ⟨a,b⟩ hp
    change f (a,b) ≠ 0 at hp
    cases a <;> cases b <;> first
      | exact ⟨(_, _), rfl⟩
      | exfalso; apply hp; simp [f, outerCoeff]
  change (∑' p, f p) = _
  rw [← hi.tsum_eq hf]
  apply tsum_congr
  intro p
  simp [e, f, outerCoeff, ← map_mul]

private theorem dual_two (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (a : Leg Lattice Lattice) :
    PowerSeries.coeff 2 (I.dual r a) =
      if a = .pole then gramSum fun Y => I.rows' r Y •
        (-(1/2 : ℝ) • letter (.out Y) (.out Y)) else 0 := by
  rw [dual_coeff]
  by_cases ha : a = .pole <;> simp [ha, spin_two, gramSum_zero]

private theorem dual_odd (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (j : ℕ) (hj : j = 3 ∨ j = 5) (a : Leg Lattice Lattice) :
    PowerSeries.coeff j (I.dual r a) = 0 := by
  rw [dual_coeff]
  simp [spin_odd j hj, gramSum_zero]

private theorem dot_term_coeff (U : FormalVec Lattice Lattice) (j : ℕ)
    (p : Leg Lattice Lattice × Leg Lattice Lattice) :
    PowerSeries.coeff j (U p.1 * U p.2 * PowerSeries.C (letter p.1 p.2)) =
      (∑ q ∈ Finset.antidiagonal j,
        PowerSeries.coeff q.1 (U p.1) * PowerSeries.coeff q.2 (U p.2)) * letter p.1 p.2 := by
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mul]

private theorem row_energy_four (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (hm : ∑' Y, I.rows' r Y = 0) :
    OuterHom 2 (PowerSeries.coeff 4 (formalDot (I.dual r) (I.dual r))) := by
  rw [formalDot, coeff_formalSum]
  apply hom_gramSum
  intro p
  rw [dot_term_coeff, Finset.sum_eq_single (2,2)]
  · obtain ⟨a,b⟩ := p
    simp only [dual_two]
    by_cases ha : a = .pole <;> by_cases hb : b = .pole
    · subst a; subst b
      have hp : OuterHom 1 (gramSum fun Y => I.rows' r Y •
          (-(1/2 : ℝ) • letter (.out Y) (.out Y))) :=
        hom_gramSum fun Y => hom_smul (hom_smul (hom_letter Y Y) _) _
      simpa [letter, letterPoly] using hom_mul hp hp
    all_goals simp [ha, hb, OuterHom]
  · intro q hq hne
    have hsum := Finset.mem_antidiagonal.mp hq
    have hc : q.1 = 0 ∨ q.2 = 0 ∨ q.1 = 3 ∨ q.2 = 3 := by
      rcases q with ⟨x,y⟩
      have hn : ¬ (x = 2 ∧ y = 2) := fun hh => hne (Prod.ext hh.1 hh.2)
      omega
    rcases hc with hh | hh | hh | hh
    · rw [hh, dual_zero I r hm, zero_mul]
    · rw [hh, dual_zero I r hm, mul_zero]
    · rw [hh, dual_odd I r 3 (Or.inl rfl), zero_mul]
    · rw [hh, dual_odd I r 3 (Or.inl rfl), mul_zero]
  · simp

private theorem dual_even_nonpole (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (k : ℕ) (hk : k = 2 ∨ k = 4) (a : Leg Lattice Lattice) (ha : a ≠ .pole) :
    PowerSeries.coeff k (I.dual r a) = 0 := by
  rcases hk with rfl | rfl
  · simp [dual_two, ha]
  · rw [dual_coeff]
    have he (Y : Lattice) : PowerSeries.coeff 4 (outSpin Y a) = 0 := by
      rw [spin_explicit]
      by_cases hb : a = .out Y
      · subst a
        simp [formalG, PowerSeries.coeff_X]
      · simp [ha, hb]
    simp [he, gramSum_zero]

private theorem mixed_energy (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (k : ℕ) (hk : k = 2 ∨ k = 4) (a b : Leg Lattice Lattice) :
    PowerSeries.coeff 1 (I.dual r a) * PowerSeries.coeff k (I.dual r b) * letter a b = 0 := by
  by_cases hb : b = .pole
  · subst b
    rw [dual_first]
    cases a <;> simp [outerCoeff, letter, letterPoly]
  · rw [dual_even_nonpole I r k hk b hb, mul_zero, zero_mul]

private theorem row_energy_odd (I : FormalInput Lattice Lattice) (r : RowOf Lattice)
    (hm : ∑' Y, I.rows' r Y = 0) (j : ℕ) (hj : j ∈ ({0,1,3,5} : Finset ℕ)) :
    PowerSeries.coeff j (formalDot (I.dual r) (I.dual r)) = 0 := by
  rw [formalDot, coeff_formalSum]
  suffices he : ∀ p : Leg Lattice Lattice × Leg Lattice Lattice,
      PowerSeries.coeff j (I.dual r p.1 * I.dual r p.2 *
        PowerSeries.C (letter p.1 p.2)) = 0 by
    simp [he, gramSum_zero]
  intro p
  rw [dot_term_coeff, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hsum := Finset.mem_antidiagonal.mp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  have h : q.1 = 0 ∨ q.2 = 0 ∨ q.1 = 3 ∨ q.2 = 3 ∨
      (q.1 = 1 ∧ (q.2 = 2 ∨ q.2 = 4)) ∨ (q.2 = 1 ∧ (q.1 = 2 ∨ q.1 = 4)) := by omega
  rcases h with h | h | h | h | ⟨h,hk⟩ | ⟨h,hk⟩
  · rw [h, dual_zero I r hm, zero_mul, zero_mul]
  · rw [h, dual_zero I r hm, mul_zero, zero_mul]
  · rw [h, dual_odd I r 3 (Or.inl rfl), zero_mul, zero_mul]
  · rw [h, dual_odd I r 3 (Or.inl rfl), mul_zero, zero_mul]
  · rw [h]
    exact mixed_energy I r _ hk _ _
  · rw [h, mul_comm (PowerSeries.coeff q.1 _) (PowerSeries.coeff 1 _)]
    have hl : letter p.1 p.2 = letter p.2 p.1 := by
      cases p.1 <;> cases p.2 <;> simp [letter, letterPoly, Sym2.eq_swap]
    rw [hl]
    exact mixed_energy I r _ hk _ _

theorem energy_two (I : FormalInput Lattice Lattice) (hm : ∀ r, ∑' Y, I.rows' r Y = 0) :
    I.energyCoef 2 = (1/2 : ℝ) • gramSum fun r =>
      I.bondWeight 0 r • dotSeries (I.rows' r) (I.rows' r) := by
  unfold FormalInput.energyCoef FormalInput.energyAt
  rw [PowerSeries.coeff_smul, coeff_formalSum]
  simp only [PowerSeries.coeff_smul]
  change (1/2 : ℝ) • gramSum (fun r => I.bondWeight 0 r •
    PowerSeries.coeff 2 (formalDot (I.dual r) (I.dual r))) = _
  simp only [row_energy_two I _ (hm _)]

theorem energy_hom (I : FormalInput Lattice Lattice) (hm : ∀ r, ∑' Y, I.rows' r Y = 0) :
    OuterHom 1 (I.energyCoef 2) ∧ OuterHom 2 (I.energyCoef 4) ∧
      ∀ j ∈ ({0,1,3,5} : Finset ℕ), I.energyCoef j = 0 := by
  constructor
  · rw [energy_two I hm]
    exact hom_smul (hom_gramSum fun r => hom_smul (hom_dotSeries _ _) _) _
  constructor
  · unfold FormalInput.energyCoef FormalInput.energyAt
    rw [PowerSeries.coeff_smul, coeff_formalSum]
    simp only [PowerSeries.coeff_smul]
    exact hom_smul (hom_gramSum fun r => hom_smul (row_energy_four I r (hm r)) _) _
  · intro j hj
    unfold FormalInput.energyCoef FormalInput.energyAt
    rw [PowerSeries.coeff_smul, coeff_formalSum]
    simp only [PowerSeries.coeff_smul]
    change (1/2 : ℝ) • gramSum (fun r => I.bondWeight 0 r •
      PowerSeries.coeff j (formalDot (I.dual r) (I.dual r))) = 0
    simp only [row_energy_odd I _ (hm _) j hj, smul_zero, gramSum_zero]

end SigmaModel.ExactMatch
