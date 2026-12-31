module

public import Phi44.Proofs.S1011.Cum.MomentReadout
public import Phi44.Proofs.S1011.Cum.PrimeEnergy

/-!
# The fourth-cumulant readout for the matched tuned tori

The fields at the fine site zero are read in their native laws
at paper lines 3750–3754.
-/

public section

open MeasureTheory

namespace Phi44.Proofs.Cum

theorem primeEnergy_integral_site_zero {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (M m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ) :
    (Integrable (fun φ => f (φ 0)) (gibbsLaw (primeEnergy T M m)) ↔
      Integrable (fun φ => f (φ 0)) (T.law (M - 1) (m - 1))) ∧
    (∫ φ, f (φ 0) ∂gibbsLaw (primeEnergy T M m)) =
      ∫ φ, f (φ 0) ∂T.law (M - 1) (m - 1) := by
  have move {N P : ℕ} [NeZero N] [NeZero P] (e : N = P) :
      transportEnergy e (fun φ : TorusField N => f (φ 0)) = fun φ => f (φ 0) := by
    subst P
    rfl
  let R (F : TorusField (levelSide D.Q D.b M m) → ℝ) :=
    (Integrable F (gibbsLaw (primeEnergy T M m)) ↔
      Integrable (fun φ => f (φ 0)) (T.law (M - 1) (m - 1))) ∧
    (∫ φ, F φ ∂gibbsLaw (primeEnergy T M m)) = ∫ φ, f (φ 0) ∂T.law (M - 1) (m - 1)
  exact (congrArg R (move (prime_side_eq D.Q D.b M m hm))).mp
    (primeEnergy_integral T M m hm (fun φ => f (φ 0)))

theorem tuned_cumulant_readout {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (M m : ℕ) (hm : 1 ≤ m)
    [IsProbabilityMeasure (T.law M m)] [IsProbabilityMeasure (T.law (M - 1) (m - 1))]
    {r K A L : ℝ}
    (hU4 : Integrable (fun φ => φ 0 ^ 4) (T.law M m))
    (hU2 : Integrable (fun φ => φ 0 ^ 2) (T.law M m))
    (hV4 : Integrable (fun φ => φ 0 ^ 4) (T.law (M - 1) (m - 1)))
    (hV2 : Integrable (fun φ => φ 0 ^ 2) (T.law (M - 1) (m - 1)))
    (hg : 0 ≤ T.coup M m) (hg₁ : T.coup M m ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hK : 0 ≤ K) :
    let C := refCov D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)
    |∫ φ, wickProduct C 2 (fun _ => 0) φ ∂T.law M m| ≤ K * T.coup M m →
    |(∫ φ, φ 0 ^ 2 ∂T.law M m) - ∫ φ, φ 0 ^ 2 ∂gibbsLaw (primeEnergy T M m)| ≤
      K * (T.coup M m ^ 2 + r) →
    |(∫ φ, wickProduct C 4 (fun _ => 0) φ ∂T.law M m) -
      (∫ φ, wickProduct C 4 (fun _ => 0) φ ∂gibbsLaw (primeEnergy T M m)) + L| ≤
      A * (T.coup M m ^ 3 + r) →
    |cum4 (T.law M m) (fun φ => φ 0) - cum4 (T.law (M - 1) (m - 1)) (fun φ => φ 0) + L| ≤
      (A + 15 * K ^ 2) * (T.coup M m ^ 3 + r) := by
  intro C hwick hrough hcompare
  let v := C 0 0
  have hwick' : |(∫ φ, φ 0 ^ 2 ∂T.law M m) - v| ≤ K * T.coup M m := by
    have hw (φ : TorusField (D.levSide M m)) : wickProduct C 2 (fun _ => 0) φ = φ 0 ^ 2 - v := by
      exact (wickProduct_two (fun x y => C x y) (fun _ => 0) φ).trans (by rw [pow_two])
    simp_rw [hw] at hwick
    rwa [integral_sub hU2 (integrable_const v), integral_const, probReal_univ, one_smul] at hwick
  rw [(primeEnergy_integral_site_zero T M m hm (fun u => u ^ 2)).2] at hrough
  have hw (φ : TorusField (D.levSide M m)) :
      wickProduct C 4 (fun _ => 0) φ = φ 0 ^ 4 - 6 * v * φ 0 ^ 2 + 3 * v ^ 2 :=
    wickProduct_four_diagonal (fun x y => C x y) 0 φ
  have hw' (φ : TorusField (levelSide D.Q D.b M m)) :
      wickProduct C 4 (fun _ => 0) φ = φ 0 ^ 4 - 6 * v * φ 0 ^ 2 + 3 * v ^ 2 := hw φ
  simp_rw [hw, hw'] at hcompare
  rw [(primeEnergy_integral_site_zero T M m hm
    (fun u => u ^ 4 - 6 * v * u ^ 2 + 3 * v ^ 2)).2] at hcompare
  exact cumulant_comparison_from_wick _ _ _ _ hU4 hU2 hV4 hV2 hg hg₁ hr hr₁ hK hwick' hrough hcompare

end Phi44.Proofs.Cum
