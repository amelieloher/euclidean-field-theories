module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.S1011.Chains.Star
import Phi44.Proofs.S1011.Chains.Step

/-! Geometric iteration of the one-step error and the terminal estimate,
paper lines 3506–3513. -/

open Finset MeasureTheory

namespace Phi44.Proofs

/-- The level and the native side of a step name the same field space. -/
public theorem chains_transport_star {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N')
    {F : TorusField N → ℝ} {f : TorusSite N → TorusSite N → ℝ} (hf : IsStarBound F f) :
    ∃ f' : TorusSite N' → TorusSite N' → ℝ, IsStarBound (transportEnergy e F) f' ∧
      starSum f' = starSum f := by
  subst N'
  exact ⟨f, hf, rfl⟩

private noncomputable def chainsGeometric (a : ℕ → ℝ) (i n : ℕ) : ℝ :=
  (∑ j ∈ Ico i n, (1 / 2 : ℝ) ^ (j - i) * a j) + (1 / 2 : ℝ) ^ (n - i)

private theorem chains_geometric_succ (a : ℕ → ℝ) {i n : ℕ} (hi : i < n) :
    chainsGeometric a i n = a i + (1 / 2 : ℝ) * chainsGeometric a (i + 1) n := by
  have he : Ico i n = insert i (Ico (i + 1) n) := by
    ext j
    simp only [mem_Ico, mem_insert]
    omega
  unfold chainsGeometric
  rw [he, sum_insert (by simp)]
  have hp (j : ℕ) (hj : i < j) : (1 / 2 : ℝ) ^ (j - i) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j - (i + 1)) := by
    rw [show j - i = j - (i + 1) + 1 by omega, pow_succ']
  rw [hp n hi, mul_add, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  have hs : (∑ j ∈ Ico (i + 1) n, (1 / 2 : ℝ) ^ (j - i) * a j) =
      ∑ j ∈ Ico (i + 1) n, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (j - (i + 1)) * a j) :=
    sum_congr rfl fun j hj => by rw [hp j (mem_Ico.mp hj).1, mul_assoc]
  rw [hs, add_assoc]

/-- Iteration of (i) and (ii), with the terminal estimate from (H2). -/
public theorem chains_iterate (posterior : ObservationPosterior.Stmt)
    {b Q M k n : ℕ} [NeZero b] [NeZero Q]
    {HA HB : (j : ℕ) → TorusField (levelSide Q b M j) → ℝ}
    (hA : IsChain b Q M k n HA) (hB : IsChain b Q M k n HB)
    (a : ℕ → ℝ) {C CH : ℝ} (hC : 2 * CH ≤ C) (hCH : 0 ≤ CH)
    (hnon : ∀ i, k ≤ i → i < n → 0 ≤ a i)
    (hH : ∀ i, k ≤ i → i < n → Measurable (HA i) ∧ Measurable (HB i))
    (hM : ∀ i, k ≤ i → i ≤ n → ∀ x,
      (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HA i)) +
        ∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HB i) ≤ ENNReal.ofReal CH)
    (hCon : ∀ i, k ≤ i → ∀ hi : i < n, ∀ (F : TorusField (levelSide Q b M i) → ℝ) f,
      IsStarBound F f →
      let PA := condExp b (toStep (hi.trans_le hA.le_depth) (HA i)) (toStep (hi.trans_le hA.le_depth) F)
      let PB := condExp b (toStep (hi.trans_le hA.le_depth) (HB i)) (toStep (hi.trans_le hA.le_depth) F)
      (∃ fA, IsStarBound PA fA) ∧ ∃ fB, IsStarBound PB fB ∧ starSum fB ≤ starSum f / 2)
    (hErr : ∀ i, k ≤ i → ∀ hi : i < n, ∀ (F : TorusField (levelSide Q b M i) → ℝ) f,
      IsStarBound F f →
      |(∫ φ, F φ ∂gibbsLaw (HA i)) -
        ∫ p, condExp b (toStep (hi.trans_le hA.le_depth) (HB i))
          (toStep (hi.trans_le hA.le_depth) F) p ∂gibbsLaw (HA (i + 1))| ≤ C * a i * starSum f) :
    ∀ i, k ≤ i → i ≤ n → ∀ (F : TorusField (levelSide Q b M i) → ℝ) f, IsStarBound F f →
      Integrable F (gibbsLaw (HA i)) ∧ Integrable F (gibbsLaw (HB i)) ∧
      |(∫ φ, F φ ∂gibbsLaw (HA i)) - ∫ φ, F φ ∂gibbsLaw (HB i)| ≤
        C * ((∑ j ∈ Ico i n, (1 / 2 : ℝ) ^ (j - i) * a j) + (1 / 2 : ℝ) ^ (n - i)) * starSum f := by
  have hC₀ : 0 ≤ C := (mul_nonneg two_pos.le hCH).trans hC
  have hAt (i) (hki : k ≤ i) (hin : i ≤ n) (F : TorusField (levelSide Q b M i) → ℝ) f
      (hf : IsStarBound F f) :
      (Integrable F (gibbsLaw (HA i)) ∧ |(∫ φ, F φ ∂gibbsLaw (HA i)) - F 0| ≤ CH * starSum f) ∧
      (Integrable F (gibbsLaw (HB i)) ∧ |(∫ φ, F φ ∂gibbsLaw (HB i)) - F 0| ≤ CH * starSum f) := by
    have := (hA.hasGibbsDensity i hki hin).isProbabilityMeasure
    have := (hB.hasGibbsDensity i hki hin).isProbabilityMeasure
    exact ⟨chains_star_integral (fun x => le_self_add.trans (hM i hki hin x)) hf,
      chains_star_integral (fun x => le_add_self.trans (hM i hki hin x)) hf⟩
  have hG₀ (i) (hki : k ≤ i) : 0 ≤ chainsGeometric a i n :=
    add_nonneg (sum_nonneg fun j hj => mul_nonneg (pow_nonneg (by norm_num) _)
      (hnon j (hki.trans (mem_Ico.mp hj).1) (mem_Ico.mp hj).2)) (pow_nonneg (by norm_num) _)
  have hbound (d : ℕ) (i : ℕ) (hi : n - i = d) (hki : k ≤ i) (hin : i ≤ n)
      (F : TorusField (levelSide Q b M i) → ℝ) f (hf : IsStarBound F f) :
      |(∫ φ, F φ ∂gibbsLaw (HA i)) - ∫ φ, F φ ∂gibbsLaw (HB i)| ≤
        C * chainsGeometric a i n * starSum f := by
    induction d generalizing i with
    | zero =>
      have he : i = n := by omega
      subst i
      obtain ⟨⟨_, hFA⟩, ⟨_, hFB⟩⟩ := hAt n hki hin F f hf
      have hsum : 0 ≤ starSum f := sum_nonneg fun x _ => sum_nonneg fun z _ => hf.2.1 x z
      rw [show (∫ φ, F φ ∂gibbsLaw (HA n)) - (∫ φ, F φ ∂gibbsLaw (HB n)) =
        ((∫ φ, F φ ∂gibbsLaw (HA n)) - F 0) - ((∫ φ, F φ ∂gibbsLaw (HB n)) - F 0) by ring]
      refine (abs_sub _ _).trans ((add_le_add hFA hFB).trans ?_)
      simpa only [chainsGeometric, Ico_self, sum_empty, Nat.sub_self, pow_zero,
        zero_add, mul_one, two_mul, add_mul] using mul_le_mul_of_nonneg_right hC hsum
    | succ d ih =>
      have hil : i < n := by omega
      have hin' : i + 1 ≤ n := hil
      have hki' : k ≤ i + 1 := hki.trans (Nat.le_succ _)
      let PA := condExp b (toStep (hil.trans_le hA.le_depth) (HA i)) (toStep (hil.trans_le hA.le_depth) F)
      let PB := condExp b (toStep (hil.trans_le hA.le_depth) (HB i)) (toStep (hil.trans_le hA.le_depth) F)
      obtain ⟨⟨fA, hfA⟩, fB, hfB, hBsum⟩ := hCon i hki hil F f hf
      obtain ⟨⟨hIFa, _⟩, ⟨hIFb, _⟩⟩ := hAt i hki hin F f hf
      have hPA : Integrable PA (gibbsLaw (HA (i + 1))) := (hAt (i + 1) hki' hin' PA fA hfA).1.1
      have hPB : Integrable PB (gibbsLaw (HA (i + 1))) := (hAt (i + 1) hki' hin' PB fB hfB).1.1
      have htA := chains_tower posterior hA hki hil F (hH i hki hil).1 hf.1.continuous.measurable
        hIFa hfA.1.continuous.measurable
      have hstep := chains_Dstep posterior hA hB hki hil F (hH i hki hil).1 (hH i hki hil).2
        hf.1.continuous.measurable hIFa hIFb hPA hPB hfA.1.continuous.measurable hfB.1.continuous.measurable
      have hError := hErr i hki hil F f hf
      rw [htA, ← integral_sub hPA hPB] at hError
      rw [hstep]
      refine (abs_add_le ..).trans ((add_le_add
        (ih (i + 1) (by omega) hki' hin' PB fB hfB) hError).trans ?_)
      rw [chains_geometric_succ a hil]
      calc
        _ ≤ C * chainsGeometric a (i + 1) n * (starSum f / 2) + C * a i * starSum f :=
          add_le_add_left (mul_le_mul_of_nonneg_left hBsum (mul_nonneg hC₀ (hG₀ (i + 1) hki'))) _
        _ = _ := by ring
  intro i hki hin F f hf
  exact ⟨(hAt i hki hin F f hf).1.1, (hAt i hki hin F f hf).2.1,
    hbound (n - i) i rfl hki hin F f hf⟩

end Phi44.Proofs
