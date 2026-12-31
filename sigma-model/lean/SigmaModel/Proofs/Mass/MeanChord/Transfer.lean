module

public import SigmaModel.Proofs.Mass.MeanChord.Geometry
public import SigmaModel.Proofs.Mass.Sides.Transfer

/-! Transfer the two mean cells together, including signed displacements and
seams, as in L6269. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MassMeanChord

/-- The two signed corners can be translated into the nonnegative quadrant. -/
private theorem shift_coordinates {R : ℕ} (u v : ℤ) (ℓ : ℕ) (o : Site R R) :
    let a : Site R R := ((((-u).toNat * ℓ : ℕ) : ZMod R),
      (((-v).toNat * ℓ : ℕ) : ZMod R))
    let b : Site R R := (((u.toNat * ℓ : ℕ) : ZMod R), ((v.toNat * ℓ : ℕ) : ZMod R))
    a + (o - a) = o ∧
      b + (o - a) = o + (((u * (ℓ : ℤ) : ℤ) : ZMod R),
        ((v * (ℓ : ℤ) : ℤ) : ZMod R)) := by
  dsimp only
  constructor
  · abel
  · have he (z : ℤ) : ((z.toNat * ℓ : ℕ) : ZMod R) -
        (((-z).toNat * ℓ : ℕ) : ZMod R) = ((z * (ℓ : ℤ) : ℤ) : ZMod R) := by
      have hz : ((z.toNat : ℕ) : ℤ) - ((-z).toNat : ℤ) = z := by omega
      have hh := congrArg (fun w : ℤ => (w : ZMod R))
        (congrArg (fun w : ℤ => w * (ℓ : ℤ)) hz)
      simpa only [sub_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        Nat.cast_mul] using hh
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
      rw [show ∀ a b c : ZMod R, b + (c - a) = c + (b - a) by intros; abel, he]

/-- Uniform transfer of the aligned moment estimate, with a single constant
independent of the number of scales. -/
theorem transfer_signed {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {n R P L j k h : ℕ} [NeZero R] [NeZero P],
    3 ≤ n → 2 ≤ L → k ≤ h → 3 ≤ R → 3 ≤ P → L ^ j ≤ P →
    4 * (10 * L ^ h * L ^ j + 2) ≤ R →
    ∀ {β : ℝ}, 0 < β →
    (P = R ∨ ((∃ pr : ℝ, IsPressure n β pr ∧ MassPressureWindow n β pr C₀ R) ∧
      IsDyadic P ∧ (R : ℝ) / Real.sqrt 2 ≤ P ∧ (P : ℝ) ≤ Real.sqrt 2 * R)) →
    ∀ (p : ℝ), 2 ≤ p → ∀ M : ℝ, 0 ≤ M →
    (∀ x y x' y' : ℕ, x ≤ 4 * L ^ k → y ≤ 4 * L ^ k →
      x' ≤ 4 * L ^ k → y' ≤ 4 * L ^ k →
      let ℓ := L ^ j
      eLpNorm (fun q => meanDir q (square (((x * ℓ : ℕ) : ZMod P), ((y * ℓ : ℕ) : ZMod P)) ℓ) -
        meanDir q (square (((x' * ℓ : ℕ) : ZMod P), ((y' * ℓ : ℕ) : ZMod P)) ℓ))
        (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤ ENNReal.ofReal M) →
    ∀ (o : Site R R) (u v : ℤ), u.natAbs + v.natAbs ≤ 4 * L ^ k →
    let ℓ := L ^ j
    let o' := o + (((u * (ℓ : ℤ) : ℤ) : ZMod R), ((v * (ℓ : ℤ) : ℤ) : ZMod R))
    eLpNorm (fun q => meanDir q (square o ℓ) - meanDir q (square o' ℓ))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal ((1 + Cs) * M) := by
  obtain ⟨Cs, hc, ht⟩ := patch_chord MassSides.proof hC₀
  refine ⟨Cs, hc, ?_⟩
  intro n R P L j k h _ _ hn hL hk hR hP hℓP hfit β hβ hPR p hp M hM hbound o u v huv
  dsimp only
  let ℓ := L ^ j
  let x := (-u).toNat
  let y := (-v).toNat
  let x' := u.toNat
  let y' := v.toNat
  let a : Site R R := (((x * ℓ : ℕ) : ZMod R), ((y * ℓ : ℕ) : ZMod R))
  let a' : Site R R := (((x' * ℓ : ℕ) : ZMod R), ((y' * ℓ : ℕ) : ZMod R))
  have hx : x ≤ 4 * L ^ k := by dsimp [x]; omega
  have hy : y ≤ 4 * L ^ k := by dsimp [y]; omega
  have hx' : x' ≤ 4 * L ^ k := by dsimp [x']; omega
  have hy' : y' ≤ 4 * L ^ k := by dsimp [y']; omega
  have hpow : L ^ k ≤ L ^ h := Nat.pow_le_pow_right (by omega) hk
  have hpow1 : 1 ≤ L ^ h := Nat.one_le_pow _ _ (by omega)
  have hℓR : ℓ ≤ R := by dsimp [ℓ]; nlinarith
  have hsh := shift_coordinates u v ℓ o
  change a + (o - a) = o ∧ a' + (o - a) = _ at hsh
  have htranslate := translate_chord (n := n) hn hℓR β (ENNReal.ofReal p) a a' (o - a)
  rw [hsh.1, hsh.2] at htranslate
  rw [htranslate]
  have hB := hbound x y x' y' hx hy hx' hy'
  dsimp only at hB
  rcases hPR with rfl | ⟨⟨pr, hpr, hw⟩, hd, hl, hu⟩
  · have : IsProbabilityMeasure (torusLaw β P P n) :=
      isProbabilityMeasure_torusLaw (by omega) β P P
    refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans
      (hB.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith
  · let s := 10 * L ^ h * ℓ + 2
    have hsize (w : ℕ) (hw : w ≤ 4 * L ^ k) : w * ℓ + ℓ ≤ s := by
      have ht := Nat.mul_le_mul_right ℓ (hw.trans (Nat.mul_le_mul_left 4 hpow))
      have ht' := Nat.mul_le_mul_right ℓ hpow1
      dsimp [s]
      nlinarith
    have ht' := ht hn hR hP hℓR hℓP hβ hpr hd hl hu hw hfit
      (x * ℓ) (y * ℓ) (x' * ℓ) (y' * ℓ) (hsize x hx) (hsize y hy)
      (hsize x' hx') (hsize y' hy') p (by linarith)
    refine ht'.trans ((mul_le_mul_right hB _).trans ?_)
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

end SigmaModel.MassMeanChord
