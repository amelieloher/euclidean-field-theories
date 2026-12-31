module

public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Statements.Loc.Chain

/-! Extend a rectangle with margin to all levels needed for the chord moments of L5007. -/

public section

namespace SigmaModel.CostAngleChord

/-- Sides obtained by dividing the microscopic period, with a positive unused tail. -/
@[expose] def extendSide (R L i : ℕ) : ℕ := max 1 (R / L ^ i)

instance extendSide_neZero (R L i : ℕ) : NeZero (extendSide R L i) :=
  ⟨by simp [extendSide]⟩

private theorem extendSide_eq {R L i : ℕ} (hR : 0 < R) (hd : L ^ i ∣ R) :
    extendSide R L i = R / L ^ i := by
  unfold extendSide
  exact max_eq_right (Nat.div_pos (Nat.le_of_dvd hR hd) (Nat.pos_of_dvd_of_pos hd hR))

private theorem extendSide_step {R L i : ℕ} (hR : 0 < R) (hL : 0 < L)
    (hd : L ^ (i + 1) ∣ R) : extendSide R L i = L * extendSide R L (i + 1) := by
  have hd₀ := (pow_dvd_pow L (Nat.le_succ i)).trans hd
  rw [extendSide_eq hR hd₀, extendSide_eq hR hd]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hL i)
  calc
    _ = R := Nat.mul_div_cancel' hd₀
    _ = L ^ (i + 1) * (R / L ^ (i + 1)) := (Nat.mul_div_cancel' hd).symm
    _ = _ := by rw [pow_succ, Nat.mul_assoc]

theorem extendSide_congr {L J i : ℕ} (hL : 0 < L) {t : ℕ → ℕ}
    [∀ k, NeZero (t k)] (hs : ∀ k < J, t k = L * t (k + 1)) (hi : i ≤ J) :
    extendSide (t 0) L i = t i := by
  have ht := towerSide_of_chain L t i (fun k hk => hs k (hk.trans_le hi)) 0 (Nat.zero_le _)
  have ht₀ : t 0 = L ^ i * t i := by
    simpa only [towerSide, Nat.sub_zero] using ht.symm
  have hd : L ^ i ∣ t 0 := ⟨t i, ht₀⟩
  rw [extendSide_eq (NeZero.pos (t 0)) hd, ht₀, Nat.mul_div_cancel_left _ (pow_pos hL i)]

/-- Convert the output of the prefix extension at a margin witness into an admitted rectangle.
The returned levels satisfy the side conditions for the chord window. -/
theorem extension_admitted {n L J j R W : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hdy : IsDyadic L) (hR : 0 < R) (hW : 0 < W) (φ : ℝ → ℝ)
    {s : StepScales n} (hJN : J ≤ s.N) (A K : ℝ) (D : ℕ) (hK : K = (D + 2 : ℕ))
    (hj : J ≤ j) (hdR : L ^ j ∣ R) (hdW : L ^ j ∣ W)
    (b : ℕ → ℝ)
    (hlong : ∀ k ≤ J, L ^ (j - k) ∣ R / L ^ k ∧ L ^ (j - k) ∣ W / L ^ k ∧
      b k ^ K ≤ (L : ℝ) ^ (j - k) ∧
      A * s.M k ≤ (R : ℝ) / (L : ℝ) ^ k ∧
      A * s.M k ≤ (W : ℝ) / (L : ℝ) ^ k) :
    let t := extendSide R L
    let w := extendSide W L
    (rectChain t w).IsAdmitted (fun _ => ordinaryGrid φ L) s A J ∧
    ∀ k < J, LocDerivativeSides D (t k) (w k) (b k) := by
  dsimp only
  have hL₀ : 0 < L := by omega
  have h₄ : 4 ∣ L := by
    obtain ⟨m, rfl⟩ := hdy
    have hm : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> norm_num at hL
    exact pow_dvd_pow 2 hm
  have hd (k : ℕ) (hk : k ≤ J) : L ^ k ∣ R ∧ L ^ k ∣ W :=
    ⟨(pow_dvd_pow L (hk.trans hj)).trans hdR, (pow_dvd_pow L (hk.trans hj)).trans hdW⟩
  have hcast (S k : ℕ) (hS : 0 < S) (hdk : L ^ k ∣ S) :
      (extendSide S L k : ℝ) = (S : ℝ) / (L : ℝ) ^ k := by
    rw [extendSide_eq hS hdk, Nat.cast_div hdk
      (by exact_mod_cast (pow_ne_zero k hL₀.ne')), Nat.cast_pow]
  refine ⟨⟨hJN, ?_, ?_⟩, ?_⟩
  · exact rectChain_isCompatible φ L _ _ J
      (fun k hk => extendSide_step hR hL₀ (hd (k + 1) hk).1)
      (fun k hk => extendSide_step hW hL₀ (hd (k + 1) hk).2)
  · intro k hk
    apply Periods.long_square
    · rw [hcast R k hR (hd k hk).1]
      exact (hlong k hk).2.2.2.1
    · rw [hcast W k hW (hd k hk).2]
      exact (hlong k hk).2.2.2.2
  · intro k hk
    obtain ⟨hR', hW', hpow, _, _⟩ := hlong k hk.le
    rw [hK, Real.rpow_natCast] at hpow
    have hdiv4 : 4 ∣ L ^ (j - k) :=
      h₄.trans (by simpa only [pow_one] using pow_dvd_pow L (show 1 ≤ j - k by omega))
    rw [extendSide_eq hR (hd k hk.le).1, extendSide_eq hW (hd k hk.le).2]
    refine ⟨hdiv4.trans hR', hdiv4.trans hW', ?_, ?_⟩
    · exact hpow.trans (by exact_mod_cast (Nat.le_of_dvd
        (Nat.div_pos (Nat.le_of_dvd hR (hd k hk.le).1) (pow_pos hL₀ k)) hR'))
    · exact hpow.trans (by exact_mod_cast (Nat.le_of_dvd
        (Nat.div_pos (Nat.le_of_dvd hW (hd k hk.le).2) (pow_pos hL₀ k)) hW'))

end SigmaModel.CostAngleChord
