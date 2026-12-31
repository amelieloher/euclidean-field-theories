module

public import SigmaModel.Statements.Lift.Moments
public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Lift.Chords.Scales
public import SigmaModel.Proofs.Loc.History.Marginals

/-! LiftOffsetFar. The history margin supplies the side and strength bounds for L4106–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Classical MeasureTheory Tools
open scoped ENNReal

noncomputable section

/-- At all levels through the margin index, the actual admitted sides satisfy the
distant derivative hypotheses and the smaller logarithmic patch condition. -/
theorem margin_sides {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L) (hdy : IsDyadic L)
    (φ : ℝ → ℝ) (K : StepRules) (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    (C_L P Dlog H M₀ : ℝ) (hH : 2 ≤ H) (hM₀ : 0 ≤ M₀) (D : ℕ) (Pper : ℝ)
    (hPper : (max 30 (D + 2) : ℕ) + 3 < Pper) :
    ∃ Bext : ℝ, 1 < Bext ∧
      ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
        LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
        Bext ≤ B m₀ →
        ∀ k ≤ m₀, LocDerivativeSides D (t k) (w k) (b k) ∧
          (b k) ^ 30 ≤ (t k : ℝ) ∧ (b k) ^ 30 ≤ (w k : ℝ) := by
  let Q := max 30 (D + 2)
  obtain ⟨Bext, hBext, ext⟩ := LocPrefixExtension.proof n L hn hL (max C_L 3)
    (le_max_right ..) P Dlog M₀ H hM₀ hH (Q : ℝ) 1 (by dsimp [Q]; positivity)
    zero_lt_one Pper (by simpa [Q] using hPper)
  refine ⟨Bext, hBext, ?_⟩
  intro s β b B Y J m₀ t w _ _ hist hB k hk
  have hs := hist.1
  have had := hist.2.1
  have hm := hist.2.2.2.2.1
  have hmN : m₀ ≤ s.N := by exact hm.le.trans had.le
  obtain ⟨j, _, margin⟩ := hist.2.2.2.2.2.1
  have hN : s.N = gridTop n L H β := congrArg StepScales.N hs.1
  obtain ⟨J', hJ', hlag, hside⟩ := ext β hs.2.1 B b
    (fun k hk => (hs.2.2.2 k (by rwa [hN])).2) m₀ j (t 0) (w 0)
    hist.2.2.1 hist.2.2.2.1 hB (by simpa only [hN] using margin)
  have hkJ' : k + 2 ≤ J' := by have := hlag k hk; omega
  obtain ⟨htd, hwd, hpow, _, _⟩ := hside k (by omega)
  rw [Real.rpow_natCast] at hpow
  have hsides := rectChain_sides φ L t w J (by rw [← hgrid]; exact had.compatible)
  have ht := towerSide_of_chain L t k (fun j hj => (hsides j (by omega)).1) 0 (Nat.zero_le k)
  have hw := towerSide_of_chain L w k (fun j hj => (hsides j (by omega)).2) 0 (Nat.zero_le k)
  have ht₀ : t 0 = L ^ k * t k := by simpa [towerSide] using ht.symm
  have hw₀ : w 0 = L ^ k * w k := by simpa [towerSide] using hw.symm
  rw [ht₀, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < L) _)] at htd
  rw [hw₀, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < L) _)] at hwd
  have hdiv : 4 ∣ L ^ (j - k) := by
    obtain ⟨u, hu⟩ := hdy
    have hu₁ : 1 ≤ u := by
      by_contra! hz
      have : u = 0 := by omega
      simp [this] at hu
      omega
    have h2 : 2 ∣ L := by
      rw [hu]
      change 2 ^ 1 ∣ 2 ^ u
      exact pow_dvd_pow 2 hu₁
    have h4 : 4 ∣ L ^ 2 := by simpa using pow_dvd_pow_of_dvd h2 2
    exact h4.trans (pow_dvd_pow L (by omega))
  have htlarge : (L : ℝ) ^ (j - k) ≤ (t k : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos (t k)) htd
  have hwlarge : (L : ℝ) ^ (j - k) ≤ (w k : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos (w k)) hwd
  have hb : 1 ≤ b k := one_le_strength
    (by simpa only [congrArg StepScales.L hs.1] using stiffGamma_nonneg hn (by omega : 1 ≤ L))
    (by simpa only [congrArg StepScales.H hs.1] using hH)
    (hs.2.2.2 k (hk.trans hmN)).1
  have hD := pow_le_pow_right₀ hb (le_max_right 30 (D + 2))
  have h30 := pow_le_pow_right₀ hb (le_max_left 30 (D + 2))
  exact ⟨⟨hdiv.trans htd, hdiv.trans hwd, hD.trans (hpow.trans htlarge),
    hD.trans (hpow.trans hwlarge)⟩, h30.trans (hpow.trans htlarge),
    h30.trans (hpow.trans hwlarge)⟩

/-- The marginal norm equals the norm of the same function at the corresponding history level. -/
theorem marginal_norm {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (hn : 3 ≤ n)
    (hc : X.IsCompatible g J) (hs : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (i : Fin (J + 1)) (f : Config (X.Grp i) n → ℝ) (p : ℝ≥0∞) (hf : Measurable f) :
    eLpNorm (fun q : X.LocHistory J n => f (q i)) p (X.locHistoryLaw g b β J) =
      eLpNorm f p (X.locMarginal g b β i) := by
  have hm := (LocHistoryMarginals.proof n hn g A b β J X hc hs).2 i |>.2.2.2
  have hpres : MeasurePreserving (fun q : X.LocHistory J n => q i)
      (X.locHistoryLaw g b β J) (X.locMarginal g b β i) := ⟨by fun_prop, hm⟩
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hpres

/-- Make the Loc constants common to the finite range of word lengths in the expansion. -/
theorem uniform_far_words {D : ℕ} (hFar : LocDerivativeFar.AtExponent D)
    (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ)
    (hK : LocRegularRules K φ L A C_L σ) (P Dlog : ℝ) (hP : 1000 ≤ P)
    (r : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < b₀ ∧
      ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (i : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
        b 0 = β → (∀ k < i, 1 ≤ b k) →
        (∀ k < i, t k = L * t (k + 1) ∧ w k = L * w (k + 1)) →
        LocScaleRange n L P Dlog s i (b i) → (∀ k ≤ i, s.InRange k (b k)) →
        b₀ ≤ b i → LocDerivativeSides D (t i) (w i) (b i) →
        let X := rectChain t w
        (i = 0 ∨ K.IsAvailable s β b Y i X) →
        ∀ (word : LocWord (X.Grp i) n) (l : ℕ), 2 ≤ word.length → word.length ≤ r →
          word.IsUnit → (∃ a ∈ word, ∃ a' ∈ word, l ≤ (X.per i).graphDist a.1 a'.1) →
          b i ^ (D + 1) ≤ (l : ℝ) →
          eLpNorm (locWordDeriv word (X.locAction K.grid b β i))
            (ENNReal.ofReal p) (X.locMarginal K.grid b β i) ≤
            ENNReal.ofReal (C * Real.exp (-c * l / b i ^ D)) := by
  choose c C b₀ hc hC hb₀ h using fun k : ℕ =>
    LocDerivativeFar.onChain hFar n L hn hL K φ A C_L σ hK P Dlog hP (k + 2) p (by omega) hp
  let S := Finset.range (r + 1)
  let c' := (∑ k ∈ S, (c k)⁻¹)⁻¹
  let C' := ∑ k ∈ S, C k
  let b₀' := ∑ k ∈ S, b₀ k
  have hS : 0 ∈ S := by simp [S]
  have hcSum : 0 < ∑ k ∈ S, (c k)⁻¹ :=
    Finset.sum_pos' (fun k _ => (inv_pos.mpr (hc k)).le) ⟨0, hS, inv_pos.mpr (hc 0)⟩
  have hc' : 0 < c' := inv_pos.mpr hcSum
  have hC' : 0 < C' := Finset.sum_pos' (fun k _ => (hC k).le) ⟨0, hS, hC 0⟩
  have hb₀' : 1 < b₀' := (hb₀ 0).trans_le
    (Finset.single_le_sum (fun k _ => (zero_le_one.trans (hb₀ k).le)) hS)
  refine ⟨c', C', b₀', hc', hC', hb₀', ?_⟩
  intro s β b Y i t w _ _ hb0 hb1 hside hrange hin hbi hD X hav word l hlen hlen' hu hd hsep
  let k := word.length - 2
  have hk : k ∈ S := by simp [S, k]; omega
  have hc_le : c' ≤ c k := by
    dsimp [c']
    rw [inv_le_comm₀ hcSum (hc k)]
    exact Finset.single_le_sum (fun j _ => (inv_pos.mpr (hc j)).le) hk
  have hC_le : C k ≤ C' := Finset.single_le_sum (fun j _ => (hC j).le) hk
  have hb_le : b₀ k ≤ b i := (Finset.single_le_sum
    (fun j _ => zero_le_one.trans (hb₀ j).le) hk).trans hbi
  have hh := h k s β b Y i t w hb0 hb1 hside hrange hin hb_le hD hav word l
    (by dsimp [k]; omega) hu hd hsep
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hbpos : 0 < b i := by linarith [hb₀', hbi]
  gcongr

end
end SigmaModel.LiftOffsetFar
