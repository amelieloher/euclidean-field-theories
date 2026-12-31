module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.CompactNormalization
import Phi44.Proofs.Foundations.GPPS.Support.ExchangeTilt
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Scaled ratios of marked to sourceless partition sums

The one-spin moments give the required normalization at fixed mass.
Comparison of entire partition sums extends the lower bound to masses
in the compact interval from GPPS Remark 4.5.
-/

open Filter
open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def markScale (g : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (spinScale g N * N)

theorem markScale_pos {g : ℝ} (hg : 0 < g) {N : ℕ} (hN : 0 < N) : 0 < markScale g N := by
  rw [markScale, ENNReal.ofReal_pos, spinScale_mul_eq N hN]
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

theorem markScale_ne_top (g : ℝ) (N : ℕ) : markScale g N ≠ ⊤ := ENNReal.ofReal_ne_top

theorem markScale_mono {g : ℝ} (hg : 0 < g) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    markScale g m ≤ markScale g N := by
  have hN : 0 < N := hm.trans_le hmN
  rw [markScale, markScale, spinScale_mul_eq m hm, spinScale_mul_eq N hN]
  apply ENNReal.ofReal_le_ofReal
  gcongr

theorem scaled_partition_bounds (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset (Fin N), S.card = k →
        (a : ℝ≥0∞) * blockMass g lam N ∅ ≤ markScale g N ^ k * blockMass g lam N S ∧
        markScale g N ^ k * blockMass g lam N S ≤ (b : ℝ≥0∞) * blockMass g lam N ∅ := by
  obtain ⟨a, b, ha, hb, hN⟩ := scaledMass_bounds (lam := lam) hMom hg hk
  refine ⟨Real.toNNReal a, Real.toNNReal b, Real.toNNReal_pos.mpr ha, Real.toNNReal_pos.mpr hb, ?_⟩
  filter_upwards [hN, (hMom g hg lam k).2.2.1, eventually_gt_atTop 0] with N hB hM hpos S hS
  have he : blockMass g lam N S = blockMass g lam N (blockMarks N 0 k) := by
    rw [blockMass_eq_marks_card, hS]
  let Z := blockMass g lam N ∅
  let W := blockMass g lam N (blockMarks N 0 k)
  have hz : Z.toReal > 0 := ENNReal.toReal_pos hM.2.2.1.ne' hM.2.2.2.1.ne
  have hZ : Z ≠ ⊤ := hM.2.2.2.1.ne
  have hW : W ≠ ⊤ := hM.2.2.2.2.ne
  have hs : 0 ≤ spinScale g N * N := (ENNReal.ofReal_pos.mp (markScale_pos hg hpos)).le
  rw [he]
  change ENNReal.ofReal a * Z ≤ markScale g N ^ k * W ∧
    markScale g N ^ k * W ≤ ENNReal.ofReal b * Z
  have hmw : markScale g N ^ k * W ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (markScale_ne_top g N)) hW
  constructor
  · apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) hmw).mp
    simp only [markScale, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hs]
    apply (le_div_iff₀ hz).mp
    rw [mul_div_assoc, ← ENNReal.toReal_div]
    exact hB.1
  · apply (ENNReal.toReal_le_toReal hmw (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ)).mp
    simp only [markScale, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb.le,
      ENNReal.toReal_ofReal hs]
    apply (div_le_iff₀ hz).mp
    rw [mul_div_assoc, ← ENNReal.toReal_div]
    exact hB.2

theorem scaled_partition_lower_compact (hMom : GPPSBlockMoments.Stmt)
    {g lo hi : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi) {k : ℕ} (hk : Even k) :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset (Fin N), S.card = k →
      ∀ lam ∈ Set.Icc lo hi,
        (a : ℝ≥0∞) * blockMass g lam N ∅ ≤ markScale g N ^ k * blockMass g lam N S := by
  obtain ⟨b, hb, hB⟩ := compact_mass_lower hMom hg hlohi hk
  obtain ⟨a, _, ha, _, hA⟩ := scaled_partition_bounds (lam := lo) hMom hg hk
  refine ⟨b * a, mul_pos hb ha, ?_⟩
  filter_upwards [hB, hA, (hMom g hg lo 0).2.2.1, (hMom g hg hi 0).2.2.1] with
    N hB hA hLo hHi S hS lam hlam
  have hLam : 0 < blockExchange g lam N :=
    hHi.2.1.trans_le (blockExchange_antitone hg N hlam.2)
  calc
    _ ≤ (↑(b * a) : ℝ≥0∞) * blockMass g lo N ∅ :=
      mul_le_mul_right (blockMass_antitone hg hlam.1 hLam.le hLo.2.1 ∅) _
    _ ≤ (b : ℝ≥0∞) * (markScale g N ^ k * blockMass g lo N S) := by
      rw [ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_right (hA S hS).1 _
    _ = markScale g N ^ k * ((b : ℝ≥0∞) * blockMass g lo N S) := by ac_rfl
    _ ≤ _ := mul_le_mul_right (hB S hS lam hlam) _

end Phi44.Proofs.GPPSSupport
