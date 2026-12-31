module

public import Phi44.Proofs.Foundations.GPPS.Support.TotalMultiplicity
import Phi44.Proofs.Foundations.GPPS.Support.MultiplicityScale
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Phi44.Proofs.Foundations.GPPS.Support.TiltScale
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Uniform transfer of positive event bounds on a compact mass interval

GPPS Lemma 4.6 invokes a probability bound uniform on the interval of
effective masses created by removing a component. Comparing weights on
the square-root multiplicity scale provides this uniformity starting with
laws at a fixed reference mass.
-/

open Filter
open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def doubleEventMass (g lam : ℝ) (N : ℕ) (S T : Finset (Fin N))
    (E : Current (Fin N) × Current (Fin N) → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' q, if E q then
    isingWeight Finset.univ S (blockCoupling g lam N) q.1 *
      isingWeight Finset.univ T (blockCoupling g lam N) q.2
    else 0

private theorem truncateEvent {α : Type} (w : α → ℝ≥0∞) (E : α → Prop) [DecidablePred E] (j : α → ℕ)
    {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε)
    {Z : ℝ≥0∞} (hZ : Z ≠ ⊤)
    (hmean : (∑' q, (j q : ℝ≥0∞) * w q) ≤ ENNReal.ofReal (H * (ε / 2)) * Z) :
    (ENNReal.ofReal ε * Z ≤ ∑' q, if E q then w q else 0) →
      ENNReal.ofReal (ε / 2) * Z ≤ ∑' q, if E q ∧ (j q : ℝ) ≤ H then w q else 0 := by
  intro he
  let G (q : α) := if E q ∧ (j q : ℝ) ≤ H then w q else 0
  let B (q : α) := if H < (j q : ℝ) then w q else 0
  let a := ENNReal.ofReal (ε / 2) * Z
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ
  have hsum : (∑' q, if E q then w q else 0) ≤ (∑' q, G q) + ∑' q, B q := by
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro q
    by_cases hq : (j q : ℝ) ≤ H <;> by_cases heq : E q <;>
      simp [G, B, hq, heq, not_lt_of_ge, lt_of_not_ge]
  have htail : (∑' q, B q) ≤ a := by
    have H0 : ENNReal.ofReal H ≠ 0 := (ENNReal.ofReal_pos.mpr hH).ne'
    apply (ENNReal.mul_le_mul_iff_right H0 ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal H * (∑' q, B q) ≤ ∑' q, (j q : ℝ≥0∞) * w q := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro q
        by_cases h : H < (j q : ℝ)
        · rw [show B q = w q by simp [B, h]]
          exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h.le) _
        · simp [B, h]
      _ ≤ ENNReal.ofReal (H * (ε / 2)) * Z := hmean
      _ = ENNReal.ofReal H * a := by
        rw [ENNReal.ofReal_mul hH.le, mul_assoc]
  have htwo : a + a = ENNReal.ofReal ε * Z := by
    dsimp only [a]
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  change a ≤ ∑' q, G q
  exact ENNReal.le_of_add_le_add_right ha (htwo.trans_le
    (he.trans (hsum.trans (add_le_add_right htail _))))

theorem double_mean {g lam : ℝ} {N : ℕ} (S T : Finset (Fin N)) :
    let w (q : Current (Fin N) × Current (Fin N)) :=
      isingWeight Finset.univ S (blockCoupling g lam N) q.1 *
        isingWeight Finset.univ T (blockCoupling g lam N) q.2
    (∑' q, ((multiplicity q.1 + multiplicity q.2 : ℕ) : ℝ≥0∞) * w q) =
      multiplicityMass g lam N S * blockMass g lam N T +
        blockMass g lam N S * multiplicityMass g lam N T := by
  dsimp only
  unfold multiplicityMass blockMass
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply tsum_congr
  intro m
  rw [Nat.cast_add, add_mul]
  congr 1 <;> ac_rfl

/-- At fixed even source counts, any event whose normalized probability
is at least `ε` at the lower endpoint has a positive uniform lower bound
throughout the compact mass interval, for all sufficiently large sizes.
The event can vary with the size and the source sets. -/
theorem compact_event_lower (hMom : GPPSBlockMoments.Stmt)
    {g lo hi ε : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi) (hε : 0 < ε)
    {s t : ℕ} (hs : Even s) (ht : Even t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (S T : Finset (Fin N)), S.card = s → T.card = t →
        ∀ E : Current (Fin N) × Current (Fin N) → Prop,
          ENNReal.ofReal ε * (blockMass g lo N S * blockMass g lo N T) ≤
            doubleEventMass g lo N S T E →
          ∀ lam ∈ Set.Icc lo hi,
            ENNReal.ofReal δ * (blockMass g lam N S * blockMass g lam N T) ≤
              doubleEventMass g lam N S T E := by
  classical
  obtain ⟨C, hC, hCs⟩ := multiplicityMass_sqrt_le (lam := lo) hMom hg hs
  obtain ⟨D, hD, hCt⟩ := multiplicityMass_sqrt_le (lam := lo) hMom hg ht
  let H := (C + D) / (ε / 2)
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨b, hb, htilt⟩ := exchangeRatio_pow_lower hg hlohi H
  refine ⟨(b : ℝ) * (ε / 2), by positivity, ?_⟩
  filter_upwards [hCs, hCt, htilt, (hMom g hg lo s).2.2.1, (hMom g hg lo t).2.2.1,
    (hMom g hg hi 0).2.2.1, eventually_gt_atTop 0] with N hCs hCt htN hNs hNt hNh hN
    S T hS hT E hE lam hlam
  let Z := blockMass g lo N S * blockMass g lo N T
  have hZ : Z ≠ ⊤ := by
    unfold Z
    rw [blockMass_eq_marks_card S, blockMass_eq_marks_card T, hS, hT]
    exact ENNReal.mul_ne_top hNs.2.2.2.2.ne hNt.2.2.2.2.ne
  let w (q : Current (Fin N) × Current (Fin N)) :=
    isingWeight Finset.univ S (blockCoupling g lo N) q.1 *
      isingWeight Finset.univ T (blockCoupling g lo N) q.2
  let WL (q : Current (Fin N) × Current (Fin N)) :=
    isingWeight Finset.univ S (blockCoupling g lam N) q.1 *
      isingWeight Finset.univ T (blockCoupling g lam N) q.2
  let j (q : Current (Fin N) × Current (Fin N)) := multiplicity q.1 + multiplicity q.2
  let G (q : Current (Fin N) × Current (Fin N)) := E q ∧ (j q : ℝ) ≤ H * Real.sqrt N
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hmean : (∑' q, (j q : ℝ≥0∞) * w q) ≤
      ENNReal.ofReal ((H * Real.sqrt N) * (ε / 2)) * Z := by
    change (∑' q, ((multiplicity q.1 + multiplicity q.2 : ℕ) : ℝ≥0∞) * w q) ≤ _
    rw [double_mean S T]
    refine (add_le_add (mul_le_mul_left (hCs S hS) _) (mul_le_mul_right (hCt T hT) _)).trans ?_
    have he : (H * Real.sqrt N) * (ε / 2) = C * Real.sqrt N + D * Real.sqrt N := by
      dsimp [H]
      field_simp
    rw [he, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    simpa only [Z, mul_assoc, mul_comm, mul_left_comm] using
      (le_refl (ENNReal.ofReal (C * Real.sqrt N) * Z + ENNReal.ofReal (D * Real.sqrt N) * Z))
  have hgood : ENNReal.ofReal (ε / 2) * Z ≤ ∑' q, if G q then w q else 0 :=
    truncateEvent w E j (mul_pos hH hsqrt) hε hZ hmean hE
  have hLam : 0 < blockExchange g lam N :=
    hNh.2.1.trans_le (blockExchange_antitone hg N hlam.2)
  have hnorm : blockMass g lam N S * blockMass g lam N T ≤ Z :=
    mul_le_mul' (blockMass_antitone hg hlam.1 hLam.le hNs.2.1 S)
      (blockMass_antitone hg hlam.1 hLam.le hNs.2.1 T)
  have hweights (q : Current (Fin N) × Current (Fin N)) (hq : G q) :
      (b : ℝ≥0∞) * w q ≤ WL q := by
    unfold WL
    rw [blockWeight_tilt hNs.2.1 hLam.le, blockWeight_tilt hNs.2.1 hLam.le]
    calc
      _ ≤ ENNReal.ofReal (blockExchange g lam N / blockExchange g lo N) ^ j q * w q :=
        mul_le_mul_left (htN lam hlam (j q) hq.2) _
      _ = _ := by dsimp only [j, w]; rw [pow_add]; ac_rfl
  calc
    _ ≤ ENNReal.ofReal ((b : ℝ) * (ε / 2)) * Z := mul_le_mul_right hnorm _
    _ = (b : ℝ≥0∞) * (ENNReal.ofReal (ε / 2) * Z) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, mul_assoc]
    _ ≤ (b : ℝ≥0∞) * ∑' q, if G q then w q else 0 := mul_le_mul_right hgood _
    _ ≤ doubleEventMass g lam N S T E := by
      rw [← ENNReal.tsum_mul_left, doubleEventMass]
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases hq : G q
      · simp only [hq, ite_true, hq.1]
        exact hweights q hq
      · simp [hq]

end Phi44.Proofs.GPPSSupport
