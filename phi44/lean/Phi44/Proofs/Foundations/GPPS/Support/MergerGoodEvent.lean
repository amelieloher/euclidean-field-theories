module

public import Phi44.Proofs.Foundations.GPPS.Support.CompactComparison
public import Phi44.Proofs.Foundations.GPPS.Support.ComponentGlue
public import Phi44.Proofs.Foundations.GPPS.Support.PathCounting
import Phi44.Proofs.Foundations.GPPS.Support.MultiplicityScale
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Phi44.Proofs.Foundations.GPPS.Support.ShortPathScale
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Floor.Ring

/-! # The good event for merging at finite cost

At fixed positive atom mass, discard currents with a short path between
any two marked vertices or with excessive total multiplicity. Each
discarded part has at most a quarter of the given lower bound.
-/

open Filter
open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

def boundedLongPair {N : ℕ} (g lam η H : ℝ) (S : Finset (Fin N))
    (q : CurrentPair (Fin N)) : Prop :=
  pairWeight S ∅ (blockCoupling g lam N) q ≠ 0 ∧
  (multiplicity q.1 : ℝ) + (multiplicity q.2 : ℝ) ≤ H * Real.sqrt N ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ hasShortPath q.1 x y ⌊η * Real.sqrt N⌋₊

private theorem finite_union_mass_le {α ι : Type} (w : α → ℝ≥0∞)
    (I : Finset ι) (E : ι → α → Prop) [∀ i q, Decidable (E i q)] :
    (by classical exact
      (∑' q, if ∃ i ∈ I, E i q then w q else 0) ≤
        ∑ i ∈ I, ∑' q, if E i q then w q else 0) := by
  classical
  let f (i : ι) (q : α) := if E i q then w q else 0
  have hh (J : Finset ι) : (∑' q, ∑ i ∈ J, f i q) = ∑ i ∈ J, ∑' q, f i q := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert e J he ih => simp only [Finset.sum_insert he, ENNReal.tsum_add, ih]
  change (∑' q, if ∃ i ∈ I, E i q then w q else 0) ≤ ∑ i ∈ I, ∑' q, f i q
  rw [← hh]
  apply ENNReal.tsum_le_tsum
  intro q
  by_cases h : ∃ i ∈ I, E i q
  · obtain ⟨i, hi, he⟩ := h
    rw [ite_eq_left (show ∃ i ∈ I, E i q from ⟨i, hi, he⟩), ← show f i q = w q from ite_eq_left he]
    exact Finset.single_le_sum (f := fun i => f i q) (fun _ _ => zero_le) hi
  · simp [h]

private theorem quarter_mean_tail {α : Type} (w : α → ℝ≥0∞) (j : α → ℕ)
    {H ε : ℝ} (hH : 0 < H) (Z : ℝ≥0∞)
    (hmean : (∑' q, (j q : ℝ≥0∞) * w q) ≤ ENNReal.ofReal (H * (ε / 4)) * Z) :
    (by classical exact (∑' q, if H < (j q : ℝ) then w q else 0) ≤
      ENNReal.ofReal (ε / 4) * Z) := by
  classical
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hH).ne' ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ ∑' q, (j q : ℝ≥0∞) * w q := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases h : H < (j q : ℝ)
      · rw [ite_eq_left h]
        exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h.le) _
      · simp [h]
    _ ≤ _ := hmean.trans_eq (by rw [ENNReal.ofReal_mul hH.le, mul_assoc])

private theorem short_pairs_tail {g lam η B ε : ℝ} {N L : ℕ} (S : Finset (Fin N))
    (hB : 0 < B) (hη1 : η ≤ 1) (hs : 0 < Real.sqrt (N : ℝ))
    (hL : (L : ℝ) ≤ η * Real.sqrt N)
    (hη4 : B * (S.card : ℝ) ^ 2 * η ≤ ε / 4)
    (hBM : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (L : ℝ) ≤ Real.sqrt N →
      (by classical exact
      (∑' n : Current (Fin N), if hasShortPath n x y L then
        isingWeight Finset.univ S (blockCoupling g lam N) n else 0) ≤
          ENNReal.ofReal (B * L / Real.sqrt N) * blockMass g lam N S)) :
    (by classical exact
    (∑' q : CurrentPair (Fin N), if ∃ z ∈ S ×ˢ S, z.1 ≠ z.2 ∧ hasShortPath q.1 z.1 z.2 L
      then pairWeight S ∅ (blockCoupling g lam N) q else 0) ≤
        ENNReal.ofReal (ε / 4) * (blockMass g lam N S * blockMass g lam N ∅)) := by
  classical
  let w := pairWeight S ∅ (blockCoupling g lam N)
  let Z := blockMass g lam N S * blockMass g lam N ∅
  have hEach (z : Fin N × Fin N) (hz : z ∈ S ×ˢ S) :
      (∑' q : CurrentPair (Fin N), if z.1 ≠ z.2 ∧ hasShortPath q.1 z.1 z.2 L then w q else 0) ≤
        ENNReal.ofReal (B * η) * Z := by
    by_cases h : z.1 = z.2
    · simp [h]
    rw [ENNReal.tsum_prod']
    have hrew (n m : Current (Fin N)) :
        (if z.1 ≠ z.2 ∧ hasShortPath n z.1 z.2 L then w (n, m) else 0) =
          (if hasShortPath n z.1 z.2 L then
            isingWeight Finset.univ S (blockCoupling g lam N) n else 0) *
              isingWeight Finset.univ ∅ (blockCoupling g lam N) m := by
      by_cases hp : hasShortPath n z.1 z.2 L <;> simp [h, hp, w, pairWeight]
    simp_rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    change _ * blockMass g lam N ∅ ≤ _
    have hl : (L : ℝ) ≤ Real.sqrt N := hL.trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hη1)
    have hbd := hBM z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2 h hl
    have hc : ENNReal.ofReal (B * L / Real.sqrt N) ≤ ENNReal.ofReal (B * η) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr hL) hB.le
    exact (mul_le_mul_left (hbd.trans (mul_le_mul_left hc _)) _).trans_eq (mul_assoc _ _ _)
  change (∑' q : CurrentPair (Fin N),
    if ∃ z ∈ S ×ˢ S, z.1 ≠ z.2 ∧ hasShortPath q.1 z.1 z.2 L then w q else 0) ≤ _
  calc
    _ ≤ ∑ z ∈ S ×ˢ S, ∑' q : CurrentPair (Fin N),
        if z.1 ≠ z.2 ∧ hasShortPath q.1 z.1 z.2 L then w q else 0 :=
      finite_union_mass_le w (S ×ˢ S)
        (fun z q => z.1 ≠ z.2 ∧ hasShortPath q.1 z.1 z.2 L)
    _ ≤ ∑ _z ∈ S ×ˢ S, ENNReal.ofReal (B * η) * Z := Finset.sum_le_sum hEach
    _ = ENNReal.ofReal (((S.card : ℝ) ^ 2) * (B * η)) * Z := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      have heq : (S.card : ℝ≥0∞) * S.card = ENNReal.ofReal ((S.card : ℝ) ^ 2) := by simp [pow_two]
      rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      calc
        _ = B * (S.card : ℝ) ^ 2 * η := by ring
        _ ≤ _ := hη4)) _

theorem restrict_merger_event (hMom : GPPSBlockMoments.Stmt)
    {g lam ε : ℝ} (hg : 0 < g) (hε : 0 < ε) (k : ℕ) :
    ∃ η H : ℝ, 0 < η ∧ 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset (Fin N), S.card = 2 * k + 2 → ∀ E : CurrentPair (Fin N) → Prop,
        ENNReal.ofReal ε * (blockMass g lam N S * blockMass g lam N ∅) ≤
          doubleEventMass g lam N S ∅ E →
        ENNReal.ofReal (ε / 2) * (blockMass g lam N S * blockMass g lam N ∅) ≤
          doubleEventMass g lam N S ∅ (fun q => E q ∧ boundedLongPair g lam η H S q) := by
  classical
  let k' := 2 * k + 2
  have he : Even k' := ⟨k + 1, by dsimp [k']; omega⟩
  obtain ⟨C, hC, hCN⟩ := multiplicityMass_sqrt_le (lam := lam) hMom hg he
  obtain ⟨D, hD, hDN⟩ := multiplicityMass_sqrt_le (lam := lam) hMom hg (k := 0) ⟨0, rfl⟩
  obtain ⟨B, hB, hBN⟩ := short_path_scaled (lam := lam) hMom hg k
  let H := (C + D) / (ε / 4)
  let η := min 1 ((ε / 4) / (B * (k' : ℝ) ^ 2))
  have hk' : (0 : ℝ) < k' := by dsimp [k']; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη4 : B * (k' : ℝ) ^ 2 * η ≤ ε / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η, H, hη, hH, ?_⟩
  filter_upwards [hCN, hDN, hBN, (hMom g hg lam k').2.2.1, eventually_gt_atTop 0] with
    N hCM hDM hBM hmass hN S hS E hE
  let Z := blockMass g lam N S * blockMass g lam N ∅
  let w := pairWeight S ∅ (blockCoupling g lam N)
  let j (q : CurrentPair (Fin N)) := multiplicity q.1 + multiplicity q.2
  let L := ⌊η * Real.sqrt N⌋₊
  let bad (q : CurrentPair (Fin N)) :=
    ∃ z ∈ S ×ˢ S, z.1 ≠ z.2 ∧ hasShortPath q.1 z.1 z.2 L
  let T := ENNReal.ofReal (ε / 4) * Z
  let G (q : CurrentPair (Fin N)) := E q ∧ boundedLongPair g lam η H S q
  let τ (q : CurrentPair (Fin N)) := H * Real.sqrt N < (j q : ℝ)
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hL : (L : ℝ) ≤ η * Real.sqrt N := Nat.floor_le (by positivity)
  have hZ : Z ≠ ⊤ := by
    unfold Z
    rw [blockMass_eq_marks_card, hS]
    exact ENNReal.mul_ne_top hmass.2.2.2.2.ne hmass.2.2.2.1.ne
  have hMean : (∑' q : CurrentPair (Fin N), (j q : ℝ≥0∞) * w q) ≤
      ENNReal.ofReal ((H * Real.sqrt N) * (ε / 4)) * Z := by
    change (∑' q : CurrentPair (Fin N), ((multiplicity q.1 + multiplicity q.2 : ℕ) : ℝ≥0∞) *
      (isingWeight Finset.univ S (blockCoupling g lam N) q.1 *
        isingWeight Finset.univ ∅ (blockCoupling g lam N) q.2)) ≤ _
    rw [double_mean S ∅]
    refine (add_le_add (mul_le_mul_left (hCM S hS) _) (mul_le_mul_right (hDM ∅ rfl) _)).trans ?_
    have heq : H * Real.sqrt N * (ε / 4) = C * Real.sqrt N + D * Real.sqrt N := by
      dsimp [H]
      field_simp
    rw [heq, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    simpa only [Z, mul_assoc, mul_comm, mul_left_comm] using
      le_refl (ENNReal.ofReal (C * Real.sqrt N) * Z + ENNReal.ofReal (D * Real.sqrt N) * Z)
  have hTail : (∑' q : CurrentPair (Fin N), if τ q then w q else 0) ≤ T :=
    quarter_mean_tail w j (mul_pos hH hs) Z hMean
  have hBad : (∑' q : CurrentPair (Fin N), if bad q then w q else 0) ≤ T :=
    short_pairs_tail S hB hη1 hs hL (by rwa [hS])
      (fun x hx y hy he hlen => hBM S hS x hx y hy he L hlen)
  have hcover : doubleEventMass g lam N S ∅ E ≤ doubleEventMass g lam N S ∅ G +
      ((∑' q : CurrentPair (Fin N), if τ q then w q else 0) + ∑' q : CurrentPair (Fin N), if bad q then w q else 0) := by
    rw [doubleEventMass, doubleEventMass, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro q
    change (if E q then w q else 0) ≤ @ite ℝ≥0∞ (G q) (Classical.propDecidable _) (w q) 0 +
      ((if τ q then w q else 0) + (if bad q then w q else 0))
    by_cases hq : E q
    · by_cases hw : w q = 0
      · simp [hw]
      · by_cases ht : τ q
        · rw [ite_eq_left hq, ite_eq_left ht]
          exact le_add_left (le_add_right (le_refl _))
        · by_cases hb : bad q
          · rw [ite_eq_left hq, ite_eq_left hb]
            exact le_add_left (le_add_left (le_refl _))
          · have hgq : G q := by
              refine ⟨hq, hw, ?_, ?_⟩
              · simpa only [τ, j, Nat.cast_add, not_lt] using ht
              · intro x hx y hy hxy hp
                exact hb ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy, hp⟩
            rw [ite_eq_left hq, ite_eq_left hgq]
            exact le_add_right (le_refl _)
    · rw [ite_eq_right hq]
      exact zero_le
  have hquarters : T + T = ENNReal.ofReal (ε / 2) * Z := by
    dsimp only [T]
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  have hhalves : ENNReal.ofReal (ε / 2) * Z + ENNReal.ofReal (ε / 2) * Z =
      ENNReal.ofReal ε * Z := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  change ENNReal.ofReal (ε / 2) * Z ≤ doubleEventMass g lam N S ∅ G
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (ε / 2) * Z)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ)
  rw [hhalves, ← hquarters]
  exact hE.trans (hcover.trans (add_le_add_right (add_le_add hTail hBad) _))

end Phi44.Proofs.GPPSSupport
