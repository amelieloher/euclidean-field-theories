module

public import Phi44.Proofs.Foundations.GPPS.Support.MergerGoodEvent
public import Phi44.Proofs.Foundations.GPPS.Support.MergerMap
import Phi44.Proofs.Foundations.GPPS.Support.FiberBound
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Floor.Ring

/-! # Merging two prescribed marked classes at finite cost

There are order-`N` choices of a bounded-degree joining pair on the
good event. The number of preimages of an output is at most `N` times
the bounded cost of allocating the occupied edges at the joining vertex.
-/

open Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem join_charge {α : Type} [Fintype α] {N : ℕ} (e : α ↪ Fin N)
    {r : α → α → Prop} (he : Equivalence r) {i j : α} (hij : ¬ r i j)
    (g lam : ℝ) (D : ℕ) {η : ℝ} (hη : 0 < η) (G : CurrentPair (Fin N) → Prop)
    (hreal : ∀ q, G q → realizesClasses e r q)
    (hdiag : ∀ q, G q → ∀ z, q.1 s(z, z) = 0 ∧ q.2 s(z, z) = 0)
    (hI : ∀ q, G q → η * Real.sqrt N ≤ ((joinChoices q (markedVertices e)
      (markedClass e r i) D).card : ℝ))
    (hJ : ∀ q, G q → η * Real.sqrt N ≤ ((joinChoices q (markedVertices e)
      (markedClass e r j) D).card : ℝ)) :
    (N : ℝ≥0∞) * (ENNReal.ofReal (η ^ 2) * doubleEventMass g lam N (markedVertices e) ∅ G) ≤
      (N : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * D) *
        doubleEventMass g lam N (markedVertices e) ∅ (realizesClasses e (mergedClasses r i j))) := by
  classical
  let S := markedVertices e
  let I := markedClass e r i
  let J := markedClass e r j
  let w := pairWeight S ∅ (blockCoupling g lam N)
  let X : Set (CurrentPair (Fin N)) := {q | G q}
  let choice (q : X) := joinChoices q.val S I D ×ˢ joinChoices q.val S J D
  let K := Joining e r i j D
  let f (z : Σ q : X, choice q) : K :=
    ⟨z.1.val, z.2.val.1, z.2.val.2, hreal _ z.1.property, hdiag _ z.1.property,
      (Finset.mem_product.mp z.2.property).1, (Finset.mem_product.mp z.2.property).2⟩
  have hf : Function.Injective f := by
    rintro ⟨q, ⟨⟨x, y⟩, h⟩⟩ ⟨q', ⟨⟨x', y'⟩, h'⟩⟩ hEq
    have hq : q = q' := Subtype.ext (congrArg Joining.q hEq)
    subst q'
    have hx : x = x' := congrArg Joining.x hEq
    have hy : y = y' := congrArg Joining.y hEq
    subst x'
    subst y'
    rfl
  have hmass : doubleEventMass g lam N S ∅ G = ∑' q : X, w q.val := by
    rw [tsum_subtype]
    rfl
  have hcount (q : X) :
      (N : ℝ≥0∞) * ENNReal.ofReal (η ^ 2) ≤ ((choice q).card : ℝ≥0∞) := by
    rw [Finset.card_product, Nat.cast_mul]
    have hηR : 0 ≤ η * Real.sqrt N := mul_nonneg hη.le (Real.sqrt_nonneg _)
    have h₁ := ENNReal.ofReal_le_ofReal (hI q.val q.property)
    have h₂ := ENNReal.ofReal_le_ofReal (hJ q.val q.property)
    simp only [ENNReal.ofReal_natCast] at h₁ h₂
    have hmul := mul_le_mul' h₁ h₂
    rw [← ENNReal.ofReal_mul hηR] at hmul
    have hEq : η * Real.sqrt N * (η * Real.sqrt N) = (N : ℝ) * η ^ 2 := by
      calc
        _ = (Real.sqrt N) ^ 2 * η ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    rwa [hEq, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast] at hmul
  let W (a : K) := w a.q
  let V (q : CurrentPair (Fin N)) : ℝ≥0∞ :=
    if realizesClasses e (mergedClasses r i j) q then w q else 0
  have hV (a : K) : W a ≤ V a.glued := by
    rw [show V a.glued = w a.glued from ite_eq_left (Joining.glued_realizes he hij a)]
    exact Joining.weight_le he hij g lam a
  calc
    _ = ∑' q : X, ((N : ℝ≥0∞) * ENNReal.ofReal (η ^ 2)) * w q.val := by
      rw [hmass, ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ ∑' q : X, ((choice q).card : ℝ≥0∞) * w q.val :=
      ENNReal.tsum_le_tsum fun q => mul_le_mul_left (hcount q) _
    _ = ∑' z : Σ q : X, choice q, W (f z) := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun q => ?_
      simp [W, f, tsum_fintype, nsmul_eq_mul]
    _ ≤ ∑' a : K, W a := ENNReal.tsum_comp_le_tsum_of_injective hf W
    _ ≤ (↑(N * 2 ^ (2 * D)) : ℝ≥0∞) * ∑' q, V q :=
      tsum_le_of_fiber_bound Joining.glued W V _ hV (Joining.fiber_embedding he hij)
    _ = _ := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
      rfl

/-- A positive asymptotic lower bound for a prescribed atom with one
marked source set yields such a bound after merging any two classes. -/
public theorem merge_classes_lower (hMom : GPPSBlockMoments.Stmt)
    {g lam ε : ℝ} (hg : 0 < g) (hε : 0 < ε) {α : Type} [Fintype α] (k : ℕ)
    (hk : Fintype.card α = 2 * k + 2) {r : α → α → Prop} (he : Equivalence r)
    {i j : α} (hij : ¬ r i j) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ e : α ↪ Fin N,
      let S := markedVertices e
      ENNReal.ofReal ε * (blockMass g lam N S * blockMass g lam N ∅) ≤
        doubleEventMass g lam N S ∅ (realizesClasses e r) →
      ENNReal.ofReal b * (blockMass g lam N S * blockMass g lam N ∅) ≤
        doubleEventMass g lam N S ∅ (realizesClasses e (mergedClasses r i j)) := by
  obtain ⟨η, H, hη, hH, hgood⟩ := restrict_merger_event (lam := lam) hMom hg hε k
  obtain ⟨D, hD⟩ := exists_nat_gt (8 * H / η)
  have hDpos : 0 < D := by
    exact_mod_cast ((show 0 ≤ 8 * H / η by positivity).trans_lt hD)
  have hHD : 2 * H ≤ (D : ℝ) * (η / 4) := by
    have h := (div_lt_iff₀ hη).mp hD
    linarith only [h]
  let b := ((η / 2) ^ 2 * (ε / 2)) / ((2 : ℝ) ^ (2 * D))
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨b, by positivity, ?_⟩
  filter_upwards [hgood, hsqrt.eventually_ge_atTop ((2 * k + 2 : ℕ) / (η / 4)),
    eventually_gt_atTop 0] with N hgood hsize hN e
  dsimp only
  intro h
  let S := markedVertices e
  let Z := blockMass g lam N S * blockMass g lam N ∅
  let G (q : CurrentPair (Fin N)) := realizesClasses e r q ∧ boundedLongPair g lam η H S q
  let L := ⌊η * Real.sqrt N⌋₊
  let αmass := doubleEventMass g lam N S ∅ G
  let βmass := doubleEventMass g lam N S ∅ (realizesClasses e (mergedClasses r i j))
  have hS : S.card = 2 * k + 2 := by simp [S, markedVertices, hk]
  have hSsize : (S.card : ℝ) ≤ η / 4 * Real.sqrt N := by
    rw [hS, mul_comm (η / 4)]
    exact (div_le_iff₀ (show 0 < η / 4 by positivity)).mp hsize
  have hG : ENNReal.ofReal (ε / 2) * Z ≤ αmass := hgood S hS _ h
  have hdiag (q) (hq : G q) (z : Fin N) : q.1 s(z, z) = 0 ∧ q.2 s(z, z) = 0 := by
    have hn := hq.2.1
    change isingWeight Finset.univ S (blockCoupling g lam N) q.1 *
      isingWeight Finset.univ ∅ (blockCoupling g lam N) q.2 ≠ 0 at hn
    obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.mp hn
    exact ⟨weight_pos_diag_zero _ _ hn₁ z, weight_pos_diag_zero _ _ hn₂ z⟩
  have hChoice (q : CurrentPair (Fin N)) (hq : G q) (l : α) :
      η / 2 * Real.sqrt N ≤ ((joinChoices q S (markedClass e r l) D).card : ℝ) := by
    have hsrc : IsingSources S q.1 := by
      by_contra hn
      exact hq.2.1 (by simp [pairWeight, isingWeight, hn])
    have hl : e l ∈ markedClass e r l := (mem_markedClass e r l).mpr ⟨l, he.refl l, rfl⟩
    have hlS := markedClass_subset e r l hl
    have hI v (hv : v ∈ S) (hconnect : IsingConnected Finset.univ q.1 (e l) v) :
        v ∈ markedClass e r l := by
      obtain ⟨a, rfl⟩ := (mem_markedVertices e).mp hv
      have hh := (reachable_currentGraph q.1 _ _).mpr hconnect
      obtain ⟨p⟩ := hh
      have hc := (reachable_currentGraph (q.1 + q.2) _ _).mp
        (p.mapLe (currentGraph_add_left q.1 q.2)).reachable
      exact (mem_markedClass e r l).mpr ⟨a, (hq.1 l a).mp hc, rfl⟩
    exact joinChoices_card q S _ hl hlS hsrc hI (Real.sqrt_nonneg _) hDpos
      (Nat.lt_floor_add_one _) (fun v hv hne => hq.2.2.2 _ hlS v hv hne)
      hq.2.2.1 hHD hSsize
  have hbd := join_charge e he hij g lam D (show 0 < η / 2 by positivity) G
    (fun _ hq => hq.1) hdiag (fun q hq => hChoice q hq i) (fun q hq => hChoice q hq j)
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have ht := (ENNReal.mul_le_mul_iff_right hn (by simp)).mp hbd
  have hd0 : (2 : ℝ≥0∞) ^ (2 * D) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdT : (2 : ℝ≥0∞) ^ (2 * D) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  apply (ENNReal.mul_le_mul_iff_right hd0 hdT).mp
  change (2 : ℝ≥0∞) ^ (2 * D) * (ENNReal.ofReal b * Z) ≤
    (2 : ℝ≥0∞) ^ (2 * D) * βmass
  have hcoef : (2 : ℝ≥0∞) ^ (2 * D) * ENNReal.ofReal b =
      ENNReal.ofReal ((η / 2) ^ 2) * ENNReal.ofReal (ε / 2) := by
    have hTwo : ENNReal.ofReal ((2 : ℝ) ^ (2 * D)) = (2 : ℝ≥0∞) ^ (2 * D) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [← hTwo, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [b]
    field_simp
  rw [← mul_assoc, hcoef, mul_assoc]
  exact (mul_le_mul_right hG _).trans ht

end Phi44.Proofs.GPPSSupport
