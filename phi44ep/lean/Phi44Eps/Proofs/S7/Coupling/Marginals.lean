module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S7.Coupling.Convolution
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Contact marginals of the leading trees

Paper lines 2037–2041. Pinning the first site removes the common translation.
The last two sites give a difference of two independent displacements, with
an additional independent edge when they attach to different centers.
-/

public noncomputable section

open Finset

namespace Phi44Eps.Proofs.Coupling

/-- The pairing with a function of the last two sites. -/
@[expose] def contactWeight (k : Site → ℝ) (m : ℕ) (w : (Fin (m + 2) → Site) → ℝ)
    (x : PinnedFamily Site (m + 2)) : ℝ :=
  k (x.1 (Fin.natAdd m 0) - x.1 (Fin.natAdd m 1)) * w x.1

private def starCoords (m : ℕ) : (PinnedFamily Site (m + 1) × Site) ≃ (Fin (m + 1) → Site) where
  toFun p i := p.1.1 i - p.2
  invFun v := (⟨fun i => v i - v 0, fun i hi => by
    rw [show i = 0 from Fin.ext hi]
    exact sub_self _⟩, -v 0)
  left_inv p := by
    have h := p.1.2 0 rfl
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change p.1.1 i - p.2 - (p.1.1 0 - p.2) = p.1.1 i
      rw [h]
      abel
    · change -(p.1.1 0 - p.2) = p.2
      rw [h, zero_sub, neg_neg]
  right_inv v := by
    funext i
    change v i - v 0 - -v 0 = v i
    abel

private def center {m : ℕ} (B : Finset (Fin m)) (p : Site × Site) (i : Fin m) : Site :=
  if i ∈ B then p.1 else p.2

private def pairCoords {m : ℕ} (B : Finset (Fin (m + 1))) (hB : 0 ∈ B) :
    (PinnedFamily Site (m + 1) × Site × Site) ≃ (Site × (Fin (m + 1) → Site)) where
  toFun p := (p.2.2 - p.2.1, fun i => p.1.1 i - center B p.2 i)
  invFun p :=
    let w := -p.2 0
    let W := (w, w + p.1)
    (⟨fun i => p.2 i + center B W i, fun i hi => by
      rw [show i = 0 from Fin.ext hi]
      simp [center, hB, W, w]⟩, W)
  left_inv p := by
    have h := p.1.2 0 rfl
    have hw : -(p.1.1 0 - center B p.2 0) = p.2.1 := by simp [center, hB, h]
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change p.1.1 i - center B p.2 i +
        center B (-(p.1.1 0 - center B p.2 0), -(p.1.1 0 - center B p.2 0) + (p.2.2 - p.2.1)) i = p.1.1 i
      rw [hw, show p.2.1 + (p.2.2 - p.2.1) = p.2.2 by abel]
      exact sub_add_cancel _ _
    · change (-(p.1.1 0 - center B p.2 0), -(p.1.1 0 - center B p.2 0) + (p.2.2 - p.2.1)) = p.2
      rw [hw, show p.2.1 + (p.2.2 - p.2.1) = p.2.2 by abel]
  right_inv p := by
    apply Prod.ext
    · change -p.2 0 + p.1 - -p.2 0 = p.1
      abel
    · funext i
      change p.2 i + center B (-p.2 0, -p.2 0 + p.1) i -
        center B (-p.2 0, -p.2 0 + p.1) i = p.2 i
      exact add_sub_cancel_right _ _

private theorem product_hasSum {q : Site → ℝ} (hq : HasSum q 1) (m : ℕ) :
    HasSum (fun v : Fin m → Site => ∏ i, q (v i)) 1 := by
  induction m with
  | zero =>
    simpa only [Finset.univ_eq_empty, prod_empty] using
      (hasSum_unique (f := fun _ : Fin 0 → Site => (1 : ℝ)))
  | succ m ih =>
    refine (Fin.consEquiv (fun _ : Fin (m + 1) => Site)).hasSum_iff.mp ?_
    have hh := hasSum_mul_pair hq ih
    rw [one_mul] at hh
    refine hh.congr_fun fun p => ?_
    change (∏ i, q (Fin.cons (α := fun _ => Site) p.1 p.2 i)) = q p.1 * (∏ i, q (p.2 i))
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

private theorem product_nonneg {q : Site → ℝ} (hq : ∀ x, 0 ≤ q x) {m : ℕ}
    (v : Fin m → Site) : 0 ≤ ∏ i, q (v i) := Finset.prod_nonneg fun _ _ => hq _

private theorem summable_test {X : Type*} {w f : X → ℝ} (hw : Summable w)
    (hw0 : ∀ x, 0 ≤ w x) {A : ℝ} (hf : ∀ x, |f x| ≤ A) :
    Summable (fun x => w x * f x) := by
  refine Summable.of_norm_bounded (hw.mul_right A) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
  exact mul_le_mul_of_nonneg_left (hf x) (hw0 x)

private theorem pair_test_hasSum {q : Site → ℝ} (hq : HasSum q 1) (hq0 : ∀ x, 0 ≤ q x)
    (F : Site → Site → ℝ) {A : ℝ} (hF : ∀ a b, |F a b| ≤ A) (m : ℕ) :
    HasSum (fun v : Fin (m + 2) → Site =>
      (∏ i, q (v i)) * F (v (Fin.natAdd m 0)) (v (Fin.natAdd m 1)))
      (∑' p : Site × Site, q p.1 * q p.2 * F p.1 p.2) := by
  let f (p : Site × Site) := q p.1 * q p.2 * F p.1 p.2
  have hf : Summable f := summable_test (hasSum_mul_pair hq hq).summable
    (fun p => mul_nonneg (hq0 p.1) (hq0 p.2)) (fun p => hF p.1 p.2)
  let e : ((Fin m → Site) × (Site × Site)) ≃ (Fin (m + 2) → Site) :=
    (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv Site).symm).trans (Fin.appendEquiv m 2)
  apply e.hasSum_iff.mp
  have hh := hasSum_mul_pair (product_hasSum hq m) hf.hasSum
  rw [one_mul] at hh
  refine hh.congr_fun fun p => ?_
  change (∏ i, q (Fin.append p.1 ![p.2.1, p.2.2] i)) *
      F (Fin.append p.1 ![p.2.1, p.2.2] (Fin.natAdd m 0))
        (Fin.append p.1 ![p.2.1, p.2.2] (Fin.natAdd m 1)) =
    (∏ i, q (p.1 i)) * f p.2
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, f, mul_assoc]

private theorem tsum_pair_test_flip {q k : Site → ℝ} (hq : ∀ x, q (-x) = q x) (d : Site) :
    (∑' p : Site × Site, q p.1 * q p.2 * k (p.1 - p.2 + d)) =
      ∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2 + d) := by
  rw [← (Equiv.prodCongr (Equiv.refl Site) (Equiv.neg Site)).tsum_eq
    (fun p : Site × Site => q p.1 * q p.2 * k (p.1 - p.2 + d))]
  refine tsum_congr fun p => ?_
  change q p.1 * q (-p.2) * k (p.1 - -p.2 + d) = _
  rw [hq, sub_neg_eq_add]

/-- The quartic tree has the two-site marginal in line 2037. -/
theorem quartic_contact {ε : ℝ} {g : ENNReal} {lam R : ℝ} {k : Site → ℝ} {A : ℝ}
    (h : ShapeSeriesConverge ε g lam R) (he : ∀ x, profileWeight ε g lam R (-x) = profileWeight ε g lam R x)
    (hk : ∀ x, |k x| ≤ A) :
    HasSum (contactWeight k 2 (quarticTree ε g lam R))
      (∑' p : Site × Site, profileWeight ε g lam R p.1 * profileWeight ε g lam R p.2 * k (p.1 + p.2)) := by
  let q := profileWeight ε g lam R
  let f (v : Fin 4 → Site) := (∏ i, q (v i)) * k (v 2 - v 3)
  have hf := pair_test_hasSum h.profile.2 h.profile.1 (fun a b => k (a - b)) (fun a b => hk _) 2
  have hsum : HasSum f (∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2)) := by
    have hh := tsum_pair_test_flip (k := k) he 0
    simp only [add_zero] at hh
    change HasSum f (∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2))
    rw [← hh]
    exact hf
  have hs := (starCoords 3).hasSum_iff.mpr hsum
  refine hs.prod_fiberwise fun x => ?_
  have hval : (∑' w : Site, f (starCoords 3 (x, w))) = contactWeight k 2 (quarticTree ε g lam R) x := by
    change (∑' w : Site, (∏ i, q (x.1 i - w)) * k (x.1 2 - w - (x.1 3 - w))) = _
    rw [contactWeight, quarticTree, starShape, ← tsum_mul_left]
    refine tsum_congr fun w => ?_
    have hdiff : x.1 2 - w - (x.1 3 - w) = x.1 2 - x.1 3 := by abel
    rw [hdiff, mul_comm]
    rfl
  exact hval ▸ (hs.summable.prod_factor x).hasSum

private def centerEdge (B : Finset (Fin 6)) (d : Site) : Site :=
  (if (4 : Fin 6) ∈ B then 0 else d) - (if (5 : Fin 6) ∈ B then 0 else d)

private theorem centerEdge_eq (B : Finset (Fin 6)) (w d : Site) :
    center B (w, w + d) 4 - center B (w, w + d) 5 = centerEdge B d := by
  unfold center centerEdge
  split_ifs
  · simp
  · rw [← neg_sub, add_sub_cancel_left, zero_sub]
  · rw [add_sub_cancel_left, sub_zero]
  · simp

/-- Summing the leading sextic tree over its two center coordinates. -/
theorem sextic_contact {ε : ℝ} {g : ENNReal} {lam R : ℝ} {k : Site → ℝ} {A : ℝ}
    (h : ShapeSeriesConverge ε g lam R) (he : ∀ x, profileWeight ε g lam R (-x) = profileWeight ε g lam R x)
    (hk : ∀ x, |k x| ≤ A) (B : Finset (Fin 6)) (hB : 0 ∈ B) :
    HasSum (contactWeight k 4 (sexticTree ε g lam R B))
      (if ((4 : Fin 6) ∈ B ↔ (5 : Fin 6) ∈ B) then
        ∑' p : Site × Site, profileWeight ε g lam R p.1 * profileWeight ε g lam R p.2 * k (p.1 + p.2)
      else ∑' p : Site × Site × Site, k (p.1 + p.2.1 + p.2.2) * tripleWeight (profileWeight ε g lam R) p) := by
  classical
  let q := profileWeight ε g lam R
  let H (d : Site) (a b : Site) := k (a - b + centerEdge B d)
  let f (p : Site × (Fin 6 → Site)) := q p.1 * ((∏ i, q (p.2 i)) * H p.1 (p.2 4) (p.2 5))
  have hs : Summable f := by
    refine (summable_test (hasSum_mul_pair h.profile.2 (product_hasSum h.profile.2 6)).summable
      (fun p => mul_nonneg (h.profile.1 p.1) (product_nonneg h.profile.1 p.2))
      (f := fun p => H p.1 (p.2 4) (p.2 5)) (fun _ => hk _)).congr ?_
    intro p
    exact mul_assoc _ _ _
  have ht := hs.hasSum
  rw [hs.tsum_prod] at ht
  have hfib (d : Site) :
      HasSum (fun v : Fin 6 → Site => f (d, v)) (q d *
        ∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2 + centerEdge B d)) := by
    rw [← tsum_pair_test_flip he]
    exact (pair_test_hasSum h.profile.2 h.profile.1 (H d) (fun _ _ => hk _) 4).mul_left (q d)
  simp_rw [(hfib _).tsum_eq] at ht
  have hz : (∑' d : Site, q d * ∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2 + centerEdge B d)) =
      if ((4 : Fin 6) ∈ B ↔ (5 : Fin 6) ∈ B) then
        ∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2)
      else ∑' p : Site × Site × Site, k (p.1 + p.2.1 + p.2.2) * tripleWeight q p := by
    have hpos : (∑' d : Site, q d * ∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2 + d)) =
        ∑' p : Site × Site × Site, k (p.1 + p.2.1 + p.2.2) * tripleWeight q p := by
      rw [(summable_triple_test h.profile.2 h.profile.1 hk).tsum_prod]
      refine tsum_congr fun d => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [show p.1 + p.2 + d = d + p.1 + p.2 by abel]
      unfold tripleWeight
      ring
    by_cases h4 : (4 : Fin 6) ∈ B <;> by_cases h5 : (5 : Fin 6) ∈ B
    · simp only [centerEdge, h4, h5, ↓reduceIte, sub_self, add_zero, iff_self]
      rw [tsum_mul_right, h.profile.2.tsum_eq, one_mul]
    · simp only [centerEdge, h4, h5, ↓reduceIte, zero_sub, iff_false, not_true_eq_false]
      rw [← (Equiv.neg Site).tsum_eq (fun d => q d * ∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2 + -d))]
      have hqneg : ∀ x, q (-x) = q x := he
      simpa only [Equiv.neg_apply, hqneg, neg_neg] using hpos
    · simpa only [centerEdge, h4, h5, ↓reduceIte, sub_zero, false_iff, not_true_eq_false] using hpos
    · simp only [centerEdge, h4, h5, ↓reduceIte, sub_self, add_zero, iff_self]
      rw [tsum_mul_right, h.profile.2.tsum_eq, one_mul]
  rw [hz] at ht
  have hs' := (pairCoords B hB).hasSum_iff.mpr ht
  refine hs'.prod_fiberwise fun x => ?_
  have hval : (∑' p : Site × Site, f (pairCoords B hB (x, p))) =
      contactWeight k 4 (sexticTree ε g lam R B) x := by
    rw [contactWeight, sexticTree, pairShape, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hd := centerEdge_eq B p.1 (p.2 - p.1)
    rw [add_comm p.1, sub_add_cancel] at hd
    change q (p.2 - p.1) * ((∏ i, q (x.1 i - center B p i)) *
      k (x.1 4 - center B p 4 - (x.1 5 - center B p 5) + centerEdge B (p.2 - p.1))) = _
    rw [← hd, show x.1 4 - center B p 4 - (x.1 5 - center B p 5) +
      (center B p 4 - center B p 5) = x.1 4 - x.1 5 by abel]
    change q (p.2 - p.1) * ((∏ i, q (x.1 i - center B p i)) * _) =
      k (x.1 4 - x.1 5) * (q (p.2 - p.1) * ∏ i, q (x.1 i - center B p i))
    ring
  exact hval ▸ (hs'.summable.prod_factor x).hasSum

end Phi44Eps.Proofs.Coupling
