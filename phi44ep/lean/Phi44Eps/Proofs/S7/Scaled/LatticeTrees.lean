module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Scaled.TreeSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Changes of variables for the tree convolutions

A jump on a leaf replaces its profile by the convoluted profile. Joining
two quartic trees instead replaces the bridge profile in the two-centre tree
(line 1889).
-/

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Scaled

private def sumPair : (Site × Site) ≃ (Site × Site) where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

public theorem summable_conv {q p : Site → ℝ} (hq : Summable q) (hp : Summable p) :
    Summable (siteConv q p) := by
  have h := (sumPair.symm.summable_iff.2 (summable_mul_pair hq hp)).prod
  exact h.congr fun x => rfl

public theorem conv_nonneg {q p : Site → ℝ} (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a) :
    ∀ x, 0 ≤ siteConv q p x :=
  fun _ => tsum_nonneg fun _ => mul_nonneg (hq _) (hp _)

private theorem summable_conv_at {q p : Site → ℝ} (hq : Summable q) (hp : Summable p) (x : Site) :
    Summable fun w : Site => q w * p (x - w) :=
  (summable_mul_pair hq hp).comp_injective (fun _ _ h => (Prod.mk.inj h).1)

private theorem conv_shift (q p : Site → ℝ) (x c : Site) :
    (∑' b : Site, q (x - b) * p (b - c)) = siteConv q p (x - c) := by
  rw [← (Equiv.subLeft x).tsum_eq (fun b => q (x - b) * p (b - c)), siteConv]
  refine tsum_congr fun z => ?_
  change q (x - (x - z)) * p (x - z - c) = q z * p (x - c - z)
  rw [sub_sub_cancel, show x - z - c = x - c - z by abel]

private theorem conv_shift_summable {q p : Site → ℝ} (hq : Summable q) (hp : Summable p) (x c : Site) :
    Summable fun b : Site => q (x - b) * p (b - c) := by
  refine ((Equiv.subLeft x).summable_iff.2 (summable_conv_at hq hp (x - c))).congr fun z => ?_
  change q (x - z) * p (x - c - (x - z)) = q (x - z) * p (z - c)
  rw [show x - c - (x - z) = z - c by abel]

private theorem transfer_jump {J : Type} {q p : Site → ℝ} (hq : Summable q) (hp : Summable p)
    (hq0 : ∀ z, 0 ≤ q z) (hp0 : ∀ z, 0 ≤ p z)
    (c : J → Site) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (x : Site)
    (hs : Summable fun j => w j * siteConv q p (x - c j)) :
    (∑' b : Site, q (x - b) * ∑' j, w j * p (b - c j)) =
      ∑' j, w j * siteConv q p (x - c j) := by
  let F (t : J × Site) := w t.1 * (q (x - t.2) * p (t.2 - c t.1))
  have hF0 (t : J × Site) : 0 ≤ F t := mul_nonneg (hw t.1) (mul_nonneg (hq0 _) (hp0 _))
  have hi (j : J) : Summable (fun b => F (j, b)) := (conv_shift_summable hq hp x (c j)).mul_left (w j)
  have he (j : J) : (∑' b, F (j, b)) = w j * siteConv q p (x - c j) := by
    change (∑' b, w j * (q (x - b) * p (b - c j))) = _
    rw [tsum_mul_left, conv_shift]
  have ho : Summable (fun j => ∑' b, F (j, b)) := hs.congr fun j => (he j).symm
  have hF : Summable F := (summable_prod_of_nonneg hF0).2 ⟨hi, ho⟩
  have hF' : Summable (fun t : Site × J => F t.swap) := (Equiv.prodComm Site J).summable_iff.2 hF
  calc
    _ = ∑' b : Site, ∑' j, F (j, b) := by
      refine tsum_congr fun b => ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by simp only [F]; ring
    _ = ∑' t : Site × J, F t.swap := hF'.tsum_prod.symm
    _ = ∑' t, F t := (Equiv.prodComm Site J).tsum_eq F
    _ = _ := hF.tsum_prod.trans (tsum_congr he)

public theorem jump_star {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → Site)
    {q p : Site → ℝ} (hq : Summable q) (hp : Summable p) (hq0 : ∀ z, 0 ≤ q z) (hp0 : ∀ z, 0 ≤ p z) :
    jumpShape q i (starShape fun _ => p) x =
      starShape (Function.update (fun _ => p) i (siteConv q p)) x := by
  let w (a : Site) := ∏ j ∈ univ.erase i, p (x j - a)
  have he (b a : Site) :
      ∏ j, p (Function.update x i b j - a) = w a * p (b - a) := by
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]
  have hs : Summable (fun a => w a * siteConv q p (x i - a)) := by
    refine (summable_star_at i x (Function.update (fun _ => p) i (siteConv q p)) (fun j => ?_)).congr (fun a => update_product p (siteConv q p) (fun j => x j - a) i)
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using summable_conv hq hp
    · simpa only [Function.update_of_ne h] using hp
  simp only [jumpShape, starShape, he, update_product]
  exact transfer_jump hq hp hq0 hp0 id w (fun _ => prod_nonneg fun _ _ => hp0 _) (x i) hs

public theorem jump_pair {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → Site)
    (B : Finset ι) {q p : Site → ℝ} (hq : Summable q) (hp : Summable p)
    (hq0 : ∀ z, 0 ≤ q z) (hp0 : ∀ z, 0 ≤ p z) :
    jumpShape q i (pairShape B p fun _ => p) x =
      pairShape B p (Function.update (fun _ => p) i (siteConv q p)) x := by
  let c (a : Site × Site) (j : ι) := if j ∈ B then a.1 else a.2
  let w (a : Site × Site) := p (a.2 - a.1) * ∏ j ∈ univ.erase i, p (x j - c a j)
  have he (b : Site) (a : Site × Site) :
      p (a.2 - a.1) * (∏ j, p (Function.update x i b j - c a j)) = w a * p (b - c a i) := by
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self, ← mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]
  have hs : Summable (fun a => w a * siteConv q p (x i - c a i)) := by
    refine (summable_pair_at i x B p (Function.update (fun _ => p) i (siteConv q p)) hp (fun j => ?_)).congr (fun a => ?_)
    · by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using summable_conv hq hp
      · simpa only [Function.update_of_ne h] using hp
    · rw [update_product]
      exact (mul_assoc _ _ _).symm
  simp only [jumpShape, pairShape]
  change (∑' b : Site, q (x i - b) * ∑' a : Site × Site,
    p (a.2 - a.1) * (∏ j, p (Function.update x i b j - c a j))) =
      ∑' a : Site × Site, p (a.2 - a.1) *
        ∏ j, Function.update (fun _ : ι => p) i (siteConv q p) j (x j - c a j)
  simp only [he, update_product, ← mul_assoc]
  exact transfer_jump hq hp hq0 hp0 (fun a => c a i) w
    (fun _ => mul_nonneg (hp0 _) (prod_nonneg fun _ _ => hp0 _)) (x i) hs

private theorem bridge_sum {p k : Site → ℝ} (hp : Summable p) (hk : Summable k)
    (hp0 : ∀ z, 0 ≤ p z) (hk0 : ∀ z, 0 ≤ k z)
    (hpE : ∀ z, p (-z) = p z) (hkE : ∀ z, k (-z) = k z) (c d : Site) :
    (∑' a : Site × Site, k (a.1 - a.2) * (p (a.1 - c) * p (a.2 - d))) =
      siteConv (siteConv p k) p (d - c) := by
  let F (a : Site × Site) := k (a.1 - a.2) * (p (a.1 - c) * p (a.2 - d))
  have hpC := (Equiv.subRight c).summable_iff.2 hp
  have hpD := (Equiv.subRight d).summable_iff.2 hp
  have hf : Summable F := by
    refine ((summable_mul_pair hpC hpD).mul_left (∑' x, k x)).of_nonneg_of_le
      (fun a => mul_nonneg (hk0 _) (mul_nonneg (hp0 _) (hp0 _))) (fun a => ?_)
    exact mul_le_mul_of_nonneg_right (hk.le_tsum _ (fun _ _ => hk0 _)) (mul_nonneg (hp0 _) (hp0 _))
  have ha (b : Site) : (∑' a : Site, F (a, b)) = p (b - d) * siteConv p k (b - c) := by
    rw [siteConv, ← (Equiv.subRight c).tsum_eq (fun z => p z * k (b - c - z)), ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    have he : k (a - b) = k (b - a) := by rw [← hkE (b - a), neg_sub]
    change k (a - b) * (p (a - c) * p (b - d)) =
      p (b - d) * (p (a - c) * k (b - c - (a - c)))
    rw [he, show b - c - (a - c) = b - a by abel]
    ring
  change (∑' a, F a) = _
  rw [show (∑' a, F a) = ∑' b, ∑' a, F (a, b) from
    ((Equiv.prodComm Site Site).tsum_eq F).symm.trans ((Equiv.prodComm Site Site).summable_iff.2 hf).tsum_prod]
  refine Eq.trans (tsum_congr ha) ?_
  rw [siteConv, ← (Equiv.subRight c).tsum_eq
    (fun y => siteConv p k y * p (d - c - y))]
  refine tsum_congr fun b => ?_
  change p (b - d) * siteConv p k (b - c) =
    siteConv p k (b - c) * p (d - c - (b - c))
  rw [show d - c - (b - c) = -(b - d) by abel, hpE, mul_comm]

private noncomputable def bridgeTerm (f h p k : Site → ℝ) (t : (Site × Site) × (Site × Site)) : ℝ :=
  (f t.1.1 * h t.1.2) * (k (t.2.1 - t.2.2) * (p (t.2.1 - t.1.1) * p (t.2.2 - t.1.2)))

private theorem bridgeTerm_summable {f h p k : Site → ℝ}
    (hp : Summable p) (hk : Summable k) (hp0 : ∀ z, 0 ≤ p z) (hk0 : ∀ z, 0 ≤ k z)
    (hf0 : ∀ z, 0 ≤ f z) (hh0 : ∀ z, 0 ≤ h z) (s : Site × Site) :
    Summable fun a : Site × Site => bridgeTerm f h p k (s, a) := by
  have hnon := mul_nonneg (hf0 s.1) (hh0 s.2)
  have h₁ := (Equiv.subRight s.1).summable_iff.2 hp
  have h₂ := (Equiv.subRight s.2).summable_iff.2 hp
  have hab := (summable_mul_pair h₁ h₂).mul_left ((f s.1 * h s.2) * ∑' x, k x)
  refine Summable.of_nonneg_of_le
    (fun a => mul_nonneg hnon (mul_nonneg (hk0 (a.1 - a.2)) (mul_nonneg (hp0 _) (hp0 _))))
    (fun a => ?_) hab
  change (f s.1 * h s.2) * (k (a.1 - a.2) * (p (a.1 - s.1) * p (a.2 - s.2))) ≤
    ((f s.1 * h s.2) * ∑' x, k x) * (p (a.1 - s.1) * p (a.2 - s.2))
  calc
    _ ≤ (f s.1 * h s.2) * ((∑' x, k x) * (p (a.1 - s.1) * p (a.2 - s.2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk.le_tsum _ (fun _ _ => hk0 _))
        (mul_nonneg (hp0 _) (hp0 _))) hnon
    _ = _ := (mul_assoc _ _ _).symm

private theorem bridge_double {f h p k : Site → ℝ}
    (hp : Summable p) (hk : Summable k) (hp0 : ∀ z, 0 ≤ p z) (hk0 : ∀ z, 0 ≤ k z)
    (hpE : ∀ z, p (-z) = p z) (hkE : ∀ z, k (-z) = k z)
    (hf0 : ∀ z, 0 ≤ f z) (hh0 : ∀ z, 0 ≤ h z)
    (hf : ∀ a, Summable (fun c : Site => p (a - c) * f c))
    (hh : ∀ b, Summable (fun d : Site => p (b - d) * h d))
    (hs : Summable (fun s : Site × Site => siteConv (siteConv p k) p (s.2 - s.1) * (f s.1 * h s.2))) :
    (∑' a : Site × Site, k (a.1 - a.2) * ((∑' c : Site, p (a.1 - c) * f c) *
      (∑' d : Site, p (a.2 - d) * h d))) =
      ∑' s : Site × Site, siteConv (siteConv p k) p (s.2 - s.1) * (f s.1 * h s.2) := by
  let V := bridgeTerm f h p k
  have hEq (s : Site × Site) : (∑' a : Site × Site, V (s,a)) =
      siteConv (siteConv p k) p (s.2 - s.1) * (f s.1 * h s.2) := by
    change (∑' a : Site × Site, (f s.1 * h s.2) *
      (k (a.1 - a.2) * (p (a.1 - s.1) * p (a.2 - s.2)))) = _
    rw [tsum_mul_left, bridge_sum hp hk hp0 hk0 hpE hkE, mul_comm]
  have hV0 (t : (Site × Site) × (Site × Site)) : 0 ≤ V t :=
    mul_nonneg (mul_nonneg (hf0 _) (hh0 _)) (mul_nonneg (hk0 _) (mul_nonneg (hp0 _) (hp0 _)))
  have hi (s : Site × Site) : Summable (fun a : Site × Site => V (s,a)) :=
    bridgeTerm_summable hp hk hp0 hk0 hf0 hh0 s
  have ho : Summable (fun s => ∑' a : Site × Site, V (s,a)) := hs.congr fun s => (hEq s).symm
  have hV : Summable V := (summable_prod_of_nonneg hV0).2 ⟨hi, ho⟩
  have hswap : Summable (fun t : (Site × Site) × (Site × Site) => V t.swap) :=
    (Equiv.prodComm (Site × Site) (Site × Site)).summable_iff.2 hV
  calc
    _ = ∑' a : Site × Site, ∑' s : Site × Site, V (s,a) := by
      refine tsum_congr fun a => ?_
      rw [(hf a.1).tsum_mul_tsum (hh a.2) (summable_mul_pair (hf a.1) (hh a.2)), ← tsum_mul_left]
      refine tsum_congr fun s => ?_
      simp only [V, bridgeTerm]
      ring
    _ = ∑' t : (Site × Site) × (Site × Site), V t.swap := hswap.tsum_prod.symm
    _ = ∑' t, V t := (Equiv.prodComm (Site × Site) (Site × Site)).tsum_eq V
    _ = _ := hV.tsum_prod.trans (tsum_congr hEq)

private theorem pair_prod_split {ι : Type} [Fintype ι] [DecidableEq ι] (B : Finset ι)
    (p : Site → ℝ) (x : ι → Site) (s : Site × Site) :
    (∏ j, p (x j - if j ∈ B then s.1 else s.2)) =
      (∏ j : B, p (x j - s.1)) * (∏ j : (Bᶜ : Finset ι), p (x j - s.2)) := by
  rw [← prod_mul_prod_compl B (fun j => p (x j - if j ∈ B then s.1 else s.2)),
    prod_coe_sort B (fun j => p (x j - s.1)), prod_coe_sort Bᶜ (fun j => p (x j - s.2))]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [ite_eq_left hj]
  · exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_compl.1 hj)]

public theorem join_star {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    {p : Site → ℝ} (hp : Summable p) (hp0 : ∀ z, 0 ≤ p z) (hpE : ∀ z, p (-z) = p z)
    {R : ℝ} (hk : Summable (smoothingKernel R)) (hk0 : ∀ z, 0 ≤ smoothingKernel R z)
    (hkE : ∀ z, smoothingKernel R (-z) = smoothingKernel R z)
    (B : Finset ι) (x : ι → Site) :
    joinShape R B (starShape fun _ => p) (starShape fun _ => p) x =
      pairShape B (siteConv (siteConv p (smoothingKernel R)) p) (fun _ => p) x := by
  let f (c : Site) := ∏ j : B, p (x j - c)
  let h (d : Site) := ∏ j : (Bᶜ : Finset ι), p (x j - d)
  let k := smoothingKernel R
  have hf (a : Site) : Summable (fun c : Site => p (a - c) * f c) := by
    refine (summable_star_at none (attachSite (fun j : B => x j) a) (fun _ => p) (fun _ => hp)).congr fun c => ?_
    rw [Fintype.prod_option]
    rfl
  have hh (b : Site) : Summable (fun d : Site => p (b - d) * h d) := by
    refine (summable_star_at none (attachSite (fun j : (Bᶜ : Finset ι) => x j) b)
      (fun _ => p) (fun _ => hp)).congr fun d => ?_
    rw [Fintype.prod_option]
    rfl
  have hs : Summable (fun s : Site × Site => siteConv (siteConv p k) p (s.2 - s.1) * (f s.1 * h s.2)) :=
    (summable_pair_at i x B (siteConv (siteConv p k) p) (fun _ => p)
      (summable_conv (summable_conv hp hk) hp) (fun _ => hp)).congr fun s =>
        congrArg (siteConv (siteConv p k) p (s.2 - s.1) * ·) (pair_prod_split B p x s)
  have hf0 (z : Site) : 0 ≤ f z := prod_nonneg fun _ _ => hp0 _
  have hh0 (z : Site) : 0 ≤ h z := prod_nonneg fun _ _ => hp0 _
  simp only [joinShape, starShape, Fintype.prod_option, attachSite, Option.elim, pairShape, pair_prod_split]
  exact bridge_double hp hk hp0 hk0 hpE hkE hf0 hh0 hf hh hs

end Phi44Eps.Proofs.Scaled
