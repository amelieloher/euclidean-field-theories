module

public import SigmaModel.Statements.Spin.Covariance
public import SigmaModel.Proofs.Obs.Trace.Star

/-! Weighted common-centre row sums and mass restoration, L3721–L3727. -/

public section

namespace SigmaModel.SpinSameAncestor

open ObsTrace

theorem star_of_norm {c : ℝ} {o : Lattice} {p : Lattice → ℝ} {K : ℝ}
    (hp : StarLe c o p K) : StarLe c o p (spinStarNorm c o p) := by
  have hn (z : Lattice) :
      0 ≤ weight c (euclNorm (z - o)) * |p z| :=
    mul_nonneg (weight_nonneg c (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hs : Summable (fun z => weight c (euclNorm (z - o)) * |p z|) :=
    summable_of_sum_le hn hp
  intro S
  exact hs.sum_le_tsum S (fun z _ => hn z)

private theorem commonSup_nonneg (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (c : ℝ) (i : ℕ) (o : Lattice) (u : Lattice →₀ ℝ) :
    0 ≤ sSup (insert 0 ((↑(u.support ×ˢ u.support) : Set (Lattice × Lattice)).image
      fun xy => spinStarNorm c o
        (fun v => predChain g C 0 i xy.1 v - predChain g C 0 i xy.2 v))) := by
  apply le_csSup _ (Set.mem_insert _ _)
  exact (((u.support ×ˢ u.support).finite_toSet.image _).insert 0).bddAbove

/-- Each row difference on the common support is controlled by the defect parameter. -/
theorem row_sub_norm_le {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {c : ℝ} {i : ℕ} {o : Lattice} {u : Lattice →₀ ℝ} {x y : Lattice}
    (hx : x ∈ u.support) (hy : y ∈ u.support) :
    spinStarNorm c o (fun v => predChain g C 0 i x v - predChain g C 0 i y v) ≤
      spinCommonDelta g C c i o u := by
  unfold spinCommonDelta
  have hm : (x,y) ∈ u.support ×ˢ u.support := Finset.mem_product.mpr ⟨hx, hy⟩
  let f : Lattice × Lattice → ℝ := fun xy =>
    spinStarNorm c o (fun v => predChain g C 0 i xy.1 v - predChain g C 0 i xy.2 v)
  have hfinite : (insert 0 (f '' (↑(u.support ×ˢ u.support) :
      Set (Lattice × Lattice)))).Finite :=
    ((u.support ×ˢ u.support).finite_toSet.image f).insert 0
  have h := le_csSup hfinite.bddAbove
    (Set.mem_insert_of_mem 0 (Set.mem_image_of_mem f (show (x,y) ∈
      (↑(u.support ×ˢ u.support) : Set (Lattice × Lattice)) from hm)))
  exact h.trans (le_add_of_nonneg_left (abs_nonneg _))

/-- At a common centre, the pair defects bound the row differences in every finite sum. -/
theorem row_sub_star_le {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {c B : ℝ} {i : ℕ} {o : Lattice} {u : Lattice →₀ ℝ}
    (h : ∀ x ∈ u.support, StarLe c o (predChain g C 0 i x) B)
    {x y : Lattice} (hx : x ∈ u.support) (hy : y ∈ u.support) :
    StarLe c o (fun v => predChain g C 0 i x v - predChain g C 0 i y v)
      (spinCommonDelta g C c i o u) :=
  star_mono (star_of_norm (star_sub (h x hx) (h y hy))) (row_sub_norm_le hx hy)

/-- The defect is uniformly bounded whenever each row is uniformly bounded. -/
theorem commonDelta_bounds {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {c B : ℝ} {i : ℕ} {o : Lattice} {u : Lattice →₀ ℝ} (hB : 0 ≤ B)
    (hu : u.sum (fun _ a => |a|) ≤ 1)
    (h : ∀ x ∈ u.support, StarLe c o (predChain g C 0 i x) B) :
    |u.sum (fun _ a => a)| ≤ spinCommonDelta g C c i o u ∧
      spinCommonDelta g C c i o u ≤ 1 + 2 * B := by
  constructor
  · exact le_add_of_nonneg_right (commonSup_nonneg g C c i o u)
  · unfold spinCommonDelta
    have hm : |u.sum (fun _ a => a)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans hu
    apply add_le_add hm
    apply csSup_le (Set.insert_nonempty _ _)
    rintro z (rfl | ⟨xy, hxy, rfl⟩)
    · positivity
    · have hh := Finset.mem_product.mp (Finset.mem_coe.mp hxy)
      have hs := star_sub (h _ hh.1) (h _ hh.2)
      have h0 (v : Lattice) :
          0 ≤ weight c (euclNorm (v-o)) *
            |predChain g C 0 i xy.1 v - predChain g C 0 i xy.2 v| :=
        mul_nonneg (weight_nonneg _ (Real.sqrt_nonneg _)) (abs_nonneg _)
      exact (Real.tsum_le_of_sum_le h0 hs).trans_eq (by ring)

/-- Mass restoration preserves a weighted row bound, including for signed zero-mass rows. -/
theorem sharp_weight_bound {S : Finset Lattice} (o : S) (r : ℝ)
    {c B : ℝ} (hc : 0 ≤ c) {p : Lattice → ℝ} (hp : StarLe c o.1 p B) :
    (∑ y : S, weight c (euclNorm (y.1-o.1)) * |spinSharp o r p y|) ≤
      |∑' z, p z| + 2 * B := by
  classical
  let w := fun y : S => weight c (euclNorm (y.1-o.1))
  let q := fun y : S => if euclNorm (y.1-o.1) ≤ r/10 then p y.1 else 0
  have hw (y : S) : 1 ≤ w y := one_le_weight hc (Real.sqrt_nonneg _)
  have hq : (∑ y, w y * |q y|) ≤ B := by
    calc
      _ ≤ ∑ y : S, w y * |p y.1| := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw y))
        dsimp [q]
        split <;> simp
      _ ≤ B := by
        let f := fun y : Lattice => weight c (euclNorm (y-o.1)) * |p y|
        change (∑ y : S, f y.1) ≤ B
        rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f]
        exact hp S
  have hqa : |∑ y, q y| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans hq)
    exact le_mul_of_one_le_left (abs_nonneg _) (hw y)
  have ho : w o = 1 := by simp [w, weight, euclNorm]
  let M := (∑' z, p z) - ∑ y, q y
  have hM : |M| ≤ |∑' z, p z| + B := (abs_sub _ _).trans (add_le_add_right hqa _)
  calc
    _ ≤ ∑ y : S, w y * (|q y| + if y = o then |M| else 0) := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw y))
      change |q y + if y = o then M else 0| ≤ _
      split
      · exact abs_add_le _ _
      · simp
    _ = (∑ y, w y * |q y|) + |M| := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ho, one_mul]
    _ ≤ _ := by linarith

theorem sharp_sub {S : Finset Lattice} (o : S) (r : ℝ)
    {p q : Lattice → ℝ} (hp : Summable p) (hq : Summable q) :
    spinSharp o r (fun z => p z - q z) = spinSharp o r p - spinSharp o r q := by
  classical
  funext y
  unfold spinSharp
  simp only [Pi.sub_apply, hp.tsum_sub hq]
  have he (z : S) :
      (if euclNorm (z.1 - o.1) ≤ r / 10 then p z.1 - q z.1 else 0) =
      (if euclNorm (z.1 - o.1) ≤ r / 10 then p z.1 else 0) -
      (if euclNorm (z.1 - o.1) ≤ r / 10 then q z.1 else 0) := by
    split <;> simp_all
  simp_rw [he, Finset.sum_sub_distrib]
  split_ifs <;> ring

/-- For mass-one rows the restored difference has at most twice the original budget. -/
theorem sharp_sub_weight {S : Finset Lattice} (o : S) (r : ℝ)
    {c B : ℝ} (hc : 0 ≤ c) {p q : Lattice → ℝ} (hp : HasSum p 1) (hq : HasSum q 1)
    (h : StarLe c o.1 (fun z => p z - q z) B) :
    (∑ y : S, weight c (euclNorm (y.1-o.1)) * |spinSharp o r p y-spinSharp o r q y|) ≤
      2 * B := by
  have hm : HasSum (fun z => p z - q z) 0 := by
    simpa only [sub_self] using hp.sub hq
  have H := sharp_weight_bound o r hc h
  rw [hm.tsum_eq, abs_zero, zero_add, sharp_sub o r hp.summable hq.summable] at H
  exact H

/-- A finite signed combination of mass-restored rows has a weighted budget
controlled by its mass and by the common-centre defect. -/
theorem sharp_combination {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {c B : ℝ} {i : ℕ} {o : Lattice} {u : Lattice →₀ ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hu : u.sum (fun _ a => |a|) ≤ 1)
    (h : ∀ x ∈ u.support, StarLe c o (predChain g C 0 i x) B)
    (hMass : ∀ x ∈ u.support, HasSum (predChain g C 0 i x) 1)
    {S : Finset Lattice} (Y : S) (hY : Y.1 = o) (r : ℝ) :
    (∑ y : S, weight c (euclNorm (y.1-o)) *
      |u.sum (fun x a => a * spinSharp Y r (predChain g C 0 i x) y)|) ≤
      (3+2*B) * spinCommonDelta g C c i o u := by
  classical
  let δ := spinCommonDelta g C c i o u
  have hδ := (commonDelta_bounds hB hu h).1
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans hδ
  by_cases hem : u.support.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hem
    let p x y := spinSharp Y r (predChain g C 0 i x) y
    let w (y : S) := weight c (euclNorm (y.1-o))
    let m := u.sum (fun _ a => a)
    have hdecomp (y : S) : u.sum (fun x a => a * p x y) =
        m*p x₀ y + ∑ x ∈ u.support, u x * (p x y-p x₀ y) := by
      simp only [m, Finsupp.sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hp : ∑ y : S, w y * |p x₀ y| ≤ 1+2*B := by
      have H := sharp_weight_bound Y r hc (hY.symm ▸ h x₀ hx₀)
      rw [(hMass x₀ hx₀).tsum_eq, abs_one, hY] at H
      exact H
    have hd (x : Lattice) (hx : x ∈ u.support) :
        ∑ y : S, w y * |p x y-p x₀ y| ≤ 2*δ := by
      have H := sharp_sub_weight Y r hc (hMass x hx) (hMass x₀ hx₀)
        (hY.symm ▸ row_sub_star_le h hx hx₀)
      rw [hY] at H
      exact H
    calc
      _ ≤ ∑ y : S, w y *
          (|m| * |p x₀ y| + ∑ x ∈ u.support, |u x| * |p x y-p x₀ y|) := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ (Real.sqrt_nonneg _))
        rw [hdecomp, ← abs_mul]
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ = |m| * (∑ y : S, w y * |p x₀ y|) +
          ∑ x ∈ u.support, |u x| * (∑ y : S, w y * |p x y-p x₀ y|) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun y _ => by ring)
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_congr rfl (fun y _ => by ring)
      _ ≤ |m| * (1+2*B) + ∑ x ∈ u.support, |u x| * (2*δ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
          (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hd x hx) (abs_nonneg _))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have h1 := mul_le_mul_of_nonneg_right hδ (show 0 ≤ 1+2*B by positivity)
        have h2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*δ by positivity)
        change |m| * (1 + 2 * B) + u.sum (fun _ a => |a|) * (2 * δ) ≤ _
        change |m| ≤ δ at hδ
        change |m| * (1+2*B) ≤ δ*(1+2*B) at h1
        change _ ≤ (3+2*B)*δ
        linarith only [h1,h2]
  · have he : u.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    simp only [Finsupp.sum, he, Finset.sum_empty, abs_zero, mul_zero, Finset.sum_const_zero]
    positivity

end SigmaModel.SpinSameAncestor

