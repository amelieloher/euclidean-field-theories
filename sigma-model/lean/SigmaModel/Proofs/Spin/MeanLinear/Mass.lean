module

public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Proofs.Lift.BandFine.Geometry

/-!
# Grouped descendant masses
The disjoint coarse-cell square sum in L3633, used in SpinMeanLinearComparison.
-/

public section

namespace SigmaModel.SpinMeanLinear

open SpinMeanProof

noncomputable section

/-- The absolute mass of a sum of arrays is bounded by the sum of their masses,
also after multiplication by a nonnegative site weight. -/
theorem weighted_abs_sum {I J : Type} [Fintype I] (a : I → J →₀ ℝ)
    (w : J → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ i, a i).sum (fun x v => w x * |v|) ≤
      ∑ i, (a i).sum (fun x v => w x * |v|) := by
  classical
  let U := Finset.univ.biUnion (fun i => (a i).support)
  have hs (i : I) : (a i).support ⊆ U := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hsum : (∑ i, a i).support ⊆ U := by
    intro x hx
    by_contra hn
    simp only [Finsupp.mem_support_iff] at hx
    apply hx
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.notMem_support_iff.mp (fun h => hn (hs i h))
  have he (f : J →₀ ℝ) (hf : f.support ⊆ U) :
      f.sum (fun x v => w x * |v|) = ∑ x ∈ U, w x * |f x| :=
    Finsupp.sum_of_support_subset f hf _ (fun _ _ => by simp)
  rw [he _ hsum]
  simp_rw [he _ (hs _)]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum, Finsupp.finsetSum_apply]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw x)

/-- For nonnegative functions supported on disjoint sets, the square sum of
their sum is the sum of the individual square sums. -/
theorem disjoint_square_sum {I J : Type} [Fintype I] [Fintype J]
    (f : I → J → ℝ)
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) :
    ∑ y, (∑ i, f i y) ^ 2 = ∑ i, ∑ y, f i y ^ 2 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ∃ i, f i y ≠ 0
  · obtain ⟨i,hi⟩ := h
    have hz (j : I) (hj : j ≠ i) : f j y = 0 :=
      (hd j i hj y).resolve_right hi
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj]; simp) (by simp)]
  · push Not at h
    simp [h]

private theorem ancestorMass_nonneg {G : Type} [AddCommGroup G] (T : Periods G)
    (g : ℕ → StepGrid) (k m : ℕ) (c : Lattice →₀ ℝ) (y : G) :
    0 ≤ spinAncestorMass T g k m c y := by
  classical
  unfold spinAncestorMass Finsupp.sum
  exact Finset.sum_nonneg fun x _ => by dsimp only; split <;> positivity

private theorem ancestorMass_smul {G : Type} [AddCommGroup G] (T : Periods G)
    (g : ℕ → StepGrid) (k m : ℕ) (c : Lattice →₀ ℝ) (a : ℝ) (ha : 0 ≤ a) (y : G) :
    spinAncestorMass T g k m (a • c) y = a * spinAncestorMass T g k m c y := by
  classical
  unfold spinAncestorMass
  rw [Finsupp.sum_smul_index (by simp)]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  rw [abs_mul, abs_of_nonneg ha]
  split <;> simp_all

private theorem ancestorMass_sum_le {G I : Type} [AddCommGroup G] [Fintype I]
    (T : Periods G) (g : ℕ → StepGrid) (k m : ℕ) (c : I → Lattice →₀ ℝ) (y : G) :
    spinAncestorMass T g k m (∑ i, c i) y ≤ ∑ i, spinAncestorMass T g k m (c i) y := by
  classical
  let w (x : Lattice) : ℝ := if T.proj (ancestor g k x m) = y then 1 else 0
  have hw (x : Lattice) : 0 ≤ w x := by unfold w; split <;> norm_num
  have he (a : Lattice →₀ ℝ) :
      spinAncestorMass T g k m a y = a.sum (fun x v => w x * |v|) := by
    unfold spinAncestorMass Finsupp.sum
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [w]
    split <;> simp_all
  simp_rw [he]
  exact weighted_abs_sum c w hw

/-- Combine the cellwise descendant mass estimates with disjointness of their
ancestor fibres. -/
theorem descendant_mass_weighted {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {k m h : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) (k+h))
    (hm : m ≤ h) (S : Finset Lattice) (hS : Set.InjOn (X.per (k+h)).proj S)
    (line : S → Option (Fin 2 × Fin (L^h))) (c : S → ℝ) (hc : ∀ Y, 0 ≤ c Y)
    (hc₁ : ∑ Y, c Y = 1) (z : Lattice → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hz : ∀ x, |z x| ≤ A) :
    let a := ∑ Y : S, c Y • averageCoefficients (spinDescendants (L^h) Y.1 (line Y)) z
    let Γ := spinAncestorMass (X.per (k+m)) (fun _ => ordinaryGrid φ L) k m a
    a.sum (fun _ v => |v|) ≤ A ∧
      Real.sqrt (∑ y, Γ y^2) ≤
        A * Real.sqrt ((L : ℝ)^m / (L : ℝ)^h) * Real.sqrt (∑ Y, c Y^2) := by
  classical
  intro a Γ
  let g : ℕ → StepGrid := fun _ => ordinaryGrid φ L
  let aY (Y : S) := averageCoefficients (spinDescendants (L^h) Y.1 (line Y)) z
  let ΓY (Y : S) := spinAncestorMass (X.per (k+m)) g k m (aY Y)
  have haY (Y : S) := descendant_mass hL hX hm le_rfl Y.1 (line Y) z A hA
    (fun x _ => hz x)
  have h₁ : a.sum (fun _ v => |v|) ≤ ∑ Y : S, c Y * (aY Y).sum (fun _ v => |v|) := by
    have h := weighted_abs_sum (fun Y : S => c Y • aY Y) (fun _ => 1) (fun _ => zero_le_one)
    simp only [one_mul] at h
    refine h.trans_eq ?_
    apply Finset.sum_congr rfl
    intro Y _
    rw [Finsupp.sum_smul_index (by simp)]
    simp_rw [abs_mul, abs_of_nonneg (hc Y)]
    exact (Finset.mul_sum _ _ _).symm
  refine ⟨h₁.trans ?_, ?_⟩
  · calc
      _ ≤ ∑ Y : S, c Y * A := Finset.sum_le_sum fun Y _ =>
        mul_le_mul_of_nonneg_left (haY Y).1 (hc Y)
      _ = A := by rw [← Finset.sum_mul, hc₁, one_mul]
  have hpos (Y : S) (y : X.Grp (k+m)) : 0 ≤ ΓY Y y :=
    ancestorMass_nonneg _ _ _ _ _ _
  have hdisj (Y Z : S) (hYZ : Y ≠ Z) (y : X.Grp (k+m)) :
      ΓY Y y = 0 ∨ ΓY Z y = 0 := by
    have hf (Y : S) (hY : ΓY Y y ≠ 0) :
        X.liftAncestor g (k+m) (h-m) y = (X.per (k+m+(h-m))).proj Y.1 := by
      have hex : ∃ x ∈ (aY Y).support, (X.per (k+m)).proj (ancestor g k x m) = y := by
        by_contra hh
        apply hY
        unfold ΓY spinAncestorMass Finsupp.sum
        exact Finset.sum_eq_zero fun x hx => by simp [show _ ≠ y from fun he => hh ⟨x,hx,he⟩]
      obtain ⟨x,hx,he⟩ := hex
      have hx' := descendant_ancestor (φ := φ) (k := k) hL
        (averageCoefficients_support _ _ hx)
      have hproj := LiftBandFine.ancestor_project hL hX (k+m) (h-m) (by omega)
        (ancestor g k x m)
      rw [← he]
      rw [← LiftBandFine.ancestor_add, show m+(h-m)=h by omega] at hproj
      exact hproj.trans (congrArg (X.per (k+m+(h-m))).proj hx')
    by_contra hh
    push Not at hh
    have he := (hf Y hh.1).symm.trans (hf Z hh.2)
    rw [show k+m+(h-m)=k+h by omega] at he
    exact hYZ (Subtype.ext (hS Y.2 Z.2 he))
  have hΓ (y : X.Grp (k+m)) : Γ y ≤ ∑ Y : S, c Y * ΓY Y y := by
    refine (ancestorMass_sum_le _ _ _ _ (fun Y : S => c Y • aY Y) y).trans_eq ?_
    exact Finset.sum_congr rfl fun Y _ => ancestorMass_smul _ _ _ _ _ _ (hc Y) _
  have hΓpos (y : X.Grp (k+m)) : 0 ≤ Γ y := ancestorMass_nonneg _ _ _ _ _ _
  let r := Real.sqrt ((L : ℝ)^m / (L : ℝ)^h)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ y, (∑ Y : S, c Y * ΓY Y y)^2 := Finset.sum_le_sum fun y _ =>
      (sq_le_sq₀ (hΓpos y) (Finset.sum_nonneg fun Y _ => mul_nonneg (hc Y) (hpos Y y))).mpr
        (hΓ y)
    _ = ∑ Y : S, ∑ y, (c Y * ΓY Y y)^2 := by
      apply disjoint_square_sum
      intro Y Z hn y
      rcases hdisj Y Z hn y with h | h
      · exact Or.inl (by rw [h,mul_zero])
      · exact Or.inr (by rw [h,mul_zero])
    _ ≤ ∑ Y : S, c Y^2 * (A*r)^2 := by
      apply Finset.sum_le_sum
      intro Y _
      simp_rw [mul_pow, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [mul_pow] using (Real.sqrt_le_iff.mp (haY Y).2).2
    _ = _ := by
      change _ = (A * r * Real.sqrt (∑ Y, c Y^2))^2
      rw [← Finset.sum_mul, mul_pow (A*r),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      ring

end

end SigmaModel.SpinMeanLinear


