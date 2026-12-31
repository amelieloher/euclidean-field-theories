module

public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Normed.Module.Basic
public import YMFlow.Lib.Taylor.Taylor03

/-!
# TreePolyN: polynomials in the coordinates of a field, by words

A slot is a link with the index of a basis vector of the Lie algebra; `coord A (e,α) = ⟪u_α, A e⟫`.
A noncommutative polynomial with coefficients in a normed algebra `k` is an element of
`MonoidAlgebra k (FreeMonoid slot)`; `ev φ` evaluates the letters at `φ`, `Nw φ` is the weighted
`ℓ¹` size `Σ_w ‖κ w‖ Π_{x ∈ w} φ x`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow

variable {N : ℕ}

/-- Words in the slots. -/
abbrev Word (N : ℕ) := FreeMonoid (Lib.Taylor.Slot N)

/-- The product of `φ` over the letters of a word. -/
def wt (φ : Lib.Taylor.Slot N → ℝ) : Word N →* ℝ := FreeMonoid.lift φ

theorem wt_apply (φ : Lib.Taylor.Slot N → ℝ) (w : Word N) : wt φ w = (w.toList.map φ).prod :=
  FreeMonoid.lift_apply _ _

theorem list_prod_nonneg (φ : Lib.Taylor.Slot N → ℝ) (hφ : ∀ x, 0 ≤ φ x) (l : List (Lib.Taylor.Slot N)) :
    0 ≤ (l.map φ).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using mul_nonneg (hφ a) ih

theorem wt_nonneg {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (w : Word N) : 0 ≤ wt φ w := by
  rw [wt_apply]; exact list_prod_nonneg φ hφ _

theorem list_abs_prod_le (ψ φ : Lib.Taylor.Slot N → ℝ) (h : ∀ x, |ψ x| ≤ φ x) (l : List (Lib.Taylor.Slot N)) :
    |(l.map ψ).prod| ≤ (l.map φ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_mul (h a) ih (abs_nonneg _) ((abs_nonneg _).trans (h a))

theorem abs_wt_le {ψ φ : Lib.Taylor.Slot N → ℝ} (h : ∀ x, |ψ x| ≤ φ x) (w : Word N) : |wt ψ w| ≤ wt φ w := by
  rw [wt_apply, wt_apply]; exact list_abs_prod_le ψ φ h _

theorem list_prod_scale (φ : Lib.Taylor.Slot N → ℝ) (t : ℝ) (l : List (Lib.Taylor.Slot N)) :
    (l.map fun x => t * φ x).prod = t ^ l.length * (l.map φ).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ]; ring

theorem wt_scale (φ : Lib.Taylor.Slot N → ℝ) (t : ℝ) (w : Word N) :
    wt (fun x => t * φ x) w = t ^ w.length * wt φ w := by
  rw [wt_apply, wt_apply, list_prod_scale]; rfl

theorem list_prod_mono (ψ φ : Lib.Taylor.Slot N → ℝ) (h0 : ∀ x, 0 ≤ ψ x) (h : ∀ x, ψ x ≤ φ x)
    (l : List (Lib.Taylor.Slot N)) : (l.map ψ).prod ≤ (l.map φ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (h a) ih (list_prod_nonneg ψ h0 l) ((h0 a).trans (h a))

theorem wt_mono {ψ φ : Lib.Taylor.Slot N → ℝ} (h0 : ∀ x, 0 ≤ ψ x) (h : ∀ x, ψ x ≤ φ x) (w : Word N) :
    wt ψ w ≤ wt φ w := by
  rw [wt_apply, wt_apply]; exact list_prod_mono ψ φ h0 h _

section Gen

variable {k : Type} [NormedRing k]

/-- The weighted `ℓ¹` size `Σ_w ‖κ w‖ wt φ w`. -/
def Nw (φ : Lib.Taylor.Slot N → ℝ) (κ : MonoidAlgebra k (Word N)) : ℝ :=
  ∑ w ∈ κ.coeff.support, ‖κ.coeff w‖ * wt φ w

variable {φ : Lib.Taylor.Slot N → ℝ}

theorem Nw_nonneg (hφ : ∀ x, 0 ≤ φ x) (κ : MonoidAlgebra k (Word N)) : 0 ≤ Nw φ κ :=
  Finset.sum_nonneg fun w _ => mul_nonneg (norm_nonneg _) (wt_nonneg hφ w)

theorem Nw_eq_of_subset (κ : MonoidAlgebra k (Word N)) {S : Finset (Word N)}
    (hS : κ.coeff.support ⊆ S) : Nw φ κ = ∑ w ∈ S, ‖κ.coeff w‖ * wt φ w := by
  unfold Nw
  refine Finset.sum_subset hS fun w _ hw => ?_
  rw [Finsupp.notMem_support_iff.1 hw, norm_zero, zero_mul]

theorem Nw_add_le (hφ : ∀ x, 0 ≤ φ x) (κ κ' : MonoidAlgebra k (Word N)) :
    Nw φ (κ + κ') ≤ Nw φ κ + Nw φ κ' := by
  classical
  have hs : (κ + κ').coeff.support ⊆ κ.coeff.support ∪ κ'.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [Nw_eq_of_subset _ hs, Nw_eq_of_subset κ Finset.subset_union_left,
    Nw_eq_of_subset κ' Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nonneg hφ w)

theorem Nw_zero : Nw φ (0 : MonoidAlgebra k (Word N)) = 0 := by
  simp [Nw]

theorem Nw_sum_le (hφ : ∀ x, 0 ≤ φ x) {ι : Type} (s : Finset ι) (f : ι → MonoidAlgebra k (Word N)) :
    Nw φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Nw φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nw_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nw_add_le hφ _ _).trans (by linarith)

theorem Nw_single (w : Word N) (M : k) : Nw φ (MonoidAlgebra.single w M) = ‖M‖ * wt φ w := by
  classical
  rw [Nw_eq_of_subset (S := {w}) _ (by simpa using Finsupp.support_single_subset)]
  simp

theorem Nw_mul_le (hφ : ∀ x, 0 ≤ φ x) (κ κ' : MonoidAlgebra k (Word N)) :
    Nw φ (κ * κ') ≤ Nw φ κ * Nw φ κ' := by
  classical
  rw [MonoidAlgebra.mul_def]
  simp only [Finsupp.sum]
  refine (Nw_sum_le hφ _ _).trans ?_
  rw [Nw, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => (Nw_sum_le hφ _ _).trans ?_
  rw [Nw, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Nw_single, map_mul]
  calc ‖κ.coeff u * κ'.coeff v‖ * (wt φ u * wt φ v)
      ≤ (‖κ.coeff u‖ * ‖κ'.coeff v‖) * (wt φ u * wt φ v) :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (mul_nonneg (wt_nonneg hφ u) (wt_nonneg hφ v))
    _ = ‖κ.coeff u‖ * wt φ u * (‖κ'.coeff v‖ * wt φ v) := by ring

theorem Nw_mono {ψ : Lib.Taylor.Slot N → ℝ} (h0 : ∀ x, 0 ≤ ψ x) (h : ∀ x, ψ x ≤ φ x)
    (κ : MonoidAlgebra k (Word N)) : Nw ψ κ ≤ Nw φ κ :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (wt_mono h0 h w) (norm_nonneg _)

/-! ## Supports: degrees and letters -/

theorem mem_support_mul [DecidableEq (Word N)] {κ κ' : MonoidAlgebra k (Word N)} {w : Word N}
    (hw : w ∈ (κ * κ').coeff.support) :
    ∃ u ∈ κ.coeff.support, ∃ v ∈ κ'.coeff.support, w = u * v := by
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hw
  obtain ⟨u, hu, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, hv, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu'
  by_cases h : u * v = w
  · exact ⟨u, hu, v, hv, h.symm⟩
  · simp [h] at hv'

/-- Every word of the support has length `m`. -/
def Hom (m : ℕ) (κ : MonoidAlgebra k (Word N)) : Prop := ∀ w ∈ κ.coeff.support, w.length = m

/-- Every letter of every word of the support lies in `S`. -/
def Lett (S : Set (Lib.Taylor.Slot N)) (κ : MonoidAlgebra k (Word N)) : Prop :=
  ∀ w ∈ κ.coeff.support, ∀ x ∈ w.toList, x ∈ S

theorem Hom.mul {m m' : ℕ} {κ κ' : MonoidAlgebra k (Word N)} (h : Hom m κ) (h' : Hom m' κ') :
    Hom (m + m') (κ * κ') := by
  classical
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_support_mul hw
  rw [FreeMonoid.length_mul, h u hu, h' v hv]

theorem Lett.mul {S : Set (Lib.Taylor.Slot N)} {κ κ' : MonoidAlgebra k (Word N)} (h : Lett S κ)
    (h' : Lett S κ') : Lett S (κ * κ') := by
  classical
  intro w hw x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_support_mul hw
  rw [FreeMonoid.toList_mul, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h u hu x hx
  · exact h' v hv x hx

theorem Hom.add {m : ℕ} {κ κ' : MonoidAlgebra k (Word N)} (h : Hom m κ) (h' : Hom m κ') :
    Hom m (κ + κ') := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_add] at hw
  rcases Finset.mem_union.1 (Finsupp.support_add hw) with hw | hw
  · exact h w hw
  · exact h' w hw

theorem Lett.add {S : Set (Lib.Taylor.Slot N)} {κ κ' : MonoidAlgebra k (Word N)} (h : Lett S κ)
    (h' : Lett S κ') : Lett S (κ + κ') := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_add] at hw
  rcases Finset.mem_union.1 (Finsupp.support_add hw) with hw | hw
  · exact h w hw
  · exact h' w hw

theorem Hom.zero (m : ℕ) : Hom m (0 : MonoidAlgebra k (Word N)) := by
  intro w hw; simp at hw

theorem Lett.zero (S : Set (Lib.Taylor.Slot N)) : Lett S (0 : MonoidAlgebra k (Word N)) := by
  intro w hw; simp at hw

theorem Hom.sum {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → MonoidAlgebra k (Word N)}
    (h : ∀ i ∈ s, Hom m (f i)) : Hom m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Hom.zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Lett.sum {S : Set (Lib.Taylor.Slot N)} {ι : Type} (s : Finset ι) {f : ι → MonoidAlgebra k (Word N)}
    (h : ∀ i ∈ s, Lett S (f i)) : Lett S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lett.zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Hom.single {w : Word N} (M : k) : Hom w.length (MonoidAlgebra.single w M) := by
  classical
  intro u hu
  rw [MonoidAlgebra.coeff_single] at hu
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hu)]

theorem Lett.single {S : Set (Lib.Taylor.Slot N)} {w : Word N} (hw : ∀ x ∈ w.toList, x ∈ S) (M : k) :
    Lett S (MonoidAlgebra.single w M) := by
  classical
  intro u hu
  rw [MonoidAlgebra.coeff_single] at hu
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hu)]
  exact hw

theorem Hom.one : Hom 0 (1 : MonoidAlgebra k (Word N)) := by
  rw [MonoidAlgebra.one_def]; exact Hom.single (w := 1) 1

theorem Lett.one (S : Set (Lib.Taylor.Slot N)) : Lett S (1 : MonoidAlgebra k (Word N)) := by
  rw [MonoidAlgebra.one_def]; exact Lett.single (by simp) 1

theorem Hom.pow {m : ℕ} {κ : MonoidAlgebra k (Word N)} (h : Hom m κ) (n : ℕ) :
    Hom (m * n) (κ ^ n) := by
  induction n with
  | zero => simpa using Hom.one
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul h

theorem Lett.pow {S : Set (Lib.Taylor.Slot N)} {κ : MonoidAlgebra k (Word N)} (h : Lett S κ) (n : ℕ) :
    Lett S (κ ^ n) := by
  induction n with
  | zero => simpa using Lett.one S
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Nw_scale {m : ℕ} {κ : MonoidAlgebra k (Word N)} (h : Hom m κ) (t : ℝ) :
    Nw (fun x => t * φ x) κ = t ^ m * Nw φ κ := by
  rw [Nw, Nw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [wt_scale, h w hw]; ring

section Alg

variable [NormedAlgebra ℝ k]

/-- Evaluation of the letters at `φ`, a ring homomorphism. -/
def ev (φ : Lib.Taylor.Slot N → ℝ) : MonoidAlgebra k (Word N) →+* k :=
  MonoidAlgebra.liftNCRingHom (RingHom.id k) ((algebraMap ℝ k : ℝ →* k).comp (wt φ))
    (fun x y => (Algebra.commutes (wt φ y) x).symm)

theorem ev_single (φ : Lib.Taylor.Slot N → ℝ) (w : Word N) (M : k) :
    ev φ (MonoidAlgebra.single w M) = wt φ w • M := by
  simp only [ev, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.coe_comp,
    Function.comp_apply, Algebra.smul_def]
  exact (Algebra.commutes _ _).symm

theorem ev_eq_sum (φ : Lib.Taylor.Slot N → ℝ) (κ : MonoidAlgebra k (Word N)) :
    ev φ κ = ∑ w ∈ κ.coeff.support, wt φ w • κ.coeff w := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single κ]
  rw [map_finsuppSum]
  simp only [ev_single]
  rfl

theorem ev_eq_of_subset (φ : Lib.Taylor.Slot N → ℝ) (κ : MonoidAlgebra k (Word N)) {S : Finset (Word N)}
    (hS : κ.coeff.support ⊆ S) : ev φ κ = ∑ w ∈ S, wt φ w • κ.coeff w := by
  rw [ev_eq_sum]
  exact Finset.sum_subset hS fun w _ hw => by rw [Finsupp.notMem_support_iff.1 hw, smul_zero]

theorem ev_smul (φ : Lib.Taylor.Slot N → ℝ) (r : ℝ) (κ : MonoidAlgebra k (Word N)) :
    ev φ (r • κ) = r • ev φ κ := by
  classical
  have hs : (r • κ).coeff.support ⊆ κ.coeff.support := by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [ev_eq_of_subset φ _ hs, ev_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_comm]

theorem Nw_smul (r : ℝ) (κ : MonoidAlgebra k (Word N)) : Nw φ (r • κ) ≤ |r| * Nw φ κ := by
  classical
  have hs : (r • κ).coeff.support ⊆ κ.coeff.support := by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [Nw_eq_of_subset _ hs, Nw, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]

theorem norm_ev_le {ψ : Lib.Taylor.Slot N → ℝ} (h : ∀ x, |ψ x| ≤ φ x) (κ : MonoidAlgebra k (Word N)) :
    ‖ev ψ κ‖ ≤ Nw φ κ := by
  rw [ev_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_wt_le h w) (norm_nonneg _)

theorem Hom.smul {m : ℕ} {κ : MonoidAlgebra k (Word N)} (h : Hom m κ) (r : ℝ) : Hom m (r • κ) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_smul] at hw
  exact h w (Finsupp.support_smul hw)

theorem Lett.smul {S : Set (Lib.Taylor.Slot N)} {κ : MonoidAlgebra k (Word N)} (h : Lett S κ) (r : ℝ) :
    Lett S (r • κ) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_smul] at hw
  exact h w (Finsupp.support_smul hw)

/-- Homogeneous elements scale: `ev (tφ) κ = t^m ev φ κ`. -/
theorem ev_scale {m : ℕ} {κ : MonoidAlgebra k (Word N)} (h : Hom m κ) (t : ℝ) :
    ev (fun x => t * φ x) κ = t ^ m • ev φ κ := by
  rw [ev_eq_sum, ev_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [wt_scale, h w hw, mul_smul]

end Alg

end Gen

end YMFlow.M2.Proofs.TreePolyN
