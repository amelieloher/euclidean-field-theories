module

public import SigmaModel.Proofs.Step.LowExpansion.ScalarTaylor
public import SigmaModel.Proofs.Step.LowExpansion.LetterEval

/-! The vector operations of the short sampling formula in LowExpansionParts
(L1904–L1926, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical
open scoped Topology

variable {X X' : Type} {n r : ℕ} {φ : Leg X X' → Amb n}

/-- A vector formula with finitely many active legs, whose scalar coordinates have the
specified Taylor coefficients. -/
def VectorRealization (φ : Leg X X' → Amb n) (r : ℕ)
    (f : ℝ → Amb n) (F : FormalVec X X') : Prop :=
  ∃ S : Finset (Leg X X'), ∃ a : Leg X X' → ℝ → ℝ,
    (∀ i, TaylorRealization φ r (a i) (F i)) ∧
    (∀ i ∉ S, a i = 0 ∧ F i = 0) ∧
    f = fun t => ∑ i ∈ S, a i t • φ i

namespace VectorRealization

variable {f h : ℝ → Amb n} {F H : FormalVec X X'}

theorem zero : VectorRealization φ r 0 0 := by
  refine ⟨∅, fun _ => 0, fun _ => TaylorRealization.zero, ?_, ?_⟩
  · simp
  · funext t
    simp

theorem leg (i : Leg X X') :
    VectorRealization φ r (fun _ => φ i) (legVec i) := by
  classical
  let a : Leg X X' → ℝ → ℝ := fun j => if j = i then 1 else 0
  refine ⟨{i}, a, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [a, legVec, Pi.single_apply] using (TaylorRealization.one (φ := φ) (r := r))
    · simpa [a, legVec, Pi.single_apply, hj] using
        (TaylorRealization.zero (φ := φ) (r := r))
  · intro j hj
    have hji : j ≠ i := by simpa using hj
    simp [a, legVec, hji]
  · funext t
    simp [a]

theorem add (hf : VectorRealization φ r f F) (hh : VectorRealization φ r h H) :
    VectorRealization φ r (f + h) (F + H) := by
  obtain ⟨S, a, ha, hza, hF⟩ := hf
  obtain ⟨T, b, hb, hzb, hH⟩ := hh
  refine ⟨S ∪ T, fun i => a i + b i, fun i => (ha i).add (hb i), ?_, ?_⟩
  · intro i hi
    have hiS : i ∉ S := fun hs => hi (Finset.mem_union_left _ hs)
    have hiT : i ∉ T := fun hs => hi (Finset.mem_union_right _ hs)
    obtain ⟨hz₁, hz₂⟩ := hza i hiS
    obtain ⟨hz₃, hz₄⟩ := hzb i hiT
    simp [hz₁, hz₂, hz₃, hz₄]
  · funext t
    rw [Pi.add_apply, hF, hH]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have he₁ : ∑ i ∈ S, a i t • φ i = ∑ i ∈ S ∪ T, a i t • φ i :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [(hza i hi).1]
    have he₂ : ∑ i ∈ T, b i t • φ i = ∑ i ∈ S ∪ T, b i t • φ i :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi => by simp [(hzb i hi).1]
    rw [he₁, he₂]

theorem smul {c : ℝ → ℝ} {C : Formal X X'}
    (hc : TaylorRealization φ r c C) (hf : VectorRealization φ r f F) :
    VectorRealization φ r (fun t => c t • f t) (C • F) := by
  obtain ⟨S, a, ha, hza, hF⟩ := hf
  refine ⟨S, fun i => c * a i, fun i => hc.mul (ha i), ?_, ?_⟩
  · intro i hi
    obtain ⟨h₁, h₂⟩ := hza i hi
    simp [h₁, h₂]
  · funext t
    rw [hF, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Pi.mul_apply, smul_smul]

theorem sub (hf : VectorRealization φ r f F) (hh : VectorRealization φ r h H) :
    VectorRealization φ r (f - h) (F - H) := by
  have hm : TaylorRealization φ r (fun _ => (-1 : ℝ)) (-1) := by
    have h := hasEval_C (φ := φ) (-1)
    have hc := TaylorRealization.constant (r := r) (MvPowerSeries.C (-1)) h.1
    rw [h.2] at hc
    simpa using hc
  have he : f - h = f + (fun t => (-1 : ℝ) • h t) := by
    funext t
    simp [sub_eq_add_neg]
  rw [he, sub_eq_add_neg, ← neg_one_smul (Formal X X') H]
  exact hf.add (hh.smul hm)

theorem sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → Amb n) (F : ι → FormalVec X X')
    (h : ∀ i ∈ S, VectorRealization φ r (f i) (F i)) :
    VectorRealization φ r (∑ i ∈ S, f i) (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (φ := φ) (r := r))
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite kernel row commutes with the Taylor representation. -/
theorem kernel {ι κ : Type*} (K : κ → ι → ℝ) (x : κ) (S : Finset ι)
    (U : ι → FormalVec X X') (v : ι → ℝ → Amb n)
    (hK : ∀ i ∉ S, K x i = 0)
    (hv : ∀ i ∈ S, VectorRealization φ r (v i) (U i)) :
    VectorRealization φ r (fun t => ∑ i ∈ S, K x i • v i t) (kerVec K U x) := by
  have he : kerVec K U x = ∑ i ∈ S, K x i • U i := by
    funext a
    unfold kerVec
    rw [formalSum_eq_finset (fun i => K x i • U i a) S (fun i hi => by simp [hK i hi])]
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [he]
  have hh (i : ι) (hi : i ∈ S) :
      VectorRealization φ r (fun t => K x i • v i t) (K x i • U i) := by
    have heval := hasEval_C (φ := φ) (K x i)
    have hc := TaylorRealization.constant (r := r) (MvPowerSeries.C (K x i)) heval.1
    rw [heval.2] at hc
    have h := (hv i hi).smul hc
    have eq : (PowerSeries.C (MvPowerSeries.C (K x i)) : Formal X X') • U i =
        K x i • U i := by
      funext a
      change PowerSeries.C (MvPowerSeries.C (K x i)) * U i a = K x i • U i a
      simp [Algebra.smul_def, PowerSeries.C_apply, MvPowerSeries.algebraMap_apply]
    rwa [eq] at h
  have heq : (∑ i ∈ S, fun t => K x i • v i t) = fun t => ∑ i ∈ S, K x i • v i t := by
    funext t
    rw [Finset.sum_apply]
  rw [← heq]
  exact sum S _ _ hh

/-- The formal scalar product evaluates to the Taylor coefficients of the actual inner product. -/
theorem dot (hf : VectorRealization φ r f F) (hh : VectorRealization φ r h H)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0) :
    TaylorRealization φ r (fun t => inner ℝ (f t) (h t)) (formalDot F H) := by
  obtain ⟨S, a, ha, hza, hF⟩ := hf
  obtain ⟨T, b, hb, hzb, hH⟩ := hh
  let L : Leg X X' × Leg X X' → Formal X X' :=
    fun p => F p.1 * H p.2 * PowerSeries.C (letter p.1 p.2)
  let g : Leg X X' × Leg X X' → ℝ → ℝ :=
    fun p t => a p.1 t * b p.2 t * inner ℝ (φ p.1) (φ p.2)
  have hzero (p : Leg X X' × Leg X X') (hp : p ∉ S ×ˢ T) : L p = 0 := by
    by_cases hs : p.1 ∈ S
    · have hT' : p.2 ∉ T := fun h => hp (Finset.mem_product.mpr ⟨hs, h⟩)
      simp [L, (hzb p.2 hT').2]
    · simp [L, (hza p.1 hs).2]
  have hreal (p : Leg X X' × Leg X X') (_ : p ∈ S ×ˢ T) :
      TaylorRealization φ r (g p) (L p) := by
    obtain ⟨hL, hE⟩ := hasEval_letter (φ := φ) he ht p.1 p.2
    have hc := TaylorRealization.constant (r := r) (letter p.1 p.2) hL
    rw [hE] at hc
    exact ((ha p.1).mul (hb p.2)).mul hc
  have H := TaylorRealization.finiteSum (S ×ˢ T) g L hreal hzero
  have heq : (∑ p ∈ S ×ˢ T, g p) = fun t => inner ℝ (f t) (h t) := by
    funext t
    rw [hF, hH]
    simp only [Finset.sum_apply, Finset.sum_product, sum_inner, inner_sum, g,
      real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq] at H
  exact H

theorem tang (hf : VectorRealization φ r f F) (hh : VectorRealization φ r h H)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0) :
    VectorRealization φ r (fun t => SigmaModel.tang (f t) (h t)) (formalTang F H) :=
  hh.sub (hf.smul (hf.dot hh he ht))

end VectorRealization

end SigmaModel.LowExpansionAux
