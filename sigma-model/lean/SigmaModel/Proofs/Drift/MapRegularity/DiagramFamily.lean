module

public import SigmaModel.Proofs.Drift.MapRegularity.DiagramBound

/-!
# Uniform estimates for finite families of shapes

For `DriftMapRegularity` at L2341–2348. Only the maximum number of
position slots enters the output rate. The number of shapes enters the constant.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

noncomputable section

structure DiagramShape (m : ℕ) where
  internal : ℕ
  edges : ℕ
  source : Fin edges → Fin internal ⊕ Fin m
  target : Fin edges → Fin internal ⊕ Fin m
  connected : DiagramConnected source target

def DiagramShape.sumValue {m : ℕ} (S : DiagramShape m) {X : Type} [Fintype X]
    (I : Fin m → X) (K : Fin S.edges → ℝ → (Fin S.internal ⊕ Fin m → X) → ℝ)
    (t : ℝ) : ℝ :=
  ∑ z : Fin S.internal → X, ∏ e, K e t (Sum.elim z I)

def diagramConstant {m : ℕ} (S : DiagramShape m) (n : ℕ) (b : ℝ)
    (B : Fin S.edges → ℝ) : ℝ :=
  ((∏ e, B e) * max 1 (S.edges : ℝ) ^ n) *
    (∑' z : Lattice, Real.exp (-(b / (S.internal + 1)) * euclNorm z)) ^ S.internal

theorem diagramConstant_nonneg {m : ℕ} (S : DiagramShape m) (n : ℕ) (b : ℝ)
    (B : Fin S.edges → ℝ) (hB : ∀ e, 0 ≤ B e) : 0 ≤ diagramConstant S n b B := by
  unfold diagramConstant
  exact mul_nonneg (mul_nonneg (prod_nonneg fun e _ => hB e)
    (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) _))
    (pow_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) _)

theorem diagram_family_entry_bound {m N n : ℕ} {α : Type*} [Fintype α]
    (S : α → DiagramShape (m + 1)) (hN : ∀ s, (S s).internal + (m + 1) ≤ N)
    {X : Type} [AddCommGroup X] [Fintype X] (P : Periods X) (I : Fin (m + 1) → X)
    (K : (s : α) → Fin (S s).edges → ℝ → (Fin (S s).internal ⊕ Fin (m + 1) → X) → ℝ)
    (u a δ : ℝ) (ha : 0 < a) (hδ : 0 ≤ δ) (B : (s : α) → Fin (S s).edges → ℝ)
    (hB : ∀ s e, 0 ≤ B s e)
    (hsmooth : ∀ s e x, ContDiffAt ℝ n (fun t => K s e t x) u)
    (hbound : ∀ s e x k, k ≤ n →
      |iteratedDeriv k (fun t => K s e t x) u| ≤ B s e *
        Real.exp (-a * P.dist (x ((S s).source e)) (x ((S s).target e))) * δ ^ k)
    (j : ℕ) (hj : j ≤ n) :
    let b := a / (N : ℝ) / 2
    Real.exp (b * ⨆ i : Fin (m + 1), ⨆ l : Fin (m + 1), P.dist (I i) (I l)) *
      |iteratedDeriv j (fun t => ∑ s, (S s).sumValue I (K s) t) u| ≤
        (∑ s, diagramConstant (S s) n b (B s)) * δ ^ j := by
  classical
  dsimp only
  let b := a / (N : ℝ) / 2
  let E := Real.exp (b * ⨆ i : Fin (m + 1), ⨆ l : Fin (m + 1), P.dist (I i) (I l))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hcd (s : α) : ContDiffAt ℝ j (fun t => (S s).sumValue I (K s) t) u := by
    unfold DiagramShape.sumValue
    apply ContDiffAt.sum
    intro z _
    exact contDiffAt_prod fun e _ => (hsmooth s e _).of_le (by exact_mod_cast hj)
  have hlocal (s : α) : E * |iteratedDeriv j (fun t => (S s).sumValue I (K s) t) u| ≤
      diagramConstant (S s) n b (B s) * δ ^ j := by
    let D := max 1 ((S s).edges : ℝ)
    let W := (∑' z : Lattice, Real.exp (-(b / ((S s).internal + 1)) * euclNorm z)) ^
      (S s).internal
    have hW : 0 ≤ W := pow_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) _
    have hP : 0 ≤ ∏ e, B s e := prod_nonneg fun e _ => hB s e
    have hc : ((S s).edges : ℝ) ^ j ≤ D ^ n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hj)
    have h := connected_product_sum_bound (S s).source (S s).target (S s).connected
      (hN s) P I (K s) u a ha (B s) (fun _ => δ) (hB s) (fun _ => hδ) j
      (fun e x => (hsmooth s e x).of_le (by exact_mod_cast hj))
      (fun e x k hk => hbound s e x k (hk.trans hj))
    change _ ≤ ((∏ e, B s e) * (∑ _ : Fin (S s).edges, δ) ^ j) * W at h
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (pow_nonneg hδ _)) hP) hW).trans_eq ?_)
    change _ = ((∏ e, B s e) * D ^ n) * W * δ ^ j
    ring
  rw [iteratedDeriv_fun_sum fun s _ => hcd s]
  change E * |∑ s, iteratedDeriv j (fun t => (S s).sumValue I (K s) t) u| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hE).trans ?_
  rw [mul_sum, sum_mul]
  exact sum_le_sum fun s _ => hlocal s

end

end SigmaModel.DriftMapRegularity

