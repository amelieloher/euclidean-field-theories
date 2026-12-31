module

public import SigmaModel.Proofs.Exp.MatrixTerms.Envelope
import SigmaModel.Proofs.Exp.LocalTerms.Geometry

/-!
# Summation of the ordinary degree envelopes (L1630–L1634)

The geometric site bound is summed starting at insertion count two for the
order-six tail. All weights are nonnegative, so the finite site sums commute
with the absolutely convergent degree sum.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical

/-- A common constant for polynomially weighted geometric tails. -/
theorem tail_budget : ∃ C : ℝ, 108 ≤ C ∧
    ∀ (c q : ℝ) (j : ℕ), 0 ≤ c → 0 ≤ q → q ≤ 1 / 4 → j ≤ 2 →
      Summable (fun l : ℕ => 12 * c * ((l : ℝ) + j + 2) ^ 2 * q ^ (l + j + 1)) ∧
      (∑' l : ℕ, 12 * c * ((l : ℝ) + j + 2) ^ 2 * q ^ (l + j + 1)) ≤ C * c * q ^ (j + 1) := by
  obtain ⟨C, hC, h⟩ := polynomial_geometric_tail
  refine ⟨108 + 48 * C, by linarith, ?_⟩
  intro c q j hc hq hq' hj
  obtain ⟨hs, hb⟩ := h q j hq hq' hj
  have hm (l : ℕ) : 12 * c * ((l : ℝ) + j + 2) ^ 2 * q ^ (l + j + 1) ≤
      (48 * c) * (((l : ℝ) + j + 1) ^ 2 * q ^ (l + j + 1)) := by
    calc
      _ ≤ 12 * c * (2 * ((l : ℝ) + j + 1)) ^ 2 * q ^ (l + j + 1) := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) j]
      _ = _ := by ring
  have hsum := (hs.mul_left (48 * c)).of_nonneg_of_le (fun _ => by positivity) hm
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' l : ℕ, (48 * c) * (((l : ℝ) + j + 1) ^ 2 * q ^ (l + j + 1)) :=
      hsum.tsum_le_tsum hm (hs.mul_left _)
    _ ≤ 48 * c * (C * q ^ (j + 1)) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hc (pow_nonneg hq (j + 1))]

@[expose] noncomputable def tailBudgetConstant : ℝ := Classical.choose tail_budget

theorem tailBudgetConstant_ge : 108 ≤ tailBudgetConstant :=
  (Classical.choose_spec tail_budget).1

section Generic

variable {G L : Type} [AddCommGroup G] (T : Periods G) (M : ℕ)
  (supp : L → Finset G) (t : ℝ) (ht : 0 ≤ t)
  (a : ℕ → L → ℝ) (rho : ℕ → ℝ)
  (ha : ∀ k l, 0 ≤ a k l) (hs : ∀ l, (supp l).Nonempty)
  (hsite : ∀ k, SiteLe T M t supp (a k) (rho k))

include ht ha hs hsite in
theorem tail_summable (h : Summable fun k : ℕ => rho (k + 2)) (l : L) :
    Summable fun k : ℕ => a (k + 2) l := by
  classical
  obtain ⟨y, hy⟩ := hs l
  apply h.of_nonneg_of_le (fun k => ha _ _) _
  intro k
  have hsite' := hsite (k + 2) y {l} (by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact hy)
  simp only [Finset.sum_singleton] at hsite'
  have he : 1 ≤ Real.exp (t * T.load M (supp l)) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg ht (Nat.cast_nonneg _))
  exact (le_mul_of_one_le_left (ha _ _) he).trans hsite'

include ht ha hs hsite in
theorem site_tail (h : Summable fun k : ℕ => rho (k + 2)) :
    SiteLe T M t supp (fun l => ∑' k : ℕ, a (k + 2) l) (∑' k : ℕ, rho (k + 2)) := by
  classical
  intro y Y hy
  have hS (l : L) := tail_summable T M supp t ht a rho ha hs hsite h l
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun l _ => (hS l).mul_left _)]
  exact (summable_sum (s := Y) fun l _ => (hS l).mul_left
    (Real.exp (t * T.load M (supp l)))).tsum_le_tsum (fun k => hsite (k + 2) y Y hy) h

end Generic

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

theorem degreeEnvelope_nonneg {K B Z : ℝ} (hK : 0 ≤ K) (_hB : 0 ≤ B)
    (_hZ : 0 ≤ Z) (j : ℕ) (o : G') (P : Finset G') : 0 ≤ degreeEnvelope X K B Z j o P := by
  have hJ := jetProductConstant_pos.le
  have hS : 0 ≤ spinLinkConstant n := (spinLinkConstant_ge n).trans' zero_le_one
  have hP := walkCount_nonneg X (2 * (j + 1)) o P
  have hP' := walkCount_nonneg X (2 * j + 3) o P
  unfold degreeEnvelope traceEnvelope tangentEnvelope radialBudget endpointBudget
  positivity

@[expose] noncomputable def matEnvelope (K B Z : ℝ) (j : Fin 3) (o : G') (P : Finset G') : ℝ :=
  if j = 2 then ∑' l : ℕ, degreeEnvelope X K B Z (l + 2) o P
  else degreeEnvelope X K B Z j o P

theorem matEnvelope_nonneg {K B Z : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (j : Fin 3) (o : G') (P : Finset G') : 0 ≤ matEnvelope X K B Z j o P := by
  unfold matEnvelope
  split
  · exact tsum_nonneg fun l => degreeEnvelope_nonneg X hK hB hZ _ _ _
  · exact degreeEnvelope_nonneg X hK hB hZ _ _ _

theorem mat_support_nonempty (j : Fin 3) (o : G') (P : Finset G') :
    (X.supp (.term (.mat j) o P 0)).Nonempty := by
  refine ⟨o, ?_⟩
  unfold StepOn.supp wide
  simp only [StepLabel.IsMark, StepOn.place]
  apply Finset.mem_biUnion.mpr
  refine ⟨o, Finset.mem_insert_self _ _, Finset.mem_image.mpr ⟨X.T'.lift o, ?_, X.T'.proj_lift o⟩⟩
  exact ExpLocalTerms.centre_mem_ball _ (by positivity)

theorem degreeEnvelope_tail_summable {K B Z c q t : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hZ : 0 ≤ Z) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq' : q ≤ 1 / 4) (ht : 0 ≤ t)
    (j : Fin 3)
    (hsite : ∀ l, SiteLe X.T' X.M' t
      (fun p : G' × Finset G' => X.supp (.term (.mat j) p.1 p.2 0))
      (fun p => degreeEnvelope X K B Z l p.1 p.2)
      (12 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1))) (o : G') (P : Finset G') :
    Summable fun l : ℕ => degreeEnvelope X K B Z (l + 2) o P := by
  have hb := ((Classical.choose_spec tail_budget).2 c q 2 hc hq hq' (by norm_num)).1
  apply tail_summable X.T' X.M' (fun p : G' × Finset G' => X.supp (.term (.mat j) p.1 p.2 0))
    t ht (fun l p => degreeEnvelope X K B Z l p.1 p.2)
    (fun l => 12 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1))
    (fun l p => degreeEnvelope_nonneg X hK hB hZ l p.1 p.2)
    (fun p => mat_support_nonempty X j p.1 p.2) hsite _ (o, P)
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hb

theorem matEnvelope_site_of_degree {K B Z c q t : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hZ : 0 ≤ Z) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq' : q ≤ 1 / 4) (ht : 0 ≤ t)
    (j : Fin 3)
    (hsite : ∀ l, SiteLe X.T' X.M' t
      (fun p : G' × Finset G' => X.supp (.term (.mat j) p.1 p.2 0))
      (fun p => degreeEnvelope X K B Z l p.1 p.2)
      (12 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1))) :
    SiteLe X.T' X.M' t (fun p : G' × Finset G' => X.supp (.term (.mat j) p.1 p.2 0))
      (fun p => matEnvelope X K B Z j p.1 p.2)
      (tailBudgetConstant * c * q ^ ((j : ℕ) + 1)) := by
  intro y Y hy
  by_cases hj : j = 2
  · subst j
    simp only [matEnvelope, ite_true]
    obtain ⟨hs, hb⟩ := (Classical.choose_spec tail_budget).2 c q 2 hc hq hq' (by norm_num)
    have hs' : Summable (fun l : ℕ => 12 * c * (((l + 2 : ℕ) : ℝ) + 2) ^ 2 * q ^ (l + 2 + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hs
    refine (site_tail X.T' X.M' (fun p : G' × Finset G' => X.supp (.term (.mat 2) p.1 p.2 0))
      t ht (fun l p => degreeEnvelope X K B Z l p.1 p.2)
      (fun l => 12 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1))
      (fun l p => degreeEnvelope_nonneg X hK hB hZ l p.1 p.2)
      (fun p => mat_support_nonempty X 2 p.1 p.2) hsite hs' y Y hy).trans ?_
    change (∑' k : ℕ, 12 * c * (((k + 2 : ℕ) : ℝ) + 2) ^ 2 * q ^ (k + 2 + 1)) ≤
      tailBudgetConstant * c * q ^ 3
    simpa only [tailBudgetConstant, Nat.cast_add, Nat.cast_ofNat] using hb
  · simp only [matEnvelope, ite_eq_right hj]
    refine (hsite j y Y hy).trans ?_
    have hj' : (j : ℕ) ≤ 1 := by omega
    have hj'' : (j : ℝ) + 2 ≤ 3 := by
      have : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hj'
      linarith
    have hC := tailBudgetConstant_ge
    calc
      _ ≤ 108 * c * q ^ ((j : ℕ) + 1) := by
        have hpow : ((j : ℝ) + 2) ^ 2 ≤ 9 := by
          exact (pow_le_pow_left₀ (by positivity) hj'' 2).trans_eq (by norm_num)
        calc
          _ = (12 * ((j : ℝ) + 2) ^ 2) * c * q ^ ((j : ℕ) + 1) := by ring
          _ ≤ _ := by gcongr; linarith
      _ ≤ _ := by gcongr

theorem matEnvelope_connected (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') (K B Z : ℝ) (j : Fin 3) (o : G') (P : Finset G')
    (h : matEnvelope X K B Z j o P ≠ 0) : X.T'.Connected (X.supp (.term (.mat j) o P 0)) := by
  by_contra hconn
  have hz (k : ℕ) : walkCount X k o P = 0 := by
    by_contra hne
    exact hconn (walkCount_geometry X hg hc hM hM' hMM' j hne).1
  have hdeg (l : ℕ) : degreeEnvelope X K B Z l o P = 0 := by
    simp [degreeEnvelope, traceEnvelope, tangentEnvelope, hz]
  apply h
  unfold matEnvelope
  split <;> simp [hdeg]

end SigmaModel.ExpMatrixTerms
