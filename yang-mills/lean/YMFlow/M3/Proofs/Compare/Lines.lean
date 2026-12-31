module

public import YMFlow.M3.Proofs.Compare.Cell

/-!
# l.compare: the lines of the graphs

A kernel between joint links and fine points as a kernel on the joint sites (`sblk`, with the blocks link-link, link-point
and point-link), and as a function of two slots (`lin`): covariance, polynomial growth, linearity.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (phT)

variable {N : ℕ}

/-- The kernel on the joint sites with the given blocks. -/
@[expose] def sblk (A : TKer N JLink JLink) (B : TKer N JLink (Pt ℤ)) (C : TKer N (Pt ℤ) JLink) : TKer N JSite JSite := fun n x y =>
  match x, y with
  | .inl e, .inl e' => A n e e'
  | .inl e, .inr x => B n e x
  | .inr x, .inl e => C n x e
  | .inr _, .inr _ => 0

/-- A kernel on the joint sites as a function of two slots. -/
@[expose] def lin (L : TKer N JSite JSite) (s : Fin 2 → JSlot N) : T3 := tl L.lab (s 0) (s 1)

theorem lin_add (L L' : TKer N JSite JSite) (s : Fin 2 → JSlot N) : lin (L + L') s = lin L s + lin L' s := rfl

theorem lin_smul (a : ℝ) (L : TKer N JSite JSite) (s : Fin 2 → JSlot N) : lin (a • L) s = a • lin L s := rfl

/-- The lines are covariant. -/
theorem cv_lin {X : Lie N} {b : ℕ} {L : TKer N JSite JSite} (h : L.CommMagnetic X (jointSiteSites b) (jointSiteSites b)) :
    Cv X (jointSiteSites b) (lin L) := by
  intro u s α
  rw [sum_fin2]
  refine (mag_entry h u (s 0) (s 1) (α 0) (α 1)).trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_)
  rw [Fin.prod_univ_two]
  rfl

private theorem eval_zero_entry {S S' : Type} {F : TKer N S S'} {t : ℝ} {s : S} {s' : S'} (h : ∀ n, F n s s' = 0) : F.eval t s s' = 0 := by
  simp only [TKer.eval, h, smul_zero, Finset.sum_const_zero]

theorem commMagnetic_sblk {X : Lie N} {b : ℕ} {A : TKer N JLink JLink} {B : TKer N JLink (Pt ℤ)} {C : TKer N (Pt ℤ) JLink}
    (hA : A.CommMagnetic X (jointLinkSites b) (jointLinkSites b)) (hB : B.CommMagnetic X (jointLinkSites b) (finePtSites b))
    (hC : C.CommMagnetic X (finePtSites b) (jointLinkSites b)) :
    (sblk A B C).CommMagnetic X (jointSiteSites b) (jointSiteSites b) := by
  intro u hu n s s' α β
  rcases s with s | s <;> rcases s' with s' | s'
  · exact hA u hu n s s' α β
  · exact hB u hu n s s' α β
  · exact hC u hu n s s' α β
  · have h : (sblk A B C).eval = fun t s s' => (sblk A B C).eval t s s' := rfl
    show taylorCoeff n (fun t => (_ * (sblk A B C).eval t (.inr _) (.inr _) * _) α β) = 0
    have e : ∀ t : ℝ, (magPhase X t ((u 0 : ℝ) * (jointSiteSites b).pos (.inr s) 1) *
        (sblk A B C).eval t (.inr ((finePtSites b).shift u s)) (.inr ((finePtSites b).shift u s')) *
        magPhase X t (-((u 0 : ℝ) * (jointSiteSites b).pos (.inr s') 1))) α β = 0 := fun t => by
      rw [eval_zero_entry fun _ => rfl, mul_zero, zero_mul]
      rfl
    refine (congrArg (taylorCoeff n) (funext e)).trans ?_
    have := YMFlow.Lib.Ward.tT_apply (fun _ : ℝ => (0 : ℝ)) n
    rw [← this, tT_const, zero_smul]
    rfl

/-- Polynomial growth of a family of kernels, with the factor `Λ`. -/
@[expose] def KG {κ S S' : Type} (dS : SiteData S) (dS' : SiteData S') (Λ : κ → ℝ) (F : κ → TKer N S S') : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ i n s s' α β, |F i n s s' α β| ≤ C * Λ i * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K

theorem kg_of_poly {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (h : F.PolyGrowth dS dS') :
    KG dS dS' (fun _ : Unit => 1) fun _ => F := by
  obtain ⟨C, hC, K, hK⟩ := YMFlow.Lib.Majorant.polyGrowth_nat h
  exact ⟨C, hC, K, fun _ n s s' α β => by rw [mul_one]; exact hK n s s' α β⟩

section Growth

variable {κ : Type} {b : ℕ} {Λ : κ → ℝ}

theorem KG.zero {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} : KG dS dS' Λ fun _ => (0 : TKer N S S') :=
  ⟨0, le_rfl, 0, fun i n s s' α β => by simp⟩

theorem KG.adj {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : κ → TKer N S S'} (h : KG dS dS' Λ F) :
    KG dS' dS Λ fun i => (F i).adj := by
  obtain ⟨C, hC, K, hK⟩ := h
  refine ⟨C, hC, K, fun i n s s' α β => (hK i n s' s β α).trans (le_of_eq ?_)⟩
  rw [add_right_comm]

theorem KG.add {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F F' : κ → TKer N S S'} (h : KG dS dS' Λ F)
    (h' : KG dS dS' Λ F') (hΛ : ∀ i, 0 ≤ Λ i) : KG dS dS' Λ fun i => F i + F' i := by
  obtain ⟨C, hC, K, hK⟩ := h
  obtain ⟨C', hC', K', hK'⟩ := h'
  refine ⟨C + C', add_nonneg hC hC', K + K', fun i n s s' α β => (abs_add_le _ _).trans ?_⟩
  have h1 : 1 ≤ 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s') := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s), YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_right K K')) (mul_nonneg hC (hΛ i))
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_left K' K)) (mul_nonneg hC' (hΛ i))
  linarith [hK i n s s' α β, hK' i n s s' α β]

/-- A line between two slots of a configuration grows polynomially. -/
theorem pg_line {ι : Type} [Fintype ι] {L : κ → TKer N JSite JSite} (h : KG (jointSiteSites b) (jointSiteSites b) Λ L)
    (hΛ : ∀ i, 0 ≤ Λ i) (x y : ι) : PG (jointSiteSites b) Λ fun i (s : ι → JSlot N) => lin (L i) ![s x, s y] := by
  obtain ⟨C, hC, K, hK⟩ := h
  refine ⟨3 * C * 2 ^ K, by positivity, K, fun i s => (n3_le_of _ _ fun n => hK i n (s x).1 (s y).1 (s x).2 (s y).2).trans ?_⟩
  have h1 := le_wt (jointSiteSites b) s x
  have h2 := le_wt (jointSiteSites b) s y
  have h3 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos (s x).1)
  have h4 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos (s y).1)
  have h5 : (1 + enorm4 ((jointSiteSites b).pos (s x).1) + enorm4 ((jointSiteSites b).pos (s y).1)) ^ K ≤
      2 ^ K * (1 + wt (jointSiteSites b) s) ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC (hΛ i))
  linarith

theorem kg_sblk {A : κ → TKer N JLink JLink} {B : κ → TKer N JLink (Pt ℤ)} {C : κ → TKer N (Pt ℤ) JLink}
    (hA : KG (jointLinkSites b) (jointLinkSites b) Λ A) (hB : KG (jointLinkSites b) (finePtSites b) Λ B)
    (hC : KG (finePtSites b) (jointLinkSites b) Λ C) (hΛ : ∀ i, 0 ≤ Λ i) :
    KG (jointSiteSites b) (jointSiteSites b) Λ fun i => sblk (A i) (B i) (C i) := by
  obtain ⟨C₁, h₁, K₁, b₁⟩ := hA
  obtain ⟨C₂, h₂, K₂, b₂⟩ := hB
  obtain ⟨C₃, h₃, K₃, b₃⟩ := hC
  have key : ∀ (i : κ) (x : ℝ) (D : ℝ) (k : ℕ), 1 ≤ x → 0 ≤ D → D ≤ C₁ + C₂ + C₃ → k ≤ K₁ + K₂ + K₃ →
      D * Λ i * x ^ k ≤ (C₁ + C₂ + C₃) * Λ i * x ^ (K₁ + K₂ + K₃) := fun i x D k hx hD h hk =>
    mul_le_mul (mul_le_mul_of_nonneg_right h (hΛ i)) (pow_le_pow_right₀ hx hk) (by positivity) (mul_nonneg (by positivity) (hΛ i))
  have one_le : ∀ s s', 1 ≤ 1 + enorm4 ((jointSiteSites b).pos s) + enorm4 ((jointSiteSites b).pos s') := fun s s' => by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos s), YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos s')]
  refine ⟨C₁ + C₂ + C₃, by positivity, K₁ + K₂ + K₃, fun i n s s' α β => ?_⟩
  rcases s with s | s <;> rcases s' with s' | s'
  · exact (b₁ i n s s' α β).trans (key i _ _ _ (one_le (.inl s) (.inl s')) h₁ (by linarith) (by omega))
  · exact (b₂ i n s s' α β).trans (key i _ _ _ (one_le (.inl s) (.inr s')) h₂ (by linarith) (by omega))
  · exact (b₃ i n s s' α β).trans (key i _ _ _ (one_le (.inr s) (.inl s')) h₃ (by linarith) (by omega))
  · refine (abs_zero (α := ℝ)).le.trans (mul_nonneg (mul_nonneg (by positivity) (hΛ i)) (pow_nonneg ?_ _))
    linarith [one_le (.inr s) (.inr s')]

end Growth

end YMFlow.M3.Proofs.Compare
