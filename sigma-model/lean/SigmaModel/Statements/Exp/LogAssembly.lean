module

public import SigmaModel.Statements.Exp.Assembly

/-!
# Assembly of p.exp.log/bounds (L1690–L1694, L1721–L1741)

The absolute tuple estimate supports the low/high partition. The grouped estimates use a common
load exponent and polynomial power.
-/

@[expose] public section

namespace SigmaModel

open Bg.Polymer

/-- Split the background sum at order six, using absolute convergence on the graph domain. -/
theorem Selections.smoothOut_split {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G' Λ : Type}
    [AddCommGroup G'] (S : Selections 𝕜 n G' Λ) (T' : Periods G') (u' : ℝ)
    (o : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n)
    (hs : (∀ f ∈ E, ‖T'.diff V f‖ < 4 * u') →
      ∀ sel, Summable fun c => ‖S.smoothSummand T' sel o P E c V‖) :
    S.smoothOut T' u' o P E V = S.lowOut T' u' o P E V + S.highOut T' u' o P E V := by
  classical
  unfold Selections.smoothOut Selections.lowOut Selections.highOut Selections.smoothPart
  by_cases h : ∀ f ∈ E, ‖T'.diff V f‖ < 4 * u'
  · simp only [ite_eq_left h]
    rw [← neg_add, ← (hs h _).of_norm.tsum_add (hs h _).of_norm]
    congr 1
    apply tsum_congr
    intro c
    by_cases hc : S.tupleOrder c < 6
    · simp [Selections.smoothSummand, hc, Nat.not_le_of_lt hc]
    · simp [Selections.smoothSummand, hc, Nat.le_of_not_lt hc]
  · simp only [ite_eq_right h, zero_add]

/-- Assemble the log bounds from the two grouped estimates and the absolute tuple estimate. -/
theorem logBounds (ht : LogTupleBounds.Stmt) (hf : LogSmoothBounds.Stmt)
    (hk : LogCoverBounds.Stmt) : LogBounds.Stmt := by
  intro s hs
  obtain ⟨st, hst, ht⟩ := ht s hs
  obtain ⟨sf, _, hf⟩ := hf s hs
  obtain ⟨sk, _, hk⟩ := hk s hs
  let s₁ := max st (max sf sk)
  have hst' : st ≤ s₁ := le_max_left _ _
  have hsf' : sf ≤ s₁ := (le_max_left sf sk).trans (le_max_right _ _)
  have hsk' : sk ≤ s₁ := (le_max_right sf sk).trans (le_max_right _ _)
  refine ⟨s₁, hst.trans hst', fun r m => ?_⟩
  obtain ⟨Ct, Nt, hCt, ht⟩ := ht r m
  obtain ⟨Cf, Nf, hCf, hf⟩ := hf r m
  obtain ⟨Ck, Nk, hCk, hk⟩ := hk r m
  let C := max Ct (max Cf Ck)
  let N := max Nt (max Nf Nk)
  refine ⟨C, N, hCt.trans (le_max_left _ _), ?_⟩
  intro 𝕜 _ n G' Λ _ _ S T' u' M' Q X ε a t hL hu hM hMX hQ hB ht₁ hSite hε hsmall
  have hX : 1 ≤ X := (by exact_mod_cast hM : (1 : ℝ) ≤ M').trans hMX
  have hSite' (s' : ℝ) (hs' : s' ≤ s₁) : SiteLe T' M' s' S.supp (fun l => t l * a l) ε :=
    hSite.mono hs' (fun _ => le_rfl) (fun l => mul_nonneg (zero_le_one.trans (ht₁ l)) (hB.nonneg l))
      le_rfl
  have hBound (c : ℝ) (p : ℕ) (hc : 1 ≤ c) (hc' : c ≤ C) (hp : p ≤ N) :
      c * Q * X ^ p * ε ≤ C * Q * X ^ N * ε := by
    have hprod := mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hQ)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hprod (pow_le_pow_right₀ hX hp) (by positivity) (by positivity)) hε
  have bt := hBound Ct Nt hCt (le_max_left _ _) (le_max_left _ _)
  have bf := hBound Cf Nf hCf ((le_max_left Cf Ck).trans (le_max_right _ _))
    ((le_max_left Nf Nk).trans (le_max_right _ _))
  have bk := hBound Ck Nk hCk ((le_max_right Cf Ck).trans (le_max_right _ _))
    ((le_max_right Nf Nk).trans (le_max_right _ _))
  have ht := ht 𝕜 n G' Λ S T' u' M' Q X ε a t hL hu hM hMX hQ hB ht₁
    (hSite' _ hst') hε (bt.trans hsmall)
  have hf := hf 𝕜 n G' Λ S T' u' M' Q X ε a t hL hu hM hMX hQ hB ht₁
    (hSite' _ hsf') hε (bf.trans hsmall)
  have hk := hk 𝕜 n G' Λ S T' u' M' Q X ε a t hL hu hM hMX hQ hB ht₁
    (hSite' _ hsk') hε (bk.trans hsmall)
  obtain ⟨_, _, _, _, hsummable, _⟩ := ht
  exact ⟨fun sel θ hθ hm => (hf sel θ hθ hm).mono (div_le_div_of_nonneg_right bf hθ.le),
    fun θ hθ hm => (hk θ hθ hm).mono (div_le_div_of_nonneg_right bk hθ.le),
    fun o P E V => S.smoothOut_split T' u' o P E V fun h sel => hsummable sel o P E V h⟩

/-- Assemble the connected-set and ordered-tuple estimates at the same load exponent. -/
theorem joining (hSets : JoinSets.Stmt) (hTuples : JoinTuples.Stmt) : Joining.Stmt := by
  intro s hs
  obtain ⟨ss, hss, hSets⟩ := hSets s hs
  obtain ⟨st, _, hTuples⟩ := hTuples s hs
  refine ⟨max ss st, hss.trans (le_max_left _ _), fun m => ?_⟩
  obtain ⟨Cs, hCs, hSets⟩ := hSets m
  obtain ⟨Ct, _, hTuples⟩ := hTuples m
  refine ⟨max Cs Ct, hCs.trans (le_max_left _ _), ?_⟩
  intro G' Λ _ T' M' supp a ε hM hSupp ha hSite hSmall
  have hε : 0 ≤ ε := by simpa using hSite (0 : G') ∅ (by simp)
  have hSmall' (C : ℝ) (hC : C ≤ max Cs Ct) : C * (M' : ℝ) ^ 2 * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hε).trans hSmall
  have hsSite := hSite.mono (le_max_left ss st) (fun _ => le_rfl) ha le_rfl
  have htSite := hSite.mono (le_max_right ss st) (fun _ => le_rfl) ha le_rfl
  exact ⟨fun y Y hY =>
      (hSets G' Λ T' M' supp a ε hM hSupp ha hsSite (hSmall' Cs (le_max_left _ _)) y Y hY).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε),
    fun y Y hY =>
      (hTuples G' Λ T' M' supp a ε hM hSupp ha htSite (hSmall' Ct (le_max_right _ _)) y Y hY).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)⟩

end SigmaModel
