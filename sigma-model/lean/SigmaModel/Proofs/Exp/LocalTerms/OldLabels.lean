module

public import SigmaModel.Proofs.Exp.LocalTerms.Supports

/-! # OldLabels (L1648–L1653).
For a support meeting the output site, retain one input site in its preimage neighbourhood.
The projected load spends at most the available input exponential weight.
-/

public section

namespace SigmaModel.ExpLocalTerms

open scoped Classical
open ObsLoads

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem old_support_near {P : Finset G} {J : Finset (EdgeOf G)}
    (hg : X.g.IsLawful) (hM' : 1 ≤ X.M') (hMM' : X.M ≤ 2 * X.M')
    (hP : P.Nonempty) {y : G'} (hy : y ∈ X.supp (.old P J)) :
    ∃ x ∈ P, X.T'.graphDist (X.T.blockOf X.g X.T' x) y ≤ 206 * X.M' := by
  have hy' : y ∈ wide X.g X.T' X.M 20 (blocksOf X.g X.T X.T' P) := by
    simpa [StepOn.supp, StepOn.place, StepLabel.IsMark, hP.ne_empty] using hy
  obtain ⟨z, hz, hd⟩ := wide_near hg hM' hMM' (by norm_num) (by norm_num) hy'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨x, hx, hd⟩

private theorem old_pointwise
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : 1 ≤ X.M)
    (hM' : 1 ≤ X.M') (hMM' : X.M ≤ 2 * X.M') {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ (g : StepGrid) (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (T : Periods G) (T' : Periods G') (M M' : ℕ) (P : Finset G) (P' : Finset G'),
      g.IsLawful → T.IsCoarse g T' → 1 ≤ M → 1 ≤ M' → M ≤ 2 * M' →
      (∀ Y ∈ P', ∃ x ∈ P, T'.graphDist (T.blockOf g T' x) Y ≤ 206 * M') →
      (T'.load M' P' : ℝ) ≤ C * (1 + T.load M P / g.side))
    (hside : t * C ≤ 32 * X.g.side) {P : Finset G} {J : Finset (EdgeOf G)}
    (hP : P.Nonempty) :
    Real.exp (t * X.T'.load X.M' (X.supp (.old P J))) ≤
      Real.exp (t * C) * Real.exp (32 * X.T.load X.M P) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hp := hC X.g G G' X.T X.T' X.M X.M' P (X.supp (.old P J)) hg hc
    hM hM' hMM' (fun _ hy => old_support_near X hg hM' hMM' hP hy)
  have hs : (0 : ℝ) < X.g.side := Nat.cast_pos.mpr hg.side_pos
  have he : t * C / X.g.side ≤ 32 := (div_le_iff₀ hs).mpr (by linarith)
  calc
    _ ≤ t * (C * (1 + X.T.load X.M P / X.g.side)) := mul_le_mul_of_nonneg_left hp ht
    _ = t * C + (t * C / X.g.side) * X.T.load X.M P := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) _

private theorem weighted_cover {ι α : Type} (Y : Finset ι) (B : Finset α)
    (rel : α → ι → Prop) (w : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ Y, 0 ≤ w i)
    (hc : ∀ i ∈ Y, w i ≠ 0 → ∃ x ∈ B, rel x i)
    (hb : ∀ x ∈ B, ∑ i ∈ Y.filter (rel x), w i ≤ a) :
    ∑ i ∈ Y, w i ≤ (B.card : ℝ) * a := by
  calc
    _ ≤ ∑ i ∈ Y, ∑ x ∈ B, if rel x i then w i else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : w i = 0
      · simp [he]
      · obtain ⟨x, hx, hr⟩ := hc i hi he
        exact (show w i ≤ (if rel x i then w i else 0) by simp [hr]).trans
          (Finset.single_le_sum (f := fun y => if rel y i then w i else 0)
            (fun y _ => by split <;> simp_all) hx)
    _ = ∑ x ∈ B, ∑ i ∈ Y.filter (rel x), w i := by
      rw [Finset.sum_comm]
      simp [Finset.sum_filter]
    _ ≤ _ := by simpa using Finset.sum_le_sum hb

private theorem old_estimate (hn : 3 ≤ n) {r : ℕ} {K δ κ t C D : ℝ}
    (hR : X.IsRegular r K δ κ true) (hg : X.g.IsLawful)
    (hM : 1 ≤ X.M) (hM' : 1 ≤ X.M') (hMM' : X.M ≤ 2 * X.M')
    (hM'M : X.M' ≤ X.M) (ht : 0 ≤ t) (hside : t * C ≤ 32 * X.g.side)
    (hC : ∀ (g : StepGrid) (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (T : Periods G) (T' : Periods G') (M M' : ℕ) (P : Finset G) (P' : Finset G'),
      g.IsLawful → T.IsCoarse g T' → 1 ≤ M → 1 ≤ M' → M ≤ 2 * M' →
      (∀ Y ∈ P', ∃ x ∈ P, T'.graphDist (T.blockOf g T' x) Y ≤ 206 * M') →
      (T'.load M' P' : ℝ) ≤ C * (1 + T.load M P / g.side))
    (hD : (X.g.block.card : ℝ) ≤ D) (hb : (X.M : ℝ) ≤ X.big)
    (hK : Real.exp (t * C) * 413 ^ 2 * D ≤ K) :
    ∃ N : Finset G → Finset (EdgeOf G) → ℝ,
      (∀ P J, 0 ≤ N P J) ∧ (∀ P J q, ‖X.K P J q‖ ≤ N P J) ∧
      (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) ∧
      SiteLe X.T' X.M' t (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
        (fun α => N α.1 α.2) (K * X.big ^ 2 * κ) := by
  obtain ⟨N, hN, hsum⟩ := hR.cover.bound
  let N' P J := if X.K P J = 0 then 0 else N P J
  let q₀ : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩
  have hpos P J : 0 ≤ N P J := (norm_nonneg _).trans (hN P J (fun _ => q₀))
  have hle P J : N' P J ≤ N P J := by dsimp [N']; split <;> simp_all
  have hnonneg P J : 0 ≤ N' P J := by dsimp [N']; split <;> simp_all
  have hsupp P J (h : N' P J ≠ 0) : P.Nonempty ∧ X.T.Connected P := by
    have hn : X.K P J ≠ 0 := by
      intro he
      exact h (by simp [N', he])
    obtain ⟨q, hq⟩ : ∃ q, X.K P J q ≠ 0 := by
      by_contra! hh
      exact hn (funext hh)
    obtain ⟨hne, hsub, hconn, _⟩ := hR.cover.active P J q hq
    obtain ⟨e, he⟩ := hne
    exact ⟨⟨e.1, hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))⟩, hconn⟩
  refine ⟨N', hnonneg, ?_, ?_, ?_⟩
  · intro P J q
    dsimp [N']
    split
    · rename_i h
      simp [h]
    · exact hN P J q
  · intro P J h
    obtain ⟨hne, hconn⟩ := hsupp P J h
    simpa [StepOn.supp, StepOn.place, StepLabel.IsMark, hne.ne_empty] using
      connected_wide_old hg hR.coarse P hconn X.M 20 (by norm_num)
  intro y Y hY
  let B := sitesOf X.g X.T X.T' (graphBox X.T' y (206 * X.M'))
  let w (p : Finset G × Finset (EdgeOf G)) :=
    Real.exp (32 * X.T.load X.M p.1) * N' p.1 p.2
  have hw p : 0 ≤ w p := mul_nonneg (Real.exp_nonneg _) (hnonneg _ _)
  have hpoint (p : Finset G × Finset (EdgeOf G)) :
      Real.exp (t * X.T'.load X.M' (X.supp (.old p.1 p.2))) * N' p.1 p.2 ≤
        Real.exp (t * C) * w p := by
    by_cases he : N' p.1 p.2 = 0
    · simp [w, he]
    · dsimp [w]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (old_pointwise X hg hR.coarse hM hM' hMM' ht hC hside (hsupp _ _ he).1)
        (hnonneg _ _)
  have hcover (p : Finset G × Finset (EdgeOf G)) (hp : p ∈ Y) (hn : w p ≠ 0) :
      ∃ x ∈ B, x ∈ p.1 := by
    have he : N' p.1 p.2 ≠ 0 := by intro he; exact hn (by simp [w, he])
    obtain ⟨x, hx, hd⟩ := old_support_near X hg hM' hMM' (hsupp _ _ he).1 (hY p hp)
    exact ⟨x, fine_mem_sitesOf hg hR.coarse
      (mem_graphBox X.T' (by rwa [graphDist_symm])), hx⟩
  have hsum' (x : G) (_ : x ∈ B) : ∑ p ∈ Y.filter (fun p => x ∈ p.1), w p ≤ κ := by
    apply le_trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hle _ _)
      (Real.exp_nonneg _))
    exact hsum x _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hBc : (B.card : ℝ) ≤ 413 ^ 2 * D * X.big ^ 2 := by
    have h1 : (B.card : ℝ) ≤ ((2 * (206 * X.M') + 1 : ℕ) : ℝ) ^ 2 * X.g.block.card := by
      exact_mod_cast (sitesOf_card (g := X.g) (T := X.T) (T' := X.T') _).trans
        (Nat.mul_le_mul_right _ (graphBox_card X.T' y (206 * X.M')))
    have h2 : (2 * (206 * X.M') + 1 : ℕ) ≤ 413 * X.M := by omega
    calc
      _ ≤ _ := h1
      _ ≤ (413 * X.big) ^ 2 * D := by
        gcongr
        exact (Nat.cast_le.mpr h2).trans (by push_cast; gcongr)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ Y, Real.exp (t * C) * w p := Finset.sum_le_sum fun p _ => hpoint p
    _ = Real.exp (t * C) * ∑ p ∈ Y, w p := by rw [Finset.mul_sum]
    _ ≤ Real.exp (t * C) * (B.card * κ) := mul_le_mul_of_nonneg_left
      (weighted_cover Y B (fun x p => x ∈ p.1) w κ (fun p _ => hw p) hcover (fun x hx => by
        refine le_trans ?_ (hsum' x hx)
        apply le_of_eq
        apply Finset.sum_congr
        · ext p
          simp
        · intro p _
          rfl))
      (Real.exp_nonneg _)
    _ ≤ K * X.big ^ 2 * κ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hR.small'.1
      calc
        _ ≤ Real.exp (t * C) * (413 ^ 2 * D * X.big ^ 2) :=
          mul_le_mul_of_nonneg_left hBc (Real.exp_nonneg _)
        _ = (Real.exp (t * C) * 413 ^ 2 * D) * X.big ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hK (sq_nonneg _)

end SigmaModel.ExpLocalTerms

namespace SigmaModel

open ExpLocalTerms

theorem OldLabels.proof_of (hLarge : LargeStep.Stmt) : OldLabels.Stmt := by
  intro n Cl t hn _ ht
  obtain ⟨C, hC, hp⟩ := LoadProjection.proof 206
  obtain ⟨P₀, hlarge⟩ := hLarge n 0 Cl hn
  let L₀ := max 2 ⌈t * C⌉₊
  refine ⟨2, L₀, P₀, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ?_⟩⟩⟩
  let D : ℕ := max (ObsEnergy.blockBox L).card (ObsEnergy.blockBox (5 * L)).card
  let K := max 1 (Real.exp (t * C) * 413 ^ 2 * D)
  refine ⟨K, le_max_left _ _, fun P hP => ?_⟩
  obtain ⟨H₀, hH⟩ := hlarge P hP L ((le_max_left _ _).trans hL) K (le_max_left _ _)
  refine ⟨H₀, fun H hH' k hk X₀ hX₀ => ?_⟩
  have hs := hH H hH' σ a W Kc k hk X₀ hX₀
  obtain ⟨ε, b, c, _, hreg, _⟩ := hX₀.kernels
  intro 𝕜 _ G G' _ _ X r δ κ he hR
  have hg : X.g.IsLawful := he.symm ▸ hreg.grid.lawful
  have hside : X.g.side = L ∨ X.g.side = 5 * L := he.symm ▸ hX₀.side
  have hD : (X.g.block.card : ℝ) ≤ D := by
    have hh := ObsEnergy.block_card_le hg
    rw [Fintype.card_coe] at hh
    change (X.g.block.card : ℝ) ≤ (D : ℝ)
    apply Nat.cast_le.mpr
    rcases hside with h | h <;> rw [h] at hh
    · exact hh.trans (le_max_left _ _)
    · exact hh.trans (le_max_right _ _)
  have hM : 1 ≤ X.M := by exact_mod_cast (show (1 : ℝ) ≤ X.M from
    he.symm ▸ (le_max_left _ _).trans hs.range.1)
  have hM' : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' from
    he.symm ▸ (le_max_left _ _).trans hs.range.2)
  have hMM' : X.M ≤ 2 * X.M' := by exact_mod_cast (show (X.M : ℝ) ≤ 2 * X.M' from
    he.symm ▸ hs.ratioM.2)
  have hM'M : X.M' ≤ X.M := he.symm ▸ hs.ratioM.1
  have hL' : t * C ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hL))
  have hside' : (L : ℝ) ≤ X.g.side := by
    rcases hside with h | h
    · rw [h]
    · rw [h]
      push_cast
      linarith
  have hp' : 1 ≤ X.p := he.symm ▸ hs.one_le_p
  have hb : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  exact old_estimate X hn hR hg hM hM' hMM' hM'M ht (by linarith) hp hD hb
    (le_max_right _ _)

end SigmaModel
