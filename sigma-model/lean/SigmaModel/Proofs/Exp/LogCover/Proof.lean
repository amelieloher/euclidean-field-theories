module

public import SigmaModel.Proofs.Exp.LogCover.Scaling
public import SigmaModel.Proofs.Exp.LogCover.Locality
public import SigmaModel.Proofs.Exp.LogCover.Grouping
public import SigmaModel.Statements.Exp.LogAssembly
public import SigmaModel.Proofs.Exp.LogJoin.Proof
public import SigmaModel.Proofs.Exp.LogTuples.Proof

/-!
# LogCoverBounds and LogBounds (L1690–L1696, L1714–L1741)

Use the absolute join estimate on rescaled marked members, then group the bounds.
The checked assembly combines the grouped cover, smooth and absolute tuple estimates.
-/

public section

namespace SigmaModel

open Bg.Polymer
open Classical

namespace LogCover

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
variable {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}

private noncomputable def joinKey (S : Selections 𝕜 n G Λ)
    (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) : Finset G × Finset (EdgeOf G) :=
  (supportUnion S.joinSupp D, D.toRight.biUnion S.outsOf)

private theorem grouped_bound {r M m : ℕ} {Q X s B B' : ℝ} {a : Λ → ℝ}
    (hL : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hF : (S.smoothOut T u).IsRegular T r M u s B') (hs : 0 ≤ s)
    (N : Finset (Selections.CorrKey G ⊕ Finset Λ) → ℝ)
    (hN : ∀ D, 0 ≤ N D) (hSite : SiteLe T M s (supportUnion S.joinSupp) N B)
    (hle : ∀ P J D V, ‖S.coverSummand T u P J D V‖ ≤ N D) :
    ∃ K : Finset G → Finset (EdgeOf G) → ℝ,
      (∀ P J V, ‖S.coverOut T u P J V‖ ≤ K P J) ∧
      ∀ y (P : Finset (Finset G × Finset (EdgeOf G))), (∀ p ∈ P, y ∈ p.1) →
        ∑ p ∈ P, Real.exp (s * T.load M p.1) * K p.1 p.2 ≤ B := by
  let K (P : Finset G) (J : Finset (EdgeOf G)) :=
    if P.Nonempty then ∑' D, fiberMajorant (joinKey S) N (P, J) D else 0
  refine ⟨K, ?_, ?_⟩
  · intro P J V
    by_cases hp : P.Nonempty
    · have hf := fiber_summable (joinKey S) N hN hs hSite (P, J) hp
      have hle' (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :
          ‖S.coverSummand T u P J D V‖ ≤ fiberMajorant (joinKey S) N (P, J) D := by
        unfold fiberMajorant
        split_ifs with h
        · exact hle P J D V
        · have hn : ¬ (S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧
              D.toRight.biUnion S.outsOf = J) := fun hd => h (Prod.ext hd.2.1 hd.2.2)
          simp only [Selections.coverSummand, ite_eq_right hn, norm_zero, le_refl]
      have hv := hf.of_nonneg_of_le (fun _ => norm_nonneg _) hle'
      rw [show K P J = ∑' D, fiberMajorant (joinKey S) N (P, J) D from ite_eq_left hp]
      exact (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum hle' hf)
    · have hz : S.coverOut T u P J V = 0 := by
        by_contra hn
        obtain ⟨hJ, hsites, _, _⟩ := cover_active hL hB hF P J V hn
        obtain ⟨e, he⟩ := hJ
        exact hp ⟨e.1, hsites (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))⟩
      simp only [K, ite_eq_right hp, hz, norm_zero, le_refl]
  · intro y P hP
    have heq (p : Finset G × Finset (EdgeOf G)) (hp : p ∈ P) :
        K p.1 p.2 = ∑' D, fiberMajorant (joinKey S) N p D := by
      rw [show K p.1 p.2 = ∑' D, fiberMajorant (joinKey S) N (p.1, p.2) D from
        ite_eq_left ⟨y, hP p hp⟩]
    refine (le_of_eq (Finset.sum_congr rfl fun p hp => congrArg
      (Real.exp (s * T.load M p.1) * ·) (heq p hp))).trans ?_
    exact grouped_site (joinKey S) N hN hs hSite y P hP

private theorem grouped_scaled [Countable Λ] {r M m : ℕ} {Q X s B B' θ : ℝ} {a : Λ → ℝ}
    (hL : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hF : (S.smoothOut T u).IsRegular T r M u s B') (hs : 0 ≤ s) (hM : 1 ≤ M)
    (hθ : 1 ≤ θ) (N : Finset (Selections.CorrKey G ⊕ Finset Λ) → ℝ)
    (hN : ∀ D, 0 ≤ N D)
    (hSite : SiteLe T M s (supportUnion S.joinSupp) (fun D => 2 ^ D.card * N D) B)
    (hle : ∀ P J D V, ‖(scaled S θ).coverSummand T u P J D V‖ ≤ N D) :
    (S.coverOut T u).IsRegular T M u s (B / θ) := by
  have hθpos : 0 < θ := zero_lt_one.trans_le hθ
  have hS : SiteLe T M s (supportUnion S.joinSupp) N B :=
    hSite.mono le_rfl
      (fun D => le_mul_of_one_le_left (hN D) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      (fun D => mul_nonneg (by positivity) (hN D)) le_rfl
  have hdiv : SiteLe T M s (supportUnion S.joinSupp) (fun D => N D / θ) (B / θ) := by
    simpa only [div_eq_mul_inv, mul_comm] using hS.smul (inv_nonneg.mpr hθpos.le)
  have hb P J D V : ‖S.coverSummand T u P J D V‖ ≤ N D / θ := by
    apply (le_div_iff₀ hθpos).mpr
    rw [mul_comm]
    exact (scaled_cover_norm S T u θ hθ P J D V).trans (hle P J D V)
  refine ⟨by omega, cover_measurable hL, cover_local hL hF, cover_active hL hB hF,
    cover_invariant hL hF, ?_⟩
  exact grouped_bound hL hB hF hs _ (fun D => div_nonneg (hN D) hθpos.le) hdiv hb

end LogCover

/-- Recover the grouped signed-cover estimate, with the multiplier of a marked member. -/
private theorem cover_of (hj : LogJoinBounds.Stmt) (hf : LogSmoothBounds.Stmt) :
    LogCoverBounds.Stmt := by
  intro s hs
  obtain ⟨sj, hsj, hj⟩ := hj s hs
  obtain ⟨sf, _, hf⟩ := hf s hs
  let s₁ := max sj sf
  refine ⟨s₁, hsj.trans (le_max_left _ _), fun r m => ?_⟩
  obtain ⟨Cj, Nj, hCj, hj⟩ := hj r m
  obtain ⟨Cf, Nf, hCf, hf⟩ := hf r m
  let C := max Cj Cf
  let N := max Nj Nf
  have hC : 1 ≤ C := hCj.trans (le_max_left _ _)
  refine ⟨C, N, hC, ?_⟩
  intro 𝕜 _ n G Λ _ _ S T u M Q X ε a t hL hu hM hMX hQ hB ht hSite hε hsmall
  have hX : 1 ≤ X := (by exact_mod_cast hM : (1 : ℝ) ≤ M).trans hMX
  have hta (l : Λ) : 0 ≤ t l * a l :=
    mul_nonneg (zero_le_one.trans (ht l)) (hB.nonneg l)
  have hSite' (v : ℝ) (hv : v ≤ s₁) :
      SiteLe T M v S.supp (fun l => t l * a l) ε :=
    hSite.mono hv (fun _ => le_rfl) hta le_rfl
  have hBound (c : ℝ) (p : ℕ) (hc : 1 ≤ c) (hc' : c ≤ C) (hp : p ≤ N) :
      c * Q * X ^ p * ε ≤ C * Q * X ^ N * ε := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hQ))
        (pow_le_pow_right₀ hX hp) (by positivity) (by positivity)) hε
  have bj := hBound Cj Nj hCj (le_max_left _ _) (le_max_left _ _)
  have bf := hBound Cf Nf hCf (le_max_right _ _) (le_max_right _ _)
  have hF := hf 𝕜 n G Λ S T u M Q X ε a t hL hu hM hMX hQ hB ht
    (hSite' _ (le_max_right _ _)) hε (bf.trans hsmall)
      (fun _ => True) 1 zero_lt_one fun c _ _ =>
        Finset.one_le_prod₀ fun i _ => Finset.one_le_prod₀ fun l _ => ht l
  change (S.smoothOut T u).IsRegular T r M u s (Cf * Q * X ^ Nf * ε / 1) at hF
  intro θ hθ hm
  let θ' := max 1 θ
  have hθ' : 1 ≤ θ' := le_max_left _ _
  have hm' (D : Finset Λ) (hd : S.IsMember D) : θ' ≤ ∏ l ∈ D, t l :=
    max_le (Finset.one_le_prod₀ fun l _ => ht l) (hm D hd)
  have hL' := LogCover.scaled_local hL θ'
  have hB' := LogCover.scaled_bounds hB (zero_le_one.trans hQ) (zero_le_one.trans hX) hθ' ht hm'
  have hSitej : SiteLe T M sj (LogCover.scaled S θ').supp
      (fun l => 1 * (t l * a l)) ε := by
    simpa only [LogCover.scaled, one_mul] using hSite' sj (le_max_left _ _)
  obtain ⟨W, hW, hleW, hsiteW, _⟩ :=
    hj 𝕜 n G Λ (LogCover.scaled S θ') T u M Q X ε (fun l => t l * a l) (fun _ => 1)
      hL' hu hM hMX hQ hB' (fun _ => le_rfl) hSitej hε (bj.trans hsmall)
  have hK := LogCover.grouped_scaled hL hB hF hs hM hθ' W hW hsiteW hleW
  apply hK.mono
  exact (div_le_div_of_nonneg_right bj (zero_le_one.trans hθ')).trans
    (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hQ))
        (pow_nonneg (zero_le_one.trans hX) _)) hε) hθ (le_max_right _ _))

/-- Group the absolute joined envelope and remove a marked multiplier (L1741). -/
theorem LogCoverBounds.proof_of (hf : LogSmoothBounds.Stmt) : LogCoverBounds.Stmt :=
  cover_of LogJoinBounds.proof hf

/-- The full log bounds assemble the absolute tuple and the two grouped bounds. -/
theorem LogBounds.proof_of (hf : LogSmoothBounds.Stmt) : LogBounds.Stmt :=
  logBounds LogTupleBounds.proof hf (LogCoverBounds.proof_of hf)

end SigmaModel
