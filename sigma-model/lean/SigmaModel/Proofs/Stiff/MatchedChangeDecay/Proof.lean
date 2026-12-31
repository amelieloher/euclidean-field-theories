module

public import SigmaModel.Statements.Stiff.MatchedParts

/-!
# MatchedChangeDecay, P2:L2842–2846
The derivatives of the change of the potential on each of the two grids. `CentreChangeDecay`
is used on each grid with the common graph as the set of coordinates, and `GluedGeometry`
compares the distances. Both are taken as named hypotheses.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

namespace SigmaModel

namespace MatchedChangeDecay

/-- A decay bound on the sites of one grid gives the same bound on the common graph, if the
embedding does not increase distances, the derivative vanishes off the image, and the changed
sites of the grid lie in the changed set of the common graph. -/
private theorem transfer_bound {g : Grid} {d : ℕ} {ι : Type} (emb : g.X ↪ ι)
    (dist : ι → ι → ℕ) (hdist : ∀ x y, dist (emb x) (emb y) ≤ siteDist x y)
    (S : g.X → Prop) (T : Finset ι) (hST : ∀ u, S u → emb u ∈ T)
    (w : ι → Amb d) (b : ℕ → ℝ) (hb : ∀ l, 0 ≤ b l)
    (hout : ∀ y : ι, y ∉ Set.range emb → w y = 0)
    (hin : ∀ (x : g.X) (l : ℕ), (∀ u, S u → l ≤ siteDist x u) → ‖w (emb x)‖ ≤ b l)
    (x : ι) (l : ℕ) (hl : ∀ y ∈ T, l ≤ dist x y) : ‖w x‖ ≤ b l := by
  by_cases hx : x ∈ Set.range emb
  · obtain ⟨x₀, rfl⟩ := hx
    exact hin x₀ l fun u hu => (hl _ (hST u hu)).trans (hdist x₀ u)
  · rw [hout x hx, norm_zero]
    exact hb l

/-- A larger rate gives a smaller bound. -/
private theorem exp_rate_mono {rate rate₀ C : ℝ} (hC : 0 ≤ C) (h : rate ≤ rate₀) (l L : ℕ) :
    C * Real.exp (-4*rate₀*l/L) ≤ C * Real.exp (-4*rate*l/L) := by
  have hl : rate * l ≤ rate₀ * l := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg l)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg L)

end MatchedChangeDecay

/-- The second half of `MatchedChangeField`, P2:L2842–2846, from `CentreChangeDecay` on each
grid and `GluedGeometry`. -/
theorem MatchedChangeDecay.proof_of (hC : CentreChangeDecay.Stmt) (hG : GluedGeometry.Stmt) :
    MatchedChangeDecay.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨rate₀, hrate₀, hC⟩ := hC d hd φ hφ c B a vh hc hB ha hvh
  refine ⟨rate₀, hrate₀, fun rate _ hrate η csp _ _ hcsp => ?_⟩
  obtain ⟨L₀, _, hC⟩ := hC csp hcsp
  refine ⟨max L₀ 1000001, by omega, fun L hL h8 M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  have h8' : 8 ≤ (L : ℝ) * csp :=
    h8.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg L))
  obtain ⟨τ₀, σ₀, C, hτ₀, hσ₀, hσ₀1, hCpos, hC⟩ :=
    hC L (by omega) h8' M M' p Cc ac hM hM' hp hCc hac
  refine ⟨τ₀, σ₀, C, hτ₀, hσ₀, hσ₀1, hCpos, fun tests ht hrad j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨b₀, hb₀, hC⟩ := hC tests ht hrad j Ader Ch ch hCh hch
  refine ⟨b₀, hb₀, ?_⟩
  intro g g' D D' s₀ same hb hs₀ hpair A A' s m hA hs hm P hP i i' hi fr hfr V V' hVV
  obtain ⟨hgL, hg'L, -, hφD, hφD', htD, htD', -, -, hbb, hin, hin', hsame, hdiff, -⟩ := hpair
  obtain ⟨hV, hVA, hVA'⟩ := hVV
  have hgeo := hG g g' hin.1 hin'.1 (hgL.trans hg'L.symm) A A' s j m hA (by omega)
    (fun h => hsame (hm.symm.trans h))
    (fun h => ⟨(hdiff (hm.symm.trans h)).1, (hdiff (hm.symm.trans h)).2.1⟩) P hP i i' hi
  obtain ⟨hdist, hdist', -, hchange, hchange', -⟩ := hgeo
  intro G z hz grid x l hl
  refine le_trans ?_ (MatchedChangeDecay.exp_rate_mono hCpos.le hrate l L)
  have hb0 : ∀ l : ℕ, 0 ≤ C * Real.exp (-4*rate₀*l/L) := fun l =>
    mul_nonneg hCpos.le (Real.exp_nonneg _)
  cases grid with
  | false =>
    obtain ⟨hout, hbound⟩ := hC g hgL D hφD htD hb hin (Glued P) i fr hfr A V
      (fun t => (hV t).1) hVA z hz
    exact MatchedChangeDecay.transfer_bound i (gluedGraph P).dist hdist
      (fun u => g.index u ∈ neighbourhood A (2*j+1)) (gluedChange P j)
      (fun u hu => (hchange u).2 hu)
      (euclidSite (euclidGrad (fun z => G true false z - G false false z) z))
      (fun l => C * Real.exp (-4*rate₀*l/L)) hb0 hout hbound x l hl
  | true =>
    obtain ⟨hout, hbound⟩ := hC g' hg'L D' hφD' htD' (hbb ▸ hb) hin' (Glued P) i' fr hfr A' V'
      (fun t => (hV t).2.1) hVA' z hz
    exact MatchedChangeDecay.transfer_bound i' (gluedGraph P).dist hdist'
      (fun u => g'.index u ∈ neighbourhood A' (2*j+1)) (gluedChange P j)
      (fun u hu => (hchange' u).2 hu)
      (euclidSite (euclidGrad (fun z => G true true z - G false true z) z))
      (fun l => C * Real.exp (-4*rate₀*l/L)) hb0 hout hbound x l hl

end SigmaModel
