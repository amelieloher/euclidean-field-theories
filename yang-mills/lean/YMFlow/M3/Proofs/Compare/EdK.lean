module

public import YMFlow.M3.Proofs.Compare.Mat
public import YMFlow.M3.Proofs.Compare.Kd
public import YMFlow.Lib.Ward.PK4

/-!
# l.compare: the kernels of the joint construction as matrices over the slots decay exponentially

A bound `|F(s,s')| ≤ C(1+|s|)^K e^{-c|s-s'|}` in the original frames gives `ED` of the matrix `emb j j' F` over the
joint slots (`ed_emb`). Such bounds: from the exponential decay in transport frames (`YMFlow.Lib.Ward.n3_kernel_le`),
for `𝒦` on the joint space (`vok_jointPhiVert`) and for `𝒟_f` (`vok_jointDVert`, `YMFlow.Lib.Ward.jointDker_eq`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- The bound of `ED` for a kernel between two kinds of sites. -/
@[expose] def Bnd {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ p q,
    n3 (tl F.lab p q) ≤ C * (1 + enorm4 (dS.pos p.1)) ^ K * Real.exp (-(c * enorm4 (dS.pos p.1 - dS'.pos q.1)))

theorem ed_emb {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {j : S → JSite} {j' : S' → JSite}
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (pj : ∀ s, (jointSiteSites b).pos (j s) = dS.pos s) (pj' : ∀ s', (jointSiteSites b).pos (j' s') = dS'.pos s')
    {F : TKer N S S'} (h : Bnd dS dS' F) : ED b (emb j j' F) := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  refine ⟨c, hc, C, hC, K, fun x y => ?_⟩
  have hw : 0 ≤ wJ (N := N) b x := zero_le_one.trans (wS_one_le _ x)
  have h0 : 0 ≤ C * wJ b x ^ K * Real.exp (-(c * enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1))) := by
    positivity
  by_cases hx : ∃ s, j s = x.1
  · by_cases hy : ∃ s', j' s' = y.1
    · obtain ⟨s, hs⟩ := hx
      obtain ⟨s', hs'⟩ := hy
      obtain ⟨x1, α⟩ := x
      obtain ⟨y1, β⟩ := y
      simp only at hs hs'
      subst hs hs'
      rw [emb_at hj hj' F s α s' β]
      have e : wJ (N := N) b (j s, α) = 1 + enorm4 (dS.pos s) := by
        show 1 + enorm4 ((jointSiteSites b).pos (j s)) = _
        rw [pj]
      rw [e, pj, pj']
      exact h (s, α) (s', β)
    · rw [emb_off_r F x hy, n3_zero]; exact h0
  · rw [emb_off_l F hx y, n3_zero]; exact h0

/-- From the exponential decay in transport frames. -/
theorem bnd_expDecay {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.ExpDecay X dS dS') : Bnd dS dS' F := by
  obtain ⟨c, hc, B, hB, hK⟩ := n3_kernel_le (X := X) (dS := dS) (dS' := dS') (F := fun _ : Unit => F)
    (by obtain ⟨C, c, hc, h⟩ := h; exact ⟨C, c, hc, fun _ => h⟩)
  exact ⟨c, hc, B, hB, 2, fun p q => hK () p.1 q.1 p.2 q.2 (dS.pos p.1) (Or.inl rfl)⟩

/-- From a vertex with two slots. -/
theorem bnd_vok {S : Type} {X : Lie N} {dS : SiteData S} {F : TKer N S S} (hF : SOk dS) (hE : FinCell dS)
    (h : VOk X dS fun (_ : Unit) (cfg : Fin 2 → S × LieIdx N) => tl F.lab (cfg 0) (cfg 1)) : Bnd dS dS F := by
  obtain ⟨c, hc, C, hC, K, hV⟩ := h.dec_unif hF hE
  refine ⟨c, hc, C, hC, K, fun p q => ?_⟩
  have h1 := hV () ![p.1, q.1] ![p.2, q.2] 0 1
  rw [YMFlow.Lib.Misc.enorm4_sub_comm]
  exact h1

/-- A bound passes to a kernel with smaller entries. -/
theorem Bnd.of_le {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F G : TKer N S S'} (h : Bnd dS dS' F)
    (hle : ∀ p q, n3 (tl G.lab p q) ≤ n3 (tl F.lab p q)) : Bnd dS dS' G := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  exact ⟨c, hc, C, hC, K, fun p q => (hle p q).trans (h p q)⟩

end YMFlow.M3.Proofs.Compare
