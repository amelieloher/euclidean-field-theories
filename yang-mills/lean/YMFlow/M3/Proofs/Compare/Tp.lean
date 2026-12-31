module

public import YMFlow.M3.Proofs.Compare.S1
public import YMFlow.M3.Proofs.Compare.Verts

/-!
# l.compare: the sums of Step 1 as pairings over the cell

The term `⟨𝔭,𝒢∘𝔭⟩` of `𝒱_R` (`JointData.calV`, B:553), the fine links of the cell against all fine links, is the pairing
`cs` of the tadpole with `𝒢∘𝔭` over the slots (`tp_cs`); the right side of (e.var) in l.ward, `Σ_c 𝔭_c𝔟(ℳ)_c` over the
joint labels of the cell, is the pairing `cs` of the tadpole with `𝔟(ℳ)` (`cell_cs`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- The fine links of the cell at the origin as slots. -/
@[expose] def fcS (b : ℕ) (c : ((Dir → Fin b) × Dir) × LieIdx N) : JSlot N :=
  (jf (fineCellLab b c).1, (fineCellLab b c).2)

theorem fcS_eq (c : ((Dir → Fin b) × Dir) × LieIdx N) :
    fcS b c = (Sum.inl (jointCell b (.inl c.1, c.2)).1, (jointCell (N := N) b (.inl c.1, c.2)).2) := rfl

theorem fcS_inj : Function.Injective (fcS (N := N) b) := fun c c' h => by
  rw [fcS_eq, fcS_eq] at h
  have h1 : jointCell (N := N) b (.inl c.1, c.2) = jointCell b (.inl c'.1, c'.2) :=
    Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have h2 := cell_inj h1
  exact Prod.ext (Sum.inl_injective (Prod.mk.inj h2).1) (Prod.mk.inj h2).2

theorem fcS_surj (hb : 0 < b) (x : JSlot N) (hx : ∃ e, jf e = x.1) (hc : sCellPt b x.1 = 0) : ∃ c, fcS b c = x := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨x1, α⟩ := x
  simp only at he
  subst he
  obtain ⟨c, hc'⟩ := cell_surj (N := N) hb ((.inl e, α) : JLab N) hc
  rcases c with ⟨p | i, β⟩
  · refine ⟨(p, β), ?_⟩
    rw [fcS_eq]
    exact Prod.ext (congrArg Sum.inl (Prod.mk.inj hc').1) (Prod.mk.inj hc').2
  · exact absurd (Prod.mk.inj hc').1 Sum.inr_ne_inl

theorem fcS_cell (c : ((Dir → Fin b) × Dir) × LieIdx N) : sCellPt b (fcS b c).1 = 0 := by
  rw [fcS_eq]
  exact cell_pt _

/-- **The term `⟨𝔭,𝒢∘𝔭⟩` of `𝒱_R` is a pairing over the cell.** -/
theorem tp_cs (hb : 0 < b) {X : Lie N} {u : Vx N} (hu0 : ∀ x, (¬∃ e, jf e = x.1) → u x = 0) (gu : Vg (wJ b) u)
    {Go : TKer N (Link ℤ) (Link ℤ)} (hGd : Go.ExpDecay X (fineLinkSites b) (fineLinkSites b)) (n : Fin 3) :
    ∑' p : (((Dir → Fin b) × Dir) × LieIdx N) × FLab N, coefProd ![fun m => u (fcS b p.1) m,
      fun m => Go m (fineCellLab b p.1).1 p.2.1 (fineCellLab b p.1).2 p.2.2, fun m => u (jf p.2.1, p.2.2) m] n =
      cs b u (av (emb jf jf Go) u) n := by
  have eG : ED b (emb jf jf Go) := ed_emb jf_inj jf_inj (fun _ => rfl) (fun _ => rfl) (bnd_expDecay hGd)
  set F : (((Dir → Fin b) × Dir) × LieIdx N) × FLab N → T3 := fun p =>
    u (fcS b p.1) * (tl Go.lab (fineCellLab b p.1) p.2 * u (jf p.2.1, p.2.2))
  obtain ⟨K, C, hC, hg⟩ := gu
  have smF : Sm F := Sm.of_abs fun n => (sm_tadGo hb (X := X) (f := fun i => u (Sum.inl i.1, i.2))
    ⟨C, hC, K, fun i => hg _⟩ hGd n).congr fun p => by rw [T3.coefProd_three, mul_assoc]; rfl
  have gu' : Vg (wJ b) u := ⟨K, C, hC, hg⟩
  rw [tsum_of_sm smF fun p => by rw [T3.coefProd_three, mul_assoc]; rfl, smF.tsum_prod]
  unfold cs
  have hsupp : Function.support (fun x : JSlot N => cut b u x * av (emb jf jf Go) u x) ⊆ Set.range (fcS b) := by
    intro x hx
    by_cases hc : sCellPt b x.1 = 0
    · by_cases hf : ∃ e, jf e = x.1
      · exact fcS_surj hb x hf hc
      · exact absurd (by simp only [cut, if_pos hc, hu0 x hf, zero_mul]) hx
    · exact absurd (by simp only [cut, if_neg hc, zero_mul]) hx
  rw [← fcS_inj.tsum_eq hsupp]
  refine congrArg (fun a : T3 => a n) (tsum_congr fun c => ?_)
  have e1 : av (emb jf jf Go) u (fcS b c) = ∑' q : FLab N, tl Go.lab (fineCellLab b c) q * u (jf q.1, q.2) := by
    unfold av
    rw [tsum_img jf_inj fun y hy => by rw [emb_off_r _ _ hy, zero_mul]]
    exact tsum_congr fun q => by rw [fcS, emb_at jf_inj jf_inj]
  have sq : Summable fun q : FLab N => tl Go.lab (fineCellLab b c) q * u (jf q.1, q.2) := by
    have := (sm_row hb eG gu' (fcS b c)).comp_inj (g := fun q : FLab N => ((jf q.1, q.2) : JSlot N))
      (fun q q' h => Prod.ext (jf_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    refine this.summable.congr fun q => ?_
    rw [fcS, emb_at jf_inj jf_inj]
  rw [cut, if_pos (fcS_cell c), e1, ← sq.tsum_mul_left]

/-- **The pairing over the joint labels of the cell** of two vectors, the first zero at the points. -/
theorem cell_cs (hb : 0 < b) {u β : Vx N} (hu0 : ∀ p α, u (.inr p, α) = 0) (gβ : Vg (wJ b) β) (n : Fin 3) :
    ∑' c : ((Dir → Fin b) × Dir ⊕ Dir) × LieIdx N, coefProd ![fun m => u (.inl (jointCell b c).1, (jointCell b c).2) m,
      fun m => β (.inl (jointCell b c).1, (jointCell b c).2) m] n = cs b u β n := by
  set e : ((Dir → Fin b) × Dir ⊕ Dir) × LieIdx N → JSlot N := fun c => (.inl (jointCell b c).1, (jointCell b c).2)
  have he : Function.Injective e := fun c c' h => cell_inj (Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have hsupp : Function.support (fun x : JSlot N => cut b u x * β x) ⊆ Set.range e := by
    intro x hx
    by_cases hc : sCellPt b x.1 = 0
    · obtain ⟨xs | p, α⟩ := x
      · obtain ⟨c, hc'⟩ := cell_surj (N := N) hb ((xs, α) : JLab N) hc
        exact ⟨c, by simp only [e, hc']⟩
      · exact absurd (by simp only [cut, hu0, ite_self, zero_mul]) hx
    · exact absurd (by simp only [cut, if_neg hc, zero_mul]) hx
  have sm : Sm fun x : JSlot N => cut b u x * β x := sm_vd_vg (isWt_J hb) (vd_cut hb u) gβ
  unfold cs
  rw [← he.tsum_eq hsupp, T3.tsum_apply ((sm.comp_inj he).summable)]
  refine tsum_congr fun c => ?_
  rw [T3.coefProd_two]
  simp only [e, cut, cell_pt c, if_true]
  rfl

end YMFlow.M3.Proofs.Compare
