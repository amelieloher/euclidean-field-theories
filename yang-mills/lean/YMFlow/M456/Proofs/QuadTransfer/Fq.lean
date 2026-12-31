module

public import YMFlow.M456.Proofs.QuadTransfer.Geom

/-!
# l.quadtransfer: the plaquette variables `F_{Q,ξ}` as word sums

For a plaquette `Q` of `Y_R` and `2R < L`, `F_{Q,ξ} = Fpxi 0 R (plaqAt 0 Q) ξ` (13:219) is
`-(1/N) Re tr(U[0,x] U(Q) U[0,x]⁻¹ ξ)` (`fpxi_eq`), a word sum with one word of at most `2 #(links of Y_R) + 4` link letters,
all of them internal links of `Y_R` (`boxT`), and one constant letter `ξ`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow

variable {N : ℕ}

/-- The internal links of `Y_R ⊂ ℤ⁴`, as links of the torus. -/
def boxT (L : ℕ+) (R : ℕ) : Set (Link (Torus L)) := projLink L '' {e | InBox R e}

theorem boxT_sub_internal {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) :
    boxT L R ⊆ internalLinks (centredCubeT (L := L) R) := by
  rintro f ⟨e, he, rfl⟩
  exact projLink_mem_internal hL he

theorem inCube_of_box {R : ℕ} {Z w : Pt ℤ} (hZ : InCube 0 R Z) (h : YMFlow.Lib.Graphs.Box Z w) :
    InCube 0 R w := by
  intro a
  have h1 := h.abs_le a
  have h2 := hZ a
  simp only [Pi.zero_apply, sub_zero] at h1 h2 ⊢
  exact h1.trans h2

theorem rootL_inBox {R : ℕ} {Q : Plaq ℤ} (hQ : PlaqWithin (InCube 0 R) Q) :
    ∀ f ∈ rootL Q, InBox R f.1 := by
  have hc : InCube 0 R Q.1 := (hQ 0).1
  have hpath : ∀ f ∈ YMFlow.Lib.OneStep.pathL Q.1, InBox R f.1 := fun f hf =>
    ⟨inCube_of_box hc (pathL_box Q.1 f hf).1, inCube_of_box hc (pathL_box Q.1 f hf).2⟩
  intro f hf
  simp only [rootL, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · exact hpath f hf
  · simp only [plaqL, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(hQ 0).1, (hQ 0).2⟩
    · exact ⟨(hQ 1).1, (hQ 1).2⟩
    · exact ⟨(hQ 2).1, (hQ 2).2⟩
    · exact ⟨(hQ 3).1, (hQ 3).2⟩
  · simp only [YMFlow.Lib.OneStep.invL, List.mem_map, List.mem_reverse] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact hpath g hg

/-- The links of the path to a point of `Y_R` are distinct internal links of `Y_R`. -/
theorem length_pathL_le {R : ℕ} {z : Pt ℤ} (hz : InCube 0 R z) :
    (YMFlow.Lib.OneStep.pathL z).length ≤ (boxLinks R).card := by
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup (YMFlow.Lib.OneStep.pathL_fst_nodup z)]
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
  exact mem_boxLinks.2 ⟨inCube_of_box hz (pathL_box z f hf).1, inCube_of_box hz (pathL_box z f hf).2⟩

theorem length_rootL_le {R : ℕ} {Q : Plaq ℤ} (hQ : PlaqWithin (InCube 0 R) Q) :
    (rootL Q).length ≤ 2 * (boxLinks R).card + 4 := by
  have hc : InCube 0 R Q.1 := (hQ 0).1
  have h := length_pathL_le hc
  simp only [rootL, List.length_append, YMFlow.Lib.OneStep.invL, List.length_map, List.length_reverse,
    plaqL, List.length_cons, List.length_nil]
  omega

theorem nlk_tword (L : ℕ+) (l : List (Link ℤ × Bool)) : nlk (tword (N := N) L l) = l.length := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [tword, nlk] at ih ⊢; exact ih

theorem cnorm_tword (L : ℕ+) (l : List (Link ℤ × Bool)) : cnorm (tword (N := N) L l) = 1 := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [tword, cnorm] at ih ⊢; exact ih

theorem lettersIn_tword {L : ℕ+} {R : ℕ} {l : List (Link ℤ × Bool)} (h : ∀ f ∈ l, InBox R f.1) :
    LettersIn (boxT L R) (tword (N := N) L l) := by
  intro e s he
  simp only [tword, List.mem_map] at he
  obtain ⟨f, hf, hfe⟩ := he
  simp only [Letter.lnk.injEq] at hfe
  exact ⟨f.1, h f hf, hfe.1⟩

/-- The word sum of `F_{Q,ξ}`. -/
def fqW (L : ℕ+) (Q : Plaq ℤ) (ξ : Lie N) : List (ℝ × List (Letter (Link (Torus L)) N)) :=
  [(-(1 / (N : ℝ)), tword L (rootL Q) ++ [Letter.cst ξ.mat])]

/-- **`F_{Q,ξ}` is a word sum.** -/
theorem fpxi_eq {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {Q : Plaq ℤ} (hQ : PlaqWithin (InCube 0 R) Q)
    (ξ : Lie N) (U : Field (Torus L) (SU N)) :
    Fpxi (0 : Pt (Torus L)) R (plaqAt 0 Q) ξ U = wsf (fqW L Q ξ) U := by
  rw [Fpxi, inner_skewPart, hol_rooted L R hL U Q hQ, coe_lval]
  simp [wsf, fqW, wfun, weval_append, weval_cons, weval_nil, Letter.val]

theorem mass_fqW (L : ℕ+) (Q : Plaq ℤ) (ξ : Lie N) : mass (fqW L Q ξ) = (1 / (N : ℝ)) * ‖ξ.mat‖ := by
  simp [mass, fqW, cnorm_append, cnorm_tword, cnorm]

theorem nlkLe_fqW {L : ℕ+} {R : ℕ} {Q : Plaq ℤ} (hQ : PlaqWithin (InCube 0 R) Q) (ξ : Lie N) :
    NlkLe (2 * (boxLinks R).card + 4) (fqW L Q ξ) := by
  intro p hp
  simp only [fqW, List.mem_singleton] at hp
  subst hp
  simp only [nlk_append, nlk_tword]
  have : nlk ([Letter.cst ξ.mat] : List (Letter (Link (Torus L)) N)) = 0 := rfl
  rw [this, add_zero]
  exact length_rootL_le hQ

theorem wsIn_fqW {L : ℕ+} {R : ℕ} {Q : Plaq ℤ} (hQ : PlaqWithin (InCube 0 R) Q) (ξ : Lie N) :
    WSIn (boxT L R) (fqW L Q ξ) := by
  intro p hp
  simp only [fqW, List.mem_singleton] at hp
  subst hp
  intro e s he
  rcases List.mem_append.1 he with he | he
  · exact lettersIn_tword (rootL_inBox hQ) e s he
  · simp at he

end YMFlow.M456.Proofs.QuadTransfer
