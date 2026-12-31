module

public import YMFlow.M3.Proofs.Compare.Conv

/-!
# l.compare: the terms of (e.var) and the graphs with one vertex

The seven sums of (e.var) on the joint space (`FvSm`) and the three sums of the first line of (e.functional) as sums
over configurations.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- The label sets of the cell. -/
abbrev CJ (b N : ℕ) : Type := ((Dir → Fin b) × Dir ⊕ Dir) × LieIdx N
/-- The gauge labels of the cell. -/
abbrev CP (b N : ℕ) : Type := (Dir → Fin b) × LieIdx N

/-! ## Two vertices -/

section Two

variable {G dG : TKer N JLink JLink} {Nk dN : TKer N (Pt ℤ) JLink}

/-- The configurations of the third sum of `Σ`. -/
@[expose] def eCubV (p : (CJ K.b N × JLab N) × (Fin 4 → JLab N)) : I6 → JSlot N :=
  eCub (jointCell K.b) (p.1.1, ![p.2 1, p.2 2, p.1.2, p.2 0, p.2 3])

theorem eCubV_inj : Function.Injective (eCubV (N := N) K) := fun p q h => by
  have h1 := eCub_inj (cell_inj (b := K.b)) h
  have h2 : p.1.1 = q.1.1 := (Prod.mk.inj h1).1
  have h3 := fun r => congrFun (Prod.mk.inj h1).2 r
  refine Prod.ext (Prod.ext h2 (h3 2)) (funext fun r => ?_)
  fin_cases r
  · exact h3 3
  · exact h3 0
  · exact h3 1
  · exact h3 4

theorem phi_swap (a b c : JLab N) : T3.mk (jointPhiVert K W0 X ![a, b, c]) = T3.mk (jointPhiVert K W0 X ![a, c, b]) := by
  rw [← jointPhiVert_perm K X W0 2 (Equiv.swap 1 2) ![a, b, c]]
  exact congrArg (fun f => T3.mk (jointPhiVert K W0 X f)) (funext fun r => by fin_cases r <;> rfl)

theorem var3_conv (h : SmC K.b (.inl 0) w1 fun s => V22 (vP K X W0 2) (vP K X W0 2) s * L3 (sG dG.adj) (sG G.adj) (sG G) s) :
    (Sm fun q : (CJ K.b N × JLab N) × (Fin 4 → JLab N) => tl G.lab (q.2 0) (q.2 1) *
      T3.mk (jointPhiVert K W0 X ![jointCell K.b q.1.1, q.2 1, q.2 2]) * tl G.lab (q.2 2) (q.2 3) *
      T3.mk (jointPhiVert K W0 X ![q.1.2, q.2 3, q.2 0]) * tl dG.lab q.1.2 (jointCell K.b q.1.1)) ∧
    ∑' q : (CJ K.b N × JLab N) × (Fin 4 → JLab N), tl G.lab (q.2 0) (q.2 1) *
      T3.mk (jointPhiVert K W0 X ![jointCell K.b q.1.1, q.2 1, q.2 2]) * tl G.lab (q.2 2) (q.2 3) *
      T3.mk (jointPhiVert K W0 X ![q.1.2, q.2 3, q.2 0]) * tl dG.lab q.1.2 (jointCell K.b q.1.1) =
    Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) w1 (sG dG.adj) (sG G.adj) (sG G) := by
  refine conv_gen (eCubV K) (eCubV_inj K) (fun p => cell_pt p.1.1) (fun s hs h' => ?_) h fun q => ?_
  · obtain ⟨p, e⟩ := cub_range K X W0 _ s hs h'
    refine ⟨((p.1, p.2 2), ![p.2 3, p.2 0, p.2 1, p.2 4]), Eq.trans (congrArg (eCub (jointCell K.b)) (Prod.ext rfl ?_)) e⟩
    funext r
    fin_cases r <;> rfl
  · have e := cub_at (G₁ := dG.adj) (G₂ := G.adj) (G₃ := G) K X W0 (jointCell K.b q.1.1) ![q.2 1, q.2 2, q.1.2, q.2 0, q.2 3]
    refine Eq.trans ?_ (one_smul ℝ _).symm
    refine Eq.trans ?_ e.symm
    change _ = T3.mk (jointPhiVert K W0 X ![jointCell K.b q.1.1, q.2 1, q.2 2]) * T3.mk (jointPhiVert K W0 X ![q.1.2, q.2 0, q.2 3]) *
      (tl dG.lab q.1.2 (jointCell K.b q.1.1) * tl G.lab (q.2 0) (q.2 1) * tl G.lab (q.2 2) (q.2 3))
    rw [phi_swap K X W0 q.1.2 (q.2 0) (q.2 3)]
    ring

/-- The configurations of the fifth sum of `Σ`. -/
@[expose] def eGhV (p : (CJ K.b N × JLab N) × (GLab N × JLab N × GLab N × JLab N)) : I6 → JSlot N :=
  eGh (jointCell K.b) (p.1.1, p.1.2, p.2)

theorem var5_conv (h : SmC K.b (.inl 0) w1 fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG dG.adj) (sN Nk).adj (sN Nk) s) :
    (Sm fun q : (CJ K.b N × JLab N) × (GLab N × JLab N × GLab N × JLab N) => tl Nk.lab q.2.1 q.2.2.1 *
      T3.mk (fun n => jointDker K.b X ![jointCell K.b q.1.1] n q.2.2.1.1 q.2.2.2.1.1 q.2.2.1.2 q.2.2.2.1.2) *
      tl Nk.lab q.2.2.2.1 q.2.2.2.2 *
      T3.mk (fun n => jointDker K.b X ![q.1.2] n q.2.2.2.2.1 q.2.1.1 q.2.2.2.2.2 q.2.1.2) * tl dG.lab q.1.2 (jointCell K.b q.1.1)) ∧
    ∑' q : (CJ K.b N × JLab N) × (GLab N × JLab N × GLab N × JLab N), tl Nk.lab q.2.1 q.2.2.1 *
      T3.mk (fun n => jointDker K.b X ![jointCell K.b q.1.1] n q.2.2.1.1 q.2.2.2.1.1 q.2.2.1.2 q.2.2.2.1.2) *
      tl Nk.lab q.2.2.2.1 q.2.2.2.2 *
      T3.mk (fun n => jointDker K.b X ![q.1.2] n q.2.2.2.2.1 q.2.1.1 q.2.2.2.2.2 q.2.1.2) * tl dG.lab q.1.2 (jointCell K.b q.1.1) =
    Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) w1 (sG dG.adj) (sN Nk).adj (sN Nk) := by
  refine conv_gen (eGhV K) (fun p q h' => ?_) (fun p => cell_pt p.1.1) (fun s hs h' => ?_) h fun q => ?_
  · have h1 := eGh_inj (cell_inj (b := K.b)) h'
    have h2 : p.1.1 = q.1.1 := (Prod.mk.inj h1).1
    have h3 : p.1.2 = q.1.2 := (Prod.mk.inj (Prod.mk.inj h1).2).1
    have h4 : p.2 = q.2 := (Prod.mk.inj (Prod.mk.inj h1).2).2
    exact Prod.ext (Prod.ext h2 h3) h4
  · obtain ⟨p, e⟩ := gh_range K X _ s hs h'
    exact ⟨((p.1, p.2.1), p.2.2), e⟩
  · refine Eq.trans ?_ (one_smul ℝ _).symm
    refine Eq.trans ?_ (gh_at (G := dG.adj) (N₁ := Nk) (N₂ := Nk) K X (jointCell K.b q.1.1) q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).symm
    change _ = _ * (tl dG.lab q.1.2 (jointCell K.b q.1.1) * _ * _)
    ring

theorem var6_conv (h : SmC K.b (.inr 1) w1 fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG G) (sN dN).adj (sN Nk) s) :
    (Sm fun q : (CP K.b N × JLab N) × (JLab N × JLab N) × GLab N × JLab N => tl dN.lab (jointGCell K.b q.1.1) q.1.2 *
      (T3.mk (fun n => jointDker K.b X ![q.2.1.1] n q.1.2.1 q.2.2.1.1 q.1.2.2 q.2.2.1.2) * tl Nk.lab q.2.2.1 q.2.2.2 *
      T3.mk (fun n => jointDker K.b X ![q.2.1.2] n q.2.2.2.1 (jointGCell K.b q.1.1).1 q.2.2.2.2 (jointGCell K.b q.1.1).2) *
      tl G.lab q.2.1.1 q.2.1.2)) ∧
    ∑' q : (CP K.b N × JLab N) × (JLab N × JLab N) × GLab N × JLab N, tl dN.lab (jointGCell K.b q.1.1) q.1.2 *
      (T3.mk (fun n => jointDker K.b X ![q.2.1.1] n q.1.2.1 q.2.2.1.1 q.1.2.2 q.2.2.1.2) * tl Nk.lab q.2.2.1 q.2.2.2 *
      T3.mk (fun n => jointDker K.b X ![q.2.1.2] n q.2.2.2.1 (jointGCell K.b q.1.1).1 q.2.2.2.2 (jointGCell K.b q.1.1).2) *
      tl G.lab q.2.1.1 q.2.1.2) =
    Two K.b (gV1 K.b X) (gV2 K.b X) (.inr 1) w1 (sG G) (sN dN).adj (sN Nk) := by
  refine conv_gen (eGc (jointGCell K.b)) (eGc_inj gcell_inj) (fun p => gcell_pt p.1.1) (gc_range K X _) h fun q => ?_
  refine Eq.trans ?_ (one_smul ℝ _).symm
  refine Eq.trans ?_ (gh_at (G := G) (N₁ := dN) (N₂ := Nk) K X q.2.1.1 q.2.1.2 (jointGCell K.b q.1.1) q.1.2 q.2.2.1 q.2.2.2).symm
  ring

end Two

/-! ## One vertex -/

section One

variable {G G' : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink}

/-- The graph of `𝒲''`. -/
@[expose] def QW (G : TKer N JLink JLink) (s : Fin 2 → JSlot N) : T3 := vW K X W1 H 1 s * lin (sG G) ![s 1, s 0]

/-- The graph of `Φ⁗` with two lines. -/
@[expose] def Q4 (G G' : TKer N JLink JLink) (s : Fin 4 → JSlot N) : T3 :=
  vP K X W0 3 s * (lin (sG G) ![s 0, s 1] * lin (sG G') ![s 2, s 3])

/-- The graph of `𝒟_{ij}`; the slots are `(k, φ, i, j)`. -/
@[expose] def QD (Nk : TKer N (Pt ℤ) JLink) (G : TKer N JLink JLink) (s : Fin 4 → JSlot N) : T3 :=
  vD K.b X 2 s * (lin (sN Nk) ![s 1, s 0] * lin (sG G) ![s 2, s 3])

theorem left_ne {a c : T3} (h : a * c ≠ 0) : a ≠ 0 := fun e => h (by rw [e, zero_mul])

theorem w_conv (h : SmC K.b 0 w1 (QW K X W1 H G)) :
    (Sm fun p : CJ K.b N × JLab N => T3.mk (jointWVert K W1 H X ![jointCell K.b p.1, p.2]) * tl G.lab p.2 (jointCell K.b p.1)) ∧
    ∑' p : CJ K.b N × JLab N, T3.mk (jointWVert K W1 H X ![jointCell K.b p.1, p.2]) * tl G.lab p.2 (jointCell K.b p.1) =
      CG K.b 0 w1 (QW K X W1 H G) := by
  refine conv_gen (fun p => ![Lib.Graphs.sJ (jointCell K.b p.1), Lib.Graphs.sJ p.2]) (fun p q h' => ?_) (fun p => cell_pt p.1) (fun s hs h' => ?_) h fun q => ?_
  · exact Prod.ext (cell_inj (Lib.Graphs.sJ_inj (congrFun h' 0))) (Lib.Graphs.sJ_inj (congrFun h' 1))
  · obtain ⟨a, c, rfl⟩ := vW1_ne K X W1 H (left_ne h')
    obtain ⟨p, rfl⟩ := cell_surj (YMFlow.Lib.Misc.K_b_pos K) a hs
    exact ⟨(p, c), rfl⟩
  · exact Eq.trans (congrArg₂ (· * ·) (vW1 K X W1 H _ _).symm rfl) (one_smul ℝ _).symm

theorem q4_at (i j k l : JLab N) : Q4 K X W0 G G' ![Lib.Graphs.sJ i, Lib.Graphs.sJ j, Lib.Graphs.sJ k, Lib.Graphs.sJ l] =
    T3.mk (jointPhiVert K W0 X ![i, j, k, l]) * (tl G.lab i j * tl G'.lab k l) :=
  congrArg₂ (· * ·) (vP3 K X W0 i j k l) rfl

theorem q4_range (s : Fin 4 → JSlot N) (hs : sCellPt K.b (s 0).1 = 0) (h : Q4 K X W0 G G' s ≠ 0) :
    ∃ p i j k, s = ![Lib.Graphs.sJ (jointCell K.b p), Lib.Graphs.sJ i, Lib.Graphs.sJ j, Lib.Graphs.sJ k] := by
  obtain ⟨a, i, j, k, rfl⟩ := vP3_ne K X W0 (left_ne h)
  obtain ⟨p, rfl⟩ := cell_surj (YMFlow.Lib.Misc.K_b_pos K) a hs
  exact ⟨p, i, j, k, rfl⟩

theorem q4_conv (h : SmC K.b 0 w1 (Q4 K X W0 G G')) :
    (Sm fun p : CJ K.b N × (Fin 3 → JLab N) => T3.mk (jointPhiVert K W0 X ![jointCell K.b p.1, p.2 0, p.2 1, p.2 2]) *
      tl G.lab (jointCell K.b p.1) (p.2 0) * tl G'.lab (p.2 1) (p.2 2)) ∧
    ∑' p : CJ K.b N × (Fin 3 → JLab N), T3.mk (jointPhiVert K W0 X ![jointCell K.b p.1, p.2 0, p.2 1, p.2 2]) *
      tl G.lab (jointCell K.b p.1) (p.2 0) * tl G'.lab (p.2 1) (p.2 2) = CG K.b 0 w1 (Q4 K X W0 G G') := by
  refine conv_gen (fun p => ![Lib.Graphs.sJ (jointCell K.b p.1), Lib.Graphs.sJ (p.2 0), Lib.Graphs.sJ (p.2 1), Lib.Graphs.sJ (p.2 2)]) (fun p q h' => ?_) (fun p => cell_pt p.1)
    (fun s hs h' => ?_) h fun q => ?_
  · refine Prod.ext (cell_inj (Lib.Graphs.sJ_inj (congrFun h' 0))) (funext fun r => ?_)
    fin_cases r
    · exact Lib.Graphs.sJ_inj (congrFun h' 1)
    · exact Lib.Graphs.sJ_inj (congrFun h' 2)
    · exact Lib.Graphs.sJ_inj (congrFun h' 3)
  · obtain ⟨p, i, j, k, rfl⟩ := q4_range K X W0 s hs h'
    exact ⟨(p, ![i, j, k]), rfl⟩
  · refine Eq.trans ?_ (one_smul ℝ _).symm
    rw [q4_at]
    ring

theorem var2_conv (h : SmC K.b 0 w1 (Q4 K X W0 G.adj G')) :
    (Sm fun q : (CJ K.b N × JLab N) × (JLab N × JLab N) => T3.mk (jointPhiVert K W0 X ![jointCell K.b q.1.1, q.1.2, q.2.1, q.2.2]) *
      tl G'.lab q.2.1 q.2.2 * tl G.lab q.1.2 (jointCell K.b q.1.1)) ∧
    ∑' q : (CJ K.b N × JLab N) × (JLab N × JLab N), T3.mk (jointPhiVert K W0 X ![jointCell K.b q.1.1, q.1.2, q.2.1, q.2.2]) *
      tl G'.lab q.2.1 q.2.2 * tl G.lab q.1.2 (jointCell K.b q.1.1) = CG K.b 0 w1 (Q4 K X W0 G.adj G') := by
  refine conv_gen (fun p => ![Lib.Graphs.sJ (jointCell K.b p.1.1), Lib.Graphs.sJ p.1.2, Lib.Graphs.sJ p.2.1, Lib.Graphs.sJ p.2.2]) (fun p q h' => ?_) (fun p => cell_pt p.1.1)
    (fun s hs h' => ?_) h fun q => ?_
  · exact Prod.ext (Prod.ext (cell_inj (Lib.Graphs.sJ_inj (congrFun h' 0))) (Lib.Graphs.sJ_inj (congrFun h' 1)))
      (Prod.ext (Lib.Graphs.sJ_inj (congrFun h' 2)) (Lib.Graphs.sJ_inj (congrFun h' 3)))
  · obtain ⟨p, i, j, k, rfl⟩ := q4_range K X W0 s hs h'
    exact ⟨((p, i), j, k), rfl⟩
  · refine Eq.trans ?_ (one_smul ℝ _).symm
    rw [q4_at]
    change _ = _ * (tl G.lab q.1.2 (jointCell K.b q.1.1) * _)
    ring

theorem qd_at (i j : JLab N) (φ : GLab N) (k : JLab N) : QD K X Nk G ![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i, Lib.Graphs.sJ j] =
    T3.mk (fun n => jointDker K.b X ![i, j] n k.1 φ.1 k.2 φ.2) * (tl Nk.lab φ k * tl G.lab i j) :=
  congrArg₂ (· * ·) (vD2 X K.b k φ i j) rfl

theorem d2_conv (h : SmC K.b 2 w1 (QD K X Nk G)) :
    (Sm fun p : CJ K.b N × JLab N × GLab N × JLab N => tl Nk.lab p.2.2.1 p.2.2.2 *
      T3.mk (fun n => jointDker K.b X ![jointCell K.b p.1, p.2.1] n p.2.2.2.1 p.2.2.1.1 p.2.2.2.2 p.2.2.1.2) *
      tl G.lab (jointCell K.b p.1) p.2.1) ∧
    ∑' p : CJ K.b N × JLab N × GLab N × JLab N, tl Nk.lab p.2.2.1 p.2.2.2 *
      T3.mk (fun n => jointDker K.b X ![jointCell K.b p.1, p.2.1] n p.2.2.2.1 p.2.2.1.1 p.2.2.2.2 p.2.2.1.2) *
      tl G.lab (jointCell K.b p.1) p.2.1 = CG K.b 2 w1 (QD K X Nk G) := by
  refine conv_gen (fun p => ![Lib.Graphs.sJ p.2.2.2, Lib.Graphs.sP p.2.2.1, Lib.Graphs.sJ (jointCell K.b p.1), Lib.Graphs.sJ p.2.1]) (fun p q h' => ?_) (fun p => cell_pt p.1)
    (fun s hs h' => ?_) h fun q => ?_
  · exact Prod.ext (cell_inj (Lib.Graphs.sJ_inj (congrFun h' 2))) (Prod.ext (Lib.Graphs.sJ_inj (congrFun h' 3))
      (Prod.ext (Lib.Graphs.sP_inj (congrFun h' 1)) (Lib.Graphs.sJ_inj (congrFun h' 0))))
  · obtain ⟨k, φ, i, j, rfl⟩ := vD2_ne X (left_ne h')
    obtain ⟨p, rfl⟩ := cell_surj (YMFlow.Lib.Misc.K_b_pos K) i hs
    exact ⟨(p, j, φ, k), rfl⟩
  · refine Eq.trans ?_ (one_smul ℝ _).symm
    rw [qd_at]
    ring

theorem var4_conv (h : SmC K.b 2 w1 (QD K X Nk G.adj)) :
    (Sm fun q : (CJ K.b N × JLab N) × (GLab N × JLab N) => tl Nk.lab q.2.1 q.2.2 *
      T3.mk (fun n => jointDker K.b X ![jointCell K.b q.1.1, q.1.2] n q.2.2.1 q.2.1.1 q.2.2.2 q.2.1.2) *
      tl G.lab q.1.2 (jointCell K.b q.1.1)) ∧
    ∑' q : (CJ K.b N × JLab N) × (GLab N × JLab N), tl Nk.lab q.2.1 q.2.2 *
      T3.mk (fun n => jointDker K.b X ![jointCell K.b q.1.1, q.1.2] n q.2.2.1 q.2.1.1 q.2.2.2 q.2.1.2) *
      tl G.lab q.1.2 (jointCell K.b q.1.1) = CG K.b 2 w1 (QD K X Nk G.adj) := by
  refine conv_gen (fun p => ![Lib.Graphs.sJ p.2.2, Lib.Graphs.sP p.2.1, Lib.Graphs.sJ (jointCell K.b p.1.1), Lib.Graphs.sJ p.1.2]) (fun p q h' => ?_) (fun p => cell_pt p.1.1)
    (fun s hs h' => ?_) h fun q => ?_
  · exact Prod.ext (Prod.ext (cell_inj (Lib.Graphs.sJ_inj (congrFun h' 2))) (Lib.Graphs.sJ_inj (congrFun h' 3)))
      (Prod.ext (Lib.Graphs.sP_inj (congrFun h' 1)) (Lib.Graphs.sJ_inj (congrFun h' 0)))
  · obtain ⟨k, φ, i, j, rfl⟩ := vD2_ne X (left_ne h')
    obtain ⟨p, rfl⟩ := cell_surj (YMFlow.Lib.Misc.K_b_pos K) i hs
    exact ⟨((p, j), φ, k), rfl⟩
  · refine Eq.trans ?_ (one_smul ℝ _).symm
    rw [qd_at]
    change _ = _ * (_ * tl G.lab q.1.2 (jointCell K.b q.1.1))
    ring

theorem var7_conv (h : SmC K.b 1 w1 (QD K X Nk G)) :
    (Sm fun q : (CP K.b N × JLab N) × (JLab N × JLab N) => tl Nk.lab (jointGCell K.b q.1.1) q.1.2 *
      (T3.mk (fun n => jointDker K.b X ![q.2.1, q.2.2] n q.1.2.1 (jointGCell K.b q.1.1).1 q.1.2.2 (jointGCell K.b q.1.1).2) *
      tl G.lab q.2.1 q.2.2)) ∧
    ∑' q : (CP K.b N × JLab N) × (JLab N × JLab N), tl Nk.lab (jointGCell K.b q.1.1) q.1.2 *
      (T3.mk (fun n => jointDker K.b X ![q.2.1, q.2.2] n q.1.2.1 (jointGCell K.b q.1.1).1 q.1.2.2 (jointGCell K.b q.1.1).2) *
      tl G.lab q.2.1 q.2.2) = CG K.b 1 w1 (QD K X Nk G) := by
  refine conv_gen (fun p => ![Lib.Graphs.sJ p.1.2, Lib.Graphs.sP (jointGCell K.b p.1.1), Lib.Graphs.sJ p.2.1, Lib.Graphs.sJ p.2.2]) (fun p q h' => ?_) (fun p => gcell_pt p.1.1)
    (fun s hs h' => ?_) h fun q => ?_
  · exact Prod.ext (Prod.ext (gcell_inj (Lib.Graphs.sP_inj (congrFun h' 1))) (Lib.Graphs.sJ_inj (congrFun h' 0)))
      (Prod.ext (Lib.Graphs.sJ_inj (congrFun h' 2)) (Lib.Graphs.sJ_inj (congrFun h' 3)))
  · obtain ⟨k, φ, i, j, rfl⟩ := vD2_ne X (left_ne h')
    obtain ⟨p, rfl⟩ := gcell_surj (YMFlow.Lib.Misc.K_b_pos K) φ hs
    exact ⟨((p, k), i, j), rfl⟩
  · refine Eq.trans ?_ (one_smul ℝ _).symm
    rw [qd_at]
    ring

end One

end YMFlow.M3.Proofs.Compare
