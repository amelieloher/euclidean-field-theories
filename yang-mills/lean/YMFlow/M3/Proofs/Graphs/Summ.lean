module

public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.M3.Proofs.Graphs.Frames
public import YMFlow.M3.Proofs.Graphs.Vert

/-!
# x.graphs, stage 5c: the sums of `ℱ_∞` and of `⟨𝔭,𝒢𝔭⟩` converge absolutely

For lines `G`, `M` with exponential decay (`ExD`) the terms of each graph decay in the sum of the distances along it, uniformly in the
root label; the sums over the other labels are at most of polynomial growth in the root label.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward
open scoped Classical

variable {N : ℕ} {ε c c₁ : ℝ} {Cj Cj₁ : ℕ → ℝ}

/-- The sums over `Y` of the terms at a root label converge, and grow at most polynomially with the root. -/
def RS {Y : Type} (f : FLab N × Y → T3) : Prop := (∀ i, Sm fun y => f (i, y)) ∧ FB (fun _ => 0) rF fun i => ∑' y, f (i, y)

theorem RS.mk' {Y : Type} {f : FLab N × Y → T3} {S : FLab N × Y → ℝ} {T : FLab N → Y → ℝ} (hf : FB S (fun p => rF p.1) f) (hT : SU T)
    {M : ℝ} (hM : 0 < M) (h : ∀ p, T p.1 p.2 ≤ M * S p) : RS f := hf.sm hT hM h rF (fun _ => rfl) rF0

section Terms

variable {V : (d : ℕ) → (Fin d → FLab N) → T3} {G : FLab N → FLab N → T3} {M : GLab N → FLab N → T3}
  (hG : ExD lF lF G) (hM : ExD lG lF M) {Y : Type}

theorem fb3 (h3 : VD lF (V 3)) (i j k : Y → FLab N) :
    FB (fun y => dF (j y) (i y) + dF (k y) (i y)) (fun y => rF (i y)) fun y => V 3 ![i y, j y, k y] :=
  (fb_three h3).comp fun y => (i y, j y, k y)

include hG in
theorem fbG (a b : Y → FLab N) : FB (fun y => dF (a y) (b y)) (fun y => rF (a y)) fun y => G (a y) (b y) :=
  hG.fb.comp fun y => (a y, b y)

include hM in
theorem fbM' (a : Y → GLab N) (b : Y → FLab N) : FB (fun y => dG (a y) (b y)) (fun y => rG (a y)) fun y => M (a y) (b y) :=
  hM.fb.comp fun y => (a y, b y)

include hM in
theorem fbM (a : Y → GLab N) (b : Y → FLab N) : FB (fun y => dG (a y) (b y)) (fun y => rF (b y)) fun y => M (a y) (b y) := by
  have h := hM.tp.fb.comp fun y => (b y, a y)
  exact h.weak (fun _ => Lib.Misc.enorm4_nonneg _) (fun y => le_of_eq (by
    show enorm4 (lG (a y) - lF (b y)) = enorm4 (lF (b y) - lG (a y))
    rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub])) fun _ => le_rfl

/-- A further factor with a new label `b` at a known label `a`. -/
theorem FB.ext {S r : Y → ℝ} {f g : Y → T3} {a b : Y → FLab N} (hf : FB S r f)
    (hg : FB (fun y => dF (a y) (b y)) (fun y => rF (a y)) g) (hS : ∀ y, 0 ≤ S y) (hr : ∀ y, 0 ≤ r y) (hw : ∀ y, rF (a y) ≤ r y + S y) :
    FB (fun y => S y + dF (a y) (b y)) r fun y => f y * g y :=
  hf.step hg hS hr (fun _ => dF0 _ _) (fun _ => rF0 _) hw

include hG

/-- `V_i𝒢`. -/
theorem fb_loop (h3 : VD lF (V 3)) (i j k : Y → FLab N) :
    FB (fun y => dF (j y) (i y) + dF (k y) (i y)) (fun y => rF (i y)) fun y => V 3 ![i y, j y, k y] * G (j y) (k y) :=
  (fb3 h3 i j k).step0 (fbG hG j k) (fun _ => add_nonneg (dF0 _ _) (dF0 _ _)) (fun _ => rF0 _) (fun _ => dF0 _ _) (fun _ => rF0 _)
    fun y => by linarith [rF_le (j y) (i y), dF0 (k y) (i y)]

theorem rs_loop (h3 : VD lF (V 3)) : RS fun p : FLab N × FLab N × FLab N => V 3 ![p.1, p.2.1, p.2.2] * G p.2.1 p.2.2 := by
  have h := fb_loop hG h3 (fun p : FLab N × FLab N × FLab N => p.1) (fun p => p.2.1) fun p => p.2.2
  refine RS.mk' h (su_F.prod su_F) one_pos fun p => ?_
  rw [one_mul]

theorem fb_2 (h2 : VD lF (V 2)) (i j : Y → FLab N) :
    FB (fun y => dF (j y) (i y)) (fun y => rF (i y)) fun y => V 2 ![i y, j y] * G (i y) (j y) := by
  have h : FB (fun y => dF (j y) (i y)) (fun y => rF (i y)) fun y => V 2 ![i y, j y] := (fb_two h2).comp fun y => (i y, j y)
  exact h.step0 (fbG hG i j) (fun _ => dF0 _ _) (fun _ => rF0 _) (fun _ => dF0 _ _) (fun _ => rF0 _) fun y =>
    le_add_of_nonneg_right (dF0 _ _)

/-- `V_{ij}𝒢_{ij}`. -/
theorem rs_two (h2 : VD lF (V 2)) : RS fun p : FLab N × FLab N => V 2 ![p.1, p.2] * G p.1 p.2 := by
  have h := fb_2 hG h2 (fun p : FLab N × FLab N => p.1) fun p => p.2
  refine RS.mk' h su_F one_pos fun p => ?_
  rw [one_mul]

theorem fb_4 (h4 : VD lF (V 4)) (i j k l : Y → FLab N) : FB (fun y => dF (j y) (i y) + dF (k y) (i y) + dF (l y) (i y))
    (fun y => rF (i y)) fun y => V 4 ![i y, j y, k y, l y] * G (i y) (j y) * G (k y) (l y) := by
  have h : FB (fun y => dF (j y) (i y) + dF (k y) (i y) + dF (l y) (i y)) (fun y => rF (i y)) fun y => V 4 ![i y, j y, k y, l y] :=
    (fb_four h4).comp fun y => (i y, j y, k y, l y)
  have S0 : ∀ y, 0 ≤ dF (j y) (i y) + dF (k y) (i y) + dF (l y) (i y) := fun y => add_nonneg (add_nonneg (dF0 _ _) (dF0 _ _)) (dF0 _ _)
  have h1 := h.step0 (fbG hG i j) S0 (fun _ => rF0 _) (fun _ => dF0 _ _) (fun _ => rF0 _) fun y => le_add_of_nonneg_right (S0 y)
  exact h1.step0 (fbG hG k l) S0 (fun _ => rF0 _) (fun _ => dF0 _ _) (fun _ => rF0 _) fun y => by
    linarith [rF_le (k y) (i y), dF0 (j y) (i y), dF0 (l y) (i y)]

/-- `V_{ijkl}𝒢_{ij}𝒢_{kl}`. -/
theorem rs_four (h4 : VD lF (V 4)) : RS fun p : FLab N × FLab N × FLab N × FLab N =>
    V 4 ![p.1, p.2.1, p.2.2.1, p.2.2.2] * G p.1 p.2.1 * G p.2.2.1 p.2.2.2 := by
  have h := fb_4 hG h4 (fun p : FLab N × FLab N × FLab N × FLab N => p.1) (fun p => p.2.1) (fun p => p.2.2.1) fun p => p.2.2.2
  refine RS.mk' h (su_F.prod (su_F.prod su_F)) one_pos fun p => ?_
  rw [one_mul, add_assoc]

theorem fb_th (h3 : VD lF (V 3)) (i l0 l1 l2 l3 l4 : Y → FLab N) :
    FB (fun y => dF (l0 y) (i y) + dF (l1 y) (i y) + dF (i y) (l2 y) + dF (l0 y) (l3 y) + dF (l1 y) (l4 y)) (fun y => rF (i y))
      fun y => V 3 ![i y, l0 y, l1 y] * G (i y) (l2 y) * G (l0 y) (l3 y) * G (l1 y) (l4 y) * V 3 ![l2 y, l3 y, l4 y] := by
  have n : ∀ i j : FLab N, 0 ≤ dF i j := dF0
  have s0 : ∀ y, 0 ≤ dF (l0 y) (i y) + dF (l1 y) (i y) := fun y => add_nonneg (n _ _) (n _ _)
  have s1 := (fb3 h3 i l0 l1).ext (fbG hG i l2) s0 (fun _ => rF0 _) fun y => le_add_of_nonneg_right (s0 y)
  have s0' : ∀ y, 0 ≤ dF (l0 y) (i y) + dF (l1 y) (i y) + dF (i y) (l2 y) := fun y => add_nonneg (s0 y) (n _ _)
  have s2 := s1.ext (fbG hG l0 l3) s0' (fun _ => rF0 _) fun y => by linarith [rF_le (l0 y) (i y), n (l1 y) (i y), n (i y) (l2 y)]
  have s0'' : ∀ y, 0 ≤ dF (l0 y) (i y) + dF (l1 y) (i y) + dF (i y) (l2 y) + dF (l0 y) (l3 y) := fun y => add_nonneg (s0' y) (n _ _)
  have s3 := s2.ext (fbG hG l1 l4) s0'' (fun _ => rF0 _) fun y => by
    linarith [rF_le (l1 y) (i y), n (l0 y) (i y), n (i y) (l2 y), n (l0 y) (l3 y)]
  exact s3.step0 (fb3 h3 l2 l3 l4) (fun y => add_nonneg (s0'' y) (n _ _)) (fun _ => rF0 _) (fun _ => add_nonneg (n _ _) (n _ _))
    (fun _ => rF0 _) fun y => by
      linarith [rF_le (l2 y) (i y), dF_symm (l2 y) (i y), n (l0 y) (i y), n (l1 y) (i y), n (l0 y) (l3 y), n (l1 y) (l4 y)]

/-- The graph with two cubic vertices joined by three lines. -/
theorem rs_theta (h3 : VD lF (V 3)) : RS fun p : FLab N × (Fin 5 → FLab N) =>
    V 3 ![p.1, p.2 0, p.2 1] * G p.1 (p.2 2) * G (p.2 0) (p.2 3) * G (p.2 1) (p.2 4) * V 3 ![p.2 2, p.2 3, p.2 4] := by
  have h := fb_th hG h3 (fun p : FLab N × (Fin 5 → FLab N) => p.1) (fun p => p.2 0) (fun p => p.2 1) (fun p => p.2 2) (fun p => p.2 3)
    fun p => p.2 4
  refine RS.mk' h (su_F.pow 5) two_pos ?_
  rintro ⟨i, l⟩
  show ∑ r, dF (l r) i ≤ 2 * (dF (l 0) i + dF (l 1) i + dF i (l 2) + dF (l 0) (l 3) + dF (l 1) (l 4))
  rw [Fin.sum_univ_five]
  linarith [dF_symm (l 2) i, dF_tri (l 3) (l 0) i, dF_tri (l 4) (l 1) i, dF_symm (l 3) (l 0), dF_symm (l 4) (l 1), dF0 i (l 2),
    dF0 (l 0) (l 3), dF0 (l 1) (l 4)]

theorem fb_p {a b : FLab N → T3} (ha : FB (fun _ => 0) rF a) (hb : FB (fun _ => 0) rF b) (i j : Y → FLab N) :
    FB (fun y => dF (i y) (j y)) (fun y => rF (i y)) fun y => a (i y) * G (i y) (j y) * b (j y) := by
  have h1 : FB (fun y => dF (i y) (j y)) (fun y => rF (i y)) fun y => a (i y) * G (i y) (j y) :=
    ((ha.comp i).ext (fbG hG i j) (fun _ => le_rfl) (fun _ => rF0 _) fun _ => (add_zero _).ge).weak (fun _ => rF0 _)
      (fun _ => (zero_add _).ge) fun _ => le_rfl
  exact h1.step0 (hb.comp j) (fun _ => dF0 _ _) (fun _ => rF0 _) (fun _ => le_rfl) (fun _ => rF0 _) fun y => by
    linarith [rF_le (j y) (i y), dF_symm (i y) (j y)]

/-- `𝔞_i𝒢_{ij}𝔟_j` for `𝔞`, `𝔟` of polynomial growth. -/
theorem rs_pair {a b : FLab N → T3} (ha : FB (fun _ => 0) rF a) (hb : FB (fun _ => 0) rF b) :
    RS fun p : FLab N × FLab N => a p.1 * G p.1 p.2 * b p.2 := by
  have h := fb_p hG ha hb (fun p : FLab N × FLab N => p.1) fun p => p.2
  refine RS.mk' h su_F one_pos fun p => ?_
  show dF p.2 p.1 ≤ 1 * dF p.1 p.2
  rw [one_mul, dF_symm]

theorem fb_lp {b : FLab N → T3} (h3 : VD lF (V 3)) (hb : FB (fun _ => 0) rF b) (i j k l : Y → FLab N) :
    FB (fun y => dF (j y) (i y) + dF (k y) (i y) + dF (i y) (l y)) (fun y => rF (i y))
      fun y => V 3 ![i y, j y, k y] * G (j y) (k y) * G (i y) (l y) * b (l y) := by
  have s0 : ∀ y, 0 ≤ dF (j y) (i y) + dF (k y) (i y) := fun y => add_nonneg (dF0 _ _) (dF0 _ _)
  exact ((fb_loop hG h3 i j k).ext (fbG hG i l) s0 (fun _ => rF0 _) fun y => le_add_of_nonneg_right (s0 y)).step0 (hb.comp l)
    (fun y => add_nonneg (s0 y) (dF0 _ _)) (fun _ => rF0 _) (fun _ => le_rfl) (fun _ => rF0 _) fun y => by
      linarith [rF_le (l y) (i y), dF_symm (i y) (l y), s0 y]

/-- `V_{iab}𝒢_{ab}𝒢_{ij}𝔟_j`, all labels together. -/
theorem rs_loop_pair {b : FLab N → T3} (h3 : VD lF (V 3)) (hb : FB (fun _ => 0) rF b) :
    RS fun p : FLab N × (FLab N × FLab N) × FLab N => V 3 ![p.1, p.2.1.1, p.2.1.2] * G p.2.1.1 p.2.1.2 * G p.1 p.2.2 * b p.2.2 := by
  have h := fb_lp hG h3 hb (fun p : FLab N × (FLab N × FLab N) × FLab N => p.1) (fun p => p.2.1.1) (fun p => p.2.1.2) fun p => p.2.2
  refine RS.mk' h ((su_F.prod su_F).prod su_F) one_pos fun p => ?_
  rw [one_mul, dF_symm p.2.2]

omit hG
include hM

variable (K : Construction N ε) (X : Lie N)

omit hM in
theorem fbD1 (i k : Y → FLab N) (φ : Y → GLab N) :
    FB (fun y => dF (k y) (i y) + dG (φ y) (i y)) (fun y => rF (i y)) fun y => vD1 K X (i y) (k y) (φ y) :=
  (fb_D1 (N := N) K X).comp fun y => (i y, k y, φ y)

theorem fb_gh0 (i k : Y → FLab N) (φ φ' : Y → GLab N) : FB (fun y => dF (k y) (i y) + dG (φ' y) (i y) + dG (φ y) (k y)) (fun y => rF (i y))
    fun y => vD1 K X (i y) (k y) (φ' y) * M (φ y) (k y) :=
  (fbD1 K X i k φ').step (fbM hM φ k) (fun _ => add_nonneg (dF0 _ _) (dG0 _ _)) (fun _ => rF0 _) (fun _ => dG0 _ _) (fun _ => rF0 _)
    fun y => by linarith [rF_le (k y) (i y), dG0 (φ' y) (i y)]

/-- `𝒩𝒟_i`. -/
theorem rs_D1 : RS fun p : FLab N × GLab N × FLab N => M p.2.1 p.2.2 * vD1 K X p.1 p.2.2 p.2.1 := by
  have h := fb_gh0 hM K X (fun p : FLab N × GLab N × FLab N => p.1) (fun p => p.2.2) (fun p => p.2.1) fun p => p.2.1
  refine RS.mk' (h.of_le fun p => le_of_eq (by rw [mul_comm])) (su_G.prod su_F) one_pos fun p => ?_
  linarith [dG0 p.2.1 p.2.2]

include hG

theorem fb_d2 (i j k : Y → FLab N) (φ : Y → GLab N) : FB (fun y => dF (k y) (i y) + dG (φ y) (i y) + dF (j y) (i y)) (fun y => rF (i y))
    fun y => vD2 K X (i y) (j y) (k y) (φ y) * M (φ y) (k y) * G (i y) (j y) := by
  have h : FB (fun y => dF (k y) (i y) + dG (φ y) (i y) + dF (j y) (i y)) (fun y => rF (i y))
    fun y => vD2 K X (i y) (j y) (k y) (φ y) := (fb_D2 (N := N) K X).comp fun y => ((i y, j y), k y, φ y)
  have S0 : ∀ y, 0 ≤ dF (k y) (i y) + dG (φ y) (i y) + dF (j y) (i y) := fun y => add_nonneg (add_nonneg (dF0 _ _) (dG0 _ _)) (dF0 _ _)
  exact (h.step0 (fbM hM φ k) S0 (fun _ => rF0 _) (fun _ => dG0 _ _) (fun _ => rF0 _) fun y => by
    linarith [rF_le (k y) (i y), dG0 (φ y) (i y), dF0 (j y) (i y)]).step0 (fbG hG i j) S0 (fun _ => rF0 _) (fun _ => dF0 _ _)
      (fun _ => rF0 _) fun y => le_add_of_nonneg_right (S0 y)

/-- `𝒩𝒟_{ij}𝒢_{ij}`, all labels together. -/
theorem rs_D2 : RS fun p : FLab N × FLab N × GLab N × FLab N =>
    M p.2.2.1 p.2.2.2 * vD2 K X p.1 p.2.1 p.2.2.2 p.2.2.1 * G p.1 p.2.1 := by
  have h := fb_d2 hG hM K X (fun p : FLab N × FLab N × GLab N × FLab N => p.1) (fun p => p.2.1) (fun p => p.2.2.2) fun p => p.2.2.1
  exact RS.mk' (h.of_le fun p => le_of_eq (by rw [mul_comm (M _ _)])) (su_F.prod (su_G.prod su_F)) one_pos fun p => le_of_eq (by ring)

theorem fb_gh (i j k l : Y → FLab N) (φ φ' : Y → GLab N) :
    FB (fun y => dF (k y) (i y) + dG (φ' y) (i y) + dG (φ y) (k y) + dG (φ' y) (l y) + dF (i y) (j y)) (fun y => rF (i y))
      fun y => vD1 K X (i y) (k y) (φ' y) * M (φ y) (k y) * M (φ' y) (l y) * G (i y) (j y) * vD1 K X (j y) (l y) (φ y) := by
  have s0 : ∀ y, 0 ≤ dF (k y) (i y) + dG (φ' y) (i y) + dG (φ y) (k y) := fun y => add_nonneg (add_nonneg (dF0 _ _) (dG0 _ _)) (dG0 _ _)
  have s1 := (fb_gh0 hM K X i k φ φ').step (fbM' hM φ' l) s0 (fun _ => rF0 _) (fun _ => dG0 _ _) (fun _ => rG0 _) fun y => by
    linarith [rG_le (φ' y) (i y), dF0 (k y) (i y), dG0 (φ y) (k y)]
  have s0' : ∀ y, 0 ≤ dF (k y) (i y) + dG (φ' y) (i y) + dG (φ y) (k y) + dG (φ' y) (l y) := fun y => add_nonneg (s0 y) (dG0 _ _)
  have s2 := s1.ext (fbG hG i j) s0' (fun _ => rF0 _) fun y => le_add_of_nonneg_right (s0' y)
  exact s2.step0 (fbD1 K X j l φ) (fun y => add_nonneg (s0' y) (dF0 _ _)) (fun _ => rF0 _) (fun _ => add_nonneg (dF0 _ _) (dG0 _ _))
    (fun _ => rF0 _) fun y => by linarith [rF_le (j y) (i y), dF_symm (i y) (j y), s0' y]

/-- The ghost graph, all labels together. -/
theorem rs_ghost : RS fun p : FLab N × FLab N × GLab N × FLab N × GLab N × FLab N =>
    M p.2.2.1 p.2.2.2.1 * vD1 K X p.1 p.2.2.2.1 p.2.2.2.2.1 * M p.2.2.2.2.1 p.2.2.2.2.2 * vD1 K X p.2.1 p.2.2.2.2.2 p.2.2.1 *
      G p.1 p.2.1 := by
  have h := fb_gh hG hM K X (fun p : FLab N × FLab N × GLab N × FLab N × GLab N × FLab N => p.1) (fun p => p.2.1) (fun p => p.2.2.2.1)
    (fun p => p.2.2.2.2.2) (fun p => p.2.2.1) fun p => p.2.2.2.2.1
  refine RS.mk' (h.of_le fun p => le_of_eq (congrArg n3 (by ring))) (su_F.prod (su_G.prod (su_F.prod (su_G.prod su_F)))) two_pos ?_
  rintro ⟨i, j, φ, k, φ', l⟩
  show dF j i + (dG φ i + (dF k i + (dG φ' i + dF l i))) ≤ 2 * (dF k i + dG φ' i + dG φ k + dG φ' l + dF i j)
  linarith [dG_tri φ k i, dFG_tri l φ' i, dF_symm i j, dF0 k i, dG0 φ' i, dG0 φ k, dG0 φ' l, dF0 i j]

end Terms

end YMFlow.M3.Proofs.Graphs
