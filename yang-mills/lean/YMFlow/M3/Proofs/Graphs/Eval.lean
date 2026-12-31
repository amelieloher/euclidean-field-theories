module

public import YMFlow.M3.Proofs.Graphs.CellSum

/-!
# x.graphs, stage 7b: the values of the canonical graphs

`Qf 𝔞 𝔟 = Σ 𝔞_i𝒢_{ij}𝔟_j` with `i` in the cell. The two graphs with one line between the vertices and a loop are `Qf` of the loop
`Tr(𝒢Φ'''_i)`; the graph with `Φ'''` and a vertex with one slot can be summed with the cell at either end of its line (`v24`, `v24'`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem fb_c1 : FB (fun _ => 0) rF fun _ : FLab N => (1 : T3) :=
  ⟨1, one_pos, n3 1, n3_nonneg _, 0, fun y => by rw [pow_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_one]⟩

/-! ## Two joint sums -/

section

variable {V : (d : ℕ) → (Fin d → FLab N) → T3} {G : FLab N → FLab N → T3} (hG : ExD lF lF G)

include hG in
/-- `𝔟_l𝒢_{li}V_{iab}𝒢_{ab}`, all labels together. -/
theorem is_pair_loop {b : FLab N → T3} (h3 : VD lF (V 3)) (hb : FB (fun _ => 0) rF b) :
    IS fun p : FLab N × FLab N × FLab N × FLab N =>
      b p.1 * G p.1 p.2.1 * (V 3 ![p.2.1, p.2.2.1, p.2.2.2] * G p.2.2.1 p.2.2.2) := by
  have h1 := fb_p hG hb fb_c1 (fun p : FLab N × FLab N × FLab N × FLab N => p.1) fun p => p.2.1
  have h2 := h1.step (fb_loop hG h3 (fun p : FLab N × FLab N × FLab N × FLab N => p.2.1) (fun p => p.2.2.1) fun p => p.2.2.2)
    (fun _ => dF0 _ _) (fun _ => rF0 _) (fun _ => add_nonneg (dF0 _ _) (dF0 _ _)) (fun _ => rF0 _) fun p => by
      rw [dF_symm]; exact rF_le _ _
  have h3 : FB (fun p : FLab N × FLab N × FLab N × FLab N => dF p.1 p.2.1 + (dF p.2.2.1 p.2.1 + dF p.2.2.2 p.2.1)) (fun p => rF p.1)
      fun p => b p.1 * G p.1 p.2.1 * (V 3 ![p.2.1, p.2.2.1, p.2.2.2] * G p.2.2.1 p.2.2.2) :=
    h2.of_le fun p => le_of_eq (by rw [mul_one])
  have h4 := RS.mk' h3 (su_F.prod (su_F.prod su_F)) three_pos ?_
  · exact h4.1
  rintro ⟨l, i, j, k⟩
  show dF i l + (dF j l + dF k l) ≤ 3 * (dF l i + (dF j i + dF k i))
  linarith [dF_symm l i, dF_tri j i l, dF_tri k i l, dF0 j i, dF0 k i]

include hG in
/-- `V_{ijk}𝒢_{jk}𝒢_{il}V_{lpq}𝒢_{pq}`, all labels together. -/
theorem is_loop_loop (h3 : VD lF (V 3)) : IS fun p : FLab N × (FLab N × FLab N) × FLab N × FLab N × FLab N =>
    V 3 ![p.1, p.2.1.1, p.2.1.2] * G p.2.1.1 p.2.1.2 * G p.1 p.2.2.1 *
      (V 3 ![p.2.2.1, p.2.2.2.1, p.2.2.2.2] * G p.2.2.2.1 p.2.2.2.2) := by
  have h1 := fb_lp hG h3 fb_c1 (fun p : FLab N × (FLab N × FLab N) × FLab N × FLab N × FLab N => p.1) (fun p => p.2.1.1)
    (fun p => p.2.1.2) fun p => p.2.2.1
  have h2 := h1.step (fb_loop hG h3 (fun p : FLab N × (FLab N × FLab N) × FLab N × FLab N × FLab N => p.2.2.1) (fun p => p.2.2.2.1)
    fun p => p.2.2.2.2)
    (fun _ => add_nonneg (add_nonneg (dF0 _ _) (dF0 _ _)) (dF0 _ _)) (fun _ => rF0 _) (fun _ => add_nonneg (dF0 _ _) (dF0 _ _))
    (fun _ => rF0 _) fun p => by
      linarith [rF_le p.2.2.1 p.1, dF_symm p.1 p.2.2.1, dF0 p.2.1.1 p.1, dF0 p.2.1.2 p.1]
  have h3 : FB (fun p : FLab N × (FLab N × FLab N) × FLab N × FLab N × FLab N =>
      dF p.2.1.1 p.1 + dF p.2.1.2 p.1 + dF p.1 p.2.2.1 + (dF p.2.2.2.1 p.2.2.1 + dF p.2.2.2.2 p.2.2.1)) (fun p => rF p.1)
      fun p => V 3 ![p.1, p.2.1.1, p.2.1.2] * G p.2.1.1 p.2.1.2 * G p.1 p.2.2.1 *
        (V 3 ![p.2.2.1, p.2.2.2.1, p.2.2.2.2] * G p.2.2.2.1 p.2.2.2.2) :=
    h2.of_le fun p => le_of_eq (by rw [mul_one])
  have h4 := RS.mk' h3 ((su_F.prod su_F).prod (su_F.prod (su_F.prod su_F))) three_pos ?_
  · exact h4.1
  rintro ⟨i, ⟨j, k⟩, l, p, q⟩
  show dF j i + dF k i + (dF l i + (dF p i + dF q i)) ≤ 3 * (dF j i + dF k i + dF i l + (dF p l + dF q l))
  linarith [dF_symm i l, dF_tri p l i, dF_tri q l i, dF0 j i, dF0 k i, dF0 p l, dF0 q l]

end

/-! ## The equivalences of the labels -/

/-- The labels of the slots of the theta graph. -/
def eTh : FLab N × (Fin 5 → FLab N) ≃ (Fin 6 → FLab N) where
  toFun p := ![p.1, p.2 2, p.2 0, p.2 3, p.2 1, p.2 4]
  invFun ℓ := (ℓ 0, ![ℓ 2, ℓ 4, ℓ 1, ℓ 3, ℓ 5])
  left_inv p := Prod.ext rfl (funext fun r => by fin_cases r <;> rfl)
  right_inv ℓ := funext fun r => by fin_cases r <;> rfl

/-- The labels of the slots of the graph of two loops. -/
def eDb : FLab N × (FLab N × FLab N) × FLab N × FLab N × FLab N ≃ (Fin 6 → FLab N) where
  toFun p := ![p.2.1.1, p.2.1.2, p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  invFun ℓ := (ℓ 2, (ℓ 0, ℓ 1), ℓ 3, ℓ 4, ℓ 5)
  left_inv _ := rfl
  right_inv ℓ := funext fun r => by fin_cases r <;> rfl

/-- The labels of the slots of the graph of one loop, the slot of the loop first. -/
def eL : FLab N × (FLab N × FLab N) × FLab N ≃ (Fin 4 → FLab N) where
  toFun p := ![p.2.1.1, p.2.1.2, p.1, p.2.2]
  invFun ℓ := (ℓ 2, (ℓ 0, ℓ 1), ℓ 3)
  left_inv _ := rfl
  right_inv ℓ := funext fun r => by fin_cases r <;> rfl

/-- The labels of the slots of the graph of one loop, the other slot first. -/
def eL' : FLab N × FLab N × FLab N × FLab N ≃ (Fin 4 → FLab N) where
  toFun p := ![p.2.2.1, p.2.2.2, p.2.1, p.1]
  invFun ℓ := (ℓ 3, ℓ 2, ℓ 0, ℓ 1)
  left_inv _ := rfl
  right_inv ℓ := funext fun r => by fin_cases r <;> rfl

/-- The labels of four slots. -/
def eF : FLab N × (Fin 3 → FLab N) ≃ (Fin 4 → FLab N) where
  toFun p := ![p.1, p.2 0, p.2 1, p.2 2]
  invFun ℓ := (ℓ 0, ![ℓ 1, ℓ 2, ℓ 3])
  left_inv p := Prod.ext rfl (funext fun r => by fin_cases r <;> rfl)
  right_inv ℓ := funext fun r => by fin_cases r <;> rfl

/-- The labels of two slots. -/
def eT : FLab N × FLab N ≃ (Fin 2 → FLab N) where
  toFun p := ![p.1, p.2]
  invFun ℓ := (ℓ 0, ℓ 1)
  left_inv _ := rfl
  right_inv ℓ := funext fun r => by fin_cases r <;> rfl

/-! ## The values -/

section

variable (K : Construction N ε) (W0 W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N) [Nontrivial (CV N)]
  {G : FLab N → FLab N → T3} (hG : ExD lF lF G) (hs : ∀ i j, G i j = G j i)

/-- The pairing `⟨𝔞,𝒢𝔟⟩` per cell. -/
def Qf (K : Construction N ε) (G : FLab N → FLab N → T3) (a b : FLab N → T3) : T3 := cS K fun p : FLab N × FLab N => a p.1 * G p.1 p.2 * b p.2

/-- The vertices with one slot. -/
def a1 (κ : VKind) (i : FLab N) : T3 := mV K W0 W1 H X κ 1 ![i]

theorem a1_ld (i : FLab N) : a1 K W0 W1 H X .logdet i = -ghT K X (mN K X).m i := mLd_one K X _

theorem fb_a1 {κ : VKind} (h : X3 κ = true) : FB (fun _ => 0) rF (a1 K W0 W1 H X κ) := by
  cases κ with
  | w1 => exact fb_W1 K W1.toLocalTerms X
  | logh => exact fb_H1 K H X
  | logdet => exact (fb_ghT K X (exd_mN K X)).neg.of_le fun i => le_of_eq (congrArg n3 (a1_ld K W0 W1 H X i))
  | phi => exact absurd h (by decide)
  | w2 => exact absurd h (by decide)

omit [Nontrivial (CV N)] in
include hG in
theorem is_pair {a b : FLab N → T3} (ha : FB (fun _ => 0) rF a) (hb : FB (fun _ => 0) rF b) :
    IS fun p : FLab N × FLab N => a p.1 * G p.1 p.2 * b p.2 := (rs_pair hG ha hb).1

omit [Nontrivial (CV N)] in
include hG in
theorem sm_line {b : FLab N → T3} (hb : FB (fun _ => 0) rF b) (i : FLab N) : Sm fun j => G i j * b j := by
  have h := is_pair hG fb_c1 hb i
  simpa only [one_mul] using h

theorem phi_rot (i j k : FLab N) : vPhi K W0 X 3 ![j, k, i] = vPhi K W0 X 3 ![i, j, k] := by
  have h := mV_sym K W0 W0 (Classical.choice (YMFlow.Lib.SUChart.haarChart_nonempty N)) X .phi 3 (finRotate 3) ![i, j, k]
  refine Eq.trans (congrArg (vPhi K W0 X 3) (funext fun r => ?_)) h
  fin_cases r <;> rfl

include hG in
theorem v22 {κ κ' : VKind} (h : X3 κ = true) (h' : X3 κ' = true) :
    val G K W0 W1 H X (![κ, κ'], ![0, 1], p2) 0 = Qf K G (a1 K W0 W1 H X κ) (a1 K W0 W1 H X κ') :=
  val_of 0 eT (fun _ => rfl) (is_pair hG (fb_a1 K W0 W1 H X h) (fb_a1 K W0 W1 H X h')) fun p => by
    rw [g22]; exact mul_right_comm _ _ _

omit [Nontrivial (CV N)] in
include hG in
theorem loop_pair_eq {b : FLab N → T3} (hb : FB (fun _ => 0) rF b) :
    cS K (fun p : FLab N × (FLab N × FLab N) × FLab N =>
      vPhi K W0 X 3 ![p.1, p.2.1.1, p.2.1.2] * G p.2.1.1 p.2.1.2 * G p.1 p.2.2 * b p.2.2) = Qf K G (loopT K W0 X G) b := by
  have h3 := vd_phi K W0 X 2
  refine cS_congr K (rs_loop_pair hG h3 hb).1 (is_pair hG (fb_loopT K W0 X hG) hb) fun i => ?_
  have h1 := tsum_mul_T3 ((rs_loop hG h3).1 i) (sm_line hG hb i)
  refine Eq.trans (tsum_congr fun p => mul_assoc _ _ _) (h1.2.trans ?_)
  rw [← (sm_line hG hb i).summable.tsum_mul_left]
  exact tsum_congr fun j => (mul_assoc _ _ _).symm

include hG in
theorem v24 {κ : VKind} (h : X3 κ = true) :
    val G K W0 W1 H X (![.phi, κ], ![0, 0, 0, 1], p4) 2 = Qf K G (loopT K W0 X G) (a1 K W0 W1 H X κ) := by
  rw [← loop_pair_eq K W0 X hG (fb_a1 K W0 W1 H X h)]
  refine val_of 2 eL (fun _ => rfl) (rs_loop_pair hG (vd_phi K W0 X 2) (fb_a1 K W0 W1 H X h)).1 fun p => ?_
  rw [g24]
  show vPhi K W0 X 3 ![p.2.1.1, p.2.1.2, p.1] * a1 K W0 W1 H X κ p.2.2 * (G p.2.1.1 p.2.1.2 * G p.1 p.2.2) = _
  rw [phi_rot]; ring

omit [Nontrivial (CV N)] in
include hG in
theorem pair_loop_eq {b : FLab N → T3} (hb : FB (fun _ => 0) rF b) :
    cS K (fun p : FLab N × FLab N × FLab N × FLab N =>
      b p.1 * G p.1 p.2.1 * (vPhi K W0 X 3 ![p.2.1, p.2.2.1, p.2.2.2] * G p.2.2.1 p.2.2.2)) = Qf K G b (loopT K W0 X G) := by
  have h3 := vd_phi K W0 X 2
  have h0 := is_pair_loop hG h3 hb
  refine cS_congr K h0 (is_pair hG hb (fb_loopT K W0 X hG)) fun l => ?_
  rw [(h0 l).tsum_prod]
  exact tsum_congr fun i => ((rs_loop hG h3).1 i).summable.tsum_mul_left (b l * G l i)

include hG hs in
theorem v24' {κ : VKind} (h : X3 κ = true) :
    val G K W0 W1 H X (![.phi, κ], ![0, 0, 0, 1], p4) 3 = Qf K G (a1 K W0 W1 H X κ) (loopT K W0 X G) := by
  rw [← pair_loop_eq K W0 X hG (fb_a1 K W0 W1 H X h)]
  refine val_of 3 eL' (fun _ => rfl) (is_pair_loop hG (vd_phi K W0 X 2) (fb_a1 K W0 W1 H X h)) fun p => ?_
  rw [g24]
  show vPhi K W0 X 3 ![p.2.2.1, p.2.2.2, p.2.1] * a1 K W0 W1 H X κ p.1 * (G p.2.2.1 p.2.2.2 * G p.2.1 p.1) = _
  rw [phi_rot, hs p.2.1 p.1]; ring

include hG in
theorem v26f : val G K W0 W1 H X (R26 false) 2 = Qf K G (loopT K W0 X G) (loopT K W0 X G) := by
  have h3 := vd_phi K W0 X 2
  have hL := fb_loopT K W0 X hG
  have h0 := is_loop_loop hG h3
  refine (val_of 2 eDb (fun _ => rfl) h0 fun p => ?_).trans (cS_congr K h0 (is_pair hG hL hL) fun i => ?_)
  · rw [g26f]
    show vPhi K W0 X 3 ![p.2.1.1, p.2.1.2, p.1] * vPhi K W0 X 3 ![p.2.2.1, p.2.2.2.1, p.2.2.2.2] *
      (G p.2.1.1 p.2.1.2 * G p.1 p.2.2.1 * G p.2.2.2.1 p.2.2.2.2) = _
    rw [phi_rot]; ring
  · have h1 := is_pair_loop hG h3 fb_c1 i
    simp only [one_mul] at h1
    refine Eq.trans (tsum_congr fun p => ?_) ((tsum_mul_T3 ((rs_loop hG h3).1 i) h1).2.trans ?_)
    · exact mul_assoc _ _ _
    · have e2 := h1.tsum_prod.trans (tsum_congr fun j => ((rs_loop hG h3).1 j).summable.tsum_mul_left (G i j))
      refine (congrArg (fun z => loopT K W0 X G i * z) e2).trans ?_
      exact ((sm_line hG hL i).summable.tsum_mul_left _).symm.trans (tsum_congr fun j => (mul_assoc _ _ _).symm)

/-- The cubic graph. -/
def cubT (G : FLab N → FLab N → T3) : T3 := cS K fun p : FLab N × (Fin 5 → FLab N) =>
    vPhi K W0 X 3 ![p.1, p.2 0, p.2 1] * G p.1 (p.2 2) * G (p.2 0) (p.2 3) * G (p.2 1) (p.2 4) * vPhi K W0 X 3 ![p.2 2, p.2 3, p.2 4]

include hG in
theorem v26t : val G K W0 W1 H X (R26 true) 0 = cubT K W0 X G :=
  val_of 0 eTh (fun _ => rfl) (rs_theta hG (vd_phi K W0 X 2)).1 fun p => by
    rw [g26t]
    show vPhi K W0 X 3 ![p.1, p.2 0, p.2 1] * vPhi K W0 X 3 ![p.2 2, p.2 3, p.2 4] *
      (G p.1 (p.2 2) * G (p.2 0) (p.2 3) * G (p.2 1) (p.2 4)) = _
    ring

/-- The graph of `Φ''''`. -/
def quaT (G : FLab N → FLab N → T3) : T3 := cS K fun p : FLab N × (Fin 3 → FLab N) =>
    vPhi K W0 X 4 ![p.1, p.2 0, p.2 1, p.2 2] * G p.1 (p.2 0) * G (p.2 1) (p.2 2)

omit [Nontrivial (CV N)] in
include hG in
theorem is_qua : IS fun p : FLab N × (Fin 3 → FLab N) =>
    vPhi K W0 X 4 ![p.1, p.2 0, p.2 1, p.2 2] * G p.1 (p.2 0) * G (p.2 1) (p.2 2) := fun i =>
  ((rs_four hG (vd_phi K W0 X 3)).1 i).comp_inj (g := fun p : Fin 3 → FLab N => (p 0, p 1, p 2)) fun p q h => by
    obtain ⟨h1, h2, h3⟩ := by simpa only [Prod.mk.injEq] using h
    refine funext fun r => ?_
    fin_cases r
    · exact h1
    · exact h2
    · exact h3

include hG in
theorem v14 : val G K W0 W1 H X (![.phi], 0, p4) 0 = quaT K W0 X G :=
  val_of 0 eF (fun _ => rfl) (is_qua K W0 X hG) fun p => by
    rw [g14]; exact (mul_assoc _ _ _).symm

/-! ## The vertices with two slots -/

/-- The term of `𝒩𝒟_{ij}`. -/
def d2T (G : FLab N → FLab N → T3) : T3 := cS K fun p : FLab N × FLab N × GLab N × FLab N =>
  (mN K X).m p.2.2.1 p.2.2.2 * vD2 K X p.1 p.2.1 p.2.2.2 p.2.2.1 * G p.1 p.2.1

/-- The ghost graph. -/
def ghoT (G : FLab N → FLab N → T3) : T3 := cS K fun p : FLab N × FLab N × GLab N × FLab N × GLab N × FLab N =>
  (mN K X).m p.2.2.1 p.2.2.2.1 * vD1 K X p.1 p.2.2.2.1 p.2.2.2.2.1 * (mN K X).m p.2.2.2.2.1 p.2.2.2.2.2 * vD1 K X p.2.1 p.2.2.2.2.2 p.2.2.1 *
    G p.1 p.2.1

omit [Nontrivial (CV N)] in
theorem n3_last {a b : T3} (h : b = 0) : n3 (a * b) = 0 := by rw [h, mul_zero, n3_zero]
omit [Nontrivial (CV N)] in
theorem n3_second {a b d e : T3} (h : b = 0) : n3 (a * b * d * e) = 0 := by rw [h, mul_zero, zero_mul, zero_mul, n3_zero]

theorem sm_N2 (i j : FLab N) : Sm fun p : GLab N × FLab N => (mN K X).m p.1 p.2 * vD2 K X i j p.2 p.1 :=
  summable_of_ne_finset_zero (s := pS i.1 ×ˢ lS i.1) fun p hp =>
    n3_last (dc_off K X ![i, j] 0 (by rw [Finset.mem_product] at hp; exact not_and_or.1 hp))

theorem sm_N11 (i j : FLab N) : Sm fun p : GLab N × FLab N × GLab N × FLab N =>
    (mN K X).m p.1 p.2.1 * vD1 K X i p.2.1 p.2.2.1 * (mN K X).m p.2.2.1 p.2.2.2 * vD1 K X j p.2.2.2 p.1 := by
  have h1 : ∀ {k : FLab N} {φ : GLab N}, φ ∉ pS i.1 ∨ k ∉ lS i.1 → vD1 K X i k φ = 0 := fun h => dc_off K X ![i] 0 h
  have h2 : ∀ {k : FLab N} {φ : GLab N}, φ ∉ pS j.1 ∨ k ∉ lS j.1 → vD1 K X j k φ = 0 := fun h => dc_off K X ![j] 0 h
  refine summable_of_ne_finset_zero (s := pS j.1 ×ˢ lS i.1 ×ˢ pS i.1 ×ˢ lS j.1) fun p hp => ?_
  simp only [Finset.mem_product, not_and_or] at hp
  rcases hp with hp | hp | hp | hp
  · exact n3_last (h2 (.inl hp))
  · exact n3_second (h1 (.inr hp))
  · exact n3_second (h1 (.inl hp))
  · exact n3_last (h2 (.inr hp))

omit [Nontrivial (CV N)] in
/-- The joint sum over the line and the labels of the trace. -/
theorem line_sum {Z : Type} {u : FLab N → FLab N → Z → T3} (hu : ∀ i j, Sm (u i j))
    (h : IS fun p : FLab N × FLab N × Z => u p.1 p.2.1 p.2.2 * G p.1 p.2.1) :
    (IS fun p : FLab N × FLab N => (∑' z, u p.1 p.2 z) * G p.1 p.2) ∧
      cS K (fun p : FLab N × FLab N => (∑' z, u p.1 p.2 z) * G p.1 p.2) = cS K fun p : FLab N × FLab N × Z => u p.1 p.2.1 p.2.2 * G p.1 p.2.1 := by
  have e : ∀ i j, (∑' z, u i j z) * G i j = ∑' z, u i j z * G i j := fun i j => ((hu i j).summable.tsum_mul_right _).symm
  have h1 : IS fun p : FLab N × FLab N => (∑' z, u p.1 p.2 z) * G p.1 p.2 := fun i => by
    simp only [e]; exact (h i).iter
  refine ⟨h1, cS_congr K h1 h fun i => ?_⟩
  rw [(h i).tsum_prod]
  exact tsum_congr fun j => e i j

include hG in
theorem is_ld : (IS fun p : FLab N × FLab N => mLd K X 2 ![p.1, p.2] * G p.1 p.2) ∧
    cS K (fun p : FLab N × FLab N => mLd K X 2 ![p.1, p.2] * G p.1 p.2) = -d2T K X G + ghoT K X G := by
  obtain ⟨p1, p2⟩ := line_sum K (sm_N2 K X) (rs_D2 hG (exd_mN K X) K X).1
  obtain ⟨q1, q2⟩ := line_sum K (sm_N11 K X) (rs_ghost hG (exd_mN K X) K X).1
  have e : (fun p : FLab N × FLab N => mLd K X 2 ![p.1, p.2] * G p.1 p.2) = fun p =>
      -((∑' z : GLab N × FLab N, (mN K X).m z.1 z.2 * vD2 K X p.1 p.2 z.2 z.1) * G p.1 p.2) +
        (∑' z : GLab N × FLab N × GLab N × FLab N, (mN K X).m z.1 z.2.1 * vD1 K X p.1 z.2.1 z.2.2.1 * (mN K X).m z.2.2.1 z.2.2.2 *
          vD1 K X p.2 z.2.2.2 z.1) * G p.1 p.2 := funext fun p => by
    rw [← neg_mul, ← add_mul]
    exact congrArg (fun a => a * G p.1 p.2) (mLd_two K X ![p.1, p.2])
  have p1' : IS fun p : FLab N × FLab N => -((∑' z : GLab N × FLab N, (mN K X).m z.1 z.2 * vD2 K X p.1 p.2 z.2 z.1) * G p.1 p.2) :=
    fun i => (p1 i).neg
  rw [e]
  refine ⟨p1'.add q1, ?_⟩
  rw [cS_add K p1' q1, cS_neg, p2, q2]
  rfl

include hG in
theorem is_f2 {κ : VKind} (h : X3 κ = true) : IS fun p : FLab N × FLab N => mV K W0 W1 H X κ 2 ![p.1, p.2] * G p.1 p.2 := by
  cases κ with
  | w1 => exact (rs_two hG (V := vW K W1.toLocalTerms X) (vd_W K W1.toLocalTerms X 1)).1
  | logh => exact (rs_two hG (V := vH K H X) (vd_H K H X 1)).1
  | logdet => exact (is_ld K X hG).1
  | phi => exact absurd h (by decide)
  | w2 => exact absurd h (by decide)

include hG in
theorem v12 {κ : VKind} (h : X3 κ = true) : val G K W0 W1 H X (![κ], 0, p2) 0 =
    cS K fun p : FLab N × FLab N => mV K W0 W1 H X κ 2 ![p.1, p.2] * G p.1 p.2 :=
  val_of 0 eT (fun _ => rfl) (is_f2 K W0 W1 H X hG h) fun p => by rw [g12]; rfl

end

end YMFlow.M3.Proofs.Graphs
