module

public import YMFlow.M3.Proofs.Graphs.Summ

/-!
# x.graphs, stage 5d: `AbsConv` and `TadpolePairAbsConv` on the fine lattice

For kernels with exponential decay, the first one symmetric (`abs_conv`, `pair_conv`); `tad_mk` is the tadpole `𝔭` as an element of `T3`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward
open scoped Classical

variable {N : ℕ} {ε c c₁ : ℝ} {Cj Cj₁ : ℕ → ℝ}

section Abs

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N)
  (G : FLab N → FLab N → T3) (M : GLab N → FLab N → T3)

/-- The loop `Tr(𝒢Φ'''_i)`. -/
def loopT (i : FLab N) : T3 := ∑' p : FLab N × FLab N, vPhi K W0 X 3 ![i, p.1, p.2] * G p.1 p.2

/-- The ghost loop `Tr(𝒩𝒟_i)`. -/
def ghT (i : FLab N) : T3 := ∑' p : GLab N × FLab N, M p.1 p.2 * vD1 K X i p.2 p.1

/-- The tadpole `𝔭`. -/
def tadT (i : FLab N) : T3 :=
  vW K W1 X 1 ![i] + vH K H X 1 ![i] + (1 / 2 : ℝ) • loopT K W0 X G i - ghT K X M i

variable {G M} (hG : ExD lF lF G) (hM : ExD lG lF M) (hs : ∀ i j, G i j = G j i)

include hG in
theorem fb_loopT : FB (fun _ => 0) rF (loopT K W0 X G) := (rs_loop hG (vd_phi K W0 X 2)).2

include hM in
theorem fb_ghT : FB (fun _ => 0) rF (ghT K X M) := (rs_D1 hM K X).2

theorem fb_W1 : FB (fun _ => 0) rF fun i => vW K W1 X 1 ![i] := fb_one (V := vW K W1 X) (vd_W K W1 X 0)

theorem fb_H1 : FB (fun _ => 0) rF fun i => vH K H X 1 ![i] := fb_one (V := vH K H X) (vd_H K H X 0)

include hG hM in
theorem fb_tadT : FB (fun _ => 0) rF (tadT K W0 W1 H X G M) := by
  have h0 : ∀ _ : FLab N, (0 : ℝ) ≤ 0 := fun _ => le_rfl
  have h1 := (((fb_W1 K W1 X).add h0 rF0 (fb_H1 K H X)).add h0 rF0 ((fb_loopT K W0 X hG).smul (1 / 2))).add h0 rF0
    (fb_ghT K X hM).neg
  refine h1.of_le fun i => le_of_eq ?_
  unfold tadT; rw [sub_eq_add_neg]

end Abs

section Conv

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N)
  {G : TKer N (Link ℤ) (Link ℤ)} {M : TKer N (Pt ℤ) (Link ℤ)}

/-- The entries of a kernel on the field labels in `T3`. -/
def tFF (G : TKer N (Link ℤ) (Link ℤ)) (i j : FLab N) : T3 := T3.mk fun m => G.labFF m i j
/-- The entries of a kernel from the field labels to the gauge labels in `T3`. -/
def tGF (M : TKer N (Pt ℤ) (Link ℤ)) (φ : GLab N) (j : FLab N) : T3 := T3.mk fun m => M.labGF m φ j

theorem dV1_mk (i k : FLab N) (φ : GLab N) : T3.mk ((fineLattice K W0 W1 H X).dV 1 ![i] k φ) = vD1 K X i k φ := by
  unfold vD1
  split_ifs with h
  · exact T3.ext fun n => if_pos h
  · exact T3.ext fun n => if_neg h

theorem dV2_mk (i j k : FLab N) (φ : GLab N) : T3.mk ((fineLattice K W0 W1 H X).dV 2 ![i, j] k φ) = vD2 K X i j k φ := by
  unfold vD2
  split_ifs with h
  · exact T3.ext fun n => if_pos h
  · exact T3.ext fun n => if_neg h

theorem wV1_mk (i : FLab N) : T3.mk ((fineLattice K W0 W1 H X).wV 1 ![i]) = vW K W1 X 1 ![i] + vH K H X 1 ![i] :=
  vW_add K W1 H X 0 ![i]

theorem wV2_mk (i j : FLab N) : T3.mk ((fineLattice K W0 W1 H X).wV 2 ![i, j]) = vW K W1 X 2 ![i, j] + vH K H X 2 ![i, j] :=
  vW_add K W1 H X 1 ![i, j]

variable (hG : ExD lF lF (tFF G)) (hM : ExD lG lF (tGF M)) (hs : ∀ i j, tFF G i j = tFF G j i)

include hG hs in
theorem loop_sw (i : FLab N) : (Sm fun p : FLab N × FLab N => tFF G p.1 p.2 * vPhi K W0 X 3 ![i, p.2, p.1]) ∧
    ∑' p : FLab N × FLab N, tFF G p.1 p.2 * vPhi K W0 X 3 ![i, p.2, p.1] = loopT K W0 X (tFF G) i := by
  have h := (rs_loop hG (vd_phi K W0 X 2)).1 i
  have e : (fun p : FLab N × FLab N => tFF G p.1 p.2 * vPhi K W0 X 3 ![i, p.2, p.1]) =
      fun p => vPhi K W0 X 3 ![i, p.2, p.1] * tFF G p.2 p.1 := funext fun p => by rw [hs, mul_comm]
  rw [e]
  refine ⟨h.swap, ?_⟩
  exact (Equiv.prodComm (FLab N) (FLab N)).tsum_eq fun p : FLab N × FLab N => vPhi K W0 X 3 ![i, p.1, p.2] * tFF G p.1 p.2

include hG hM hs in
/-- **The tadpole in `T3`.** -/
theorem tad_mk (i : FLab N) : T3.mk ((fineLattice K W0 W1 H X).tadpole G.labFF M.labGF i) = tadT K W0 W1 H X (tFF G) (tGF M) i := by
  refine T3.ext fun n => ?_
  obtain ⟨l1, l2⟩ := loop_sw K W0 X hG hs i
  have h1 := (rs_D1 hM K X).1 i
  have e1 : ∑' p : FLab N × FLab N, coefProd ![fun m => G.labFF m p.1 p.2, (fineLattice K W0 W1 H X).phiV 3 ![i, p.2, p.1]] n =
      loopT K W0 X (tFF G) i n := by
    rw [← l2]; exact tsum_of_sm l1 fun p => T3.coefProd_two _ _ n
  have e2 : ∑' p : GLab N × FLab N, coefProd ![fun m => M.labGF m p.1 p.2, (fineLattice K W0 W1 H X).dV 1 ![i] p.2 p.1] n =
      ghT K X (tGF M) i n := tsum_of_sm h1 fun p => by rw [T3.coefProd_two, dV1_mk]; rfl
  have e3 : (fineLattice K W0 W1 H X).wV 1 ![i] n = (vW K W1 X 1 ![i] + vH K H X 1 ![i]) n := by rw [← wV1_mk K W0 W1 H X i]; rfl
  show (fineLattice K W0 W1 H X).wV 1 ![i] n + (1 / 2) * _ - _ = _
  rw [e1, e2, e3]
  rfl

/-- Sums over the cell and the other labels. -/
theorem sm_cell {C Y : Type} [Fintype C] {f : FLab N × Y → T3} (h : RS f) (a : C → FLab N) : Sm fun p : C × Y => f (a p.1, p.2) :=
  sm_fin_prod (f := fun p : C × Y => f (a p.1, p.2)) fun x => h.1 (a x)

include hG hM hs in
/-- **All the sums of `ℱ_∞` converge absolutely.** -/
theorem abs_conv : (fineLattice K W0 W1 H X).AbsConv G.labFF M.labGF fun _ => 1 := by
  have h3 : VD lF (vPhi K W0 X 3) := vd_phi K W0 X 2
  refine ⟨fun n => ⟨?_, ?_⟩, fun n => ⟨fun i => ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · refine abs_of_sm (n := n) (sm_cell (rs_theta hG h3) (fineLattice K W0 W1 H X).cell) fun p => ?_
    refine (one_mul _).trans ((T3.coefProd_five _ _ _ _ _ n).trans (congrArg (fun a : T3 => a n) ?_))
    show vPhi K W0 X 3 _ * vPhi K W0 X 3 _ * tFF G _ _ * tFF G _ _ * tFF G _ _ = _
    ring
  · refine abs_of_sm (n := n) (sm_cell (rs_ghost hG hM K X) (fineLattice K W0 W1 H X).cell) fun p => ?_
    refine (one_mul _).trans ((T3.coefProd_five _ _ _ _ _ n).trans ?_)
    rw [dV1_mk, dV1_mk]; rfl
  · exact abs_of_sm (n := n) (loop_sw K W0 X hG hs i).1 fun p => T3.coefProd_two _ _ n
  · exact abs_of_sm (n := n) ((rs_D1 hM K X).1 i) fun p => by rw [T3.coefProd_two, dV1_mk]; rfl
  · have hw := (sm_cell (rs_two hG (V := vW K W1 X) (vd_W K W1 X 1)) (fineLattice K W0 W1 H X).cell).add
      (sm_cell (rs_two hG (V := vH K H X) (vd_H K H X 1)) (fineLattice K W0 W1 H X).cell)
    refine abs_of_sm (n := n) hw fun p => ?_
    rw [T3.coefProd_two, wV2_mk]
    refine congrArg (fun a : T3 => a n) ?_
    show _ * tFF G _ _ = _
    rw [hs, add_mul]
  · refine abs_of_sm (n := n) ((sm_cell (rs_four hG (vd_phi K W0 X 3)) (fineLattice K W0 W1 H X).cell).comp_inj
      (g := fun p : _ × (Fin 3 → FLab N) => (p.1, p.2 0, p.2 1, p.2 2)) ?_) fun p => T3.coefProd_three _ _ _ n
    rintro ⟨a, p⟩ ⟨b, q⟩ h
    obtain ⟨h0, h1, h2, h3⟩ := by simpa only [Prod.mk.injEq] using h
    subst h0
    refine congrArg (Prod.mk a) (funext fun r => ?_)
    fin_cases r
    · exact h1
    · exact h2
    · exact h3
  · exact abs_of_sm (n := n) (sm_cell (rs_D2 hG hM K X) (fineLattice K W0 W1 H X).cell) fun p => by
      rw [T3.coefProd_three, dV2_mk]; rfl

include hG hM hs in
/-- **The sum `⟨𝔭,𝒢𝔭⟩` converges absolutely.** -/
theorem pair_conv : (fineLattice K W0 W1 H X).TadpolePairAbsConv G.labFF M.labGF := fun n => by
  have ht := fb_tadT K W0 W1 H X hG hM
  refine abs_of_sm (n := n) (sm_cell (rs_pair hG ht ht) (fineLattice K W0 W1 H X).cell) fun p => ?_
  rw [T3.coefProd_three]
  have e := fun i => tad_mk K W0 W1 H X hG hM hs i
  rw [← e, ← e]
  rfl

end Conv

end YMFlow.M3.Proofs.Graphs
