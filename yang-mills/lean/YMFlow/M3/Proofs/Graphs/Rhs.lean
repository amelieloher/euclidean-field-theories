module

public import YMFlow.M3.Proofs.Graphs.Total

/-!
# x.graphs, stage 8: the right side of (e.graphs), and the identity

`rhs_fun` and `rhs_pair` write `ℱ_∞(𝒢,𝒩)` and `⟨𝔭,𝒢𝔭⟩` in `T3`; `cell_w2` is the vertex of `W_{∞,2}` without slots; `identity` is (e.graphs).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The vertex without slots -/

theorem wcirc_shift {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (b : ℕ) (X : Lie N) (t : ℝ) (x : Pt ℤ) :
    Wcirc W (translate x (magTilde b X t)) = Wcirc W (magField X (t / (b : ℝ) ^ 2)) :=
  tsum_congr fun S => by
    unfold magTilde
    rw [YMFlow.Lib.Misc.translate_gaugeAct, W.gauge S, YMFlow.Lib.Taylor.translate_magField, W.gauge S]

theorem cell_w2 (K : Construction N ε) (W1 W2 : LocalAction N c Cj) (X : Lie N) (t : ℝ) :
    cellVertex K W1 W2 X .w2 t = (K.b : ℝ) ^ 4 * Wcirc W2.toLocalTerms (magField X (t / (K.b : ℝ) ^ 2)) := by
  show ∑ x : Dir → Fin K.b, Wcirc W2.toLocalTerms (translate (fun i => ((x i : ℕ) : ℤ)) (magTilde K.b X t)) = _
  rw [Finset.sum_congr rfl fun x _ => wcirc_shift W2.toLocalTerms K.b X t _, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rfl

/-! ## The right side -/

section

variable (K : Construction N ε) (W0 W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N) [Nontrivial (CV N)]
  {G : TKer N (Link ℤ) (Link ℤ)} (hG : ExD lF lF (tFF G)) (hs : ∀ i j, tFF G i j = tFF G j i)

omit [Nontrivial (CV N)] in
include hG hs in
theorem rhs_pair {M : TKer N (Pt ℤ) (Link ℤ)} (hM : ExD lG lF (tGF M)) (n : Fin 3) :
    (fineLattice K W0 W1.toLocalTerms H X).tadpolePair G.labFF M.labGF n =
      Qf K (tFF G) (tadT K W0 W1.toLocalTerms H X (tFF G) (tGF M)) (tadT K W0 W1.toLocalTerms H X (tFF G) (tGF M)) n := by
  have ht := fb_tadT K W0 W1.toLocalTerms H X hG hM
  refine tsum_of_sm (n := n) (sm_cell (rs_pair hG ht ht) (cl K)) fun p => (T3.coefProd_three _ _ _ n).trans ?_
  have e := fun i => tad_mk K W0 W1.toLocalTerms H X hG hM hs i
  exact congrArg₂ (fun a b : T3 => (a * tFF G (cl K p.1) p.2 * b) n) (e (cl K p.1)) (e p.2)

omit [Nontrivial (CV N)] in
include hG hs in
theorem rf1 (n : Fin 3) : ∑' p : CT K × FLab N, coefProd ![(fineLattice K W0 W1.toLocalTerms H X).wV 2
      ![(fineLattice K W0 W1.toLocalTerms H X).cell p.1, p.2], fun m => G.labFF m p.2 ((fineLattice K W0 W1.toLocalTerms H X).cell p.1)] n =
      w2T K W1 H X (tFF G) n := by
  have hw := (sm_cell (rs_two hG (V := vW K W1.toLocalTerms X) (vd_W K W1.toLocalTerms X 1)) (cl K)).add
    (sm_cell (rs_two hG (V := vH K H X) (vd_H K H X 1)) (cl K))
  have hw' : Sm fun p : CT K × FLab N =>
      (vW K W1.toLocalTerms X 2 ![cl K p.1, p.2] + vH K H X 2 ![cl K p.1, p.2]) * tFF G (cl K p.1) p.2 :=
    Summable.congr hw fun p => congrArg n3 (add_mul _ _ _).symm
  refine tsum_of_sm (n := n) hw' fun p => (T3.coefProd_two _ _ n).trans ?_
  exact congrArg₂ (fun a b : T3 => (a * b) n) (wV2_mk K W0 W1.toLocalTerms H X (cl K p.1) p.2) (hs p.2 (cl K p.1))

omit [Nontrivial (CV N)] in
include hG in
theorem rf2 (n : Fin 3) : ∑' p : CT K × (Fin 3 → FLab N), coefProd ![(fineLattice K W0 W1.toLocalTerms H X).phiV 4
      ![(fineLattice K W0 W1.toLocalTerms H X).cell p.1, p.2 0, p.2 1, p.2 2],
      fun m => G.labFF m ((fineLattice K W0 W1.toLocalTerms H X).cell p.1) (p.2 0), fun m => G.labFF m (p.2 1) (p.2 2)] n =
      quaT K W0 X (tFF G) n :=
  tsum_of_sm (n := n) (sm_fin_prod (f := fun p : CT K × (Fin 3 → FLab N) =>
    vPhi K W0 X 4 ![cl K p.1, p.2 0, p.2 1, p.2 2] * tFF G (cl K p.1) (p.2 0) * tFF G (p.2 1) (p.2 2))
    fun a => is_qua K W0 X hG (cl K a)) fun _ => T3.coefProd_three _ _ _ n

include hG in
theorem rf3 {M : TKer N (Pt ℤ) (Link ℤ)} (hM : tGF M = (mN K X).m) (n : Fin 3) :
    ∑' p : CT K × FLab N × GLab N × FLab N, coefProd ![fun m => M.labGF m p.2.2.1 p.2.2.2,
      (fineLattice K W0 W1.toLocalTerms H X).dV 2 ![(fineLattice K W0 W1.toLocalTerms H X).cell p.1, p.2.1] p.2.2.2 p.2.2.1,
      fun m => G.labFF m ((fineLattice K W0 W1.toLocalTerms H X).cell p.1) p.2.1] n = d2T K X (tFF G) n :=
  tsum_of_sm (n := n) (sm_cell (rs_D2 hG (exd_mN K X) K X) (cl K)) fun p => (T3.coefProd_three _ _ _ n).trans
    (congrArg₂ (fun a b : T3 => (a * b * tFF G (cl K p.1) p.2.1) n) (congrFun (congrFun hM p.2.2.1) p.2.2.2)
      (dV2_mk K W0 W1.toLocalTerms H X (cl K p.1) p.2.1 p.2.2.2 p.2.2.1))

omit [Nontrivial (CV N)] in
include hG in
theorem rf4 (n : Fin 3) : (fineLattice K W0 W1.toLocalTerms H X).toLoopPhi.cubicGraph (fun _ => 1) G.labFF G.labFF G.labFF n =
    cubT K W0 X (tFF G) n := by
  refine tsum_of_sm (n := n) (sm_cell (rs_theta hG (vd_phi K W0 X 2)) (cl K)) fun p => ?_
  refine (one_mul _).trans ((T3.coefProd_five _ _ _ _ _ n).trans (congrArg (fun a : T3 => a n) ?_))
  have r : ∀ a b c d e : T3, a * b * c * d * e = a * c * d * e * b := fun a b c d e => by ring
  exact r (vPhi K W0 X 3 ![cl K p.1, p.2 0, p.2 1]) (vPhi K W0 X 3 ![p.2 2, p.2 3, p.2 4]) (tFF G (cl K p.1) (p.2 2))
    (tFF G (p.2 0) (p.2 3)) (tFF G (p.2 1) (p.2 4))

include hG in
theorem rf5 {M : TKer N (Pt ℤ) (Link ℤ)} (hM : tGF M = (mN K X).m) (n : Fin 3) :
    (fineLattice K W0 W1.toLocalTerms H X).toLoopGauge.ghostGraph (fun _ => 1) M.labGF M.labGF G.labFF n = ghoT K X (tFF G) n := by
  refine tsum_of_sm (n := n) (sm_cell (rs_ghost hG (exd_mN K X) K X) (cl K)) fun p => ?_
  refine (one_mul _).trans ((T3.coefProd_five _ _ _ _ _ n).trans ?_)
  have r : ∀ {a a' b b' c c' d d' : T3} (e : T3), a = a' → b = b' → c = c' → d = d' → (a * b * c * d * e) n = (a' * b' * c' * d' * e) n :=
    fun e h1 h2 h3 h4 => by rw [h1, h2, h3, h4]
  exact r (tFF G (cl K p.1) p.2.1) (congrFun (congrFun hM p.2.2.1) p.2.2.2.1)
    (dV1_mk K W0 W1.toLocalTerms H X (cl K p.1) p.2.2.2.1 p.2.2.2.2.1) (congrFun (congrFun hM p.2.2.2.2.1) p.2.2.2.2.2)
    (dV1_mk K W0 W1.toLocalTerms H X p.2.1 p.2.2.2.2.2 p.2.2.1)

include hG hs in
theorem rhs_fun {M : TKer N (Pt ℤ) (Link ℤ)} (hM : tGF M = (mN K X).m) (n : Fin 3) :
    (fineLattice K W0 W1.toLocalTerms H X).functional G.labFF M.labGF (fun _ => 1) n =
      ((1 / 2 : ℝ) • w2T K W1 H X (tFF G) + (1 / 8 : ℝ) • quaT K W0 X (tFF G) - (1 / 2 : ℝ) • d2T K X (tFF G) -
        (1 / 12 : ℝ) • cubT K W0 X (tFF G) + (1 / 2 : ℝ) • ghoT K X (tFF G)) n := by
  have e1 := rf1 K W0 W1 H X hG hs n
  have e2 := rf2 K W0 W1 H X hG n
  have e3 := rf3 K W0 W1 H X hG hM n
  have e4 := rf4 K W0 W1 H X hG n
  have e5 := rf5 K W0 W1 H X hG hM n
  unfold LoopSpace.functional LoopSpace.functionalLocal LoopPhi.functionalPsi
  rw [e4, e5, e1, e2, e3]
  simp only [T3.add_apply, T3.sub_apply, T3.smul_apply]
  ring

end

/-! ## The identity -/

section

variable {K : Construction N ε} {W0 W1 W2 : LocalAction N c Cj} {H : HaarChart N} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {δ c' : ℝ} {C : ℕ → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ K.b) (tgo N K.b) δ c' C (gk inv)) (hN : 0 < N)
  (hδ : 0 < δ) (hc0 : 0 < c') [Nonempty (LieIdx N)] [Nontrivial (CV N)] (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0)
  (hF : F2AbsConvS K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 2)

include hc hN hδ hc0 hKD hF in
/-- **(e.graphs).** -/
theorem identity {G : TKer N (Link ℤ) (Link ℤ)} {M : TKer N (Pt ℤ) (Link ℤ)} (eG : tFF G = (mG h).m) (eM : tGF M = (mN K X).m) (n : Fin 3) :
    frakF2 K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 n = graphsRHS K W0 W1.toLocalTerms W2.toLocalTerms H X G M n := by
  have hG : ExD lF lF (tFF G) := by rw [eG]; exact exd_mG h
  have hM : ExD lG lF (tGF M) := by rw [eM]; exact exd_mN K X
  have hs : ∀ i j, tFF G i j = tFF G j i := fun i j => by
    rw [eG]; exact congrFun (congrFun (congrArg LMat.m (mG_sym h)) j) i
  have v := fun {n' m : ℕ} {Γ : VacGraph n' m} (hΓ : Good Γ) (hm : 0 < m) => contr_val hc hN hδ hc0 h hF hΓ hm n
  rw [frakF2_eq, sum_graphs _ fun n' m Γ p hΓ => contr_gMap hc hN hδ hc0 h hKD hF n n' m Γ p hΓ]
  unfold graphsRHS
  rw [rhs_fun K W0 W1 H X hG hs eM, rhs_pair K W0 W1 H X hG hs hM, eG, eM]
  have e0 : contraction K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 (![.w2], (0 : Fin 0 → Fin 1), id) n =
      taylorCoeff n fun t => (K.b : ℝ) ^ 4 * Wcirc W2.toLocalTerms (magField X (t / (K.b : ℝ) ^ 2)) := by
    unfold contraction
    rw [dif_neg (lt_irrefl 0), coefProdN_T3, Fin.prod_univ_one]
    exact congrArg (taylorCoeff (n : ℕ)) (funext fun t => cell_w2 K W1 W2 X t)
  have e1 : ∑ i, (if X3 i then contraction K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 (![i], (0 : Fin 2 → Fin 1), p2) n else 0) =
      (∑ i, if X3 i then val (mG h).m K W0 W1 H X (![i], (0 : Fin 2 → Fin 1), p2) 0 else 0) n := by
    rw [fsum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : X3 i = true
    · rw [if_pos q, if_pos q]; exact v (good12 q) two_pos
    · rw [if_neg q, if_neg q]; rfl
  have e2 : ∑ i : VKind × VKind, (if X3 i.1 && X3 i.2 then
        contraction K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 (![i.1, i.2], (![0, 1] : Fin 2 → Fin 2), p2) n else 0) =
      (∑ i : VKind × VKind, if X3 i.1 && X3 i.2 then val (mG h).m K W0 W1 H X (![i.1, i.2], (![0, 1] : Fin 2 → Fin 2), p2) 0 else 0) n := by
    rw [fsum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : (X3 i.1 && X3 i.2) = true
    · rw [if_pos q, if_pos q]
      have q' := Bool.and_eq_true_iff.1 q
      exact v (good22 q'.1 q'.2) two_pos
    · rw [if_neg q, if_neg q]; rfl
  have e3 : ∑ i, (if X3 i then
        contraction K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 (![.phi, i], (![0, 0, 0, 1] : Fin 4 → Fin 2), p4) n else 0) =
      (∑ i, if X3 i then val (mG h).m K W0 W1 H X (![.phi, i], (![0, 0, 0, 1] : Fin 4 → Fin 2), p4) 0 else 0) n := by
    rw [fsum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : X3 i = true
    · rw [if_pos q, if_pos q]; exact v (good24 q) four_pos
    · rw [if_neg q, if_neg q]; rfl
  have e4 := v good14 four_pos
  have e5 := v (good26 true) (by norm_num)
  have e6 := v (good26 false) (by norm_num)
  have g := congrArg (fun a : T3 => a n) (graphs_sum (W1 := W1) (H := H) h hKD)
  simp only [T3.add_apply, T3.sub_apply, T3.smul_apply] at g
  simp only [T3.add_apply, T3.sub_apply, T3.smul_apply]
  rw [e0, e1, e2, e3, e4, e5, e6]
  refine Eq.trans ?_ ((congrArg (fun x => taylorCoeff (n : ℕ) (fun t => (K.b : ℝ) ^ 4 *
    Wcirc W2.toLocalTerms (magField X (t / (K.b : ℝ) ^ 2))) + x) g).trans ?_)
  · simp only [Fin.mk_zero']
    ring
  · ring

end

end YMFlow.M3.Proofs.Graphs
