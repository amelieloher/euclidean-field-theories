module

public import YMFlow.M3.Proofs.Graphs.Eval

/-!
# x.graphs, stage 7c: the sum of the canonical graphs

The graphs with lines give `ℱ_∞(𝒢,𝒩) - ½⟨𝔭,𝒢𝔭⟩` (`graphs_sum`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The canonical graphs are admitted -/

theorem good12 {i : VKind} (h : X3 i = true) : Good (![i], (0 : Fin 2 → Fin 1), p2) := by
  refine (good_one _).2 ((c12a _ _).2 ?_)
  cases i with
  | phi => exact absurd h (by decide)
  | w2 => exact absurd h (by decide)
  | w1 => decide
  | logh => decide
  | logdet => decide
theorem good14 : Good (![.phi], (0 : Fin 4 → Fin 1), p4) := (good_one _).2 ((c14a _ _).2 (by decide))
theorem good22 {i j : VKind} (h : X3 i = true) (h' : X3 j = true) : Good (![i, j], (![0, 1] : Fin 2 → Fin 2), p2) := by
  refine (good_two _).2 ((c22a _ _).2 ?_)
  revert i j; decide
theorem good24 {i : VKind} (h : X3 i = true) : Good (![.phi, i], (![0, 0, 0, 1] : Fin 4 → Fin 2), p4) := by
  refine (good_two _).2 ((c24a _ _).2 ?_)
  revert i; decide +kernel
theorem good26 (i : Bool) : Good (R26 i) := by
  refine (good_two _).2 ?_
  revert i; decide +kernel

/-! ## Sums over the kinds -/

theorem sum_kinds (f : VKind → T3) : ∑ i, (if X3 i then f i else 0) = f .w1 + f .logh + f .logdet := by
  rw [show (Finset.univ : Finset VKind) = {.w1, .logh, .logdet, .phi, .w2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [X3, add_assoc]

theorem sum_kinds2 (f : VKind → VKind → T3) : ∑ i : VKind × VKind, (if X3 i.1 && X3 i.2 then f i.1 i.2 else 0) =
    ∑ i, if X3 i then (∑ j, if X3 j then f i j else 0) else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X3 i = true
  · rw [if_pos h]; refine Finset.sum_congr rfl fun j _ => ?_
    simp [h]
  · rw [if_neg h]; refine Finset.sum_eq_zero fun j _ => ?_
    simp [h]

/-! ## The pairing is bilinear -/

section

variable (K : Construction N ε) {G : FLab N → FLab N → T3} (hG : ExD lF lF G)

include hG in
theorem Qf_add_l {a a' b : FLab N → T3} (ha : FB (fun _ => 0) rF a) (ha' : FB (fun _ => 0) rF a') (hb : FB (fun _ => 0) rF b) :
    Qf K G (fun i => a i + a' i) b = Qf K G a b + Qf K G a' b := by
  unfold Qf
  rw [← cS_add K (is_pair hG ha hb) (is_pair hG ha' hb)]
  exact congrArg _ (funext fun p => by ring)

include hG in
theorem Qf_add_r {a b b' : FLab N → T3} (ha : FB (fun _ => 0) rF a) (hb : FB (fun _ => 0) rF b) (hb' : FB (fun _ => 0) rF b') :
    Qf K G a (fun i => b i + b' i) = Qf K G a b + Qf K G a b' := by
  unfold Qf
  rw [← cS_add K (is_pair hG ha hb) (is_pair hG ha hb')]
  exact congrArg _ (funext fun p => by ring)

include hG in
theorem Qf_smul_l (r : ℝ) {a b : FLab N → T3} (ha : FB (fun _ => 0) rF a) (hb : FB (fun _ => 0) rF b) :
    Qf K G (fun i => r • a i) b = r • Qf K G a b := by
  unfold Qf
  rw [← cS_smul K r (is_pair hG ha hb)]
  exact congrArg _ (funext fun p => T3.ext3 (by simp; ring) (by simp; ring) (by simp; ring))

include hG in
theorem Qf_smul_r (r : ℝ) {a b : FLab N → T3} (ha : FB (fun _ => 0) rF a) (hb : FB (fun _ => 0) rF b) :
    Qf K G a (fun i => r • b i) = r • Qf K G a b := by
  unfold Qf
  rw [← cS_smul K r (is_pair hG ha hb)]
  exact congrArg _ (funext fun p => T3.ext3 (by simp; ring) (by simp; ring) (by simp; ring))

theorem FB.add0 {a b : FLab N → T3} (ha : FB (fun _ => 0) rF a) (hb : FB (fun _ => 0) rF b) : FB (fun _ => 0) rF fun i => a i + b i :=
  ha.add (fun _ => le_rfl) rF0 hb

variable (W0 W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N) [Nontrivial (CV N)]

/-- The sum of the vertices with one slot. -/
def aS (i : FLab N) : T3 := a1 K W0 W1 H X .w1 i + a1 K W0 W1 H X .logh i + a1 K W0 W1 H X .logdet i

theorem fb_aS : FB (fun _ => 0) rF (aS K W0 W1 H X) :=
  ((fb_a1 K W0 W1 H X (κ := .w1) rfl).add0 (fb_a1 K W0 W1 H X (κ := .logh) rfl)).add0 (fb_a1 K W0 W1 H X (κ := .logdet) rfl)

theorem tad_aS (i : FLab N) : tadT K W0 W1.toLocalTerms H X G (mN K X).m i = aS K W0 W1 H X i + (1 / 2 : ℝ) • loopT K W0 X G i := by
  unfold aS
  rw [a1_ld]
  show _ + _ + _ - _ = vW K W1.toLocalTerms X 1 ![i] + vH K H X 1 ![i] + _ + _
  ring

include hG in
theorem Qf_aS_l {b : FLab N → T3} (hb : FB (fun _ => 0) rF b) :
    ∑ i, (if X3 i then Qf K G (a1 K W0 W1 H X i) b else 0) = Qf K G (aS K W0 W1 H X) b := by
  have h1 := fb_a1 K W0 W1 H X (κ := .w1) rfl
  have h2 := fb_a1 K W0 W1 H X (κ := .logh) rfl
  have h3 := fb_a1 K W0 W1 H X (κ := .logdet) rfl
  rw [sum_kinds, ← Qf_add_l K hG h1 h2 hb, ← Qf_add_l K hG (h1.add0 h2) h3 hb]
  rfl

include hG in
theorem Qf_aS_r {b : FLab N → T3} (hb : FB (fun _ => 0) rF b) :
    ∑ i, (if X3 i then Qf K G b (a1 K W0 W1 H X i) else 0) = Qf K G b (aS K W0 W1 H X) := by
  have h1 := fb_a1 K W0 W1 H X (κ := .w1) rfl
  have h2 := fb_a1 K W0 W1 H X (κ := .logh) rfl
  have h3 := fb_a1 K W0 W1 H X (κ := .logdet) rfl
  rw [sum_kinds, ← Qf_add_r K hG hb h1 h2, ← Qf_add_r K hG hb (h1.add0 h2) h3]
  rfl

/-- The term `Tr(𝒲''𝒢)`. -/
def w2T (G : FLab N → FLab N → T3) : T3 := cS K fun p : FLab N × FLab N =>
  (vW K W1.toLocalTerms X 2 ![p.1, p.2] + vH K H X 2 ![p.1, p.2]) * G p.1 p.2

include hG in
theorem sum_f2 : ∑ i, (if X3 i then val G K W0 W1 H X (![i], 0, p2) 0 else 0) = w2T K W1 H X G + (-d2T K X G + ghoT K X G) := by
  have e1 : ∑ i, (if X3 i then val G K W0 W1 H X (![i], 0, p2) 0 else 0) =
      ∑ i, if X3 i then cS K (fun p : FLab N × FLab N => mV K W0 W1 H X i 2 ![p.1, p.2] * G p.1 p.2) else 0 :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h : X3 i = true
      · rw [if_pos h, if_pos h]; exact v12 K W0 W1 H X hG h
      · rw [if_neg h, if_neg h]
  rw [e1, sum_kinds]
  refine congrArg₂ _ ?_ (is_ld K X hG).2
  rw [← cS_add K (is_f2 K W0 W1 H X hG (κ := .w1) rfl) (is_f2 K W0 W1 H X hG (κ := .logh) rfl)]
  exact congrArg _ (funext fun p => (add_mul _ _ _).symm)

end

/-! ## The sum of the graphs with lines -/

section

variable {K : Construction N ε} {W0 W1 : LocalAction N c Cj} {H : HaarChart N} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  [Nontrivial (CV N)] (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0)

include hKD in
/-- **The graphs with lines.** -/
theorem graphs_sum : (1 / 2 : ℝ) • (∑ i, if X3 i then val (mG h).m K W0 W1 H X (![i], 0, p2) 0 else 0) +
      (1 / 8 : ℝ) • val (mG h).m K W0 W1 H X (![.phi], 0, p4) 0 -
      (1 / 2 : ℝ) • (∑ i : VKind × VKind, if X3 i.1 && X3 i.2 then val (mG h).m K W0 W1 H X (![i.1, i.2], ![0, 1], p2) 0 else 0) -
      (1 / 2 : ℝ) • (∑ i, if X3 i then val (mG h).m K W0 W1 H X (![.phi, i], ![0, 0, 0, 1], p4) 0 else 0) -
      (1 / 12 : ℝ) • val (mG h).m K W0 W1 H X (R26 true) 0 - (1 / 8 : ℝ) • val (mG h).m K W0 W1 H X (R26 false) 0 =
    (1 / 2 : ℝ) • w2T K W1 H X (mG h).m + (1 / 8 : ℝ) • quaT K W0 X (mG h).m - (1 / 2 : ℝ) • d2T K X (mG h).m -
      (1 / 12 : ℝ) • cubT K W0 X (mG h).m + (1 / 2 : ℝ) • ghoT K X (mG h).m -
      (1 / 2 : ℝ) • Qf K (mG h).m (tadT K W0 W1.toLocalTerms H X (mG h).m (mN K X).m)
        (tadT K W0 W1.toLocalTerms H X (mG h).m (mN K X).m) := by
  have hG : ExD lF lF (mG h).m := exd_mG h
  have hs : ∀ i j, (mG h).m i j = (mG h).m j i := fun i j => congrFun (congrFun (congrArg LMat.m (mG_sym h)) j) i
  have hL := fb_loopT K W0 X hG
  have hA := fb_aS K W0 W1 H X
  have e1 := sum_f2 K hG W0 W1 H X
  have e2 := v14 K W0 W1 H X hG
  have e3 : ∑ i : VKind × VKind, (if X3 i.1 && X3 i.2 then val (mG h).m K W0 W1 H X (![i.1, i.2], ![0, 1], p2) 0 else 0) =
      Qf K (mG h).m (aS K W0 W1 H X) (aS K W0 W1 H X) := by
    rw [sum_kinds2 fun i j => val (mG h).m K W0 W1 H X (![i, j], ![0, 1], p2) 0, ← Qf_aS_l K hG W0 W1 H X hA]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : X3 i = true
    · rw [if_pos q, if_pos q, ← Qf_aS_r K hG W0 W1 H X (fb_a1 K W0 W1 H X q)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases q' : X3 j = true
      · rw [if_pos q', if_pos q']; exact v22 K W0 W1 H X hG q q'
      · rw [if_neg q', if_neg q']
    · rw [if_neg q, if_neg q]
  have e4 : ∑ i, (if X3 i then val (mG h).m K W0 W1 H X (![.phi, i], ![0, 0, 0, 1], p4) 0 else 0) =
      Qf K (mG h).m (loopT K W0 X (mG h).m) (aS K W0 W1 H X) := by
    rw [← Qf_aS_r K hG W0 W1 H X hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : X3 i = true
    · rw [if_pos q, if_pos q]; exact (val_slot h hKD (good24 q) 0 2).trans (v24 K W0 W1 H X hG q)
    · rw [if_neg q, if_neg q]
  have e5 : Qf K (mG h).m (aS K W0 W1 H X) (loopT K W0 X (mG h).m) = Qf K (mG h).m (loopT K W0 X (mG h).m) (aS K W0 W1 H X) := by
    rw [← e4, ← Qf_aS_l K hG W0 W1 H X hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : X3 i = true
    · rw [if_pos q, if_pos q]; exact (v24' K W0 W1 H X hG hs q).symm.trans (val_slot h hKD (good24 q) 3 0)
    · rw [if_neg q, if_neg q]
  have e6 := v26t K W0 W1 H X hG
  have e7 := (val_slot (W1 := W1) (H := H) h hKD (good26 false) 0 2).trans (v26f K W0 W1 H X hG)
  have e8 : Qf K (mG h).m (tadT K W0 W1.toLocalTerms H X (mG h).m (mN K X).m) (tadT K W0 W1.toLocalTerms H X (mG h).m (mN K X).m) =
      Qf K (mG h).m (aS K W0 W1 H X) (aS K W0 W1 H X) +
        Qf K (mG h).m (loopT K W0 X (mG h).m) (aS K W0 W1 H X) +
        (1 / 4 : ℝ) • Qf K (mG h).m (loopT K W0 X (mG h).m) (loopT K W0 X (mG h).m) := by
    have e : tadT K W0 W1.toLocalTerms H X (mG h).m (mN K X).m = fun i => aS K W0 W1 H X i + (1 / 2 : ℝ) • loopT K W0 X (mG h).m i :=
      funext fun i => tad_aS K W0 W1 H X i
    have hL' : FB (fun _ => 0) rF fun i => (1 / 2 : ℝ) • loopT K W0 X (mG h).m i := hL.smul _
    rw [e, Qf_add_l K hG hA hL' (hA.add0 hL'), Qf_add_r K hG hA hA hL', Qf_add_r K hG hL' hA hL', Qf_smul_r K hG _ hA hL, Qf_smul_l K hG _ hL hA,
      Qf_smul_l K hG _ hL hL', Qf_smul_r K hG _ hL hL, e5]
    module
  rw [e1, e2, e3, e4, e6, e7, e8]
  module

end

end YMFlow.M3.Proofs.Graphs
