module

public import YMFlow.M3.Proofs.Retained.Conv2
public import YMFlow.M3.Statements.Joint

/-!
# x.retained, stage A6: the statement as four identities in `T3`

The sums of the statement are the coefficients of sums in `T3` (`s3`, `s4`, `sP`, `g1`, `g2`); `Ids` collects the four identities which
remain, and `stmt_of_ids` gives the statement from them with the decay of x.joint (7).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward

theorem coefProd_six (f g h k l m : Fin 3 → ℝ) (n : Fin 3) :
    coefProd ![f, g, h, k, l, m] n = (T3.mk f * T3.mk g * T3.mk h * T3.mk k * T3.mk l * T3.mk m) n := by
  rw [T3.coefProd_eq_prod, Fin.prod_univ_six]; rfl

theorem coefProd_seven (f g h k l m p : Fin 3 → ℝ) (n : Fin 3) :
    coefProd ![f, g, h, k, l, m, p] n = (T3.mk f * T3.mk g * T3.mk h * T3.mk k * T3.mk l * T3.mk m * T3.mk p) n := by
  rw [T3.coefProd_eq_prod, Fin.prod_univ_seven]; rfl

/-- A real family whose terms are the coefficients of an absolutely summable family in `T3`. -/
theorem conv {ι : Type} {f : ι → T3} {g : ι → Fin 3 → ℝ} (h : Sm f) (e : ∀ i, g i = f i) (n : Fin 3) :
    (Summable fun i => |g i n|) ∧ ∑' i, g i n = (∑' i, f i) n :=
  ⟨abs_of_sm h fun i => congrFun (e i) n, tsum_of_sm h fun i => congrFun (e i) n⟩

variable {N : ℕ} {ε : ℝ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (J : JointData N)

/-- The sum of a family of the statement in `T3`. -/
def sT {ι : Type} (g : ι → Fin 3 → ℝ) : T3 := ∑' i, T3.mk (g i)

/-- The four identities. -/
structure Ids (a₁ : ℝ) : Prop where
  e3 : ∀ a, sT (cubicTerm K W0 X J a) = T3.mk (phiVert W0.toLocalTerms X a)
  e4 : ∀ a, sT (quarticTerm K W0 X J a) - ∑ k : Fin 3, sT (pairTerm K W0 X J (a ∘ groupings k)) = T3.mk (phiVert W0.toLocalTerms X a)
  w1 : ∀ e, sT (oneW K W1 H X J e) - sT (oneGhost K X J e) + (1 / 2 : ℝ) • sT (oneLoop K W0 X J e) =
    T3.mk (calWVert W1.toLocalTerms H X ![e])
  w2 : ∀ a, sT (twoW K W1 H X J a) - sT (twoGhost K X J a) + sT (twoGhostSq K X J a) + (1 / 2 : ℝ) • sT (twoQuartic K W0 X J a) -
      (1 / 2 : ℝ) • sT (twoLoop K W0 X J a) -
      (sT (tadW K W0 W1 H X J a) - sT (tadGhost K W0 X J a) + (1 / 2 : ℝ) • sT (tadLoop K W0 X J a)) =
    T3.mk (calWVert W1.toLocalTerms H X a) + a₁ • T3.mk (phiVert W0.toLocalTerms X a)

variable {K X J}

/-- The absolute convergence of a family and its sum. -/
theorem conv' {ι : Type} {f : ι → T3} {g : ι → Fin 3 → ℝ} (h : Sm f) (e : ∀ i, T3.mk (g i) = f i) (n : Fin 3) :
    (Summable fun i => |g i n|) ∧ ∑' i, g i n = sT g n := by
  have e1 : sT g = ∑' i, f i := tsum_congr e
  rw [e1]; exact conv h e n

section Terms

variable (h : Dec3 K X J)

include h

theorem cv_cubic (a : Fin 3 → FLab N) (n : Fin 3) : (Summable fun i => |cubicTerm K W0 X J a i n|) ∧
    ∑' i, cubicTerm K W0 X J a i n = sT (cubicTerm K W0 X J a) n :=
  conv' (sm_cubic W0 h a) (fun i => T3.ext fun m => (T3.coefProd_four _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_quartic (a : Fin 4 → FLab N) (n : Fin 3) : (Summable fun i => |quarticTerm K W0 X J a i n|) ∧
    ∑' i, quarticTerm K W0 X J a i n = sT (quarticTerm K W0 X J a) n :=
  conv' (sm_quartic W0 h a) (fun i => T3.ext fun m => (T3.coefProd_five _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_pair (a : Fin 4 → FLab N) (n : Fin 3) : (Summable fun x => |pairTerm K W0 X J a x n|) ∧
    ∑' x, pairTerm K W0 X J a x n = sT (pairTerm K W0 X J a) n :=
  conv' (sm_pair W0 h a) (fun i => T3.ext fun m => (coefProd_seven _ _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_oneW (e : FLab N) (n : Fin 3) : (Summable fun i => |oneW K W1 H X J e i n|) ∧
    ∑' i, oneW K W1 H X J e i n = sT (oneW K W1 H X J e) n :=
  conv' (sm_oneW W1 H h e) (fun i => T3.ext fun m => (T3.coefProd_two _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

include W0 in
theorem cv_oneGhost (e : FLab N) (n : Fin 3) : (Summable fun x => |oneGhost K X J e x n|) ∧
    ∑' x, oneGhost K X J e x n = sT (oneGhost K X J e) n :=
  conv' (sm_oneGhost W0 h e) (fun i => T3.ext fun m => (T3.coefProd_three _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_oneLoop (e : FLab N) (n : Fin 3) : (Summable fun x => |oneLoop K W0 X J e x n|) ∧
    ∑' x, oneLoop K W0 X J e x n = sT (oneLoop K W0 X J e) n :=
  conv' (sm_oneLoop W0 h e) (fun i => T3.ext fun m => (T3.coefProd_three _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

variable (a : Fin 2 → FLab N) (n : Fin 3)

theorem cv_twoW : (Summable fun i => |twoW K W1 H X J a i n|) ∧ ∑' i, twoW K W1 H X J a i n = sT (twoW K W1 H X J a) n :=
  conv' (sm_twoW W1 H h a) (fun i => T3.ext fun m => (T3.coefProd_three _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

include W0 in
theorem cv_twoGhost : (Summable fun x => |twoGhost K X J a x n|) ∧ ∑' x, twoGhost K X J a x n = sT (twoGhost K X J a) n :=
  conv' (sm_twoGhost W0 h a) (fun i => T3.ext fun m => (T3.coefProd_four _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

include W0 in
theorem cv_twoGhostSq : (Summable fun x => |twoGhostSq K X J a x n|) ∧ ∑' x, twoGhostSq K X J a x n = sT (twoGhostSq K X J a) n :=
  conv' (sm_twoGhostSq W0 h a) (fun i => T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_twoQuartic : (Summable fun x => |twoQuartic K W0 X J a x n|) ∧ ∑' x, twoQuartic K W0 X J a x n = sT (twoQuartic K W0 X J a) n :=
  conv' (sm_twoQuartic W0 h a) (fun i => T3.ext fun m => (T3.coefProd_four _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_twoLoop : (Summable fun x => |twoLoop K W0 X J a x n|) ∧ ∑' x, twoLoop K W0 X J a x n = sT (twoLoop K W0 X J a) n :=
  conv' (sm_twoLoop W0 h a) (fun i => T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_tadW : (Summable fun x => |tadW K W0 W1 H X J a x n|) ∧ ∑' x, tadW K W0 W1 H X J a x n = sT (tadW K W0 W1 H X J a) n :=
  conv' (sm_tadW W0 W1 H h a) (fun i => T3.ext fun m => (T3.coefProd_five _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_tadGhost : (Summable fun x => |tadGhost K W0 X J a x n|) ∧ ∑' x, tadGhost K W0 X J a x n = sT (tadGhost K W0 X J a) n :=
  conv' (sm_tadGhost W0 h a) (fun i => T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

theorem cv_tadLoop : (Summable fun x => |tadLoop K W0 X J a x n|) ∧ ∑' x, tadLoop K W0 X J a x n = sT (tadLoop K W0 X J a) n :=
  conv' (sm_tadLoop W0 h a) (fun i => T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) (by ring))) n

end Terms

/-- The decay of the lines for valid joint data. -/
theorem dec3 {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) (hJ : Joint.Stmt N ε K) (hX : ‖X‖ = 1) (hV : J.ValidGap K (Fd.Winf 0) X) :
    Dec3 K X J := by
  obtain ⟨cg, -, h⟩ := hJ q hq Fd
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hxi, -⟩ := h7 J hV
  exact ⟨hxi, hV.2.1.2.1, hV.1.2.1⟩

/-- **The statement from the four identities.** -/
theorem stmt_of_ids (hJ : Joint.Stmt N ε K) (hI : ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 → ∀ J : JointData N,
    J.ValidGap K (Fd.Winf 0) X → ∀ H : HaarChart N, Ids K (Fd.Winf 0) (Fd.Winf 1) H X J (Fd.ainf 1)) :
    YMFlow.M3.Retained.Stmt N ε K := fun q hq Fd X hX J hV H => by
  have h := dec3 hq Fd hJ hX hV
  obtain ⟨e3, e4, w1, w2⟩ := hI q hq Fd X hX J hV H
  refine ⟨fun a n => ?_, fun a n => ?_, fun e n => ?_, fun a n => ?_⟩
  · have c := cv_cubic (Fd.Winf 0) h a n
    exact ⟨c.1, c.2.trans (congrArg (fun z : T3 => z n) (e3 a))⟩
  · have c := cv_quartic (Fd.Winf 0) h a n
    have d := fun k : Fin 3 => cv_pair (Fd.Winf 0) h (a ∘ groupings k) n
    refine ⟨c.1, fun k => (d k).1, ?_⟩
    rw [c.2, Finset.sum_congr rfl fun k _ => (d k).2]
    have := congrArg (fun z : T3 => z n) (e4 a)
    simpa only [T3.sub_apply, T3.finset_sum_apply, T3.mk_apply] using this
  · have c := cv_oneW (Fd.Winf 1) H h e n
    have d := cv_oneGhost (Fd.Winf 0) h e n
    have f := cv_oneLoop (Fd.Winf 0) h e n
    refine ⟨c.1, d.1, f.1, ?_⟩
    rw [c.2, d.2, f.2]
    exact congrArg (fun z : T3 => z n) (w1 e)
  · have b1 := cv_twoW (Fd.Winf 1) H h a n
    have b2 := cv_twoGhost (Fd.Winf 0) h a n
    have b3 := cv_twoGhostSq (Fd.Winf 0) h a n
    have b4 := cv_twoQuartic (Fd.Winf 0) h a n
    have b5 := cv_twoLoop (Fd.Winf 0) h a n
    have b6 := cv_tadW (Fd.Winf 0) (Fd.Winf 1) H h a n
    have b7 := cv_tadGhost (Fd.Winf 0) h a n
    have b8 := cv_tadLoop (Fd.Winf 0) h a n
    refine ⟨b1.1, b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, ?_⟩
    rw [b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2, b8.2]
    exact congrArg (fun z : T3 => z n) (w2 a)

end YMFlow.M3.Proofs.Retained
