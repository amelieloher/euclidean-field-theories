module

public import YMFlow.M2.Proofs.Output.Conj
import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc11

/-!
# l.output (i): translation invariance

A coarse translation `y` of the torus lifts to the fine translation by `b y`, a permutation of the fine links
(Haar measure is invariant), which preserves the tree (`inTree` reads the coordinates modulo `b`), the torus sums
(a reindexing of the points) and maps `Q_e` to `Q_{e+y}`. So the Laplace integral at the translated field is the
one at the field, `P^Λ_j` is translation invariant, and so are the derivatives and their limits `G'_{h,l}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open MeasureTheory Filter Topology Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- Haar measure of the fields of a torus is invariant under a permutation of the links. -/
theorem integral_perm (L : ℕ+) (π : Link (Torus L) ≃ Link (Torus L)) (F : Field (Torus L) (SU N) → ℝ) :
    ∫ U, F (fun e => U (π e)) ∂haarField L = ∫ U, F U ∂haarField L := by
  haveI := isProbabilityMeasure_haarSU N
  have hmp := measurePreserving_arrowCongr' (fun _ : Link (Torus L) => haarSU N) (fun _ => haarSU N)
    π.symm (MeasurableEquiv.refl (SU N)) (fun _ => MeasurePreserving.id _)
  exact hmp.integral_comp' F

theorem intCast_liftPt {L : ℕ+} (x : Pt (Torus L)) (k : Dir) : ((liftPt x k : ℤ) : Torus L) = x k := by
  simp [liftPt]

theorem periodic_translate {G : Type} (L : ℕ+) (z : Pt (Torus L)) (T : Link (Torus L) → G) :
    periodic L (translate z T) = translate (liftPt z) (periodic L T) := by
  funext e
  simp only [periodic, translate, projLink]
  congr 2
  funext k
  simp only [proj, Pi.add_apply, Int.cast_add, intCast_liftPt]

theorem translate_periodic_congr {G : Type} (L : ℕ+) (T : Link (Torus L) → G) (v v' : Pt ℤ)
    (h : ∀ k, ((v k : ℤ) : Torus L) = (v' k : Torus L)) :
    translate v (periodic L T) = translate v' (periodic L T) := by
  funext e
  simp only [periodic, translate, projLink]
  congr 2
  funext k
  simp only [proj, Pi.add_apply, Int.cast_add, h k]

theorem onTorus_translate (W : LocalTerms N c Cj) {L : ℕ+} (z : Pt (Torus L)) (T : Field (Torus L) (SU N)) :
    W.onTorus (translate z T) = W.onTorus T := by
  unfold LocalTerms.onTorus
  rw [periodic_translate]
  simp_rw [Lib.Misc.translate_translate]
  have e : ∀ x : Pt (Torus L), translate (liftPt x + liftPt z) (periodic L T) =
      translate (liftPt (x + z)) (periodic L T) := fun x =>
    translate_periodic_congr L T _ _ fun k => by push_cast [Pi.add_apply]; simp [intCast_liftPt]
  simp_rw [e]
  exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => rfl

theorem coarse_cast (b : ℕ) {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (a c : ZMod Lc) :
    ((b * (a + c).val : ℕ) : ZMod Lf) = ((b * a.val : ℕ) : ZMod Lf) + ((b * c.val : ℕ) : ZMod Lf) := by
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, h, ← mul_add, Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

theorem inTreeT_shift {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc))
    (e : Link (Torus Lf)) : inTreeT b ((e.1 + coarsePt h y, e.2) : Link (Torus Lf)) ↔ inTreeT b e := by
  have hd : b ∣ (Lf : ℕ) := h ▸ dvd_mul_right b Lc
  have key : ∀ k, ((e.1 + coarsePt h y) k).val % b = (e.1 k).val % b := by
    intro k
    rw [Pi.add_apply, ZMod.val_add, Nat.mod_mod_of_dvd _ hd, Lib.Critical.val_coarsePt h, Nat.add_mul_mod_self_left]
  have key' : ∀ k, liftPt (e.1 + coarsePt h y) k % (b : ℤ) = liftPt e.1 k % (b : ℤ) := by
    intro k
    simp only [liftPt]
    rw [← Int.natCast_mod, ← Int.natCast_mod, key k]
  simp only [inTreeT, inTree, liftLink, key']

theorem treeOne_translate {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc))
    (U : Field (Torus Lf) (SU N)) :
    treeOne b (translate (coarsePt h y) U) = translate (coarsePt h y) (treeOne b U) := by
  funext e
  simp only [treeOne, translate, inTreeT_shift h y e]

theorem qLocal_translate (K : Construction N ε) (Lc : ℕ+) (y : Pt (Torus Lc))
    (T : Field (Torus (K.fineSide Lc)) (SU N)) (f : Link (Torus Lc)) :
    K.qLocal (translate (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) y) T) f =
      K.qLocal T ((f.1 + y, f.2) : Link (Torus Lc)) := by
  unfold Construction.qLocal
  rw [periodic_translate, Lib.Misc.translate_translate]
  congr 1
  apply translate_periodic_congr
  intro k
  have := coarse_cast K.b (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) (f.1 k) (y k)
  simp only [Pi.add_apply, coarseZ, liftPt, Lib.Critical.val_coarsePt]
  push_cast at this ⊢
  rw [this]

/-- **The Laplace integral is invariant under coarse translations.** -/
theorem laplaceInt_translate (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (y : Pt (Torus Lc)) (c' β : ℝ) (B : Field (Torus Lc) (Lie N)) :
    laplaceInt K W Lc c' β (translate y B) = laplaceInt K W Lc c' β B := by
  have h : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl
  set z := coarsePt h y with hz
  let π : Link (Torus (K.fineSide Lc)) ≃ Link (Torus (K.fineSide Lc)) :=
    ⟨fun e => (e.1 + z, e.2), fun e => (e.1 - z, e.2), fun e => by simp, fun e => by simp⟩
  let πc : Link (Torus Lc) ≃ Link (Torus Lc) :=
    ⟨fun e => (e.1 + y, e.2), fun e => (e.1 - y, e.2), fun e => by simp, fun e => by simp⟩
  unfold laplaceInt
  rw [← integral_perm (K.fineSide Lc) π]
  congr 1
  funext U
  have hU : (fun e => U (π e)) = translate z U := rfl
  rw [hU]
  have hcond : (∀ e, ¬ inTreeT K.b e → absSU (translate z U e) ≤ c') ↔
      (∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c') := by
    constructor
    · intro hP e he
      have h2 := inTreeT_shift h y ((e.1 - z, e.2) : Link (Torus (K.fineSide Lc)))
      have h3 : e.1 - z + coarsePt h y = e.1 := by rw [← hz]; exact sub_add_cancel _ _
      rw [h3] at h2
      have h1 := hP (e.1 - z, e.2) (h2.not.mp he)
      simpa [translate] using h1
    · intro hP e he
      exact hP (e.1 + z, e.2) ((inTreeT_shift h y e).not.mpr he)
  by_cases hP : ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c'
  · rw [if_pos (hcond.2 hP), if_pos hP, treeOne_translate h y]
    simp only [onTorus_translate]
    congr 3
    refine Fintype.sum_equiv πc _ _ fun f => ?_
    rw [qLocal_translate]
    rfl
  · rw [if_neg (mt hcond.1 hP), if_neg hP]

theorem torusPj_translate (K : Construction N ε) (hL : _root_.YMFlow.M2.Laplace.Stmt N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (Lc : ℕ+) (y : Pt (Torus Lc)) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H (K.fineSide Lc) j (translate y B) = torusPj K W H (K.fineSide Lc) j B :=
  torusPj_inv K hL W hW H Lc (translate y) (fun c' β B _ _ => laplaceInt_translate K W Lc y c' β B) j B

theorem translate_sum_atLink {L : ℕ+} {l : ℕ} (x : Pt ℤ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (t : Fin l → ℝ) :
    translate (proj L x) (∑ i, t i • atLink (projLink L ((es i).1 + x, (es i).2)) (Xs i)) =
      ∑ i, t i • atLink (projLink L (es i)) (Xs i) := by
  have key : ∀ (f : Link (Torus L)) (e : Link ℤ),
      ((f.1 + proj L x, f.2) : Link (Torus L)) = projLink L ((e.1 + x, e.2)) ↔ f = projLink L e := by
    intro f e
    have : proj L (e.1 + x) = proj L e.1 + proj L x := (@Lib.Misc.proj_add L _ _)
    obtain ⟨f1, f2⟩ := f
    simp only [projLink, this, Prod.mk.injEq, add_left_inj]
  funext f
  simp only [translate, Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply, key]

/-- **`G'_{h,l}` is translation invariant.** -/
theorem gprime_transInv {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h l : ℕ) : (GprimeZ K H q (W 0).kernel (actionForms W) h l).TransInv := by
  intro x es
  ext Xs
  refine hy.gprime_eq W hW H h l es (fun i => ((es i).1 + x, (es i).2)) Xs Xs 0 fun Lc _ => ?_
  exact (dirDeriv_comp _ (translate (proj Lc x)) (torusPj_translate K hy.hL W hW H Lc _ _) _ _ _ _
    (translate_sum_atLink x es Xs)).symm

end YMFlow.M2.Proofs.Output
