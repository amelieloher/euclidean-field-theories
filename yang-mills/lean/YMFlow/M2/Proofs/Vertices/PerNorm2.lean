module

public import YMFlow.M2.Proofs.Vertices.PerNorm
public import YMFlow.Lib.Torus.Torus10
import YMFlow.Lib.Torus.Torus12

/-!
# Vertices: the norm of a periodic kernel is at most the norm of the kernel on `ℤ⁴`

For `r ≥ 0` and a kernel invariant under the periods: a torus tuple with a lift (first lift fixed) is translated by a
period so that the lift of the slot `i` is the standard lift of `x`; this is injective, and the torus diameter is at
most the diameter of the lift.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Vertices

open YMFlow YMFlow.M2
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {Lc Lf : ℕ+}

/-- The period of a lift relative to the standard lift. -/
def vOf (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (Q : FineZ K.b ⊕ Link ℤ)
    (P : FreeT K.b Lf ⊕ Link (Torus Lc)) (h : Lib.Torus.LiftOf K.b Lc Lf Q P) : Pt ℤ :=
  Classical.choose (Lib.Torus.exists_shift_of_liftOf K hL Q P h)

theorem vOf_spec (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (Q : FineZ K.b ⊕ Link ℤ)
    (P : FreeT K.b Lf ⊕ Link (Torus Lc)) (h : Lib.Torus.LiftOf K.b Lc Lf Q P) :
    Q = Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (vOf K hL Q P h) (Lib.Torus.stdLift K.b P) :=
  Classical.choose_spec (Lib.Torus.exists_shift_of_liftOf K hL Q P h)

/-- The pairs of a torus tuple (slot `i` at `x`) and a lift with colours `α`. -/
abbrev LiftPairs (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (i : Fin d) (x : FreeT b Lf ⊕ Link (Torus Lc))
    (α : Fin d → LieIdx N) : Type :=
  Σ es : {es : Fin d → FreeT b Lf ⊕ Link (Torus Lc) // es i = x}, liftsT b Lc Lf (fun k => (es.1 k, α k))

theorem liftOf_pair (b : ℕ) {d : ℕ} (i : Fin d) (x : FreeT b Lf ⊕ Link (Torus Lc)) (α : Fin d → LieIdx N)
    (p : LiftPairs b Lc Lf i x α) (k : Fin d) : Lib.Torus.LiftOf b Lc Lf (p.2.1 k).1 (p.1.1 k) :=
  Lib.Torus.liftsT_fst p.2 k

theorem liftOf_pair_i (b : ℕ) {d : ℕ} (i : Fin d) (x : FreeT b Lf ⊕ Link (Torus Lc)) (α : Fin d → LieIdx N)
    (p : LiftPairs b Lc Lf i x α) : Lib.Torus.LiftOf b Lc Lf (p.2.1 i).1 x := by
  have h := liftOf_pair b i x α p i
  rw [p.1.2] at h
  exact h

/-- The period of a pair. -/
def vP (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (i : Fin d) (x : FreeT K.b Lf ⊕ Link (Torus Lc))
    (α : Fin d → LieIdx N) (p : LiftPairs K.b Lc Lf i x α) : Pt ℤ :=
  vOf K hL (p.2.1 i).1 x (liftOf_pair_i K.b i x α p)

/-- The translate of the lift with the slot `i` at the standard lift of `x`. -/
def phiP (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (i : Fin d)
    (x : FreeT K.b Lf ⊕ Link (Torus Lc)) (α : Fin d → LieIdx N) (p : LiftPairs K.b Lc Lf i x α) :
    {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = Lib.Torus.stdLift K.b x} :=
  ⟨fun k => Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (-vP K hL i x α p) (p.2.1 k).1, by
    show Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (-vP K hL i x α p) (p.2.1 i).1 = _
    conv_lhs => rw [vOf_spec K hL (p.2.1 i).1 x (liftOf_pair_i K.b i x α p)]
    exact Lib.Torus.slotShift_neg _ _ _ _ _ _⟩

theorem phiP_injective (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (hd : 1 ≤ d) (i : Fin d)
    (x : FreeT K.b Lf ⊕ Link (Torus Lc)) (α : Fin d → LieIdx N) :
    Function.Injective (phiP (N := N) K hL i x α) := by
  rintro ⟨e1, s1⟩ ⟨e2, s2⟩ h
  set v1 := vP K hL i x α ⟨e1, s1⟩
  set v2 := vP K hL i x α ⟨e2, s2⟩
  have ht : ∀ k, Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (-v1) (s1.1 k).1 = Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (-v2) (s2.1 k).1 :=
    fun k => congrArg (fun z : {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = Lib.Torus.stdLift K.b x} => z.1 k) h
  have hes : e1 = e2 := by
    apply Subtype.ext
    funext k
    have l1 := (Lib.Torus.liftOf_slotShift K hL (-v1) _ _).2 (Lib.Torus.liftsT_fst s1 k)
    have l2 := (Lib.Torus.liftOf_slotShift K hL (-v2) _ _).2 (Lib.Torus.liftsT_fst s2 k)
    rw [ht k] at l1
    have := l1.symm.trans l2
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ this
  subst hes
  let k0 : Fin d := ⟨0, hd⟩
  have h0 : (s1.1 k0).1 = (s2.1 k0).1 :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ ((s1.2.2 k0 rfl).trans (s2.2.2 k0 rfl).symm)
  have hv : v1 = v2 := by
    apply Lib.Torus.slotShift_left_inj K.b Lc Lf ⟨Lc, hL⟩ (Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (-v1) (s1.1 k0).1)
    rw [Lib.Torus.slotShift_neg', ht k0, Lib.Torus.slotShift_neg', h0]
  have hs : s1 = s2 := by
    apply Subtype.ext
    funext k
    refine Prod.ext ?_ ((Lib.Torus.liftsT_snd s1 k).trans (Lib.Torus.liftsT_snd s2 k).symm)
    have := congrArg (Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ v1) (ht k)
    rw [Lib.Torus.slotShift_neg', hv, Lib.Torus.slotShift_neg'] at this
    exact this
  rw [hs]

theorem kernANorm_perMK (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (hd : 1 ≤ d) (r : ℝ)
    (hr : 0 ≤ r) (F : MKern (FineZ K.b) (Link ℤ) N d) (hF : PerInv K.b Lc Lf F) :
    kernANorm (posT K.b Lc Lf) r (perMK K.b Lc Lf F) ≤ kernANorm (posZ K.b) r F := by
  unfold kernANorm
  refine iSup₂_le fun x i => ?_
  refine le_iSup₂_of_le (Lib.Torus.stdLift K.b x) i ?_
  have key : ∀ α : Fin d → LieIdx N,
      ∑' es : {es : Fin d → FreeT K.b Lf ⊕ Link (Torus Lc) // es i = x},
        ∑' s' : liftsT K.b Lc Lf (fun k => (es.1 k, α k)),
          ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) (fun k => (s'.1 k).1))) * ‖F s'.1‖ₑ ≤
      ∑' es : {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = Lib.Torus.stdLift K.b x},
        ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) es.1)) * ‖F (fun k => (es.1 k, α k))‖ₑ := by
    intro α
    let g : {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = Lib.Torus.stdLift K.b x} → ℝ≥0∞ := fun es =>
      ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) es.1)) * ‖F (fun k => (es.1 k, α k))‖ₑ
    have hval : ∀ p : LiftPairs K.b Lc Lf i x α,
        ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) (fun k => (p.2.1 k).1))) * ‖F p.2.1‖ₑ =
          g (phiP K hL i x α p) := by
      intro p
      simp only [g, phiP]
      rw [posDiam_shift K hL]
      congr 2
      have hc : (fun k => (Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (-vP K hL i x α p) (p.2.1 k).1, α k)) =
          (fun k => (Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ (-vP K hL i x α p) (p.2.1 k).1, (p.2.1 k).2)) :=
        funext fun k => Prod.ext rfl (Lib.Torus.liftsT_snd p.2 k).symm
      rw [hc, perInv_apply K hL F hF]
    calc _ = ∑' p : LiftPairs K.b Lc Lf i x α,
          ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) (fun k => (p.2.1 k).1))) * ‖F p.2.1‖ₑ :=
          (ENNReal.tsum_sigma' (fun p : LiftPairs K.b Lc Lf i x α =>
            ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) (fun k => (p.2.1 k).1))) * ‖F p.2.1‖ₑ)).symm
      _ = ∑' p : LiftPairs K.b Lc Lf i x α, g (phiP K hL i x α p) := tsum_congr hval
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (phiP_injective K hL hd i x α) g
  have step1 : ∀ es : {es : Fin d → FreeT K.b Lf ⊕ Link (Torus Lc) // es i = x},
      ENNReal.ofReal (Real.exp (r * posDiam (posT K.b Lc Lf) es.1)) *
        ∑ α : Fin d → LieIdx N, (‖perMK K.b Lc Lf F (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞) ≤
      ∑ α : Fin d → LieIdx N, ∑' s' : liftsT K.b Lc Lf (fun k => (es.1 k, α k)),
        ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) (fun k => (s'.1 k).1))) * ‖F s'.1‖ₑ := by
    intro es
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (r * posDiam (posT K.b Lc Lf) es.1)) *
          ∑' s' : liftsT K.b Lc Lf (fun k => (es.1 k, α k)), ‖F s'.1‖ₑ := by
          gcongr
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' s' : liftsT K.b Lc Lf (fun k => (es.1 k, α k)),
          ENNReal.ofReal (Real.exp (r * posDiam (posT K.b Lc Lf) es.1)) * ‖F s'.1‖ₑ :=
          ENNReal.tsum_mul_left.symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun s' => by
          gcongr
          exact_mod_cast posDiam_T_le K hL es.1 (fun k => (s'.1 k).1) (fun k => Lib.Torus.liftsT_fst s' k)
  calc _ ≤ ∑' es : {es : Fin d → FreeT K.b Lf ⊕ Link (Torus Lc) // es i = x},
        ∑ α : Fin d → LieIdx N, ∑' s' : liftsT K.b Lc Lf (fun k => (es.1 k, α k)),
          ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) (fun k => (s'.1 k).1))) * ‖F s'.1‖ₑ :=
        ENNReal.tsum_le_tsum step1
    _ = ∑ α : Fin d → LieIdx N, ∑' es : {es : Fin d → FreeT K.b Lf ⊕ Link (Torus Lc) // es i = x},
        ∑' s' : liftsT K.b Lc Lf (fun k => (es.1 k, α k)),
          ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) (fun k => (s'.1 k).1))) * ‖F s'.1‖ₑ :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ α : Fin d → LieIdx N, ∑' es : {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = Lib.Torus.stdLift K.b x},
        ENNReal.ofReal (Real.exp (r * posDiam (posZ K.b) es.1)) * ‖F (fun k => (es.1 k, α k))‖ₑ :=
        Finset.sum_le_sum fun α _ => key α
    _ = _ := by
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine tsum_congr fun es => ?_
        rw [Finset.mul_sum]
        rfl

end YMFlow.M2.Proofs.Vertices
