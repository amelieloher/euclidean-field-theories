module

public import YMFlow.M2.Proofs.HeatOps.Lifts
public import Mathlib.Data.ZMod.Basic
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Torus.Torus03

/-!
# x.heatops: the norm of the periodisation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem posT_eq {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (u : FreeT b Lf ⊕ Link (Torus Lc)) (v : Pt ℤ) :
    posT b Lc Lf u = proj Lf (posZ b (Sum.map (fun x => fz hL x v) (fun c => Lib.Torus.lk c v) u)) := by
  rcases u with x | c
  · simp only [posT, Sum.map_inl, posZ, fz]
    exact (Lib.OneStep.proj_liftPt_add_smul x.1.1 v).symm
  · show coarsePosT b Lf c.1 = proj Lf (coarseZ b (Lib.Torus.lk c v).1)
    funext k
    have h0 : (b : ZMod (Lf : ℕ)) * ((Lc : ℕ) : ZMod (Lf : ℕ)) = 0 := by
      rw [← Nat.cast_mul, ← hL, ZMod.natCast_self]
    simp only [coarsePosT, coarseZ, proj, Lib.Torus.lk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftPt]
    push_cast
    rw [mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem posDiam_liftT {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (V : Fin d → Pt ℤ) :
    posDiam (posT b Lc Lf) (fun k => (s k).1) ≤ posDiam (posZ b) (fun k => (liftT hL s V k).1) := by
  refine Lib.Poly.posDiam_le _ _ fun a b' => ?_
  rw [posT_eq hL _ (V a), posT_eq hL _ (V b')]
  exact (Lib.LatticeSym.pdist_proj_le Lf _ _).trans (Lib.LatticeSym.pdist_le_posDiam (posZ b) (fun k => (liftT hL s V k).1) a b')

theorem perMK_anchor {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {F : MKern (FineZ b) (Link ℤ) N d}
    (hF : PerInv b Lc Lf F) (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (j : Fin d) :
    perMK b Lc Lf F s = ∑' V : {V : Fin d → Pt ℤ // V j = 0}, F (liftT hL s V.1) := by
  rw [perMK_eq hL]
  exact tsum_anchV (fun V => F (liftT hL s V)) (perInv_shift hL hF s) j

theorem perNorm_clause (N : ℕ) : HeatOps.PerNorm N := by
  intro b Lc Lf r d F hL hr hF
  refine ⟨?_, fun hn s => ?_⟩
  · rw [Lib.Series.kernANorm_eq]
    refine iSup₂_le fun x i => ?_
    let x' : FineZ b ⊕ Link ℤ := Sum.map (fun y => fz hL y 0) (fun c => Lib.Torus.lk c 0) x
    have h1 : ∀ u : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N, ‖perMK b Lc Lf F u‖ₑ ≤
        ∑' V : {V : Fin d → Pt ℤ // V i = 0}, ‖F (liftT hL u V.1)‖ₑ := fun u => by
      rw [perMK_anchor hL hF u i]
      exact enorm_tsum_le_tsum_enorm
    refine (Lib.Series.anch_mono _ r h1 x i).trans ?_
    rw [anch_tsum_eq]
    let φ : ({es : Fin d → FreeT b Lf ⊕ Link (Torus Lc) // es i = x} × (Fin d → LieIdx N)) ×
        {V : Fin d → Pt ℤ // V i = 0} → (Fin d → MSlot (FineZ b) (Link ℤ) N) :=
      fun q => liftT hL (fun k => (q.1.1.1 k, q.1.2 k)) q.2.1
    have hφ : Injective φ := by
      rintro ⟨⟨es, α⟩, V⟩ ⟨⟨es', α'⟩, V'⟩ h
      obtain ⟨h1, h2⟩ := liftT_inj hL h
      have e1 : es = es' := Subtype.ext (funext fun k => congrArg Prod.fst (congrFun h1 k))
      have e2 : α = α' := funext fun k => congrArg Prod.snd (congrFun h1 k)
      have e3 : V = V' := Subtype.ext h2
      rw [e1, e2, e3]
    have hj : ∀ q, (φ q i).1 = x' := by
      rintro ⟨⟨es, α⟩, V⟩
      simp only [φ, liftT, slZ, V.2, es.2, x']
    calc _ ≤ ∑' q, ENNReal.ofReal (Real.exp (r * posDiam (posZ b) (fun k => (φ q k).1))) * ‖F (φ q)‖ₑ :=
          ENNReal.tsum_le_tsum fun q => mul_le_mul_left
            (Lib.Series.ofReal_exp_mono hr le_rfl (posDiam_liftT hL (fun k => (q.1.1.1 k, q.1.2 k)) q.2.1)) _
      _ ≤ Lib.Series.anch (posZ b) r (fun u => ‖F u‖ₑ) x' i := Lib.Series.tsum_le_anch' (posZ b) r _ x' i φ hφ hj
      _ ≤ kernANorm (posZ b) r F := Lib.Series.anch_le_kernANorm (posZ b) r F x' i
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · haveI : Subsingleton (liftsT b Lc Lf s) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
      exact Summable.of_finite
    · refine (Lib.Series.summable_of_enorm (ne_top_of_le_ne_top hn ?_)).abs
      rw [← (liftsEquiv hL s).tsum_eq]
      let x' : FineZ b ⊕ Link ℤ := (slZ hL (s ⟨0, hd⟩) 0).1
      refine (Lib.Series.tsum_le_anch (posZ b) hr (fun u => ‖F u‖ₑ) x' ⟨0, hd⟩
        (fun V : AnchV d => liftT hL s V.1) ?_ ?_).trans (Lib.Series.anch_le_kernANorm (posZ b) r F x' _)
      · exact fun V V' h => Subtype.ext (liftT_inj hL h).2
      · intro V
        simp only [liftT, x', V.2 ⟨0, hd⟩ rfl]

end YMFlow.M2.Proofs.HeatOps
