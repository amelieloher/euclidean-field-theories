module

public import YMFlow.Lib.Resolvent.RX2

/-!
# x.joint, helper: rows and columns of products of kernels

A row of a product decays (or grows polynomially) when the row of the left factor does and the right factor
is local (`LL`); the same for columns. Associativity of a triple product with a local middle factor and a
decaying row on one side, a growing column on the other (the library's `trip_dlg`, `trip_gld`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

section Vectors

variable {β γ : Type} {v : β → ℝ} {z : γ → ℝ}

end Vectors

/-! ## Rows and columns of kernels -/

section Kernels

variable {S S' S'' S''' : Type}

/-- The rows grow polynomially. -/
def RG (dS' : SiteData S') (F : TKer N S S') : Prop := ∀ p, Vg (wS dS') (tl F.lab p)

variable {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''} {dS''' : SiteData S'''}

theorem nn_gd (hv : IsWt (wS (N := N) dS')) {F : TKer N S S'} {G : TKer N S' S''} (hF : RG dS' F)
    (hG : YMFlow.Lib.Resolvent.CD dS' G) : NN F G := fun p q => nn_vg_vd hv (hF p) (hG q)

/-! ## Finite rows and columns -/

/-! ## Adjoints, sums -/

theorem Loc.sub (hw : IsWt (wS (N := N) dS)) (hv : IsWt (wS (N := N) dS')) {F G : TKer N S S'}
    (hF : YMFlow.Lib.Resolvent.Loc dS dS' F) (hG : YMFlow.Lib.Resolvent.Loc dS dS' G) : YMFlow.Lib.Resolvent.Loc dS dS' (F - G) := by
  unfold YMFlow.Lib.Resolvent.Loc
  rw [YMFlow.Lib.Resolvent.tl_sub]
  have h := LL.add hw hv hF (LL.smul (-1) hG)
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

end Kernels

end YMFlow.M3.Proofs.Joint
