module

public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid
public import SigmaModel.Proofs.Compact.LocalCentres.MatchInvariance

/-!
# Oriented points on the regular reference grid (P2:L1078–1082)

The fine and coarse actions agree on block labels and reverse the
corresponding fine offsets.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

variable (g : Grid)

@[expose] def reflectFineAxis (b : Bool) : ZMod g.fine ≃ ZMod g.fine :=
  if b then Equiv.subLeft ((g.L : ZMod g.fine) - 1) else Equiv.refl _

@[expose] def fineOrient (a : Orientation) : g.X ≃ g.X :=
  (if a.2.2 then Equiv.prodComm _ _ else Equiv.refl _).trans
    (Equiv.prodCongr (reflectFineAxis g a.1) (reflectFineAxis g a.2.1))

theorem axisFineOffset_regular (hg : g.Legal) (hr : g.remainder = 0)
    (x : g.X) (i : Fin 2) :
    axisFineOffset g x i = axisOffset g (axis x i) := by
  unfold axisFineOffset axisOffset
  rw [index_regular g hr]
  have h (i : Fin 2) : axis (blockAxis g x.1, blockAxis g x.2) i =
      blockAxis g (axis x i) := by fin_cases i <;> rfl
  rw [h, blockAxis_val g hg hr]
  simp [axisStart, hr]
  have he := Nat.mod_add_div (axis x i).val g.L
  omega

theorem fineOrient_index (hg : g.Legal) (hr : g.remainder = 0)
    (a : Orientation) (x : g.X) :
    g.index (fineOrient g a x) = orientSite g.coarse a (g.index x) := by
  have h₁ := block_reflect g hg hr x.1
  have h₂ := block_reflect g hg hr x.2
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [fineOrient, reflectFineAxis, orientSite, reflectAxis, index_regular g hr, h₁.1, h₂.1]

theorem fineOrient_offset (hg : g.Legal) (hr : g.remainder = 0)
    (a : Orientation) (x : g.X) :
    (axisFineOffset g (fineOrient g a x) 0, axisFineOffset g (fineOrient g a x) 1) =
      orientOffset g.L a (axisFineOffset g x 0, axisFineOffset g x 1) := by
  have h₁ := block_reflect g hg hr x.1
  have h₂ := block_reflect g hg hr x.2
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [fineOrient, reflectFineAxis, orientOffset, offsetReflect,
      axisFineOffset_regular g hg hr, h₁.2, h₂.2]

theorem fineTranslate_index (hg : g.Legal) (hr : g.remainder = 0)
    (a : g.Y) (x : g.X) :
    g.index (fineTranslate g a x) = g.index x + a := by
  rw [index_regular g hr, index_regular g hr]
  exact Prod.ext (block_translate g hg hr x.1 a.1).1 (block_translate g hg hr x.2 a.2).1

theorem fineTranslate_offset (hg : g.Legal) (hr : g.remainder = 0)
    (a : g.Y) (x : g.X) (i : Fin 2) :
    axisFineOffset g (fineTranslate g a x) i = axisFineOffset g x i := by
  rw [axisFineOffset_regular g hg hr, axisFineOffset_regular g hg hr]
  fin_cases i
  · exact (block_translate g hg hr x.1 a.1).2
  · exact (block_translate g hg hr x.2 a.2).2

private theorem coarseOrientation_chart {n : ℕ} {τ : ℝ}
    (a : Orientation) (V : Config g.Y n) (hV : V ∈ chart τ) :
    V ∘ orientSite g.coarse a ∈ chart τ :=
  chart_pullback_of_adjacent _ (fun y i => by rw [orientSite_dist]; exact dist_step_le (y,i))
    V hV

theorem chart_translated {n : ℕ} {τ : ℝ} (a : g.Y)
    (V : Config g.Y n) (hV : V ∈ chart τ) :
    V ∘ Equiv.addRight a ∈ chart τ := by
  apply chart_pullback_of_adjacent _ _ V hV
  intro y i
  change siteDist (y + a) (y + step g.coarse g.coarse i + a) ≤ 1
  have he (x z : g.Y) : siteDist (x + a) (z + a) = siteDist x z := by
    simp [siteDist, add_sub_add_right_eq_sub]
  rw [he]
  exact dist_step_le (y,i)

/-- Equivariance under the two reflections and the interchange of the axes. -/
theorem referenceCentres_orient {n : ℕ} {τ : ℝ} (S : Config g.Y n → Config g.X n)
    (hS : g.ReferenceCentres τ S) (a : Orientation)
    (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
    S (V ∘ orientSite g.coarse a) = S V ∘ fineOrient g a := by
  have hflip₁ (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      S (V ∘ orientSite g.coarse (true,false,false)) =
        S V ∘ fineOrient g (true,false,false) := funext (hS.2.1 V hV)
  have hswap (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      S (V ∘ orientSite g.coarse (false,false,true)) =
        S V ∘ fineOrient g (false,false,true) := funext (hS.2.2 V hV)
  have hflip₂ (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      S (V ∘ orientSite g.coarse (false,true,false)) =
        S V ∘ fineOrient g (false,true,false) := by
    let f := orientSite g.coarse (false,false,true)
    let e := fineOrient g (false,false,true)
    let f₁ := orientSite g.coarse (true,false,false)
    let e₁ := fineOrient g (true,false,false)
    have hv₁ := coarseOrientation_chart g (false,false,true) V hV
    have hv₂ := coarseOrientation_chart g (true,false,false) (V ∘ f) hv₁
    calc
      _ = S (((V ∘ f) ∘ f₁) ∘ f) := rfl
      _ = S ((V ∘ f) ∘ f₁) ∘ e := hswap _ hv₂
      _ = ((S (V ∘ f)) ∘ e₁) ∘ e := by rw [hflip₁ _ hv₁]
      _ = _ := by rw [hswap V hV]; rfl
  rcases a with ⟨a,b,c⟩
  let fx := orientSite g.coarse (a,false,false)
  let fy := orientSite g.coarse (false,b,false)
  let fs := orientSite g.coarse (false,false,c)
  let ex := fineOrient g (a,false,false)
  let ey := fineOrient g (false,b,false)
  let es := fineOrient g (false,false,c)
  have hx (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      S (V ∘ fx) = S V ∘ ex := by
    cases a
    · rfl
    · exact hflip₁ V hV
  have hy (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      S (V ∘ fy) = S V ∘ ey := by
    cases b
    · rfl
    · exact hflip₂ V hV
  have hsw (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      S (V ∘ fs) = S V ∘ es := by
    cases c
    · rfl
    · exact hswap V hV
  have hv₁ := coarseOrientation_chart g (false,b,false) V hV
  have hv₂ := coarseOrientation_chart g (a,false,false) (V ∘ fy) hv₁
  calc
    _ = S (((V ∘ fy) ∘ fx) ∘ fs) := by congr 1
    _ = S ((V ∘ fy) ∘ fx) ∘ es := hsw _ hv₂
    _ = ((S (V ∘ fy)) ∘ ex) ∘ es := by rw [hx _ hv₁]
    _ = _ := by
      rw [hy V hV]
      funext x
      cases a <;> cases b <;> cases c <;> rfl

theorem referenceCentres_translate {n : ℕ} {τ : ℝ} (S : Config g.Y n → Config g.X n)
    (hS : g.ReferenceCentres τ S) (a : g.Y)
    (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
    S (V ∘ Equiv.addRight a) = S V ∘ fineTranslate g a := by
  funext x
  simpa [fineTranslate, Function.comp_def, Nat.cast_mul] using hS.1 a V hV x

end SigmaModel.CompactLocalCentres

