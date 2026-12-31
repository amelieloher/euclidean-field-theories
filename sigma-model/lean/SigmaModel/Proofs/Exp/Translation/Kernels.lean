module

public import SigmaModel.Proofs.Exp.ReferenceWindows.Precision

/-!
# Cut kernel translation for WeightTranslation (L1206–L1208, L1752)
The cutoff depends on the difference of two places; the full roots and row maps
are covariant under whole-block translations.
-/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

/-- Folding over identity fibres leaves the kernel unchanged. -/
theorem foldKernel_id {I J : Type*} (A : I → J → ℝ) (l : I → I) (p : J → J)
    (hl : ∀ x, l x = x) (hp : ∀ y, p y = y) (x : I) (y : J) :
    foldKernel l p A x y = A x y := by
  unfold foldKernel
  rw [tsum_eq_single (⟨y, hp y⟩ : {z : J // p z = y})]
  · exact congrArg (fun i => A i y) (hl x)
  · intro z hz
    exact (hz (Subtype.ext ((hp z).symm.trans z.property))).elim

theorem fold_plane (O : StepOps Lattice Lattice) :
    O.fold Periods.plane Periods.plane = O := by
  cases O
  dsimp only [StepOps.fold]
  congr 1 <;> funext x y <;> apply foldKernel_id <;>
    intro z <;> first | rfl | cases z <;> rfl

@[simp] theorem edgePlace_shift (e : EdgeOf Lattice) (a : Lattice) :
    edgePlace (e.1 + a, e.2) = edgePlace e + 2 • a := by
  funext i
  simp [edgePlace]
  ring

@[simp] theorem blockPlace_shift (g : StepGrid) (Y a : Lattice) :
    g.blockPlace (Y + a) = g.blockPlace Y + 2 • (g.mat *ᵥ a) := by
  funext i
  simp [StepGrid.blockPlace, Matrix.mulVec_add]
  ring

@[simp] theorem coarsePlace_shift (g : StepGrid) (f : EdgeOf Lattice) (a : Lattice) :
    g.coarsePlace (f.1 + a, f.2) = g.coarsePlace f + 2 • (g.mat *ᵥ a) := by
  funext i
  simp only [StepGrid.coarsePlace, edgePlace_shift, Matrix.mulVec_add, Pi.add_apply, two_nsmul]
  ring

@[simp] theorem plaquettePlace_shift (g : StepGrid) (Y a : Lattice) :
    g.plaquettePlace (Y + a) = g.plaquettePlace Y + 2 • (g.mat *ᵥ a) := by
  have he : (fun i => 2 * (Y + a) i + 1) = (fun i => 2 * Y i + 1) + 2 • a := by
    funext i
    simp
    ring
  funext i
  change g.twiceCentre i + (g.mat *ᵥ (fun ν => 2 * (Y + a) ν + 1)) i =
    g.twiceCentre i + (g.mat *ᵥ (fun ν => 2 * Y ν + 1)) i + (2 • (g.mat *ᵥ a)) i
  rw [he, Matrix.mulVec_add]
  simp only [two_nsmul, Matrix.mulVec_add, Pi.add_apply]
  ring

@[simp] theorem planePlaceDist_shift (a x y : Lattice) :
    placeDist (x + a) (y + a) = placeDist x y := by
  simp [placeDist]

theorem cutRoot_shift {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    {ε : EdgeCoef} (h : O.root = edgeKer ε) (a : Lattice) (e f : EdgeOf Lattice) :
    (O.cut g s).root (e.1 + a, e.2) (f.1 + a, f.2) = (O.cut g s).root e f := by
  simp [StepOps.cut, h, edgeKer]

theorem cutRoot'_shift {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    {ε : EdgeCoef} (h : O.root' = edgeKer ε) (a : Lattice) (e f : EdgeOf Lattice) :
    (O.cut g s).root' (e.1 + a, e.2) (f.1 + a, f.2) = (O.cut g s).root' e f := by
  simp [StepOps.cut, h, edgeKer]

theorem rowKer_shift {A : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hA : ∀ a (e f : EdgeOf Lattice),
      A (e.1 + a, e.2) (f.1 + a, f.2) = A e f)
    (c : ℝ) (a : Lattice) (r : RowOf Lattice) (x : Lattice) :
    rowKer unitStep c A (r.1, (r.2.1 + a, r.2.2)) (x + a) = rowKer unitStep c A r x := by
  have hg (e : EdgeOf Lattice) :
      gradKer unitStep (e.1 + a, e.2) (x + a) = gradKer unitStep e x := by
    simp [gradKer, show e.1 + a + unitStep e.2 = e.1 + unitStep e.2 + a by abel]
    split_ifs <;> simp_all
  unfold rowKer
  split_ifs
  · rw [hg]
  · unfold kerMul
    rw [← ((Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))).tsum_eq]
    exact tsum_congr fun e => congrArg₂ (· * ·) (hA a r.2 e) (hg e)

theorem cutIsoM_fine_shift {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    (h : O.IsCovariant g) (a : Lattice) (r t : RowOf Lattice) :
    (O.cut g s).isoM (.inl (r.1, (r.2.1 + g.mat *ᵥ a, r.2.2)))
      (t.1, (t.2.1 + a, t.2.2)) = (O.cut g s).isoM (.inl r) t := by
  classical
  simp only [StepOps.cut, Sum.elim_inl, edgePlace_shift, coarsePlace_shift,
    planePlaceDist_shift, h.isoM_shift]
  split_ifs <;> simp_all [not_le.mpr]

theorem cutIsoM_coarse_shift {O : StepOps Lattice Lattice} {g : StepGrid} {s c : ℝ}
    {ε : EdgeCoef} (h : O.IsExact unitStep unitStep c) (hr : O.root' = edgeKer ε)
    (a Y : Lattice) (t : RowOf Lattice) :
    (O.cut g s).isoM (.inr (Y + a)) (t.1, (t.2.1 + a, t.2.2)) =
      (O.cut g s).isoM (.inr Y) t := by
  have hroot (a : Lattice) (e f : EdgeOf Lattice) :
      O.root' (e.1 + a, e.2) (f.1 + a, f.2) = O.root' e f := by
    simp [hr, edgeKer]
  simp only [StepOps.cut, Sum.elim_inr, blockPlace_shift, coarsePlace_shift, planePlaceDist_shift,
    h.isoM_coarse, rowKer_shift hroot]

theorem cutIsoN_edge_shift {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    (h : O.IsCovariant g) (a : Lattice) (r t : RowOf Lattice) :
    (O.cut g s).isoN (.inl (r.1, (r.2.1 + a, r.2.2)))
      (t.1, (t.2.1 + a, t.2.2)) = (O.cut g s).isoN (.inl r) t := by
  classical
  simp only [StepOps.cut, Sum.elim_inl, coarsePlace_shift, planePlaceDist_shift, h.isoN_shift]
  split_ifs <;> simp_all [not_le.mpr]

theorem cutIsoN_plaquette_shift {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    (h : O.IsCovariant g) (a Y : Lattice) (t : RowOf Lattice) :
    (O.cut g s).isoN (.inr (Y + a)) (t.1, (t.2.1 + a, t.2.2)) =
      (O.cut g s).isoN (.inr Y) t := by
  classical
  simp only [StepOps.cut, Sum.elim_inr, plaquettePlace_shift, coarsePlace_shift,
    planePlaceDist_shift, h.isoN_shift']
  split_ifs <;> simp_all [not_le.mpr]

end SigmaModel.ExpTranslation



