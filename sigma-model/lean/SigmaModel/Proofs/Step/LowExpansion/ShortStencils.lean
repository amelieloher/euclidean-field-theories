module

public import SigmaModel.Proofs.Step.LowExpansion.FiniteRows
public import SigmaModel.Proofs.Obs.FreeStep.Grid
public import SigmaModel.Proofs.Obs.Energy.Geometry
public import SigmaModel.Proofs.Obs.Fold.BlockSupport
public import SigmaModel.Proofs.Exp.ReferenceWindows.Geometry
public import SigmaModel.Proofs.Step.FormalContraction.Adapted
public import SigmaModel.Proofs.Obs.Window.Finite
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Defs.Step.Restore

/-! Finite supports of the plane short kernels and their transposes (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical Matrix
open scoped Matrix

private theorem edge_tag_inj : Function.Injective
    (fun e : EdgeOf Lattice => (edgePlace e, e.2)) := by
  intro e f h
  change (edgePlace e, e.2) = (edgePlace f, f.2) at h
  have htag := congrArg (fun p : Lattice × Fin 2 => p.2) h
  change e.2 = f.2 at htag
  have hp : edgePlace e = edgePlace f := congrArg Prod.fst h
  apply Prod.ext
  swap
  · exact htag
  funext i
  have hi := congrFun hp i
  simp only [edgePlace, htag] at hi
  linarith

private theorem coarse_tag_inj {g : StepGrid} (hg : g.IsLawful) :
    Function.Injective (fun e : EdgeOf Lattice => (g.coarsePlace e, e.2)) := by
  intro e f h
  change (g.coarsePlace e, e.2) = (g.coarsePlace f, f.2) at h
  have htag := congrArg (fun p : Lattice × Fin 2 => p.2) h
  have hp : g.coarsePlace e = g.coarsePlace f := congrArg Prod.fst h
  apply edge_tag_inj
  change (edgePlace e, e.2) = (edgePlace f, f.2)
  apply Prod.ext
  swap
  · exact htag
  apply Matrix.mulVec_injective_of_det_ne_zero (FreeStep.grid_det_ne hg)
  exact add_left_cancel hp

private theorem block_place_inj {g : StepGrid} (hg : g.IsLawful) :
    Function.Injective g.blockPlace := by
  intro x y h
  apply Matrix.mulVec_injective_of_det_ne_zero (FreeStep.grid_det_ne hg)
  funext i
  have hi := congrFun h i
  simp only [StepGrid.blockPlace] at hi
  linarith

private theorem plaquette_place_inj {g : StepGrid} (hg : g.IsLawful) :
    Function.Injective g.plaquettePlace := by
  intro x y h
  have he := Matrix.mulVec_injective_of_det_ne_zero (FreeStep.grid_det_ne hg)
    (add_left_cancel (congrArg id h :
      g.twiceCentre + g.mat *ᵥ (fun i => 2 * x i + 1) =
        g.twiceCentre + g.mat *ᵥ (fun i => 2 * y i + 1)))
  funext i
  have hi := congrFun he i
  linarith

private theorem row_tag_inj {p : EdgeOf Lattice → Lattice}
    (hp : Function.Injective fun e => (p e, e.2)) :
    Function.Injective (fun r : RowOf Lattice => (p r.2, (r.1, r.2.2))) := by
  intro r s h
  have htag : (r.1, r.2.2) = (s.1, s.2.2) := congrArg Prod.snd h
  have hp' : p r.2 = p s.2 := congrArg Prod.fst h
  have he : r.2.2 = s.2.2 := congrArg (fun p : Fin 2 × Fin 2 => p.2) htag
  have hfirst : r.1 = s.1 := congrArg (fun p : Fin 2 × Fin 2 => p.1) htag
  apply Prod.ext hfirst
  apply hp
  change (p r.2, r.2.2) = (p s.2, s.2.2)
  apply Prod.ext
  · exact hp'
  · exact he

private theorem sum_tag_inj {p : EdgeOf Lattice → Lattice} {q : Lattice → Lattice}
    (hp : Function.Injective fun e => (p e, e.2)) (hq : Function.Injective q) :
    Function.Injective (fun r : RowOf Lattice ⊕ Lattice =>
      (r.elim (fun a => p a.2) q,
        r.elim (fun a => Sum.inl (a.1, a.2.2)) (fun _ => Sum.inr ()))) := by
  intro r s h
  cases r with
  | inl r =>
    cases s with
    | inl s =>
      apply congrArg Sum.inl
      apply row_tag_inj hp
      have hp' : p r.2 = p s.2 := congrArg Prod.fst h
      have ht' : (r.1, r.2.2) = (s.1, s.2.2) := Sum.inl.inj (congrArg Prod.snd h)
      exact Prod.ext hp' ht'
    | inr s => exact (Sum.inl_ne_inr (congrArg Prod.snd h)).elim
  | inr r =>
    cases s with
    | inl s => exact (Sum.inr_ne_inl (congrArg Prod.snd h)).elim
    | inr s => exact congrArg Sum.inr (hq (congrArg Prod.fst h))

private theorem dist_comm (x y : Lattice) : placeDist x y = placeDist y x := by
  unfold placeDist
  rw [← ObsTorus.euclNorm_neg (x - y), neg_sub]

/-- Finite rows of a truncated kernel also hold in the transpose direction. -/
theorem finite_cut_cols {A B T : Type} [Finite T] (K : A → B → ℝ)
    (p : A → Lattice) (q : B → Lattice) (tag : A → T)
    (hinj : Function.Injective fun a => (p a, tag a)) (s : ℝ) :
    FiniteKernelRows (kerT (fun a b => if placeDist (p a) (q b) ≤ s then K a b else 0)) := by
  have h := finite_cut_rows (kerT K) q p tag hinj s
  have he : kerT (fun a b => if placeDist (p a) (q b) ≤ s then K a b else 0) =
      fun b a => if placeDist (q b) (p a) ≤ s then K a b else 0 := by
    funext b a
    rw [kerT, dist_comm (p a) (q b)]
  rw [he]
  exact h

/-- Finiteness of both directions of the root and isometry cuts. -/
structure CutStencilData (O : StepOps Lattice Lattice) : Prop where
  root : FiniteKernelRows O.root
  rootT : FiniteKernelRows (kerT O.root)
  root' : FiniteKernelRows O.root'
  root'T : FiniteKernelRows (kerT O.root')
  isoM : FiniteKernelRows O.isoM
  isoMT : FiniteKernelRows (kerT O.isoM)
  isoN : FiniteKernelRows O.isoN
  isoNT : FiniteKernelRows (kerT O.isoN)

theorem cut_stencils (O : StepOps Lattice Lattice) (g : StepGrid) (hg : g.IsLawful) (s : ℝ) :
    CutStencilData (O.cut g s) := by
  let p : RowOf Lattice ⊕ Lattice → Lattice := Sum.elim
    (fun r => edgePlace r.2) g.blockPlace
  let q : RowOf Lattice ⊕ Lattice → Lattice := Sum.elim
    (fun r => g.coarsePlace r.2) g.plaquettePlace
  let r : RowOf Lattice → Lattice := fun r => g.coarsePlace r.2
  let rt : RowOf Lattice → Fin 2 × Fin 2 := fun r => (r.1,r.2.2)
  let st : RowOf Lattice ⊕ Lattice → (Fin 2 × Fin 2) ⊕ Unit :=
    Sum.elim (fun r => Sum.inl (rt r)) (fun _ => Sum.inr ())
  have hr : Function.Injective fun a => (r a, rt a) := row_tag_inj (coarse_tag_inj hg)
  have hp : Function.Injective fun a => (p a, st a) :=
    sum_tag_inj edge_tag_inj (block_place_inj hg)
  have hq : Function.Injective fun a => (q a, st a) :=
    sum_tag_inj (coarse_tag_inj hg) (plaquette_place_inj hg)
  exact ⟨finite_cut_rows O.root edgePlace edgePlace Prod.snd edge_tag_inj s,
    finite_cut_cols O.root edgePlace edgePlace Prod.snd edge_tag_inj s,
    finite_cut_rows O.root' g.coarsePlace g.coarsePlace Prod.snd (coarse_tag_inj hg) s,
    finite_cut_cols O.root' g.coarsePlace g.coarsePlace Prod.snd (coarse_tag_inj hg) s,
    finite_cut_rows O.isoM p r rt hr s, finite_cut_cols O.isoM p r st hp s,
    finite_cut_rows O.isoN q r rt hr s, finite_cut_cols O.isoN q r st hq s⟩

theorem grad_stencils (s : Fin 2 → Lattice) :
    FiniteKernelRows (gradKer s) ∧ FiniteKernelRows (kerT (gradKer s)) := by
  constructor
  · intro e
    apply ({e.1, e.1 + s e.2} : Finset Lattice).finite_toSet.subset
    intro x hx
    rcases ObsEnergy.gradKer_ne_zero hx with he | he
    · simp [he]
    · simp [he]
  · intro x
    let S := (Finset.univ : Finset (Fin 2)).biUnion fun i => {(x, i), (x - s i, i)}
    apply S.finite_toSet.subset
    intro e he
    refine Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_univ _, ?_⟩
    rcases ObsEnergy.gradKer_ne_zero he with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h.symm rfl))
    · have h' : e.1 = x - s e.2 := eq_sub_of_add_eq h.symm
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext h' rfl))

theorem row_stencils (s : Fin 2 → Lattice) (c₀ : ℝ)
    (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) (hK : FiniteKernelRows K)
    (hKT : FiniteKernelRows (kerT K)) :
    FiniteKernelRows (rowKer s c₀ K) ∧ FiniteKernelRows (kerT (rowKer s c₀ K)) := by
  have hg := grad_stencils s
  have hh := hK.mul hg.1
  have ht : FiniteKernelRows (kerT (kerMul K (gradKer s))) := by
    have he : kerT (kerMul K (gradKer s)) = kerMul (kerT (gradKer s)) (kerT K) := by
      funext x e
      exact tsum_congr fun f => mul_comm _ _
    rw [he]
    exact hg.2.mul hKT
  constructor
  · intro r
    by_cases hr : r.1 = 0
    · apply (hg.1 r.2).subset
      intro x hx
      change rowKer s c₀ K r x ≠ 0 at hx
      simp only [rowKer, hr, ite_true] at hx
      exact right_ne_zero_of_mul hx
    · simpa only [rowKer, hr, ite_false] using hh r.2
  · intro x
    let U := (Finset.univ : Finset (Fin 2)) ×ˢ ((hg.2 x).union (ht x)).toFinset
    apply U.finite_toSet.subset
    intro r hr
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    apply (Set.Finite.mem_toFinset ((hg.2 x).union (ht x))).mpr
    change rowKer s c₀ K r x ≠ 0 at hr
    by_cases he : r.1 = 0
    · simp only [rowKer, he, ite_true] at hr
      exact Or.inl (right_ne_zero_of_mul hr)
    · simp only [rowKer, he, ite_false] at hr
      exact Or.inr hr

theorem avg_stencils {g : StepGrid} (hg : g.IsLawful) :
    FiniteKernelRows g.avg ∧ FiniteKernelRows (kerT g.avg) := by
  constructor
  · intro Y
    apply (g.block.image (fun x => x + g.mat *ᵥ Y)).finite_toSet.subset
    intro x hx
    have hi : g.index x = Y := by
      by_contra hn
      exact hx (ObsFold.avg_eq_zero_of_index_ne hg hn)
    refine Finset.mem_image.mpr ⟨x - g.mat *ᵥ Y, ?_, by abel⟩
    rw [← hi]
    exact ExpReferenceWindows.offset_mem_block hg x
  · intro x
    apply (Set.finite_singleton (g.index x)).subset
    intro Y hY
    by_contra hn
    exact hY (ObsFold.avg_eq_zero_of_index_ne hg (Ne.symm hn))

/-- A window covariance row is supported inside the same distance radius. -/
theorem short_cov_stencils (X : StepData) :
    FiniteKernelRows X.shortO.cov := by
  intro x
  apply (planeBall x X.range).finite_toSet.subset
  intro y hy
  apply (Tools.mem_plane_ball x y _).mpr
  by_contra! h
  have hxy : (X.range : ℝ) < Periods.plane.dist x y := by
    simpa only [FormalContraction.plane_dist_eq] using h
  have hyx : (X.range : ℝ) < Periods.plane.dist y x := by
    rw [Tools.dist_symm]
    exact hxy
  unfold StepData.shortO at hy
  change windowCov _ _ _ _ _ x y ≠ 0 at hy
  apply hy
  unfold windowCov windowInv
  simp [window, not_le.mpr hxy, not_le.mpr hyx]

end SigmaModel.LowExpansionAux

