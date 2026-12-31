module

public import SigmaModel.Proofs.Exp.Translation.RegionGeometry
public import SigmaModel.Proofs.Exp.ReferenceWindows.ReferenceDiagonal
public import SigmaModel.Proofs.Exp.Translation.WindowReindex
public import SigmaModel.Proofs.Step.RestoreExponent.EnergyGeometry

/-! Translation of the selected kernels and spin readouts (L1237–L1241, L1313–L1333, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

/-- The algebraic prerequisites of the translation of a step. -/
structure TranslationData (D : StepData) : Prop where
  grid : D.g.IsLawful
  root : ∃ ε, D.O.root = edgeKer ε
  root' : ∃ ε, D.O.root' = edgeKer ε
  avg : D.O.avg = D.g.avg
  covariant : D.O.IsCovariant D.g
  exact : D.O.IsExact unitStep unitStep D.S.c₀

theorem TranslationData.of_regular {D : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (h : D.IsRegular Cl n L σ a W Kc P H k) : TranslationData D := by
  obtain ⟨ε, κ, C, hS, hO, _⟩ := h.kernels
  have he : D.O.IsExact unitStep unitStep D.S.c₀ := by rw [hS]; exact hO.exact
  exact ⟨hO.grid.lawful, ⟨_, hO.step.2.2.2.1⟩, ⟨_, hO.step.2.2.2.2⟩,
    hO.step.2.2.1, hO.covariant, he⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K

theorem ker_plane : (X).ker = D.cutO := fold_plane _

theorem kerRoot_shift (h : TranslationData D) (a : Lattice) (e f : EdgeOf Lattice) :
    (X).ker.root (edgeShift (D.g.mat *ᵥ a) e) (edgeShift (D.g.mat *ᵥ a) f) =
      (X).ker.root e f := by
  rw [ker_plane]
  obtain ⟨ε, hε⟩ := h.root
  exact cutRoot_shift hε _ e f

theorem kerRoot'_shift (h : TranslationData D) (a : Lattice) (e f : EdgeOf Lattice) :
    (X).ker.root' (edgeShift a e) (edgeShift a f) = (X).ker.root' e f := by
  rw [ker_plane]
  obtain ⟨ε, hε⟩ := h.root'
  exact cutRoot'_shift hε a e f

theorem kerAvg_shift (h : TranslationData D) (a Y x : Lattice) :
    (X).ker.avg (Y + a) (x + D.g.mat *ᵥ a) = (X).ker.avg Y x := by
  rw [ker_plane]
  change D.O.avg (Y + a) (x + D.g.mat *ᵥ a) = D.O.avg Y x
  simp [h.avg, StepGrid.avg, Matrix.mulVec_add]

theorem kerIsoM_shift (h : TranslationData D) (a : Lattice)
    (r : RowOf Lattice ⊕ Lattice) (t : RowOf Lattice) :
    (X).ker.isoM (affineEquiv D.g a r) (rowEquiv a t) = (X).ker.isoM r t := by
  rw [ker_plane]
  cases r with
  | inl r => exact cutIsoM_fine_shift h.covariant a r t
  | inr Y =>
    obtain ⟨ε, hε⟩ := h.root'
    exact cutIsoM_coarse_shift h.exact hε a Y t

theorem kerIsoN_shift (h : TranslationData D) (a : Lattice)
    (r : RowOf Lattice ⊕ Lattice) (t : RowOf Lattice) :
    (X).ker.isoN (Equiv.sumCongr (rowEquiv a) (Equiv.addRight a) r) (rowEquiv a t) =
      (X).ker.isoN r t := by
  rw [ker_plane]
  cases r with
  | inl r =>
    change (D.O.cut D.g (cutRange D.M)).isoN
      (.inl (r.1, (r.2.1 + a, r.2.2))) (t.1, (t.2.1 + a, t.2.2)) = _
    exact cutIsoN_edge_shift h.covariant a r t
  | inr Y => exact cutIsoN_plaquette_shift h.covariant a Y t

theorem rowK_shift (h : TranslationData D) (a : Lattice)
    (r : RowOf Lattice ⊕ Lattice) (x : Lattice) :
    (X).rowK (affineEquiv D.g a r) (x + D.g.mat *ᵥ a) = (X).rowK r x := by
  cases r with
  | inl r =>
    change rowKer unitStep D.S.c₀ (X).ker.root _ _ =
      rowKer unitStep D.S.c₀ (X).ker.root r x
    rw [ker_plane]
    obtain ⟨ε, hε⟩ := h.root
    exact rowKer_shift (cutRoot_shift hε) D.S.c₀ _ r x
  | inr Y => exact congrArg Neg.neg (kerAvg_shift (F := F) (K := K) h a Y x)

theorem prec_shift (h : TranslationData D) (a x y : Lattice) :
    (X).prec (x + D.g.mat *ᵥ a) (y + D.g.mat *ᵥ a) = (X).prec x y := by
  unfold StepOn.prec
  rw [ker_plane]
  obtain ⟨ε, hε⟩ := h.root
  exact ExpReferenceWindows.cut_gram_translate hε h.avg a x y

theorem nuFree_shift (h : TranslationData D) (a x : Lattice) :
    D.nuFree n (x + D.g.mat *ᵥ a) = D.nuFree n x := by
  obtain ⟨ε, hε⟩ := h.root
  exact ExpReferenceWindows.nuFree_translate D n hε h.avg a x

theorem covK_shift (h : TranslationData D) (a : Lattice) (B : Finset Lattice)
    (m : Finset (Mark Lattice Lattice)) (x y : Lattice) (v : ℝ) :
    @windowCov Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
      ((X).free (B.image (siteShift a)) (m.image (markEquiv D.g a))) D.range v
        (x + D.g.mat *ᵥ a) (y + D.g.mat *ᵥ a) =
      @windowCov Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist ((X).free B m)
        D.range v x y := by
  rw [free_shift, siteShift_image_map]
  exact @windowCov_reindex Lattice (Classical.decEq Lattice) _ _ _ _ _ (Equiv.addRight
    (D.g.mat *ᵥ a))
    (prec_shift (F := F) (K := K) h a) (fun x y => by simp [ExpReferenceWindows.plane_dist]) x y

theorem nu_shift (h : TranslationData D) (a : Lattice) (B : Finset Lattice)
    (m : Finset (Mark Lattice Lattice)) (x : Lattice) :
    (X).nu (B.image (siteShift a)) (m.image (markEquiv D.g a)) (x + D.g.mat *ᵥ a) =
      (X).nu B m x := by
  unfold StepOn.nu
  rw [free_shift, siteShift_image_map]
  have hw := @windowLog_reindex Lattice (Classical.decEq Lattice)
    (X).prec Periods.plane.dist ((X).free B m)
    D.range (Equiv.addRight (D.g.mat *ᵥ a)) (prec_shift (F := F) (K := K) h a)
    (fun x y => by simp [ExpReferenceWindows.plane_dist]) x
  rw [show (X).T = Periods.plane from rfl, show (X).range = D.range from rfl]
  rw [show x + D.g.mat *ᵥ a = (Equiv.addRight (D.g.mat *ᵥ a)) x from rfl, hw]

theorem parent_shift (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
    (x : Lattice) :
    (X).parent (shiftState D.g a s).V (x + D.g.mat *ᵥ a) = (X).parent s.V x := by
  unfold StepOn.parent
  rw [show (X).T.blockOf D.g (X).T' (x + D.g.mat *ᵥ a) =
    (X).T.blockOf D.g (X).T' x + a from blockOf_shift h.grid a x]
  exact stateV_shift a s _

theorem coord_shift (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
    (x : Lattice) :
    (X).coord (shiftState D.g a s).V (shiftState D.g a s).q (x + D.g.mat *ᵥ a) =
      (X).coord s.V s.q x := by
  simp only [StepOn.coord, parent_shift (F := F) (K := K) h a s, stateq_shift]

theorem turnSq_shift (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
    (x : Lattice) :
    (X).turnSq (shiftState D.g a s).V (shiftState D.g a s).q (x + D.g.mat *ᵥ a) =
      (X).turnSq s.V s.q x := by
  simp only [StepOn.turnSq, parent_shift (F := F) (K := K) h a s, stateq_shift]

theorem chosen_shift (a : Lattice) (s : StepState n Lattice Lattice)
    (A : Lattice → Option Lattice) (Y : Lattice) :
    (X).chosen (fun y => A (y - a)) (shiftState D.g a s).q (Y + a) =
      (X).chosen A s.q Y := by
  unfold StepOn.chosen
  simp only [add_sub_cancel_right]
  cases A Y <;> simp only [siteOf_shift, stateq_shift]

theorem mask_shift (a : Lattice) (q : Config Lattice n) (e : EdgeOf Lattice) (R u : ℝ) :
    Periods.plane.mask R u (fun x => q (x - a)) (edgeShift a e) =
      Periods.plane.mask R u q e := by
  have h := RestoreExponentProof.mask_move (StepSymmetry.EdgeMove.shift Periods.plane (-a))
    (RestoreExponentProof.bondDist_shift (-a)) R u q (edgeShift a e)
  simpa [StepSymmetry.EdgeMove.shift, edgeShift, sub_eq_add_neg] using h

end SigmaModel.ExpTranslation
