module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.ArrayBounds
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Geometry
public import SigmaModel.Proofs.FieldLimit.LiftLocal.ProjectCopy

/-! FieldLiftLocal, L7999–L8012: the terminal rotation and shifted terminal rotation. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

variable {n J k : ℕ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "Hist" => TorusChain.LocHistory (rectChain T T) J n

/-- The terminal array on an arbitrary history with a fixed shift of the observation. -/
@[expose] noncomputable def terminal (hk : k ≤ J) (o : Lattice) (w : Lattice → ℝ)
    (u : Amb n) (d : (X).Grp k) (a : LiftLabel ((X).Grp k) n) (h : Hist) : ℝ :=
  (X).fieldCoarseWeight k o w a.1 * rotationSite u (h ⟨k,by omega⟩ (a.1+d) : Amb n) a.2

theorem terminal_continuous (hk : k ≤ J) (o : Lattice) (w : Lattice → ℝ)
    (u : Amb n) (d : (X).Grp k) (a : LiftLabel ((X).Grp k) n) :
    Continuous (terminal (J := J) hk o w u d a) := by
  unfold terminal
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ a.2).comp
    ((rotationSite_continuous u).comp (continuous_subtype_val.comp
      ((continuous_apply _).comp (continuous_apply (⟨k,by omega⟩ : Fin (J+1)))))))

theorem terminal_future (hk : k ≤ J) (o : Lattice) (w : Lattice → ℝ)
    (u : Amb n) (d : (X).Grp k) (a : LiftLabel ((X).Grp k) n) :
    (X).IsLocFuture k (terminal (J := J) hk o w u d a) := by
  refine ⟨(terminal_continuous hk o w u d a).measurable, ?_⟩
  intro h h' he
  unfold terminal
  rw [he (⟨k,by omega⟩ : Fin (J+1)) (by change k ≤ k; exact le_rfl)]

theorem terminal_fieldRotation (hk : k ≤ J) (o : Lattice) (w : Lattice → ℝ)
    (u : Amb n) (q : Hist) :
    (fun a => terminal hk o w u 0 a q) = (X).fieldRotation ⟨k,by omega⟩ o w u q := by
  funext a
  have h := congrArg (fun v : EuclideanSpace ℝ (Bg.RotPlane n) => v a.2)
    (fieldRotation_site X ⟨k,by omega⟩ o w u q a.1)
  exact (by simpa [liftAtSite,terminal] using h.symm)

theorem terminal_site (hk : k ≤ J) (o : Lattice) (w : Lattice → ℝ)
    (u : Amb n) (d : (X).Grp k) (q : Hist) (x : (X).Grp k) :
    liftAtSite (fun a => terminal hk o w u d a q) x =
      (X).fieldCoarseWeight k o w x • rotationSite u (q ⟨k,by omega⟩ (x+d) : Amb n) :=
  liftAtSite_rotation u ((X).fieldCoarseWeight k o w)
    (fun y => (q ⟨k,by omega⟩ (y+d) : Amb n)) x

/-- Every active terminal label is owned by one of the supported plane cells. -/
theorem terminal_support {L : ℕ} {φ : ℝ → ℝ} (hL : 0 < L) (hk : k ≤ J)
    (hc : (X).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (o : Lattice) (w : Lattice → ℝ) (u : Amb n) (d : (X).Grp k)
    (h : Hist) (a : LiftLabel ((X).Grp k) n) (y : (X).Grp 0)
    (ha : terminal hk o w u d a h ≠ 0) (hy : owner (φ := φ) (L := L) k y = a.1) :
    ∃ z, w z ≠ 0 ∧ y ∈ square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) := by
  have hw : (X).fieldCoarseWeight k o w a.1 ≠ 0 := by
    intro hz
    exact ha (by simp [terminal,hz])
  obtain ⟨z,hz⟩ : ∃ z : {z : Lattice // ((X).per k).proj (o+z) = a.1}, w z ≠ 0 := by
    by_contra! he
    exact hw (by simp [TorusChain.fieldCoarseWeight,he])
  exact ⟨z.val,hz,(owner_cell hL hc k hk (o+z.val) y).1 (hy.trans z.property.symm)⟩

/-- The supported plane cells are disjoint if the projection of their labels is injective. -/
theorem support_cells_disjoint {L : ℕ} {φ : ℝ → ℝ} (hL : 0 < L) (hk : k ≤ J)
    (hc : (X).IsCompatible (fun _ => ordinaryGrid φ L) J) (o : Lattice)
    (D : Finset Lattice) (hinj : Set.InjOn (fun z => ((X).per k).proj (o+z)) D) :
    Pairwise fun z z' : D => Disjoint
      (square (fieldCorner (T 0) (T 0) (L^k) (o+z.val)) (L^k))
      (square (fieldCorner (T 0) (T 0) (L^k) (o+z'.val)) (L^k)) := by
  intro z z' hne
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  exact hne (Subtype.ext (hinj z.property z'.property
    (((owner_cell hL hc k hk _ y).2 hy).symm.trans ((owner_cell hL hc k hk _ y).2 hy'))))

/-- The selected terminal rotation has the spatial and neighboring-copy bounds
given by the corresponding observed-spin chord and folded weight bounds. -/
theorem terminal_norms {μ : Measure Hist} [IsProbabilityMeasure μ]
    (hk : k ≤ J) (p : ℝ) (hp : 1 ≤ p) (o : Lattice) (w : Lattice → ℝ)
    (u : Amb n) (hu : ‖u‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hch : ∀ (x : (X).Grp k) (i : Fin 2),
      eLpNorm (fun q : Hist => (q ⟨k,by omega⟩ (x+((X).per k).step i) : Amb n) -
        q ⟨k,by omega⟩ x) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    let W := (X).fieldCoarseWeight k o w
    let A := terminal (T := T) hk o w u 0
    let A' := terminal (T := T) hk o w u (((X).per k).step 0)
    let D := 2 * Real.sqrt (Fintype.card (Bg.RotPlane n))
    Bg.MixedNorm.squareNorm μ p
      (liftSpatialGrad ((X).per k).step (fun x h => liftAtSite (fun a => A a h) x)) ≤
      D * (Real.sqrt (∑ e : EdgeOf ((X).Grp k),
        (W (e.1+((X).per k).step e.2)-W e.1)^2) +
        C * (Real.sqrt 2 * Real.sqrt (∑ x, W x^2))) ∧
    Bg.MixedNorm.squareNorm μ p (fun x h => liftAtSite (fun a => A a h-A' a h) x) ≤
      D * (C * Real.sqrt (∑ x, W x^2)) := by
  intro W A A' D
  let v (x : (X).Grp k) (q : Hist) : Amb n := q ⟨k,by omega⟩ x
  have hv (x : (X).Grp k) : MemLp (v x) (ENNReal.ofReal p) μ :=
    (continuous_subtype_val.comp ((continuous_apply x).comp
      (continuous_apply (⟨k,by omega⟩ : Fin (J+1))))).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hb x (q : Hist) : ‖v x q‖ ≤ 1 :=
    (mem_sphere_zero_iff_norm.mp (q ⟨k,by omega⟩ x).property).le
  have hch' (x : (X).Grp k) (i : Fin 2) :
      lpNorm (v (x+((X).per k).step i)-v x) (ENNReal.ofReal p) μ ≤ C := by
    rw [← ENNReal.toReal_ofReal hC]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hch x i)
  have h₁ := rotation_gradient_bound p hp u hu W ((X).per k).step v hv hb C hC hch'
  have h₂ := rotation_neighbor_bound p hp u hu W (((X).per k).step 0) v hv hb C hC
    (fun x => by rw [← lpNorm_neg, neg_sub]; exact hch' x 0)
  have he : (fun x h => liftAtSite (fun a => A a h) x) =
      fun x h => W x • rotationSite u (v x h) := by
    funext x h
    simpa only [A,W,v,add_zero] using terminal_site hk o w u 0 h x
  have he' : (fun x h => liftAtSite (fun a => A a h-A' a h) x) =
      fun x h => W x • rotationSite u (v x h) -
        W x • rotationSite u (v (x+((X).per k).step 0) h) := by
    funext x h
    apply PiLp.ext
    intro τ
    simp [liftAtSite,A,A',terminal,v,W]
  rw [he,he']
  exact ⟨h₁,h₂⟩

end SigmaModel.FieldLiftLocalAux
