module

public import SigmaModel.Proofs.Step.RestoreExponent.EnergyIdentity
public import SigmaModel.Proofs.Exp.KineticExponent.Root

/-! The restored masked energy summed over a finite torus (L2075–L2080, L2126). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical ChangeBoundsProof StepSymmetry KineticExponentIdentity

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private noncomputable def rootVector (V : Config Lattice n) (e f : Edge) : Amb n :=
  R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 • Periods.plane.diff V f

private theorem rootVector_abs' (hR : EnergyRows R) (V : Config Lattice n) (e : Edge) :
    Summable fun f => ‖rootVector R V e f‖ := by
  apply ((hR.rows e).mul_right 2).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro f
  rw [rootVector, norm_smul]
  exact mul_le_mul_of_nonneg_left (LocSiteSums.chord_le_two Periods.plane V f) (norm_nonneg _)

private theorem rootAnchor_star (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n) :
    rootAnchor R Y V =
      ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
        (Periods.plane.mask R.geom.rStar R.u V e * (‖∑' f, rootVector R V e f‖ ^ 2 / 2)) := by
  unfold rootAnchor
  rw [(rootAnchor_abs R hR Y V).of_norm.tsum_prod, tsum_eq_sum (s := R.star Y)]
  · apply Finset.sum_congr rfl
    intro e _
    rw [square_tsum _ (rootVector_abs' R hR V e)]
    have he (l : Edge × Edge) :
        Periods.plane.mask R.geom.rStar R.u V e * R.rootPart Y e l.1 l.2 V =
          (coarseEndWeight Periods.plane e Y *
            Periods.plane.mask R.geom.rStar R.u V e / 2) *
            inner ℝ (rootVector R V e l.1) (rootVector R V e l.2) := by
      simp only [Restoration.rootPart, rootVector, real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [he, tsum_mul_left]
    ring
  · intro e he
    have h : ¬ (e.1 = Y ∨ Periods.plane.tip e = Y) :=
      fun h => he ((star_mem R Y e).mpr h)
    push Not at h
    simp [Restoration.rootPart, coarseEndWeight, h.1, h.2]

variable {G : Type} [AddCommGroup G] (T : Periods G) (V : Config G n)

private theorem mask_periodic (e : Edge) :
    Periods.plane.mask R.geom.rStar R.u (fun x => V (T.proj x)) e =
      T.mask R.geom.rStar R.u V (T.projEdge e) := by
  let a := e.1 - T.lift (T.proj e.1)
  let E := EdgeMove.shift Periods.plane a
  let e' : Edge := (T.lift (T.proj e.1), e.2)
  have ha : T.proj a = 0 := by simp [a, T.proj_lift]
  have hE : E.edge e' = e := by
    change (T.lift (T.proj e.1) + a, e.2) = e
    congr 1
    dsimp [a]
    abel
  have hq : (fun x => V (T.proj (x + a))) = fun x => V (T.proj x) := by
    funext x
    simp [map_add, ha]
  have he := mask_move E (bondDist_shift a) R.geom.rStar R.u
    (fun x => V (T.proj x)) e'
  change Periods.plane.mask R.geom.rStar R.u (fun x => V (T.proj (x + a))) e' =
    Periods.plane.mask R.geom.rStar R.u (fun x => V (T.proj x)) (E.edge e') at he
  rw [hq, hE] at he
  exact he.symm

private theorem vector_periodic (hR : EnergyRows R) (e : Edge)
    {ε : ℕ → EdgeCoef} {c d r : ℝ} (hgeom : R.geom = StepGeometry.ofRoots c d r ε) :
    (∑' f, rootVector R (fun x => V (T.proj x)) e f) =
      R.geom.apply R.lvl (bondDiff (T.extend V)) (T.liftBond (T.projEdge e)) := by
  let a := e.1 - T.lift (T.proj e.1)
  let e' : Edge := (T.lift (T.proj e.1), e.2)
  let E := (EdgeMove.shift Periods.plane a).edge
  have ha : T.proj a = 0 := by simp [a, T.proj_lift]
  have hE : E e' = e := by
    change (T.lift (T.proj e.1) + a, e.2) = e
    congr 1
    dsimp [a]
    abel
  have hr : Summable fun f => ‖edgeKer (ε R.lvl) e' f‖ := by
    simpa [hgeom, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane] using hR.rows e'
  have hper (f : Edge) :
      rootVector R (fun x => V (T.proj x)) e (E f) =
        edgeKer (ε R.lvl) e' f • T.diff V (T.projEdge f) := by
    have hp : T.projEdge (E f) = T.projEdge f := by
      change (T.proj (f.1 + a), f.2) = (T.proj f.1, f.2)
      simp [map_add, ha]
    have hd : (E f).1 - e.1 = f.1 - e'.1 := by
      rw [← hE]
      change (f.1 + a) - (e'.1 + a) = _
      abel
    rw [rootVector, T.diff_pullback, hp, hd]
    change R.geom.edge R.lvl (toPlane (f.1 - e'.1)) e.2 f.2 • _ = _
    simp [hgeom, StepGeometry.ofRoots, edgeKer, e', LocSiteSums.toLattice_toPlane]
  rw [hgeom, apply_root T V ε c d r R.lvl (T.projEdge e) hr, ← E.tsum_eq
    (fun f => rootVector R (fun x => V (T.proj x)) e f)]
  exact tsum_congr hper

theorem energy_anchor_project (hR : EnergyRows R)
    {ε : ℕ → EdgeCoef} {c d r : ℝ} (hgeom : R.geom = StepGeometry.ofRoots c d r ε)
    (Y : G) :
    (∑ e ∈ R.star (T.lift Y), coarseEndWeight Periods.plane e (T.lift Y) *
      surrogate R.geom.c₀ R.geom.dStar R.u
        ‖Periods.plane.diff (fun x => V (T.proj x)) e‖) +
      rootAnchor R (T.lift Y) (fun x => V (T.proj x)) =
        ∑ e ∈ R.star (T.lift Y), coarseEndWeight Periods.plane e (T.lift Y) *
          (surrogate R.geom.c₀ R.geom.dStar R.u ‖T.diff V (T.projEdge e)‖ +
            T.mask R.geom.rStar R.u V (T.projEdge e) *
              (‖R.geom.apply R.lvl (bondDiff (T.extend V))
                (T.liftBond (T.projEdge e))‖ ^ 2 / 2)) := by
  rw [rootAnchor_star R hR, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [T.diff_pullback, mask_periodic R T V, vector_periodic R T V hR _ hgeom]
  ring

private theorem sum_star_project [Fintype G] (f : EdgeOf G → ℝ) :
    (∑ Y : G, ∑ e ∈ R.star (T.lift Y),
      coarseEndWeight Periods.plane e (T.lift Y) * f (T.projEdge e)) =
        ∑ e : EdgeOf G, f e := by
  simp only [star_weight_sum R]
  have h (Y : G) (μ : Fin 2) :
      T.projEdge (T.lift Y, μ) = (Y, μ) ∧
        T.projEdge (T.lift Y - unitStep μ, μ) = (Y - T.step μ, μ) := by
    simp [Periods.projEdge, map_sub, T.proj_lift, Periods.step]
  simp only [(h _ _).1, (h _ _).2]
  have hshift (μ : Fin 2) : (∑ Y : G, f (Y - T.step μ, μ)) = ∑ Y : G, f (Y, μ) := by
    simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-T.step μ))
      (fun Y => f (Y, μ))
  calc
    _ = ∑ μ : Fin 2, ∑ Y : G, (f (Y, μ) + f (Y - T.step μ, μ)) / 2 :=
      Finset.sum_comm
    _ = ∑ μ : Fin 2, ∑ Y : G, f (Y, μ) := by
      apply Finset.sum_congr rfl
      intro μ _
      rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
      ring
    _ = ∑ Y : G, ∑ μ : Fin 2, f (Y, μ) := Finset.sum_comm
    _ = _ := (Fintype.sum_prod_type f).symm

theorem energy_total [Fintype G] (hR : EnergyRows R)
    {ε : ℕ → EdgeCoef} {c d r : ℝ} (hgeom : R.geom = StepGeometry.ofRoots c d r ε)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (hQ : (ε R.lvl).IsTurnInvariant)
    (hS : R.sym = Finset.univ → (ε R.lvl).swap = ε R.lvl) :
    (∑ Y : G, ((∑' p : Finset Lattice × Finset Edge,
      Periods.plane.short R.u p.2 (fun x => V (T.proj x)) *
        R.energyRaw (T.lift Y) p.1 p.2 (fun x => V (T.proj x))) +
      ∑' P, R.energyChange (T.lift Y) P (fun x => V (T.proj x)))) =
          (T.energy R.geom R.lvl R.u V : 𝕜) := by
  have hK (e f : Edge) : R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 =
      edgeKer (ε R.lvl) e f := by simp [hgeom, StepGeometry.ofRoots, edgeKer,
        LocSiteSums.toLattice_toPlane]
  simp only [energy_anchor_sum R hR _ _ hs hK hQ hS, ← RCLike.ofReal_sum]
  congr 1
  simp_rw [energy_anchor_project R T V hR hgeom]
  unfold Periods.energy
  exact sum_star_project R T (fun e => surrogate R.geom.c₀ R.geom.dStar R.u
    ‖T.diff V e‖ + T.mask R.geom.rStar R.u V e *
      (‖R.geom.apply R.lvl (bondDiff (T.extend V)) (T.liftBond e)‖ ^ 2 / 2))

end SigmaModel.RestoreExponentProof
