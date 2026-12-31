module

public import SigmaModel.Proofs.Drift.TorusMatch.LocalCovariance
public import SigmaModel.Proofs.Step.WindowTail.Coefficients
import SigmaModel.Proofs.Exp.LocalTerms.Geometry
import SigmaModel.Proofs.Step.FormalBounds.KernelBounds
import SigmaModel.Proofs.Step.WindowTail.Geometry
import SigmaModel.Proofs.Obs.TorusStep.Grid
import all SigmaModel.Proofs.Step.Symmetry.Bounds

/-!
# Matched leg windows on the plane and on the quotient, L2238–L2240

The retained second origins have radius R. Outputs have radius 2R and
fine noise sites have radius (L+1)R about the lifted block base.
The window buffer holds in both geometries.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus FormalBoundsEstimates
open scoped Matrix

private theorem plane_ball_iff (y x : Lattice) (R : ℝ) :
    x ∈ planeBall y R ↔ Periods.plane.dist y x ≤ R := by
  rw [StepSymmetry.plane_dist]
  exact ExpLocalTerms.mem_ball_iff y x R

/-- A finite quotient ball is the projection of the corresponding plane
ball about any lift of its centre. -/
theorem image_ball_iff {G : Type} [AddCommGroup G] (T : Periods G)
    (y : Lattice) (x : G) (R : ℝ) :
    x ∈ (planeBall y R).image T.proj ↔ T.dist (T.proj y) x ≤ R := by
  constructor
  · rintro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    apply (ObsEnergy.dist_le T (z := z-y) (by rw [map_sub])).trans
    exact (ExpLocalTerms.mem_ball_iff y z R).mp hz
  · intro h
    obtain ⟨z,hz,hd⟩ := ObsTorus.exists_shortest T (T.proj y) x
    refine Finset.mem_image.mpr ⟨y+z, ?_, ?_⟩
    · apply (ExpLocalTerms.mem_ball_iff _ _ _).mpr
      rw [show y+z-y = z by abel, hd]
      exact h
    · rw [map_add, hz]
      abel

/-- Map the external sites and noise sites of every leg independently. -/
def projectLeg {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (T : Periods X) (U : Periods Y) : Leg Lattice Lattice → Leg X Y
  | .pole => .pole
  | .out y => .out (U.proj y)
  | .noise x => .noise (T.proj x)

noncomputable def windowLegs (g : StepGrid) (y : Lattice) (R : ℝ) :
    Finset (Leg Lattice Lattice) :=
  {Leg.pole} ∪ (planeBall y (2*R)).image Leg.out ∪
    (planeBall (g.mat *ᵥ y) ((g.side+1)*R)).image Leg.noise

private theorem window_out_mem (g : StepGrid) (y z : Lattice) (R : ℝ) :
    Leg.out z ∈ windowLegs g y R ↔ z ∈ planeBall y (2*R) := by
  simp [windowLegs]

private theorem window_noise_mem (g : StepGrid) (y x : Lattice) (R : ℝ) :
    Leg.noise x ∈ windowLegs g y R ↔ x ∈ planeBall (g.mat *ᵥ y) ((g.side+1)*R) := by
  simp [windowLegs]

private theorem base_plane (g : StepGrid) (y : Lattice) :
    Periods.plane.blockBase g Periods.plane y = g.mat *ᵥ y := by
  simp [Periods.blockBase, Periods.siteOf, Periods.plane]

/-- The prescribed leg and origin windows have the required plane buffer. -/
theorem plane_window_buffer (I : FormalInput Lattice Lattice)
    (hg : I.grid.IsLawful) (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (y : Lattice) {R : ℝ} (hR : 0 ≤ R) :
    WindowTail.WindowBuffer I y R (windowLegs I.grid y R) (planeBall y R) := by
  refine ⟨hR, fun z hz => ⟨(plane_ball_iff y z R).mpr (by simpa [hc] using hz),?_⟩⟩
  intro a ha
  cases a with
  | pole => exact (ha (by simp [windowLegs])).elim
  | out w =>
    have hw : 2*R < Periods.plane.dist y w :=
      lt_of_not_ge (fun h => ha ((window_out_mem _ _ _ _).mpr ((plane_ball_iff _ _ _).mpr h)))
    have ht := ObsEnergy.dist_triangle Periods.plane y z w
    rw [hc] at hz
    simp only [legDistance,hc]
    linarith
  | noise x =>
    have hx : (I.grid.side+1)*R <
      Periods.plane.dist (I.grid.mat *ᵥ y) x :=
      lt_of_not_ge (fun h => ha ((window_noise_mem _ _ _ _).mpr
        ((plane_ball_iff _ _ _).mpr h)))
    have hTU : I.fine.IsCoarse I.grid I.coarse := by
      rw [hf,hc]
      exact WindowTail.plane_coarse _
    have hb := base_dist_upper I hg hTU y z
    have ht := ObsEnergy.dist_triangle Periods.plane
      (I.grid.mat *ᵥ y) (I.grid.mat *ᵥ z) x
    rw [hf,hc,base_plane,base_plane] at hb
    rw [hc] at hz
    have hside := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg I.grid.side)
    simp only [legDistance,hf,hc,base_plane]
    linarith

/-- On the compatible quotient, short origins and missing leg sites
satisfy the same buffer after projection. -/
theorem quotient_window_buffer {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (I : FormalInput X Y) (hg : I.grid.IsLawful) (hTU : I.fine.IsCoarse I.grid I.coarse)
    (y : Lattice) {R : ℝ} (hR : 0 ≤ R) :
    WindowTail.WindowBuffer I (I.coarse.proj y) R
      ((windowLegs I.grid y R).image (projectLeg I.fine I.coarse))
      ((planeBall y R).image I.coarse.proj) := by
  refine ⟨hR, fun z hz => ⟨(image_ball_iff _ _ _ _).mpr hz,?_⟩⟩
  intro a ha
  cases a with
  | pole =>
    exact (ha (Finset.mem_image.mpr ⟨.pole, by simp [windowLegs], rfl⟩)).elim
  | out w =>
    have hw : 2*R < I.coarse.dist (I.coarse.proj y) w := by
      by_contra! hh
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp
        ((image_ball_iff I.coarse y w (2*R)).mpr hh)
      exact ha (Finset.mem_image.mpr ⟨.out p,(window_out_mem _ _ _ _).mpr hp,
        congrArg Leg.out he⟩)
    have ht := ObsEnergy.dist_triangle I.coarse (I.coarse.proj y) z w
    simp only [legDistance]
    linarith
  | noise x =>
    have hbase : I.fine.blockBase I.grid I.coarse (I.coarse.proj y) =
      I.fine.proj (I.grid.mat *ᵥ y) :=
      ObsTorus.base_project hTU y
    have hx : (I.grid.side+1)*R <
        I.fine.dist (I.fine.blockBase I.grid I.coarse (I.coarse.proj y)) x := by
      rw [hbase]
      by_contra! hh
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp
        ((image_ball_iff I.fine (I.grid.mat *ᵥ y) x ((I.grid.side+1)*R)).mpr hh)
      exact ha (Finset.mem_image.mpr ⟨.noise p,(window_noise_mem _ _ _ _).mpr hp,
        congrArg Leg.noise he⟩)
    have hb := base_dist_upper I hg hTU (I.coarse.proj y) z
    have ht := ObsEnergy.dist_triangle I.fine
      (I.fine.blockBase I.grid I.coarse (I.coarse.proj y))
      (I.fine.blockBase I.grid I.coarse z) x
    have hside := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg I.grid.side)
    simp only [legDistance]
    linarith

/-- A radius-R plane ball injects into a square period of side greater
than twice the radius. -/
theorem ball_proj_injective (s : ℕ) [NeZero s] (y : Lattice) (R : ℝ)
    (hs : 2*R < s) :
    Function.Injective (fun x : planeBall y R => (Periods.square s s).proj x.val) := by
  intro x z hz
  apply Subtype.ext
  apply short_set_injective s (planeBall y R : Set Lattice) ?_ x.property z.property hz
  intro a ha b hb
  have h₁ := (plane_ball_iff y a R).mp ha
  have h₂ := (plane_ball_iff y b R).mp hb
  have ht := ObsEnergy.dist_triangle Periods.plane a y b
  rw [ObsEnergy.dist_symm Periods.plane a y] at ht
  linarith

/-- A local covariance matrix has identical entries on the common
noise carrier and its projected carrier. -/
theorem ball_covariance_fold {Γ : Type} [AddGroup Γ] {s : ℕ} [NeZero s]
    {P : PeriodQuotient Γ Lattice (Site s s)}
    {C : Lattice → Lattice → ℝ} {B : Site s s → Site s s → ℝ}
    (h : KernelFoldData P P C B) (hP : P.proj = (Periods.square s s).proj)
    {r R : ℝ} (hC : KernelRange Periods.plane id id r C)
    (y : Lattice) (hs : 2*R+r < s) :
    ∀ x z : planeBall y R, B (P.proj x.val) (P.proj z.val) = C x z := by
  intro x z
  apply local_entry_fold h hP hC
  have hx := (plane_ball_iff y x R).mp x.property
  have hz := (plane_ball_iff y z R).mp z.property
  have ht := ObsEnergy.dist_triangle Periods.plane x.val y z.val
  rw [ObsEnergy.dist_symm Periods.plane x.val y] at ht
  linarith

end SigmaModel.DriftTorusMatch
