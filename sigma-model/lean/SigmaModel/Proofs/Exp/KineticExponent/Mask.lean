module

public import SigmaModel.Proofs.Exp.KineticExponent.Geometry
public import SigmaModel.Proofs.Exp.KineticExponent.Profiles
import SigmaModel.Proofs.Loc.Near.FrozenMasks
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# The enabled masks in unassigned stencils (L1450, L1495)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem mask_from_short (T : Periods G) (q : Config G n) (e : EdgeOf G) {R u : ℝ}
    (hR : 0 < R) (hu : 0 < u)
    (hshort : ∀ f : Bond 0, bondDist (T.liftBond e) f < R * Real.log (2 / u) →
      ‖bondDiff (T.extend q) f‖ ≤ u) : T.mask R u q e = 1 := by
  unfold Periods.mask
  apply ite_eq_left
  intro f
  by_cases h : bondDist (T.liftBond e) f < R * Real.log (2 / u)
  · exact (hshort f h).trans (le_mul_of_one_le_right hu.le
      (Real.one_le_exp (div_nonneg (by unfold bondDist; positivity) hR.le)))
  · have h' : Real.log (2 / u) ≤ bondDist (T.liftBond e) f / R :=
      (le_div_iff₀ hR).2 (by rw [mul_comm]; exact le_of_not_gt h)
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h') hu.le
    rw [Real.exp_log (by positivity : 0 < 2 / u), mul_div_cancel₀ _ hu.ne'] at hm
    exact (LocSiteSums.plane_chord_le_two _ _).trans hm

variable {𝕜 : Type} [RCLike 𝕜] {G' : Type} [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem near_mono {t t' : ℝ} (h : t ≤ t') (a : Lattice) :
    X.Near s.m t a → X.Near s.m t' a := by
  rintro ⟨k, hk, ha⟩
  exact ⟨k, hk, ha.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem not_near_transfer {a b a' b' : Lattice}
    (ha : ∃ p, X.T.proj p = 0 ∧ a = a' + 2 • p)
    (hb : ∃ p, X.T.proj p = 0 ∧ b = b' + 2 • p)
    {t t' d : ℝ} (hfar : ¬ X.Near s.m t a)
    (hd : placeDist a' b' ≤ d) (ht : d + t' * X.M ≤ t * X.M) :
    ¬ X.Near s.m t' b := by
  rintro ⟨k, hk, h⟩
  apply hfar
  refine ⟨k, hk, (place_shift X.T a b _ a' b' ha hb hd).trans ?_⟩
  linarith only [h, ht]

theorem fine_unmarked {e : EdgeOf G} {t : ℝ} (ht : 0 ≤ t)
    (hfar : ¬ X.Near s.m t (X.T.bondPlace e)) : Sum.inl e ∉ s.m := by
  intro hm
  apply hfar
  refine ⟨_, hm, ?_⟩
  change X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace e) ≤ t * (X.M : ℝ)
  unfold Periods.placeDist
  refine (ciInf_le (f := fun z : {z : Lattice // X.T.proj z = 0} =>
    euclNorm (X.T.bondPlace e - X.T.bondPlace e + 2 • z.val) / 2)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le⟩
    ⟨0, map_zero _⟩).trans ?_
  simp [euclNorm, mul_nonneg ht]

theorem output_unmarked {e : EdgeOf G'} {t : ℝ} (ht : 0 ≤ t)
    (hfar : ¬ X.Near s.m t (X.g.coarsePlace (X.T'.lift e.1, e.2))) :
    Sum.inr (Sum.inr e) ∉ s.m := by
  intro hm
  apply hfar
  let a := X.g.coarsePlace (X.T'.lift e.1, e.2)
  refine ⟨_, hm, ?_⟩
  change X.T.placeDist a a ≤ t * (X.M : ℝ)
  unfold Periods.placeDist
  refine (ciInf_le (f := fun z : {z : Lattice // X.T.proj z = 0} =>
    euclNorm (a - a + 2 • z.val) / 2)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le⟩
    ⟨0, map_zero _⟩).trans ?_
  simp [euclNorm, mul_nonneg ht]

theorem fine_mask {act : Finset (EdgeOf G)} {A : G' → Option Lattice} [Fintype G]
    (hu : 0 < X.u) (hR : 0 < X.S.rStar) (hM : X.S.rStar * Real.log (2 / X.u) ≤ X.M)
    (he : X.edges s.B = Finset.univ) (ht : X.allTests s act A ≠ 0)
    (e : EdgeOf G) (hfar : ¬ X.Near s.m 5 (X.T.bondPlace e)) :
    X.T.mask X.S.rStar X.u s.q e = 1 := by
  apply mask_from_short X.T s.q e hR hu
  intro f hf
  let r : EdgeOf Lattice := (X.T.lift e.1, e.2)
  let t : EdgeOf Lattice := (toLattice f.1, f.2)
  have hd := plane_midpoint_le r t
  have hplane : toPlane (toLattice f.1) = f.1 := by rcases f.1 with ⟨x, y⟩; rfl
  have hd' : placeDist (edgePlace r) (edgePlace t) ≤ X.M := by
    have : bondDist (toPlane r.1, r.2) (toPlane t.1, t.2) =
      bondDist (X.T.liftBond e) f := by simp [r, t, Periods.liftBond, hplane]
    rw [this] at hd
    exact hd.trans (hf.le.trans hM)
  have htfar : ¬ X.Near s.m 0 (X.T.bondPlace (X.T.projEdge t)) :=
    not_near_transfer X s (a' := edgePlace r) (b' := edgePlace t)
      ⟨0, map_zero _, by simp [r, Periods.bondPlace]⟩ (fine_place_lift X.T t)
      hfar hd' (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  rw [LocNear.plane_chord]
  have hs := fine_short X s hu ht (e := X.T.projEdge t) (by rw [he]; exact mem_univ _)
    (fine_unmarked X s (t := 0) (by norm_num) htfar)
  exact hs.trans (by linarith)

theorem output_mask [Fintype G'] {R : ℝ} (hR : 0 < R) (hu : 0 < X.u')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) * (R * Real.log (2 / X.u')) ≤ X.M)
    (_hB : s.B = Finset.univ) (ht : X.IsTested s Finset.univ)
    (e : EdgeOf G') (hfar : ¬ X.Near s.m 1 (X.g.coarsePlace (X.T'.lift e.1, e.2))) :
    X.T'.mask R X.u' s.V e = 1 := by
  apply mask_from_short X.T' s.V e hR hu
  intro f hf
  let r : EdgeOf Lattice := (X.T'.lift e.1, e.2)
  let t : EdgeOf Lattice := (toLattice f.1, f.2)
  have hd := plane_midpoint_le r t
  have hplane : toPlane (toLattice f.1) = f.1 := by rcases f.1 with ⟨x, y⟩; rfl
  have hd' : placeDist (X.g.coarsePlace r) (X.g.coarsePlace t) ≤ X.M := by
    rw [coarse_distance X.g hg]
    have : bondDist (toPlane r.1, r.2) (toPlane t.1, t.2) =
      bondDist (X.T'.liftBond e) f := by simp [r, t, Periods.liftBond, hplane]
    rw [this] at hd
    exact (mul_le_mul_of_nonneg_left (hd.trans hf.le) (Nat.cast_nonneg _)).trans hM
  have htfar : ¬ X.Near s.m 0
      (X.g.coarsePlace (X.T'.lift (X.T'.projEdge t).1, (X.T'.projEdge t).2)) :=
    not_near_transfer X s (a' := X.g.coarsePlace r) (b' := X.g.coarsePlace t)
      ⟨0, map_zero _, by simp [r]⟩ (coarse_place_lift X.g X.T X.T' hc t)
      hfar hd' (by simp)
  rw [LocNear.plane_chord]
  have hn := output_unmarked X s (t := 0) (by norm_num) htfar
  have he : X.T'.projEdge t ∈ X.T'.bondsIn Finset.univ := by simp [Periods.bondsIn]
  exact le_of_not_gt (fun hh => hn ((ht _ he).2 hh))

end SigmaModel.KineticExponentIdentity
