module

public import SigmaModel.Defs.Spin.Action
public import SigmaModel.Proofs.Loc.Near.PolygonGeometry
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Patch support of the explicit action for SpinActionSmoothing

The kinetic and compensated polynomial terms retained at L3267 fit inside
the window of radius sigma to the sixth power. The rotation of a polygon uses
this repository's Obs/Classes/PolyTerms.lean.
-/

public section

namespace SigmaModel.SpinSmoothing

open LocNear LocSiteSums

private theorem patch_of_euclNorm {σ : ℝ} {z : Lattice} (hz : euclNorm z ≤ σ ^ 6) :
    z ∈ spinActionPatch σ 0 := by
  simp only [spinActionPatch, spinWindow, Fintype.mem_piFinset, Finset.mem_Icc,
    Pi.zero_apply, zero_sub, zero_add]
  intro j
  have hj := (ObsTorus.coord_abs_le z j).trans (hz.trans (Nat.le_ceil _))
  exact_mod_cast abs_le.mp hj

private theorem patch_of_stepNorm {σ : ℝ} {z : Lattice} (hz : (stepNorm z : ℝ) ≤ σ ^ 6) :
    z ∈ spinActionPatch σ 0 :=
  patch_of_euclNorm ((ObsLoads.euclNorm_le_stepNorm z).trans hz)

theorem polyLength_eq {k : ℕ} (d : Fin k → Site 0 0 × Site 0 0) :
    polyLength d = ∑ j, (euclNorm (toLattice (d j).1) + euclNorm (toLattice (d j).2)) := by
  rfl

private theorem poly_sites_bound {k : ℕ} {d : Fin k → Site 0 0 × Site 0 0} {σ : ℝ}
    (hσ : 3 ≤ σ) (hd : polyLength d ≤ σ ^ 5) :
    (∀ j g, toLattice (sqMap g (d j).1) ∈ spinActionPatch σ 0 ∧
      toLattice (sqMap g (d j).2) ∈ spinActionPatch σ 0) ∧
    ∀ i : Fin 2, toLattice (step 0 0 i) ∈ spinActionPatch σ 0 ∧
      toLattice (-step 0 0 i) ∈ spinActionPatch σ 0 := by
  have hσ₀ : 0 ≤ σ := by linarith
  have hpow : 1 ≤ σ ^ 5 := one_le_pow₀ (by linarith)
  have hR : (polyRadius d : ℝ) ≤ σ ^ 6 + 1 := by
    apply (poly_radius_length d).trans
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hσ (pow_nonneg hσ₀ 5)]
  have hK (z : Lattice) (hz : stepNorm z + 1 ≤ polyRadius d) : z ∈ spinActionPatch σ 0 := by
    apply patch_of_stepNorm
    have hz' : (stepNorm z : ℝ) + 1 ≤ polyRadius d := by exact_mod_cast hz
    linarith
  refine ⟨fun j g => ⟨hK _ (polyOffset_le d j g).1, hK _ (polyOffset_le d j g).2⟩, ?_⟩
  intro i
  have hi : stepNorm (toLattice (step 0 0 i)) = 1 ∧
      stepNorm (toLattice (-step 0 0 i)) = 1 := by fin_cases i <;> decide
  have hp : (1 : ℝ) ≤ σ ^ 6 := one_le_pow₀ (by linarith)
  exact ⟨patch_of_stepNorm (by simpa only [hi.1, Nat.cast_one] using hp),
    patch_of_stepNorm (by simpa only [hi.2, Nat.cast_one] using hp)⟩

theorem main_dependsOn {n : ℕ} (K : StepRules) (i : ℕ) {σ : ℝ} (hσ : 3 ≤ σ)
    (b : ℝ) (κ : Lattice → ℝ) :
    DependsOn (spinActionMain (n := n) K i σ b κ 0) (spinActionPatch σ 0 : Set Lattice) := by
  intro q v h
  have h₀ : (0 : Lattice) ∈ spinActionPatch σ 0 := spinWindow_centre _ _
  have hkin z (hz : z ∈ spinActionSites σ) : q z = v z := by
    apply h z
    have hpow : σ ^ 5 ≤ σ ^ 6 := pow_le_pow_right₀ (by linarith) (by decide)
    exact patch_of_euclNorm ((Finset.mem_filter.mp hz).2.trans hpow)
  unfold spinActionMain
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro z hz
    rw [show (0 : Lattice) + z = z from zero_add z, h 0 h₀, hkin z hz]
  · apply Finset.sum_congr rfl
    intro p _
    congr 1
    apply tsum_congr
    intro d
    split_ifs with hd
    · obtain ⟨hoff, hstep⟩ := poly_sites_bound hσ ((polyLength_eq d).symm ▸ hd)
      have hTang (z : Site 0 0) (hz : toLattice z ∈ spinActionPatch σ 0) :
          tangAt (fun y => q (toLattice y)) (toPlane 0) (toPlane 0 + z) =
            tangAt (fun y => v (toLattice y)) (toPlane 0) (toPlane 0 + z) := by
        have he : toLattice (toPlane (0 : Lattice) + z) = toLattice z := by
          rw [toLattice_add, toLattice_toPlane, zero_add]
        simp only [tangAt]
        rw [he, toLattice_toPlane (0 : Lattice), h 0 h₀, h _ hz]
      have hg₁ j g := hTang (sqMap g (d j).1) (hoff j g).1
      have hg₂ j g := hTang (sqMap g (d j).2) (hoff j g).2
      have hs₁ j := hTang (step 0 0 j) (hstep j).1
      have hs₂ j := hTang (-step 0 0 j) (hstep j).2
      simp only [polyTermOn, unitSquare, sub_eq_add_neg, hg₁, hg₂, hs₁, hs₂]
    · rfl

theorem main_translate {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ)
    (a : Lattice) (q : Config Lattice n) :
    spinActionMain K i σ b κ a q = spinActionMain K i σ b κ 0 (fun x => q (x + a)) := by
  unfold spinActionMain
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun z _ => by simp [add_comm]
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    apply tsum_congr
    intro d
    split_ifs
    · have hTang (z : Site 0 0) :
          tangAt (fun y => q (toLattice y)) (toPlane a) (toPlane a + z) =
            tangAt (fun y => q (toLattice y + a)) (toPlane 0) (toPlane 0 + z) := by
        simp only [tangAt, toLattice_add, toLattice_toPlane, zero_add, add_comm a]
      simp only [polyTermOn, unitSquare, sub_eq_add_neg, hTang]
    · rfl

private theorem tangAt_rotate {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site 0 0) n)
    (o x : Site 0 0) : tangAt (rotConfig g q) o x = g (tangAt q o x) := by
  change tang (g (q o)) (g (q x)) = g (tang (q o) (q x))
  simp [tang, g.inner_map_map]

theorem main_invariant {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ)
    (a : Lattice) (q : Config Lattice n) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    spinActionMain K i σ b κ a (rotConfig g q) = spinActionMain K i σ b κ a q := by
  unfold spinActionMain
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun v => spinActionKernel σ κ z * v) (g.inner_map_map _ _)
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    apply tsum_congr
    intro d
    split_ifs
    · change K.poly i p.1 p.2 d * polyTermOn K.sym d (toPlane a) (rotConfig g (q ∘ toLattice)) = _
      simp only [polyTermOn, unitSquare, tangAt_rotate, g.inner_map_map, g.norm_map]
      rfl
    · rfl

end SigmaModel.SpinSmoothing
