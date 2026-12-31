module

public import SigmaModel.Statements.Del.Profiles
public import SigmaModel.Proofs.Del.MicroscopicProfile.Frame
public import SigmaModel.Proofs.Del.MicroscopicProfile.Lift
public import SigmaModel.Proofs.Geom.CutEnergy.Lattice

/-!
# DelMicroscopicProfileEnergy
P2:L3960–3976. The cutoff half-integer lattice energy bounds the microscopic torus energy.
-/

public section

namespace SigmaModel

open Del Compact DelMicroscopicProfileEnergy

theorem DelMicroscopicProfileEnergy.proof : DelMicroscopicProfileEnergy.Stmt := by
  intro ψ hψ frame hf
  obtain ⟨C, hC, henergy⟩ := InsertionCutLatticeEnergy.proof ψ hψ
  refine ⟨C, hC, ?_⟩
  intro D s hD hs R hR _ p b phase sign t ht hts
  obtain ⟨_, _, hprofile⟩ := henergy D s hD hs
  obtain ⟨hunit, hsum, hbound⟩ := hprofile t ht hts
  let q : E2 → Amb 3 := insertionProfile ψ (D*s) t (ContinuousLinearEquiv.refl ℝ E2)
  let A := profileIsometry b (hf.2 b) phase sign
  let Q : ℤ × ℤ → Amb 3 := fun z => A (q (faceSite z))
  have hpos : 0 < D*s := mul_pos (by linarith) (by linarith)
  obtain ⟨_, hpole⟩ := InsertionProfileFamily.proof ψ hψ Set.univ isOpen_univ
    (fun _ => D*s) (fun _ => t) (fun _ => ContinuousLinearEquiv.refl ℝ E2)
    contDiff_const.contDiffOn contDiff_const.contDiffOn contDiff_const.contDiffOn
    (fun _ _ => hpos)
  have hout (z : ℤ × ℤ) (hz : 2*(D*s) ≤ ‖faceSite z‖) : Q z = (b : Amb 3) := by
    change A (q (faceSite z)) = _
    rw [show q (faceSite z) = EuclideanSpace.single 2 1 from (hpole 0 (Set.mem_univ _) _).2 hz]
    exact profileIsometry_pole b (hf.2 b) phase sign
  let u := exactInsert ψ (D*s) t frame p 0 b phase sign (fun _ => b)
  have hu (x : Site R R) : (u x : Amb 3) = Q (liftFace p x) := by
    have hA : Q (liftFace p x) = profileAt ψ (D*s) t frame b phase sign (faceOffset p x) :=
      profileIsometry_apply b (hf.2 b) phase sign ψ (D*s) t (faceOffset p x)
    simp only [u, exactInsert, sub_zero]
    split
    · have hn : ‖profileAt ψ (D*s) t frame b phase sign (faceOffset p x)‖ = 1 :=
        hA ▸ ((A.norm_map _).trans (hunit (liftFace p x)).1 :
          ‖Q (liftFace p x)‖ = 1)
      have hne : profileAt ψ (D*s) t frame b phase sign (faceOffset p x) ≠ 0 := by
        intro he
        simp [he] at hn
      simpa [hne, unitSpin, hat, hn] using hA.symm
    · rename_i h
      exact (hout (liftFace p x) (le_of_not_gt h)).symm
  have hrows (z : ℤ × ℤ) :
      latticeRowEnergy Q z = latticeRowEnergy (fun y => q (faceSite y)) z := by
    simp only [latticeRowEnergy, Q, ← A.map_sub, A.norm_map]
  have hlarge : 4*(D*s) + 4 < R := by linarith [hpos]
  have hQs : Summable (latticeRowEnergy Q) := by
    rw [funext hrows]
    change Summable (fun z => latticeRowEnergy (fun y => q (faceSite y)) z)
    simpa only [latticeRowEnergy, q] using hsum
  calc
    torusEnergy 1 u ≤ ∑' z, latticeRowEnergy Q z := torusEnergy_le_lattice hlarge p hout u hu hQs
    _ ≤ _ := by
      simp_rw [hrows]
      simpa only [latticeRowEnergy, q] using hbound

end SigmaModel
