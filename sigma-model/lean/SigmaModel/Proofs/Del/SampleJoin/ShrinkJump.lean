module

public import SigmaModel.Proofs.Del.SampleJoin.ShrinkArc
public import SigmaModel.Proofs.Del.SampleJoin.Jump
public import SigmaModel.Proofs.Del.SampleJoin.Chain
public import SigmaModel.Proofs.Geom.Profile.Regular

/-!
# Shrink a profile and take the prescribed jump for DelSampleJoin

With the energy and margin estimates along the shrink, the two moves are a
finite lattice chain with the logarithmic length of P2:L4511–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

theorem shrink_then_jump {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D : ℝ} (hD : 1 ≤ D) {frame : Sph 3 → Sph 3} (hframe : Del.IsFrame frame) :
    ∃ C > (0 : ℝ), ∀ (R : ℕ) [NeZero R], ∀ {s S : ℝ}, 0 < s → s ≤ S →
      ∀ {p : Site R R} {P Pflat faces : Finset (Site R R)}, Pflat ⊆ P → p ∈ faces →
      ∀ (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (q : Spins R 3),
      (∀ x ∈ Pflat, (q x : Amb 3) = O (EuclideanSpace.single 2 1)) →
      (∀ x ∉ Pflat, 2 * (D * S) ≤ ‖faceOffset p x‖) →
      (∀ x ∈ testSquare D s p, q x = q p) →
      (q p : Amb 3) = O (EuclideanSpace.single 2 1) →
      baseSite D s p ∈ testSquare D s p →
      ∀ {t : Tests} {E : Spins R 3 → ℝ} {M eps δ : ℝ},
      2 * δ ≤ s ^ (-4 : ℝ) → marginAt t P δ q →
      E q ≤ M - 4 * Real.pi + 5 * eps → E q ≤ M + 4 * eps →
      (∀ u ∈ Set.Icc s S, marginAt t P δ (profileSample ψ D u p A O q) ∧
        E (profileSample ψ D u p A O q) ≤ M + 4 * eps) →
      ChainWithin
        (fun x => agreesOff P q x ∧ marginAt t P δ x ∧ E x ≤ M + 4 * eps)
        (fun len a b => compactArc t P E (M + 4 * eps) δ len a b ∨
          profileJump ψ D s frame faces E M eps δ a b)
        2 (Real.pi / 2 * (C * |Real.log s - Real.log S| + 1)) (profileSample ψ D S p A O q) q := by
  obtain ⟨C, hC, hshrink⟩ := profile_shrink_arc hψ hD
  refine ⟨C, hC, ?_⟩
  intro R _ s S hs hsS p P Pflat faces hP hp A O q hflat hout htest hbase hmem
    t E M eps δ hδ hmq hlow hEq hdata
  let len := Real.pi / 2 * (C * |Real.log s - Real.log S| + 1)
  let V := fun x => agreesOff P q x ∧ marginAt t P δ x ∧ E x ≤ M + 4 * eps
  let edge (l : ℝ) (a b : Spins R 3) := compactArc t P E (M + 4 * eps) δ l a b ∨
    profileJump ψ D s frame faces E M eps δ a b
  have hv (u : ℝ) (hu : u ∈ Set.Icc s S) : V (profileSample ψ D u p A O q) := by
    refine ⟨fun x hx => ?_, hdata u hu⟩
    refine (profileSample_apply_off ?_).symm
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.2
      (zero_le_one.trans hD)) (by norm_num)).trans (hout x (fun h => hx (hP h)))
  have hVq : V q := ⟨fun _ _ => rfl, hmq, hEq⟩
  have hsh := hshrink R hs hsS hP A O q hflat hout hdata
  have hfirst : ChainWithin V edge 1 len
      (profileSample ψ D S p A O q) (profileSample ψ D s p A O q) :=
    ChainWithin.single (by dsimp [len]; positivity) (hv S ⟨hsS, le_rfl⟩)
      (hv s ⟨le_rfl, hsS⟩) (Or.inl hsh)
  obtain ⟨b, phase, sign, hb, hprofile⟩ := profile_isometry ψ (D * s) s hframe A O
  have he : b = q p := Subtype.ext (hb.trans hbase.symm)
  rw [he] at hprofile
  have hunit (x : Site R R) :
      ‖profileAt ψ (D * s) s frame (q p) phase sign (faceOffset p x)‖ = 1 := by
    obtain ⟨_, _, hreg⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
    have hn := (hreg A.toContinuousLinearEquiv A.toLinearIsometry.norm_toContinuousLinearMap_le
      A.symm.toLinearIsometry.norm_toContinuousLinearMap_le).2 s hs
    rw [← hprofile, O.norm_map]
    exact hn.1 _
  have hj := profileJump_exact hψ (mul_pos (zero_lt_one.trans_le hD) hs) frame hp phase sign q
    hmem htest hunit hδ hlow
  rw [← profileSample_exactInsert hprofile] at hj
  have hrev : profileJump ψ D s frame faces E M eps δ (profileSample ψ D s p A O q) q := by
    obtain ⟨p', hp', v, s', f, w, hEnds, hs', hm, hE⟩ := hj
    exact ⟨p', hp', v, s', f, w, hEnds.symm, hs', hm, hE⟩
  have hlast : ChainWithin V edge 1 0 (profileSample ψ D s p A O q) q :=
    ChainWithin.single le_rfl (hv s ⟨le_rfl, hsS⟩) hVq (Or.inr hrev)
  simpa only [len, add_zero] using hfirst.trans hlast

end SigmaModel.DelSampleJoin
