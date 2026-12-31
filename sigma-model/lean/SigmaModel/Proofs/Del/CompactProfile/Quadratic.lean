module

public import SigmaModel.Proofs.Del.CompactProfile.Locality
public import SigmaModel.Proofs.Del.CompactProfile.Periodization
public import SigmaModel.Proofs.Del.CompactProfile.Strip
public import SigmaModel.Proofs.Del.CompactProfile.Reference
public import SigmaModel.Proofs.Geom.Sampling.KernelSampling
public import SigmaModel.Proofs.Geom.Energy.Round

/-!
# Quadratic profile energy for DelCompactProfileEnergy, P2:L3978–3989
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Compact Del Sampling SigmaModel.Pred
open scoped Matrix

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem planeSupport (P : Patch R) :
    ∃ S : Finset Lattice, ((S.card : ℕ) : ℝ) ≤ (4*P.u+3)^2 ∧
      (∀ z ∉ S, P.profile (latticeVector z - faceCentre P.offset) = EuclideanSpace.single 2 1) ∧
      (∀ z ∈ S, stepNorm z ≤ ⌈4*P.u+4⌉₊) := by
  let S := (gridBox (faceCentre P.offset) (2*P.u)).filter fun z =>
    ‖latticeVector z - faceCentre P.offset‖ < 2*P.u
  have hu : 0 ≤ P.u := by linarith [P.scale_one, P.scale_le_radius]
  refine ⟨S, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      ((gridBox_card _ (by positivity)).trans_eq (by ring))
  · intro z hz
    apply P.exterior
    by_contra! hh
    exact hz (Finset.mem_filter.mpr ⟨mem_gridBox hh.le, hh⟩)
  · intro z hz
    have hh := (Finset.mem_filter.mp hz).2
    have htri := norm_sub_le (latticeVector z - faceCentre P.offset) (-faceCentre P.offset)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    have h := stepNorm_le_twice_latticeVector z
    exact_mod_cast (show (stepNorm z : ℝ) ≤ ⌈4*P.u+4⌉₊ by
      linarith [Nat.le_ceil (4*P.u+4), faceCentre_norm_le P.offset_le])

private theorem fold_profile_compare (P : Patch R) {κ : Lattice → ℝ}
    (hκ : Summable (fun d => |κ d| * (1 + (stepNorm d : ℝ)) ^ 3))
    (hplane : Summable (fun dz : Lattice × Lattice => |κ dz.1 *
      chordRow (fun z => P.profile (latticeVector z - faceCentre P.offset)) dz.1 dz.2|))
    (M : ℝ) (hM : (∑' d, |κ d| * (1 + (stepNorm d : ℝ)) ^ 3) ≤ M)
    {ratio : ℝ} (hu : P.u = ratio * P.scale) :
    |(∑ x : Site R R, ∑ y, planeFold R (convKer κ) x y *
        ‖(P.insert P.flat x : Amb 3) - P.insert P.flat y‖ ^ 2) -
      ∑' dz : Lattice × Lattice, κ dz.1 *
        chordRow (fun z => P.profile (latticeVector z - faceCentre P.offset)) dz.1 dz.2| ≤
      (16 * (4*ratio+3)^2 * M) / P.scale := by
  obtain ⟨S, hcard, hS, hN⟩ := planeSupport P
  have hup : 0 < P.u := by linarith [P.scale_one, P.scale_le_radius]
  have hs : 0 < P.scale := by linarith [P.scale_one]
  have hr : 0 ≤ ratio := nonneg_of_mul_nonneg_left (hu ▸ hup.le) hs
  have hsR : 2 * ((⌈4*P.u+4⌉₊ : ℝ) + P.scale) < R := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 4*P.u+4 by positivity)
    linarith [P.side_large, P.scale_le_radius]
  have hp := folded_chords_compare P.p S hS (fun z => (P.unit _).le) hN hs hsR hκ hplane
  rw [show (∑ x : Site R R, ∑ y, planeFold R (convKer κ) x y *
        ‖(P.insert P.flat x : Amb 3) - P.insert P.flat y‖ ^ 2) =
      ∑ x : Site R R, ∑ y, planeFold R (convKer κ) x y *
        ‖P.profile (latticeVector (faceLift P.p y) - faceCentre P.offset) -
          P.profile (latticeVector (faceLift P.p x) - faceCentre P.offset)‖ ^ 2 by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [P.insert_flat_read x, P.insert_flat_read y, ← map_sub, LinearIsometry.norm_map,
      faceOffset_sub, faceOffset_sub, norm_sub_rev]]
  refine hp.trans ?_
  have hc : (S.card : ℝ) ≤ (4*ratio+3)^2 * P.scale^2 := by
    refine hcard.trans ?_
    rw [hu, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [P.scale_one]
  have hm : 0 ≤ M := (tsum_nonneg fun _ => by positivity).trans hM
  calc
    _ ≤ (16 * ((4*ratio+3)^2 * P.scale^2)) / P.scale^3 * M := by gcongr
    _ = _ := by field_simp

theorem quadratic_profile_bound {L : ℕ} (hL : 0 < L)
    {α A E rate M : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hrate : 0 < rate) (hM : 0 < M)
    (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ratio ≥ 1, ∀ Aprofile : ℝ, 0 < Aprofile →
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ (R : ℕ) [NeZero R] (P : Patch R),
      P.ψ = ψ → P.u = ratio * P.scale → P.A = Aprofile →
      ∀ {κ : Lattice → ℝ} {err : ℝ}, 0 ≤ err → (∀ z, κ (-z) = κ z) →
      Summable (fun d => |κ d| * (1 + (stepNorm d : ℝ)) ^ 3) →
      (∑' d, |κ d| * (1 + (stepNorm d : ℝ)) ^ 3) ≤ M →
      (∀ i j : Fin 2, |(∑' z : Lattice, κ z * (z i : ℝ) * (z j : ℝ)) +
        (if i = j then 2 else 0)| ≤ err) →
      ∀ (K : Matrix (Site R R) (Site R R) ℝ), K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      StripBound L α A E rate K (planeFold R (convKer κ)) →
      |spinQuadratic K (P.insert P.flat) - 4 * Real.pi| ≤
        C / ratio ^ 2 + C_D / P.scale + C_D * err := by
  obtain ⟨C, hC, hround⟩ := InsertionRoundEnergy.proof ψ hψ
  obtain ⟨Cs, hCs, hstripCount⟩ := strip_disk_sum hL hα hE
  refine ⟨C, hC, fun ratio hr Ap hAp => ?_⟩
  obtain ⟨Ct, hCt, hsample⟩ := InsertionKernelSampling.proof ψ hψ ratio M hr hM
  let Cfold := 16 * (4*ratio+3)^2 * M
  let Cstrip := 2 * (A / L) * (Ap+2)^2 * UniformPrediction.momentConst rate * Cs * ratio
  have hstrip0 : 0 ≤ Cstrip := by
    have := (UniformPrediction.momentConst_pos hrate).le
    have : 0 ≤ ratio := by linarith
    dsimp [Cstrip]; positivity
  have hfold0 : 0 ≤ Cfold := by dsimp [Cfold]; positivity
  refine ⟨Ct + Cfold + Cstrip, by linarith, ?_⟩
  intro R _ P hPψ hPu hPA κ err hErr hEven hSum hMs hm K hK hRow hStrip
  let a := faceCentre P.offset
  let f := fun z => P.profile (latticeVector z - a)
  have hP : P.profile =
      insertionProfile ψ (ratio * P.scale) P.scale (ContinuousLinearEquiv.refl ℝ E2) := by
    simp [Patch.profile, hPψ, hPu]
  have hW (d : Lattice) : momentWeight κ d ≤ |κ d| * (1 + (stepNorm d : ℝ)) ^ 3 := by
    unfold momentWeight
    gcongr
    exact latticeVector_norm_le_stepNorm _
  have hs := hSum.of_nonneg_of_le (momentWeight_nonneg κ) hW
  obtain ⟨hplane, _, hTaylor⟩ := hsample κ err hErr hEven hs
    ((hs.tsum_le_tsum hW hSum).trans hMs) hm P.scale P.scale_one a
  let e := fun dz : Lattice × Lattice => κ dz.1 * chordRow f dz.1 dz.2
  let swap := Equiv.prodComm Lattice Lattice
  let ep (dz : Lattice × Lattice) := κ dz.2 *
    ‖insertionProfile ψ (ratio * P.scale) P.scale (ContinuousLinearEquiv.refl ℝ E2)
      (latticeVector (dz.1 + dz.2) - a) -
      insertionProfile ψ (ratio * P.scale) P.scale (ContinuousLinearEquiv.refl ℝ E2)
        (latticeVector dz.1 - a)‖^2
  have he (dz : Lattice × Lattice) : e dz = ep (swap dz) := by
    simp [e, ep, f, chordRow, swap, hP]
  have hAbs : Summable (fun dz => |e dz|) := by
    simp_rw [he]
    exact swap.summable_iff.mpr hplane
  have hpTaylor : |-(∑' dz, e dz)/4 - insertionEnergy P.profile| ≤
      Ct * (P.scale⁻¹ + err) := by
    rw [hP]
    simp_rw [he]
    rw [swap.tsum_eq]
    exact hTaylor
  obtain ⟨_, hlow, hupp⟩ := hround ratio P.scale hr (by linarith [P.scale_one])
  have hpRound : |insertionEnergy P.profile - 4 * Real.pi| ≤ C / ratio^2 := by
    rw [hP, abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  let KF := planeFold R (convKer κ)
  let S (K' : Matrix (Site R R) (Site R R) ℝ) :=
    ∑ x, ∑ y, K' x y * ‖(P.insert P.flat x : Amb 3) - P.insert P.flat y‖^2
  have hF : |S KF - ∑' dz, e dz| ≤ Cfold / P.scale :=
    fold_profile_compare P hSum hAbs M hMs hPu
  have hS : |S K - S KF| ≤ Cstrip / P.scale := by
    have hb := strip_chord_error hA hE hrate hK (UniformPrediction.Pair.fold_symm hEven R)
      hStrip P.centreSet (P.insert P.flat) P.b
      (fun _ hx => P.insert_off P.flat hx) P.flat_chords
    have hc := hstripCount R P.p P.offset P.offset_le P.u (P.scale_one.trans P.scale_le_radius)
    change ∑ x ∈ P.centreSet, stripWeight L α E x ≤ Cs * P.u at hc
    refine hb.trans ((mul_le_mul_of_nonneg_left hc ?_).trans_eq ?_)
    · have := UniformPrediction.momentConst_pos hrate
      positivity
    rw [hPu, hPA]
    dsimp [Cstrip]
    have hs0 : P.scale ≠ 0 := by linarith [P.scale_one]
    field_simp
  have hs0 : 0 < P.scale := by linarith [P.scale_one]
  rw [spinQuadratic_chords hK hRow]
  change |-(S K)/4 - 4 * Real.pi| ≤ _
  have hsum := (abs_sub_le _ (-(∑' dz, e dz)/4) _).trans
    (add_le_add ((abs_sub_le _ (-(S KF)/4) _).trans
      (add_le_add (show |-(S K)/4 - -(S KF)/4| ≤ Cstrip/P.scale by
        rw [show -(S K)/4 - -(S KF)/4 = -(S K - S KF)/4 by ring, abs_div, abs_neg]
        norm_num
        linarith [abs_nonneg (S K - S KF)])
        (show |-(S KF)/4 - -(∑' dz, e dz)/4| ≤ Cfold/P.scale by
          rw [show -(S KF)/4 - -(∑' dz, e dz)/4 = -(S KF - ∑' dz, e dz)/4 by ring,
            abs_div, abs_neg]
          norm_num
          linarith [abs_nonneg (S KF - ∑' dz, e dz)])))
      ((abs_sub_le _ (insertionEnergy P.profile) _).trans (add_le_add hpTaylor hpRound)))
  refine hsum.trans ?_
  rw [mul_add, ← div_eq_mul_inv]
  simp only [add_div, add_mul]
  linarith [mul_nonneg hfold0 hErr, mul_nonneg hstrip0 hErr]

end
end SigmaModel.DelCompactProfileEnergy
