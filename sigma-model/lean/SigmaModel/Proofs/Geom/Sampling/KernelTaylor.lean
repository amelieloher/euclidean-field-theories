module

public import SigmaModel.Proofs.Geom.Sampling.KernelRows
public import SigmaModel.Proofs.Geom.Profile.Regular

/-!
# InsertionKernelTaylor, P2:L3982–3990, L4039–4043
-/

public section

namespace SigmaModel

open Sampling
open scoped Topology InnerProductSpace

private theorem linear_energy_sum {q : E2 → Amb 3} {R A : ℝ}
    (hR : 0 ≤ R) (h₁ : ∀ x, ‖fderiv ℝ q x‖ ≤ A)
    (hc : ∀ x, R < ‖x‖ → q x = EuclideanSpace.single 2 1)
    (a : E2) {K : Bg.Lattice → ℝ} (hs : Summable (momentWeight K))
    (hl : Summable (fun pz => |linearEnergy q a K pz|))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ i j : Fin 2,
      |(∑' p : Bg.Lattice, K p * (p i : ℝ) * (p j : ℝ)) +
        (if i = j then 2 else 0)| ≤ ε) :
    Summable (fun z => insertionEnergyDensity q (latticeVector z - a)) ∧
      |(∑' pz, linearEnergy q a K pz) +
          4 * ∑' z, insertionEnergyDensity q (latticeVector z - a)| ≤
        (2 * R + 3) ^ 2 * (4 * ε * A ^ 2) := by
  let f := fun z => insertionEnergyDensity q (latticeVector z - a)
  let g := fun z => ∑' p : Bg.Lattice, linearEnergy q a K (p, z)
  have hz (z : Bg.Lattice) (hz : z ∉ gridBox a R) :
      fderiv ℝ q (latticeVector z - a) = 0 :=
    fderiv_zero_of_exterior hc (lt_of_not_ge (fun h => hz (mem_gridBox h)))
  have hf_zero (z : Bg.Lattice) (hz' : z ∉ gridBox a R) : f z = 0 := by
    simp [f, insertionEnergyDensity, hz z hz']
  have hg_zero (z : Bg.Lattice) (hz' : z ∉ gridBox a R) : g z = 0 := by
    simp [g, linearEnergy, hz z hz']
  have hf : Summable f := summable_of_ne_finset_zero hf_zero
  have hg : Summable g := summable_of_ne_finset_zero hg_zero
  have hlocal (z : Bg.Lattice) : |g z + 4 * f z| ≤ 4 * ε * A ^ 2 := by
    have h := linear_moment_error hs hε hm (fderiv ℝ q (latticeVector z - a))
    have heq : g z + 4 * f z =
        (∑' p, K p * ‖fderiv ℝ q (latticeVector z - a) (latticeVector p)‖ ^ 2) +
          2 * ∑ i : Fin 2, ‖fderiv ℝ q (latticeVector z - a)
            (EuclideanSpace.single i 1)‖ ^ 2 := by
      simp only [g, f, linearEnergy, insertionEnergyDensity]
      ring
    rw [heq]
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (h₁ _) 2) (by positivity))
  obtain ⟨hab, hb⟩ := finite_abs_sum (gridBox a R) (fun z => g z + 4 * f z)
    (fun z hz => by simp [hf_zero z hz, hg_zero z hz]) (fun z _ => hlocal z)
  have hl' : Summable (linearEnergy q a K) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hl)
  have heq : (∑' pz, linearEnergy q a K pz) = ∑' z, g z := by
    rw [← (Equiv.prodComm Bg.Lattice Bg.Lattice).tsum_eq (linearEnergy q a K)]
    exact ((Equiv.prodComm Bg.Lattice Bg.Lattice).summable_iff.mpr hl').tsum_prod
  refine ⟨hf, ?_⟩
  change |(∑' pz, linearEnergy q a K pz) + 4 * ∑' z, f z| ≤ _
  rw [heq, ← hf.tsum_mul_left, ← hg.tsum_add (hf.mul_left 4)]
  have hnorm : Summable (fun z => ‖g z + 4 * f z‖) := by
    simpa only [Real.norm_eq_abs] using hab
  calc
    _ ≤ ∑' z, |g z + 4 * f z| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right (gridBox_card a hR) (by positivity))

private theorem profile_slice_smooth {ψ : ℝ → ℝ} {D t : ℝ} (ht : 0 < t)
    (hs : ContDiffOn ℝ (↑(⊤ : ENat)) (fun p : ℝ × E2 =>
      insertionProfile ψ (D * p.1) p.1 (ContinuousLinearEquiv.refl ℝ E2) p.2)
      {p | 0 < p.1}) :
    ContDiff ℝ 2 (insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hmem : {p : ℝ × E2 | 0 < p.1} ∈ 𝓝 (t, x) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds ht
  exact ((hs.contDiffAt hmem).of_le (by simp)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

private theorem scaled_error {D M C t ε : ℝ} (hD : 1 ≤ D) (ht : 1 ≤ t)
    (hM : 0 < M) (hC : 0 < C) (hε : 0 ≤ ε) :
    (2 * (2 * D * t) + 3) ^ 2 * ((C / t) * (C / t ^ 2) * M + ε * (C / t) ^ 2) ≤
      (4 * D + 3) ^ 2 * C ^ 2 * (M + 1) * (t⁻¹ + ε) := by
  have ht' : 0 < t := by linarith
  have hR : 2 * (2 * D * t) + 3 ≤ (4 * D + 3) * t := by nlinarith
  calc
    _ ≤ ((4 * D + 3) * t) ^ 2 *
        ((C / t) * (C / t ^ 2) * M + ε * (C / t) ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR 2) (by positivity)
    _ = (4 * D + 3) ^ 2 * C ^ 2 * (M * t⁻¹ + ε) := by field_simp
    _ ≤ _ := by
      rw [mul_assoc ((4 * D + 3) ^ 2 * C ^ 2) (M + 1)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hM.le hε, inv_nonneg.mpr ht'.le]

private theorem quarter_error (u v : ℝ) : |-u / 4 - v| = |u + 4 * v| / 4 := by
  rw [show -u / 4 - v = -(u + 4 * v) / 4 by ring, abs_div, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]

theorem InsertionKernelTaylor.proof : InsertionKernelTaylor.Stmt := by
  intro ψ hψ D M hD hM
  obtain ⟨C, hC, hreg⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  let I := ContinuousLinearEquiv.refl ℝ E2
  have hI : ‖I.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hIi : ‖I.symm.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  obtain ⟨hsmooth, hbounds⟩ := hreg I hI hIi
  refine ⟨(4 * D + 3) ^ 2 * C ^ 2 * (M + 1), by positivity, ?_⟩
  intro K ε hε _
  dsimp only
  intro hs hMs hm t ht a
  have ht' : 0 < t := by linarith
  let q := insertionProfile ψ (D * t) t I
  let R := 2 * D * t
  let A := C / t
  let B := C / t ^ 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨_, hc, hb, _⟩ := hbounds t ht'
  have hc' (x : E2) (hx : R < ‖x‖) : q x = EuclideanSpace.single 2 1 := hc x hx.le
  have h₁ (x : E2) : ‖fderiv ℝ q x‖ ≤ A := by
    rw [← norm_iteratedFDeriv_one]
    simpa only [pow_one] using hb 1 le_rfl (by decide) x
  have h₂ (x : E2) : ‖iteratedFDeriv ℝ 2 q x‖ ≤ B := hb 2 (by decide) (by decide) x
  have hq : ContDiff ℝ 2 q := profile_slice_smooth ht' hsmooth
  have hs' : Summable (momentWeight K) := hs
  obtain ⟨he, hl, herr⟩ := kernel_row_error hq hR hA hB hc' h₁ h₂ a hs'
  obtain ⟨hf, hmerr⟩ := linear_energy_sum hR h₁ hc' a hs' hl hε hm
  have hsum : |(∑' pz, chordEnergy q a K pz) - ∑' pz, linearEnergy q a K pz| ≤
      2 * (2 * R + 3) ^ 2 * (2 * A * B) * M :=
    herr.trans (mul_le_mul_of_nonneg_left hMs (by positivity))
  let e := fun zp : Bg.Lattice × Bg.Lattice => chordEnergy q a K (zp.2, zp.1)
  have he' : Summable (fun zp => |e zp|) :=
    (Equiv.prodComm Bg.Lattice Bg.Lattice).summable_iff.mpr he
  refine ⟨he', hf, ?_⟩
  change |-(∑' zp, e zp) / 4 - ∑' z, insertionEnergyDensity q (latticeVector z - a)| ≤ _
  have heq : (∑' zp, e zp) = ∑' pz, chordEnergy q a K pz :=
    (Equiv.prodComm Bg.Lattice Bg.Lattice).tsum_eq (chordEnergy q a K)
  rw [heq]
  have htotal := abs_sub_le (∑' pz, chordEnergy q a K pz)
    (∑' pz, linearEnergy q a K pz)
    (-(4 * ∑' z, insertionEnergyDensity q (latticeVector z - a)))
  rw [sub_neg_eq_add, sub_neg_eq_add] at htotal
  have htotal' := htotal.trans (add_le_add hsum hmerr)
  calc
    _ = |(∑' pz, chordEnergy q a K pz) +
          4 * ∑' z, insertionEnergyDensity q (latticeVector z - a)| / 4 := quarter_error _ _
    _ ≤ (2 * R + 3) ^ 2 * (A * B * M + ε * A ^ 2) := by
      apply (div_le_iff₀ (by norm_num)).mpr
      refine htotal'.trans_eq ?_
      ring
    _ ≤ _ := scaled_error hD ht hM hC hε

end SigmaModel
