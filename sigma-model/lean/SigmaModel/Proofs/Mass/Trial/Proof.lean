module

public import SigmaModel.Proofs.Mass.Trial.LocalTrial
public import SigmaModel.Proofs.Mass.Trial.Scales
public import SigmaModel.Proofs.Mass.AngleMoments.Proof
public import SigmaModel.Proofs.Mass.Nondegenerate.Proof
public import SigmaModel.Proofs.Mass.TestResidual.Assembly

/-! MassAngleTrial (u.s1415.trial), L6361–L6373.
The constants are chosen before h, and the remaining-stiffness thresholds after h. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open MassTrial SpinPredictionBounds

private theorem absorb_sqrt {P C e D : ℝ}
    (hP : 0 < P) (hC : 0 < C) (he : 0 < e) (hD : 0 < D) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀, P*C/Real.sqrt h ≤ e/(4*D) := by
  let r := 4*D*P*C/e
  have hr : 0 < r := by positivity
  obtain ⟨h₀, hh₀⟩ := exists_nat_gt (r^2+1)
  have h0 : 1 ≤ h₀ := by
    by_contra! hbad
    have : h₀ = 0 := by omega
    rw [this, Nat.cast_zero] at hh₀
    nlinarith
  refine ⟨h₀, h0, fun h hh => ?_⟩
  have hh' : (h₀ : ℝ) ≤ h := by exact_mod_cast hh
  have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hs : r ≤ Real.sqrt h := (Real.le_sqrt hr.le hpos.le).mpr (by linarith)
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hpos) (by positivity)]
  have h := (div_le_iff₀ he).mp hs
  nlinarith

theorem MassAngleTrial.proof : MassAngleTrial.Stmt := by
  have htests := MassTests.proof
  have hnondeg := MassAngleNondegenerate.proof_of htests.1
  have hmoments := MassAngleMoments.proof
  intro n L _ hn hL hdy H mStar ρ smoothing a C₀ hH hmStar ha hC₀ hdir hcost
  obtain ⟨C, hC, hdir'⟩ := hdir 2 le_rfl
  obtain ⟨K, Bcost, hK, hBcost, hcost'⟩ := hcost 2 le_rfl
  obtain ⟨Cg, hCg, hmom⟩ := hmoments n L hn hL hdy H mStar ρ smoothing a C₀
    hH hmStar ha hC₀ hdir
  obtain ⟨η, hη, hnd, hhnd, hnon⟩ := hnondeg n L hn hL hdy H mStar ρ smoothing a C₀
    hH hmStar ha hC₀ hdir hcost
  obtain ⟨D, hD, hAD⟩ := rotation_bound n
  let e := η/(1+(planes n).card)
  have he : 0 < e := by positivity
  have hD' : 0 < D := by linarith
  obtain ⟨δ, hδ, hδ', herr⟩ := choose_delta hD' hC he
  obtain ⟨C₁, h₁, hscore⟩ := htests.1 n L hn hL K hK
  have hsl : 0 < 2 * stiffGamma n L := by linarith [gamma_pos hn hL]
  obtain ⟨C₂, h₂, hres⟩ := htests.2 n L hn hL K (2*stiffGamma n L) hK hsl
  let P := C₁ * Real.sqrt (2/δ)
  have hP : 0 < P := by positivity
  obtain ⟨habs, hhabs, habs'⟩ := absorb_sqrt hP hCg he hD'
  obtain ⟨hshort, hhshort, hshort'⟩ := short_exponent (L := L) hL hδ hδ'
  let h₀ := max hnd (max habs hshort)
  refine ⟨e/(2*D)/(2*(P+C₂)), δ, h₀, by positivity, hδ, hδ', by omega, ?_⟩
  intro h hh
  have hhnd' : hnd ≤ h := by omega
  have hhabs' : habs ≤ h := by omega
  have hhshort' : hshort ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  obtain ⟨Bdir, hBdir, hdirh⟩ := hdir' h hh1
  obtain ⟨Bmom, hBmom, hmomh⟩ := hmom h hh1
  obtain ⟨Bnd, hBnd, hnonh⟩ := hnon h hhnd'
  obtain ⟨Bfit, hBfit, hfit⟩ := fit hn hL ha h
  let B₀ := max Bcost (max Bdir (max Bmom (max Bnd Bfit)))
  refine ⟨B₀, hBcost.trans (le_max_left _ _), ?_⟩
  intro β B j R _ hgrid hB hadm
  have hBs : Bcost ≤ B j ∧ Bdir ≤ B j ∧ Bmom ≤ B j ∧ Bnd ≤ B j ∧ Bfit ≤ B j := by
    simpa only [B₀, max_le_iff] using hB
  obtain ⟨hbc, hbd, hbm, hbn, hbf⟩ := hBs
  have hb1 : 1 ≤ B j := hBcost.trans hbc
  have hb : 0 < B j := by linarith
  have hβ : 0 < β := by linarith [hgrid.1]
  have hj := hgrid.2.2 j hgrid.2.1
  have hprev (i : ℕ) (hi : i ≤ j) : 0 < B i ∧ B i ≤ B j + 2*stiffGamma n L*(j-i : ℕ) := by
    have hi' := hgrid.2.2 i (hi.trans hgrid.2.1)
    have h₁ := remaining_anti hn hL hi' hj hi
    have h₂ := (remaining_spacing hn hL hi' hj hi hb1).2
    exact ⟨by linarith, by linarith⟩
  let k := ⌊δ * h⌋₊
  let ℓ := L^j
  let M := L^k*ℓ
  let t := L^h*ℓ
  obtain ⟨hk, hk64, hkh, hkδ, hshift, hsize⟩ := hshort' h hhshort'
  have hk_le : k ≤ h := by omega
  have hℓ : 1 ≤ ℓ := Nat.one_le_pow _ _ (by omega)
  have hM : ℓ ≤ M := by
    have hLk : 1 ≤ L^k := Nat.one_le_pow _ _ (by omega)
    dsimp [M]
    simpa using Nat.mul_le_mul_right ℓ hLk
  have hMt : M ≤ t := Nat.mul_le_mul_right ℓ (Nat.pow_le_pow_right (by omega) hk_le)
  have htR : 16*(t+2) ≤ R := hfit hj hbf hadm.2.1
  have hbox : 8*(M+2) ≤ R := by omega
  have hlong : 2*(t+ℓ) ≤ R := by omega
  have htrace := hcost' β B j R hgrid hbc hadm
  have hs := hscore β B j k R hβ hb1 hk hk64 (by omega : 4*(M+2) ≤ R) htrace
  have hr := hres β B j k R hβ hb1 hk hk64 (by omega : 4*(M+2) ≤ R) hprev htrace
  have hs' : MassRotationEstimate n R β ℓ M (fun f d =>
      C₁*Real.sqrt (B j/k)*(f+(ℓ:ℝ)/Real.sqrt β*d)) := by simpa [ℓ, M] using hs
  refine ⟨?_, fun o => ?_⟩
  · change (M:ℝ)*Real.sqrt h ≤ (L:ℝ)^h*(L:ℝ)^j
    dsimp [M, ℓ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ (L:ℝ)^j)]
  let y := mobDirection (n := n) (L := L) ρ smoothing B j
  let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h o
  obtain ⟨hy, hyeq, hynorm, hY⟩ := hdirh β B j R hgrid hbd hadm
  obtain ⟨hF, _, _, _, _, _, _, _, _, hgrad, _, _⟩ := hmomh β B j R hgrid hbm hadm o
  have hchord := (hY o).2.2 k hk_le 0 ((2*L^k : ℕ) : ℤ)
    (by simpa only [Int.natAbs_natCast, Int.natAbs_zero, zero_add] using
      Nat.mul_le_mul_right (L^k) (by decide : 2 ≤ 4))
  have hchord' : eLpNorm (fun q : Config (Site R R) n =>
      y (ambient (mobCellSpins o q)) - y (ambient (mobCellSpins (o+massAngleAcross M) q)))
        2 (torusLaw β R R n) ≤ ENNReal.ofReal (C*Real.sqrt ((1+(k:ℝ))/B j)) := by
    simpa [massAngleAcross, M, ℓ, y, Nat.cast_mul, mul_assoc] using hchord
  have hnon' := hnonh β B j R hgrid hbn hadm o
  have hlocal : LocalData (ℓ := ℓ) (M := M) (t := t) (h := h) (k := k)
      β (B j) o y C Cg η := by
    refine ⟨hℓ, hM, hMt, hbox, hlong, hy, hyeq, hynorm, ?_, ?_, hchord', ?_⟩
    · simpa [massAngleFunction, massAngleLong, t, ℓ, y] using hF
    · simpa [massAngleFunction, massAngleLong, t, ℓ, y] using hgrad
    · simpa [massAngleLong, t, ℓ, y] using hnon'
  exact local_trial (by omega) hb hβ hh1 hk hC hCg hη hD hδ h₁ h₂ hkδ hshift hAD herr
    (habs' h hhabs') hs' hr o y hlocal

end SigmaModel
