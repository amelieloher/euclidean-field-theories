module

public import Phi44.Proofs.S12.OneForm.Domain

/-! The two integrations by parts extended to the weak domain of (e.oneform). -/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

@[expose] noncomputable def curvatureMultiplier (H : (X → ℝ) → ℝ) (i j : X)
    (z : X → ℝ) : ℝ :=
  sitePartial j (sitePartial i H) z / driftWeight H z

private theorem curvatureContinuous {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (i j : X) :
    Continuous (curvatureMultiplier H i j) :=
  (smoothPartial (smoothPartial hH i) j).continuous.div (driftWeightContinuous hH)
    (fun z => (driftWeightPositive H z).ne')

theorem curvatureProduct (H : (X → ℝ) → ℝ) (i j : X) (z : X → ℝ) (a b : ℂ) :
    conj (driftWeight H z • a) * (curvatureMultiplier H i j z • b) =
      conj a * (sitePartial j (sitePartial i H) z : ℂ) * b := by
  have he : driftWeight H z * curvatureMultiplier H i j z =
      sitePartial j (sitePartial i H) z := by
    unfold curvatureMultiplier
    rw [mul_comm, div_mul_cancel₀ _ (driftWeightPositive H z).ne']
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  calc
    _ = conj a * ((driftWeight H z * curvatureMultiplier H i j z : ℝ) : ℂ) * b := by
      push_cast
      ring
    _ = _ := by rw [he]

private theorem weightedMultiplier {H p : (X → ℝ) → ℝ} {M : ℝ} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 (gibbsLaw H)) (haw : MemLp (fun z => driftWeight H z • a z) 2 (gibbsLaw H))
    (hp : Continuous p) (hM : ∀ z, |p z| ≤ M * driftWeight H z) :
    MemLp (fun z => p z • a z) 2 (gibbsLaw H) := by
  refine haw.of_le_mul (c := M) (hp.aestronglyMeasurable.smul ha.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (driftWeightPositive H z), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)

theorem driftMemLp {H : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (ha : MemLp a 2 (gibbsLaw H))
    (haw : MemLp (fun z => driftWeight H z • a z) 2 (gibbsLaw H)) (i : X) :
    MemLp (fun z => sitePartial i H z • a z) 2 (gibbsLaw H) := by
  refine weightedMultiplier ha haw (smoothPartial hH i).continuous (M := 1) fun z => ?_
  rw [one_mul, ← sq_le_sq₀ (abs_nonneg _) (driftWeightPositive H z).le,
    sq_abs, driftWeightSq]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (sitePartial j H z)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem curvatureMemLp {H : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ} {M : ℝ}
    (hH : ContDiff ℝ ∞ H) (ha : MemLp a 2 (gibbsLaw H))
    (haw : MemLp (fun z => driftWeight H z • a z) 2 (gibbsLaw H)) (i j : X)
    (hP : ∀ z, |sitePartial j (sitePartial i H) z| ≤ M * driftWeight H z ^ 2) :
    MemLp (fun z => curvatureMultiplier H i j z • a z) 2 (gibbsLaw H) := by
  refine weightedMultiplier ha haw (curvatureContinuous hH i j) (M := M) fun z => ?_
  rw [curvatureMultiplier, abs_div, abs_of_pos (driftWeightPositive H z),
    div_le_iff₀ (driftWeightPositive H z), mul_assoc, ← pow_two]
  exact hP z

private theorem compactAdjointPair {H : (X → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {a b : (X → ℝ) → ℂ} {A B : (X → ℝ) → X → ℂ}
    (ha : IsWeakGrad (gibbsLaw H) a A) (hb : IsWeakGrad (gibbsLaw H) b B)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b)
    (hAc : ∀ i, HasCompactSupport (fun z => A z i))
    (hBc : ∀ i, HasCompactSupport (fun z => B z i)) (i j : X) :
    let da := fun z => -A z i + sitePartial i H z • a z
    let db := fun z => -B z j + sitePartial j H z • b z
    (∫ z, conj (da z) * db z ∂gibbsLaw H) =
      (∫ z, conj (A z j) * B z i ∂gibbsLaw H) +
        ∫ z, conj (a z) * (sitePartial j (sitePartial i H) z : ℂ) * b z ∂gibbsLaw H := by
  dsimp only
  have := hd.isProbabilityMeasure
  let μ := gibbsLaw H
  let ρ := fun n => (mollifier n).normed (volume : Measure (X → ℝ))
  let aN := fun n => mollify (ρ n) a
  let bN := fun n => mollify (ρ n) b
  let AN := fun n z i => mollify (ρ n) (fun y => A y i) z
  let BN := fun n z j => mollify (ρ n) (fun y => B y j) z
  have haV := gibbsMemLpCompact hH.continuous hd ha.1 hac
  have hbV := gibbsMemLpCompact hH.continuous hd hb.1 hbc
  have hAV (x : X) := gibbsMemLpCompact hH.continuous hd (ha.2.1 x) (hAc x)
  have hBV (x : X) := gibbsMemLpCompact hH.continuous hd (hb.2.1 x) (hBc x)
  obtain ⟨hdaN, hda, hdaT⟩ := compactMollifyLimit hH.continuous hd (smoothPartial hH i).continuous haV hac
  obtain ⟨hdbN, hdb, hdbT⟩ := compactMollifyLimit hH.continuous hd (smoothPartial hH j).continuous hbV hbc
  obtain ⟨hWaN, hWa, hWaT⟩ := compactMollifyLimit hH.continuous hd (driftWeightContinuous hH) haV hac
  obtain ⟨hWbN, hWb, hWbT⟩ := compactMollifyLimit hH.continuous hd (curvatureContinuous hH i j) hbV hbc
  have htA (x : X) : ∃ hN : ∀ n, MemLp (fun z => AN n z x) 2 μ,
      Tendsto (fun n => (hN n).toLp (fun z => AN n z x)) atTop
        (𝓝 ((ha.2.1 x).toLp (fun z => A z x))) := by
    obtain ⟨hN, _, ht⟩ := compactMollifyLimit (p := fun _ => 1) hH.continuous hd
      continuous_const (hAV x) (hAc x)
    exact ⟨fun n => by simpa only [one_smul] using hN n, by simpa only [AN, ρ, one_smul] using ht⟩
  have htB (x : X) : ∃ hN : ∀ n, MemLp (fun z => BN n z x) 2 μ,
      Tendsto (fun n => (hN n).toLp (fun z => BN n z x)) atTop
        (𝓝 ((hb.2.1 x).toLp (fun z => B z x))) := by
    obtain ⟨hN, _, ht⟩ := compactMollifyLimit (p := fun _ => 1) hH.continuous hd
      continuous_const (hBV x) (hBc x)
    exact ⟨fun n => by simpa only [one_smul] using hN n, by simpa only [BN, ρ, one_smul] using ht⟩
  choose hAN hAT using htA
  choose hBN hBT using htB
  have hta := (hAT i).neg.add hdaT
  have htb := (hBT j).neg.add hdbT
  simp only [← MemLp.toLp_neg, ← MemLp.toLp_add] at hta htb
  have hL := tendstoIntegralInner _ _ _ _ hta htb
  have hR₁ := tendstoIntegralInner (hAN j) (hBN i) (ha.2.1 j) (hb.2.1 i) (hAT j) (hBT i)
  have hR₂ := tendstoIntegralInner hWaN hWbN hWa hWb hWaT hWbT
  simp_rw [curvatureProduct] at hR₂
  refine tendsto_nhds_unique_of_eventuallyEq hL (hR₁.add hR₂) (Eventually.of_forall fun n => ?_)
  have hρs : ContDiff ℝ ∞ (ρ n) := (mollifier n).contDiff_normed
  have hρc : HasCompactSupport (ρ n) := (mollifier n).hasCompactSupport_normed
  have haL := haV.locallyIntegrable (by norm_num)
  have hbL := hbV.locallyIntegrable (by norm_num)
  have hsa := mollifySmooth hρs hρc haL
  have hsb := mollifySmooth hρs hρc hbL
  have heA (x : X) (z : X → ℝ) : partialAt (aN n) x z = AN n z x :=
    mollifyPartial hρs hρc haL ha x z
  have heB (x : X) (z : X → ℝ) : partialAt (bN n) x z = BN n z x :=
    mollifyPartial hρs hρc hbL hb x z
  have hpair := adjointPair hH hsa hsb (mollifyCompact hρc hac) (mollifyCompact hρc hbc) i j
  simp only [aN] at heA
  simp only [bN] at heB
  simp only [adjoint, heA, heB] at hpair
  exact hpair

theorem weakAdjointPair {H : (X → ℝ) → ℝ} {M : ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {a b : (X → ℝ) → ℂ} {A B : (X → ℝ) → X → ℂ}
    (ha : IsWeakGrad (gibbsLaw H) a A) (hb : IsWeakGrad (gibbsLaw H) b B)
    (hwa : MemLp (fun z => driftWeight H z • a z) 2 (gibbsLaw H))
    (hwb : MemLp (fun z => driftWeight H z • b z) 2 (gibbsLaw H)) (i j : X)
    (hP : ∀ z, |sitePartial j (sitePartial i H) z| ≤ M * driftWeight H z ^ 2) :
    let da := fun z => -A z i + sitePartial i H z • a z
    let db := fun z => -B z j + sitePartial j H z • b z
    (∫ z, conj (da z) * db z ∂gibbsLaw H) =
      (∫ z, conj (A z j) * B z i ∂gibbsLaw H) +
        ∫ z, conj (a z) * (sitePartial j (sitePartial i H) z : ℂ) * b z ∂gibbsLaw H := by
  dsimp only
  let μ := gibbsLaw H
  let aN := fun n z => cutoff n z • a z
  let bN := fun n z => cutoff n z • b z
  let AN := fun n z i => cutoff n z • A z i + partialAt (cutoff n) i z • a z
  let BN := fun n z j => cutoff n z • B z j + partialAt (cutoff n) j z • b z
  have haN (n : ℕ) : IsWeakGrad μ (aN n) (AN n) :=
    weakGradCutoff hH.continuous hd ha (cutoffSmooth n) (cutoffCompact n)
  have hbN (n : ℕ) : IsWeakGrad μ (bN n) (BN n) :=
    weakGradCutoff hH.continuous hd hb (cutoffSmooth n) (cutoffCompact n)
  have hAc (n : ℕ) (x : X) : HasCompactSupport (fun z => AN n z x) :=
    (cutoffCompact n).smul_right.add (compactPartial (cutoffCompact n) x).smul_right
  have hBc (n : ℕ) (x : X) : HasCompactSupport (fun z => BN n z x) :=
    (cutoffCompact n).smul_right.add (compactPartial (cutoffCompact n) x).smul_right
  have hAT (x : X) : Tendsto (fun n => ((haN n).2.1 x).toLp (fun z => AN n z x)) atTop
      (𝓝 ((ha.2.1 x).toLp (fun z => A z x))) := by
    have ht := (cutoffL2 (ha.2.1 x)).add (cutoffDerivativeL2 ha.1 x)
    simp only [← MemLp.toLp_add, add_zero, AN] at ht ⊢
    exact ht
  have hBT (x : X) : Tendsto (fun n => ((hbN n).2.1 x).toLp (fun z => BN n z x)) atTop
      (𝓝 ((hb.2.1 x).toLp (fun z => B z x))) := by
    have ht := (cutoffL2 (hb.2.1 x)).add (cutoffDerivativeL2 hb.1 x)
    simp only [← MemLp.toLp_add, add_zero, BN] at ht ⊢
    exact ht
  have htDa := (hAT i).neg.add (cutoffL2 (driftMemLp hH ha.1 hwa i))
  have htDb := (hBT j).neg.add (cutoffL2 (driftMemLp hH hb.1 hwb j))
  simp only [← MemLp.toLp_neg, ← MemLp.toLp_add] at htDa htDb
  have hL := tendstoIntegralInner _ _ _ _ htDa htDb
  have hR₁ := tendstoIntegralInner _ _ _ _ (hAT j) (hBT i)
  have hwB := curvatureMemLp hH hb.1 hwb i j hP
  have hR₂ := tendstoIntegralInner _ _ _ _ (cutoffL2 hwa) (cutoffL2 hwB)
  simp_rw [smul_smul, mul_comm (cutoff _ _), ← smul_smul] at hL hR₂
  simp_rw [curvatureProduct] at hR₂
  refine tendsto_nhds_unique_of_eventuallyEq hL (hR₁.add hR₂) (Eventually.of_forall fun n => ?_)
  exact compactAdjointPair hH hd (haN n) (hbN n) (cutoffCompact n).smul_right
    (cutoffCompact n).smul_right (hAc n) (hBc n) i j

end Phi44.Proofs.OneForm
