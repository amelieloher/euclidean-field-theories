module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry
public import SigmaModel.Proofs.Lift.FlatCost.Read

/-!
# Height and tangent chart expansions (L4028–L4033)

The positive graph height admits an exact quadratic remainder factor, uniformly
through the required derivatives.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.LiftSource

open LiftFlatScore Tools

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Uniform jets of the positive graph height, its reciprocal denominator and
the height error after subtracting the quadratic term. -/
theorem height_jets (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (u : E → V) (p : E) (R g : ℝ), 1 ≤ R → |g| * R ≤ 1 / 2 →
        JetAt r u p R →
          let h := fun t => Real.sqrt (1 - g ^ 2 * ‖u t‖ ^ 2)
          JetAt r (fun t => (1 + h t)⁻¹) p C ∧
          JetAt r (fun t => h t - 1) p (C * g ^ 2 * R ^ 2) ∧
          JetAt r (fun t => h t - 1 + g ^ 2 * ‖u t‖ ^ 2 / 2) p
            (C ^ 2 * 2 ^ r * g ^ 4 * R ^ 4) := by
  obtain ⟨A, hA, hAjet⟩ := jetAt_sqrt r (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1))
    (fun _ h => (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1)
  obtain ⟨B, hB, hBjet⟩ := jetAt_inv r (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    (fun _ h => zero_lt_one.trans_le h.1)
  let A₀ := A * (1 + 2 ^ r) ^ r
  let B₀ := B * (1 + A₀) ^ r
  let C := B₀ * 2 ^ r * 2 ^ r
  have hA₀ : 1 ≤ A₀ := by
    dsimp [A₀]
    exact one_le_mul_of_one_le_of_one_le hA
      (one_le_pow₀ (by exact le_add_of_nonneg_right (pow_nonneg (by norm_num) r)))
  have hB₀ : 1 ≤ B₀ := by
    dsimp [B₀]
    exact one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith))
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB₀ (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by norm_num))
  refine ⟨C, hC, ?_⟩
  intro E V _ _ _ _ u p R g hR hg hu
  let v := fun t => g ^ 2 * ‖u t‖ ^ 2
  let h := fun t => Real.sqrt (1 - v t)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hsmall : g ^ 2 * R ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg g) hR₀) hg 2
    rw [mul_pow, sq_abs] at h
    norm_num at h
    exact h
  have hv : JetAt r v p (g ^ 2 * (2 ^ r * R * R)) := by
    have h := (hu.inner hu).smul (g ^ 2)
    simpa only [v, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg g),
      smul_eq_mul] using h
  have hval : ‖u p‖ ≤ R := by
    simpa only [norm_iteratedFDeriv_zero] using hu.norm_le 0 (Nat.zero_le r)
  have hval' : 0 ≤ v p ∧ v p ≤ 1 / 4 := by
    exact ⟨by dsimp [v]; positivity, (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hval _) (sq_nonneg g)).trans hsmall⟩
  have hv' : JetAt r v p (2 ^ r) := hv.mono (by
    calc
      _ = 2 ^ r * (g ^ 2 * R ^ 2) := by ring
      _ ≤ 2 ^ r * 1 := mul_le_mul_of_nonneg_left (hsmall.trans (by norm_num)) (by positivity)
      _ = _ := mul_one _)
  have hrad := (JetAt.const r (1 : ℝ) p).sub hv'
  have hrad' : JetAt r (fun t => 1 - v t) p (1 + 2 ^ r) := by simpa using hrad
  have hmem : 1 - v p ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hval'.2],
    by linarith [hval'.1]⟩
  have hj : JetAt r h p A₀ := by
    have h := hAjet hrad' hmem
    rw [max_eq_right (by exact le_add_of_nonneg_right (pow_nonneg (by norm_num) r))] at h
    exact h
  have hh : 0 ≤ h p ∧ h p ≤ 1 :=
    ⟨Real.sqrt_nonneg _, by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      rw [Real.sq_sqrt (by linarith [hval'.2])]
      linarith [hval'.1]⟩
  have hdenom : JetAt r (fun t => 1 + h t) p (1 + A₀) := by
    simpa using (JetAt.const r (1 : ℝ) p).add hj
  have hinv : JetAt r (fun t => (1 + h t)⁻¹) p B₀ := by
    have h := hBjet hdenom (show 1 + h p ∈ Set.Icc (1 : ℝ) 2 from
      ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    rw [max_eq_right (by linarith : 1 ≤ 1 + A₀)] at h
    exact h
  have hpos : ∀ᶠ t in 𝓝 p, 0 < 1 - v t :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hrad'.smooth.continuousAt
      (show 0 < 1 - v p by linarith [hval'.2])
  have hidentity : (fun t => h t - 1) =ᶠ[𝓝 p] fun t => -(v t * (1 + h t)⁻¹) := by
    filter_upwards [hpos] with t ht
    have hsq : h t ^ 2 = 1 - v t := Real.sq_sqrt ht.le
    have hne : 1 + h t ≠ 0 := by dsimp [h]; positivity
    field_simp [hne]
    nlinarith only [hsq]
  have hdiff : JetAt r (fun t => h t - 1) p (C * g ^ 2 * R ^ 2) := by
    have h := (hv.mul hinv).smul (-1)
    have h' := h.congr (hidentity.mono fun t ht => by simpa only [neg_one_smul] using ht)
    refine h'.mono ?_
    dsimp only [C]
    rw [Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    ring_nf
    exact le_rfl
  have hquad :
      (fun t => h t - 1 + g ^ 2 * ‖u t‖ ^ 2 / 2) =ᶠ[𝓝 p]
        fun t => (-1 / 2 : ℝ) • ((h t - 1) * (h t - 1)) := by
    filter_upwards [hpos] with t ht
    have hsq : h t ^ 2 = 1 - g ^ 2 * ‖u t‖ ^ 2 := Real.sq_sqrt ht.le
    simp only [smul_eq_mul]
    nlinarith only [hsq]
  refine ⟨hinv.mono ?_, hdiff, ((hdiff.mul hdiff).smul (-1 / 2)).congr hquad |>.mono ?_⟩
  · dsimp [C]
    have htwo : 1 ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_right (zero_le_one.trans hB₀) htwo).trans
      (le_mul_of_one_le_right (by positivity) htwo)
  · rw [Real.norm_eq_abs, abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
    calc
      _ = (1 / 2 : ℝ) * (C ^ 2 * 2 ^ r * g ^ 4 * R ^ 4) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)

/-- The tangent coordinate readout differs from the sum of the two projected
coordinates by a second-order noise term. -/
theorem tangentRead_jets (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (u z : E → Amb n) (p : E) (R g : ℝ), 1 ≤ R → |g| * R ≤ 1 / 2 →
        JetAt r u p R → JetAt r z p R →
        JetAt r (fun t => LiftFlat.tangentRead (g ^ 2) (u t) (z t) - (u t + z t)) p
          (C * g ^ 2 * R ^ 3) := by
  obtain ⟨A, hA, hjet⟩ := height_jets r
  let C := 2 ^ r * (A + 2 ^ r * (2 ^ r) * A)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (hA.trans (le_add_of_nonneg_right (by positivity [zero_le_one.trans hA])))
  refine ⟨C, hC, ?_⟩
  intro E _ _ u z p R g hR hg hu hz
  obtain ⟨hi, _, _⟩ := hjet u p R g hR hg hu
  obtain ⟨_, hd, _⟩ := hjet z p R g hR hg hz
  have hI := (hu.inner hz).smul (g ^ 2)
  have hM := hI.mul hi
  have hD := hd.sub hM
  have h := hD.smul_fun hu
  have he : (fun t => LiftFlat.tangentRead (g ^ 2) (u t) (z t) - (u t + z t)) =
      fun t => (Real.sqrt (1 - g ^ 2 * ‖z t‖ ^ 2) - 1 -
        (g ^ 2 • inner ℝ (u t) (z t)) * (1 + Real.sqrt (1 - g ^ 2 * ‖u t‖ ^ 2))⁻¹) • u t := by
    funext t
    unfold LiftFlat.tangentRead LiftFlat.graphHeight
    rw [smul_eq_mul, div_eq_mul_inv]
    module
  rw [he]
  refine h.mono ?_
  dsimp only [C]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g)]
  ring_nf
  exact le_rfl

end SigmaModel.LiftSource


