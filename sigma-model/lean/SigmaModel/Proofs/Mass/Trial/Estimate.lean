module

public import SigmaModel.Proofs.Mass.Trial.Exterior

/-! Combining the two rotation estimates on the closed graph for MassAngleTrial,
L6366–L6371. -/

public section

open MeasureTheory

namespace SigmaModel.MassTrial

open FormCalc

variable {n R : ℕ} [NeZero R] {μ : Measure (Config (Site R R) n)}

theorem rotation_sub (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (D E : FormSp ℝ μ 1) :
    (fun q => massRotationAction o ℓ M A (D-E) q) =ᵐ[μ]
      fun q => massRotationAction o ℓ M A D q - massRotationAction o ℓ M A E q := by
  filter_upwards [Lp.coeFn_sub D.val E.val] with q hq
  unfold massRotationAction
  change ∑ x ∈ massRotationBox o ℓ M, massRotationProfile o ℓ M x *
      ∑ i : Fin n, (rotField A q x) i * ((D.val - E.val) q) (fun _ => (x,i)) = _
  rw [hq]
  simp only [Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- A weighted derivative integral is controlled by the scalar error and the two
gradient norms via the two graph tests. -/
theorem weighted_trial {β C₁ C₂ : ℝ} {ℓ M : ℕ}
    (hC₁ : 0 ≤ C₁) (s : ℝ) (hs : 0 ≤ s)
    (hscore : MassRotationEstimate n R β ℓ M (fun f d => C₁ * (f + s*d)))
    (hres : MassRotationEstimate n R β ℓ M (fun _ d => C₂*d))
    (o : Site R R) (a : Fin n × Fin n) (ha : a ∈ planes n)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχb : ∀ q, |χ q| ≤ 1)
    (hχdep : DependsOn χ (↑(massRotationBox o ℓ M) : Set (Site R R))ᶜ)
    (W V : extGraph ℝ (torusLaw β R R n) (fun _ => 1) 0) :
    |∫ q, χ q * massRotationAction o ℓ M (planeGen a.1 a.2) W.val.snd q
        ∂torusLaw β R R n| ≤
    C₁ * (‖W.val.fst - V.val.fst‖ + s*(‖W.val.snd‖+‖V.val.snd‖)) +
      C₂*‖V.val.snd‖ := by
  let A := planeGen a.1 a.2
  let ν := torusLaw β R R n
  let f := fun q => χ q * massRotationAction o ℓ M A (W-V).val.snd q
  let g := fun q => χ q * massRotationAction o ℓ M A V.val.snd q
  let w := fun q => χ q * massRotationAction o ℓ M A W.val.snd q
  obtain ⟨hf, hb₁⟩ := hscore o a ha χ hχ hχb hχdep (W-V)
  obtain ⟨hg, hb₂⟩ := hres o a ha χ hχ hχb hχdep V
  have h_ae : w =ᵐ[ν] fun q => f q + g q := by
    filter_upwards [rotation_sub o ℓ M A W.val.snd V.val.snd] with q hq
    change χ q * massRotationAction o ℓ M A W.val.snd q =
      χ q * massRotationAction o ℓ M A (W.val.snd - V.val.snd) q +
        χ q * massRotationAction o ℓ M A V.val.snd q
    rw [hq]
    ring
  change Integrable f ν at hf
  change Integrable g ν at hg
  change |∫ q, f q ∂ν| ≤ C₁*(‖W.val.fst - V.val.fst‖ +
    s*‖W.val.snd - V.val.snd‖) at hb₁
  change |∫ q, g q ∂ν| ≤ C₂*‖V.val.snd‖ at hb₂
  change |∫ q, w q ∂ν| ≤ _
  rw [integral_congr_ae h_ae, integral_add hf hg]
  calc
    _ ≤ |∫ q, f q ∂ν| + |∫ q, g q ∂ν| := abs_add_le _ _
    _ ≤ _ := add_le_add (hb₁.trans (by
      gcongr
      exact norm_sub_le _ _)) hb₂

end SigmaModel.MassTrial
