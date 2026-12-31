module

public import SigmaModel.Proofs.Step.WindowRetained.SamplePathJets
public import SigmaModel.Proofs.Step.WindowRetained.AttachmentJets
public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets

/-! Tail derivatives of the masked ordinary exponents, L2028–L2034.
Large sample coordinates give a zero germ; on the other chart the estimates are polynomial. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B P : Finset G')
  (V : D → Config G' n) (Z : X.free B ∅ × Fin n → ℝ) (a : D) (R : ℝ)

/-- Only the attachment coordinates and their parents are needed to decide the
smooth chart and differentiate the attachment cutoff. -/
structure AnglePathBudget : Prop where
  parent : ∀ x : X.free B ∅, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
    LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) x : Amb n)) a R
  coord : ∀ x : X.free B ∅, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
    LiftFlatScore.JetAt 8 (fun t => sampleCoord X B (V t) Z x) a R

/-- Every masked first power and its second power have a tail budget. The exponent
itself only needs a derivative bound on the small-coordinate branch. -/
theorem masked_exponent_path_budget (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X : StepOn 𝕜 n G G') (B P : Finset G')
      (V : D → Config G' n) (Z : X.free B ∅ × Fin n → ℝ) (a : D) (R t N : ℝ),
        1 ≤ R → 0 < t → t ≤ 1 → 0 ≤ N →
        0 < X.Kc * X.u → 3 * X.Kc * X.u ≤ 1 / 8 →
        t ≤ (3 * X.Kc * X.u) ^ 2 - (2 * X.Kc * X.u) ^ 2 →
        AnglePathBudget X B P V Z a R →
        ∀ f : D → ℝ,
          ((∀ x : X.free B ∅, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
            ‖sampleCoord X B (V a) Z x‖ ≤ 1 / 3) → LiftFlatScore.JetAt 8 f a N) →
          let A := ((1 + ((X.free B ∅).card : ℝ)) * (C * t⁻¹ ^ 8 * R ^ 128)) ^ 8
          let χ := fun y => X.att (X.calmState B (V y) Z) P
          LiftFlatScore.JetAt 8 (fun y => χ y * f y) a (2 ^ 8 * A * N) ∧
          LiftFlatScore.JetAt 8 (fun y => χ y * f y ^ 2 / 2) a
            ((2 ^ 16 * A * N ^ 2) / 2) := by
  obtain ⟨C₀,hC₀,hcut⟩ := att_path_jet
  obtain ⟨C₁,hC₁,hspin⟩ := sampled_spin_path_jet n
  let C := C₀ * C₁ ^ 16
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hC₁)
  refine ⟨C,hC,?_⟩
  intro 𝕜 G G' D _ _ _ _ _ X B P V Z a R t N hR ht ht₁ hN hKu hcap hgap h hF hf A χ
  by_cases hsmall : ∀ x : X.free B ∅,
      X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
      ‖sampleCoord X B (V a) Z x‖ ≤ 1 / 3
  · let R' := C₁ * R ^ 8
    have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hR)
    have hRR : R ≤ R' := (le_self_pow₀ hR (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) hC₁)
    have hχ := hcut X B P V (fun y => (X.calmState B (V y) Z).q)
      a R' t hR' ht ht₁ hgap (fun y hy => by
        obtain ⟨hy',hY⟩ := Finset.mem_filter.mp hy
        exact ⟨(h.parent ⟨y,hy'⟩ hY).mono hRR,
          hspin X B V a Z ⟨y,hy'⟩ R hR (hsmall ⟨y,hy'⟩ hY)
            (h.parent ⟨y,hy'⟩ hY) (h.coord ⟨y,hy'⟩ hY)⟩)
    have hχ' : LiftFlatScore.JetAt 8 (fun y => X.att (X.calmState B (V y) Z) P) a A := by
      apply hχ.mono
      dsimp [A, C, R']
      simp only [mul_pow, ← pow_mul]
      norm_num
      ring_nf
      rfl
    have hχ'' : LiftFlatScore.JetAt 8 χ a A := hχ'
    have H := LiftFlatScore.JetAt.mul hχ'' (hf hsmall)
    refine ⟨H, ?_⟩
    have hs := (hχ''.mul ((hf hsmall).mul (hf hsmall))).smul ((2 : ℝ)⁻¹)
    have he : (fun y => χ y * hF y ^ 2 / 2) =
        fun y => (2 : ℝ)⁻¹ • (χ y * (hF y * hF y)) := by
      funext y
      simp [pow_two, div_eq_mul_inv, mul_comm]
    rw [he]
    apply hs.mono
    rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
    rfl
  · push Not at hsmall
    obtain ⟨y,hy,hy'⟩ := hsmall
    have hzero := att_large_coord_germ X B V Z P a y hy hKu hcap
      (h.coord y hy).1.continuousAt hy'
    have hz₁ : (fun y => χ y * hF y) =ᶠ[nhds a] fun _ => 0 := by
      filter_upwards [hzero] with y hy
      simp [χ, hy]
    have hz₂ : (fun y => χ y * hF y ^ 2 / 2) =ᶠ[nhds a] fun _ => 0 := by
      filter_upwards [hzero] with y hy
      simp [χ, hy]
    have h1 := IntegralBase.zero_germ_bound (r := 8) hz₁ 1
    have h2 := IntegralBase.zero_germ_bound (r := 8) hz₂ 1
    refine ⟨⟨h1.1, fun k hk => (h1.2 k hk).trans ?_⟩,
      ⟨h2.1, fun k hk => (h2.2 k hk).trans ?_⟩⟩
    all_goals
      simp only [zero_mul]
      dsimp [A]
      positivity

end SigmaModel.WindowRetained
