module

public import SigmaModel.Proofs.Step.WindowRetained.EnergyPath

/-! Joint path jets of the remaining scalar quadratic terms (L2028–L2034). -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {E I J O H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [Fintype J] [Fintype O] [Fintype H] {n : ℕ}
  (D : E → EnergyData I J O H n) (a : E) (K R : ℝ)

-- All the vector quantities entering U, Z and N share a single bound.
structure EnergyVectorJets : Prop where
  isoM_eq : ∀ t, (D t).isoM = (D a).isoM
  isoN_eq : ∀ t, (D t).isoN = (D a).isoN
  isoM : ∀ i j, |(D a).isoM i j| ≤ K
  isoN : ∀ i j, |(D a).isoN i j| ≤ K
  fine : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).X i) a R
  coarse : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).X' i) a R
  zeta : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).ζ i) a R
  carried : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).zw i) a R
  normal : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).Nζ i) a R
  obs : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).obs i) a R

variable {D : E → EnergyData I J O H n} {a : E} {K R : ℝ} (h : EnergyVectorJets D a K R)
  (hK : 0 ≤ K) (hR : 0 ≤ R)

include h in
omit [Fintype O] [Fintype H] in
theorem normal_square_path (i : H) :
    LiftFlatScore.JetAt 8 (fun t => (D t).N i) a (2 ^ 8 * R ^ 2 / 2) := by
  have he : (fun t => (D t).N i) =
      fun t => (2 : ℝ)⁻¹ • inner ℝ ((D t).Nζ i) ((D t).Nζ i) := by
    funext t
    simp [EnergyData.N, div_eq_mul_inv, mul_comm]
  rw [he]
  apply (((h.normal i).inner (h.normal i)).smul (2 : ℝ)⁻¹).mono
  simp only [Real.norm_eq_abs, abs_inv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  rfl

include h hK hR in
omit [Fintype H] in
theorem bondU_path (f : J) :
    LiftFlatScore.JetAt 8 (fun t => (D t).U f) a
      (2 * 2 ^ 8 * R *
        (Fintype.card (Fin 2 × I) * K * R + Fintype.card O * K * R + R)) := by
  have hi (i : Fin 2) : LiftFlatScore.JetAt 8 (fun t =>
      inner ℝ ((D t).ζ (i,f))
        (∑ ρ, (D t).isoM (Sum.inl ρ) (i,f) • (D t).X ρ +
          ∑ Y, (D t).isoM (Sum.inr Y) (i,f) • (D t).obs Y - (D t).X' (i,f))) a
      (2 ^ 8 * R *
        (Fintype.card (Fin 2 × I) * K * R + Fintype.card O * K * R + R)) := by
    simp only [h.isoM_eq]
    have h₁ := weighted_path_sum a (fun ρ t => (D t).X ρ)
      (fun ρ => (D a).isoM (Sum.inl ρ) (i,f)) K R hK hR
      (fun ρ => h.isoM (Sum.inl ρ) (i,f)) h.fine
    have h₂ := weighted_path_sum a (fun Y t => (D t).obs Y)
      (fun Y => (D a).isoM (Sum.inr Y) (i,f)) K R hK hR
      (fun Y => h.isoM (Sum.inr Y) (i,f)) h.obs
    exact (h.zeta (i,f)).inner ((h₁.add h₂).sub (h.coarse (i,f)))
  have H := LiftFlatScore.JetAt.sum Finset.univ (fun i _ => hi i)
  unfold EnergyData.U
  apply H.mono
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring_nf
  rfl

include h hK hR in
theorem bondZ_path (f : J) :
    LiftFlatScore.JetAt 8 (fun t => (D t).Z f) a
      (2 ^ 8 * R * (R + Fintype.card ((Fin 2 × I) ⊕ O) * K * R +
        Fintype.card H * K * R)) := by
  have hi (i : Fin 2) : LiftFlatScore.JetAt 8 (fun t =>
      inner ℝ ((D t).ζ (i,f)) ((D t).ζ (i,f) -
        ∑ ρ, (D t).isoM ρ (i,f) • (D t).zw ρ -
        ∑ j, (D t).isoN j (i,f) • (D t).Nζ j)) a
      (2 ^ 8 * R * (R + Fintype.card ((Fin 2 × I) ⊕ O) * K * R +
        Fintype.card H * K * R)) := by
    simp only [h.isoM_eq, h.isoN_eq]
    have h₁ := weighted_path_sum a (fun ρ t => (D t).zw ρ)
      (fun ρ => (D a).isoM ρ (i,f)) K R hK hR
      (fun ρ => h.isoM ρ (i,f)) h.carried
    have h₂ := weighted_path_sum a (fun j t => (D t).Nζ j)
      (fun j => (D a).isoN j (i,f)) K R hK hR
      (fun j => h.isoN j (i,f)) h.normal
    exact (h.zeta (i,f)).inner (((h.zeta (i,f)).sub h₁).sub h₂)
  have H := (LiftFlatScore.JetAt.sum Finset.univ (fun i _ => hi i)).smul (2 : ℝ)⁻¹
  have he : (fun t => (D t).Z f) = fun t =>
      (2 : ℝ)⁻¹ • ∑ i, inner ℝ ((D t).ζ (i,f)) ((D t).ζ (i,f) -
        ∑ ρ, (D t).isoM ρ (i,f) • (D t).zw ρ -
        ∑ j, (D t).isoN j (i,f) • (D t).Nζ j) := by
    funext t
    simp [EnergyData.Z, div_eq_mul_inv, mul_comm]
  rw [he]
  apply H.mono
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  rfl

end SigmaModel.WindowRetained

