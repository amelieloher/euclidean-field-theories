module

public import SigmaModel.Proofs.Spin.Covariance.HarmonicTests

/-! L3683–L3686. Local Taylor errors and global polynomial envelopes for
the ordered harmonic coefficients. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinSource MeasureTheory
open scoped RealInnerProductSpace

/-- The coefficient data used by the two-test expansion. -/
structure HarmonicCoefficientData {X : Type} [Fintype X] {n : ℕ}
    (d : X → X → ℝ) (o : X) (e : Sph n) (σ η K : ℝ) (p : X → ℝ) where
  coeff : ∀ m : Fin 5, (Fin 1 → Fin n) → (Fin m.val → X × Fin n) → ℝ
  represents : ∀ m j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ^20) →
    spinWickEval (coeff m j) z = spinHarmonicJet e σ p m.val z j
  anchor : ∀ m j, (∑ v, |coeff m j v| * Real.exp (η * ∑ i, d o (v i).1)) ≤ K

/-- Coefficients for a mass-one row, with a common exponential weight. -/
theorem harmonic_coefficients (n : ℕ) (hn : 3 ≤ n) (η K : ℝ)
    (hη : 0 < η) (hK : 0 < K) :
    ∃ η' C : ℝ, 0 < η' ∧ 0 < C ∧
    ∀ {X : Type} [Fintype X] (d : X → X → ℝ) (o : X) (e : Sph n) (σ : ℝ),
      0 < σ → (∀ x, 0 ≤ d o x) → ∀ p : X → ℝ,
      (∑ x, p x) = 1 → (∑ x, Real.exp (η*d o x)*|p x|) ≤ K →
      Nonempty (HarmonicCoefficientData d o e σ η' C p) := by
  obtain ⟨η',C,hη',hC,H⟩ := harmonic_coefficient_family n 1 hn (by decide) η K hη hK
  refine ⟨η',C,hη',hC,?_⟩
  intro X _ d o e σ hσ hd p hp hrow
  obtain ⟨A,hA,hB⟩ := H d o e σ hσ hd p hp hrow
  exact ⟨⟨A,hA,hB⟩⟩

theorem harmonic_series_growth {X : Type} [Fintype X] {n : ℕ}
    {d : X → X → ℝ} {o : X} {e : Sph n} {σ η K : ℝ} {p : X → ℝ}
    (A : HarmonicCoefficientData d o e σ η K p) (hK : 0 ≤ K)
    (hd : ∀ x, 0 ≤ d o x) (hη : 0 ≤ η) (m : ℕ) (hm : m < 5) (z : X × Fin n → ℝ) :
    ‖harmonicSeries A.coeff m z‖ ≤ (Fintype.card (Fin 1 → Fin n) : ℝ)*K*(1+‖z‖)^4 := by
  rw [harmonicSeries]
  simp only [dite_eq_left hm]
  apply vector_polynomial_growth _ K hK _ (by omega)
  intro j
  refine (Finset.sum_le_sum (fun v _ => ?_)).trans (A.anchor ⟨m,hm⟩ j)
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg hη (Finset.sum_nonneg fun i _ => hd _)))

theorem harmonic_series_parity {X : Type} [Fintype X] {n : ℕ}
    (hn : 2 ≤ n) {d : X → X → ℝ} {o o' : X} {e : Sph n} {σ η K : ℝ}
    {p q : X → ℝ}
    (A : HarmonicCoefficientData d o e σ η K p)
    (B : HarmonicCoefficientData d o' e σ η K q)
    (hσ : 1 < σ) (hnσ : (n : ℝ) ≤ σ^2)
    (m k : ℕ) (z w : X × Fin n → ℝ) (hz : ‖z‖ ≤ σ^16) (hw : ‖w‖ ≤ σ^16)
    (ho : Odd (m+k)) :
    inner ℝ (harmonicSeries A.coeff m z) (harmonicSeries B.coeff k w) = 0 := by
  by_cases hm : m < 5
  · by_cases hk : k < 5
    · rw [series_matches_jet A.coeff e σ p A.represents m hm z
          (fun x => (harmonic_radius_room (by omega) hσ hnσ z hz x).2),
        series_matches_jet B.coeff e σ q B.represents k hk w
          (fun x => (harmonic_radius_room (by omega) hσ hnσ w hw x).2)]
      exact mixed_harmonic_parity hn e σ σ p q m k ho z w
    · simp [harmonicSeries,hk]
  · simp [harmonicSeries,hm]

/-- Taylor expansion of a mass-one row after subtracting the pole harmonic. -/
theorem harmonic_series_taylor (n : ℕ) (hn : 3 ≤ n) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧ ∃ d₀ : ℕ,
    ∀ b σ : ℝ, b₀ ≤ b → 1 < σ → σ ≤ 2*(1+Real.log b) → (n : ℝ) ≤ σ^2 →
      ∀ {X : Type} [Fintype X] (d : X → X → ℝ) (o : X) (e : Sph n) (η Q : ℝ)
        (p : X → ℝ), (∑ x, p x) = 1 → (∑ x, |p x|) ≤ K →
      ∀ A : HarmonicCoefficientData d o e σ η Q p,
      ∀ z, ‖z‖ ≤ σ^16 →
        ‖spinLinear (n := n) 1 p (fun x => spinChartReadAmbient e (spinNoise b) σ z x) -
          harmonic 1 (e : Amb n) -
          ∑ m ∈ Finset.Icc 1 4, spinNoise b^m • harmonicSeries A.coeff m z‖ ≤
          C*spinNoise b^5*σ^d₀ := by
  obtain ⟨C,b₀,d₀,hC,hb₀,H⟩ := SpinHarmonicExpansion.proof n 1 hn (by decide) K hK
  refine ⟨C,b₀,hC,hb₀,d₀,?_⟩
  intro b σ hb hσ hσ' hnσ X _ d o e η Q p hp hmass A z hz
  have hroom := harmonic_radius_room (by omega : 1 ≤ n) hσ hnσ z hz
  have h := H b σ hb hσ.le hσ' e p hp hmass z (fun x => (hroom x).1)
  have hs : (∑ m ∈ Finset.Icc 1 4, spinNoise b^m • harmonicSeries A.coeff m z) =
      ∑ m ∈ Finset.Icc 1 4, spinNoise b^m • spinHarmonicJet (l := 1) e σ p m z := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [series_matches_jet A.coeff e σ p A.represents m (by
      have := Finset.mem_Icc.mp hm
      omega) z (fun x => (hroom x).2)]
  rw [hs]
  have he : Finset.range 5 = insert 0 (Finset.Icc 1 4) := by decide
  change ‖_ - ∑ m ∈ Finset.range 5, spinNoise b^m •
    spinHarmonicJet (l := 1) e σ p m z‖ + _ ≤ _ at h
  rw [he, Finset.sum_insert (by decide), pow_zero, one_smul,
    harmonic_jet_zero e σ p hp z] at h
  rw [sub_sub]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans h

end SigmaModel.SpinCovarianceProof
