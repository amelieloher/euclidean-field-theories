module

public import SigmaModel.Proofs.Step.Nominal.PolyGeometry
public import SigmaModel.Proofs.Step.Nominal.RelativeJets
public import SigmaModel.Proofs.Step.Nominal.GraphJet

/-! Small rotation jets for each polynomial term of NominalTerms (L2086–L2089). -/

public section

namespace SigmaModel.Nominal

open Tools LocSiteSums

theorem average_jet {G I : Type} {n r : ℕ} {u B : ℝ}
    {V : Config G n} (S : Finset I) (f : I → Config G n → ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ S, JetAt r u (f i) V B) :
    JetAt r u (fun q => (∑ i ∈ S, f i q) / S.card) V B := by
  classical
  by_cases hs : S.card = 0
  · simp only [hs, Nat.cast_zero, div_zero]
    exact jetAt_mono (jetAt_const (0 : ℝ)) (by simpa using hB)
  have hs' : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hj := jetAt_smul (jetAt_sum S f (fun _ => B) h) (S.card : ℝ)⁻¹
  simp only [Finset.sum_const, nsmul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hs'.le)] at hj
  have he : (S.card : ℝ)⁻¹ * ((S.card : ℝ) * B) = B := by
    field_simp
  rw [he] at hj
  simpa only [smul_eq_mul, div_eq_inv_mul, mul_comm (↑S.card : ℝ)⁻¹] using hj

private theorem tangent_read {n : ℕ} (Y : Lattice) (d : Site 0 0) (q : Config Lattice n) :
    tangAt (Periods.plane.extend q) (toPlane Y) (toPlane Y + d) =
      tang (q Y : Amb n) (q (Y + toLattice d) : Amb n) := by
  simp [tangAt, Periods.extend, Periods.plane, toLattice_add, toLattice_toPlane]

private theorem unit_square_jet {n : ℕ} {u D : ℝ} {V : Config Lattice n} {Y : Lattice}
    (h : ∀ i : Fin 2,
      JetAt 8 u (fun q => tang (q Y : Amb n) (q (Y + unitStep i) : Amb n)) V D ∧
      JetAt 8 u (fun q => tang (q Y : Amb n) (q (Y - unitStep i) : Amb n)) V D) :
    JetAt 8 u (fun q => unitSquare (Periods.plane.extend q) (toPlane Y)) V
      (2 ^ (8 : ℕ) * ((9 : ℝ) ^ 8) ^ 2 * D^2) := by
  let Q : ℝ := 2 ^ 8 * ((9 : ℝ) ^ 8) ^ 2
  let f (i : Fin 2) (q : Config Lattice n) :=
    ‖tang (q Y : Amb n) (q (Y + unitStep i) : Amb n)‖^2 +
    ‖tang (q Y : Amb n) (q (Y - unitStep i) : Amb n)‖^2
  have hf (i : Fin 2) : JetAt 8 u (f i) V (2 * Q * D^2) := by
    have h₁ := jetAt_inner (h i).1 (h i).1
    have h₂ := jetAt_inner (h i).2 (h i).2
    have hj := jetAt_add h₁ h₂
    convert hj using 1
    · funext q
      simp [f]
    · dsimp [Q]
      ring
  have hj := jetAt_smul (jetAt_sum Finset.univ f (fun _ => 2 * Q * D^2)
    (fun i _ => hf i)) (1 / 4)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hj
  convert hj using 1
  · funext q
    unfold unitSquare
    simp only [sub_eq_add_neg, tangent_read, toLattice_step, f, smul_eq_mul]
    have ht (i : Fin 2) : toLattice (-step 0 0 i) = -unitStep i := by
      fin_cases i <;> ext j <;> fin_cases j <;> decide
    simp only [ht]
    ring
  · dsimp [Q]
    rw [abs_of_nonneg (by norm_num)]
    ring

/-- The unnormalized polynomial term has a uniform jet budget with one power of the
short-chord threshold per relative spin. -/
theorem poly_uniform_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (R : Restoration 𝕜 n) {h : ℕ},
      1 ≤ h → h ≤ 3 → ∀ (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0)
      (u : ℝ) (q : Config Lattice n), 0 ≤ u → u ≤ 1 →
      (∀ e ∈ R.graph Y d, ‖Periods.plane.diff q e‖ < 4 * u) →
      JetAt 8 u (fun V => polyTermOn R.sym d (toPlane Y) (Periods.plane.extend V)) q
        (C * u ^ (2*h) * (polyRadius d : ℝ)^6 * ExpPolynomialTerms.displacementProduct d) := by
  obtain ⟨D, hD, hrel⟩ := relative_tang_jet n 8
  let Q : ℝ := 2 ^ 8 * ((9 : ℝ) ^ 8) ^ 2
  let A := Q^2 * (4*D)^2
  let C := A^3 + 2*Q*(4*D)^2
  have hQ : 1 ≤ Q := by norm_num [Q]
  have hA : 1 ≤ A := by
    dsimp [A]
    have h₁ : 1 ≤ Q^2 := one_le_pow₀ hQ
    have h₂ : 1 ≤ (4*D)^2 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  have hC : 1 ≤ C := (one_le_pow₀ hA).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, ?_⟩
  intro 𝕜 _ R h hh hh' Y d u q hu hu₁ hq
  let N : ℝ := polyRadius d
  have hN : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ polyRadius d by unfold polyRadius; omega)
  have huN : u ≤ 4*u*N := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hN), hu]
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨hunits, hpoly⟩ := poly_chords R Y d q hu hq
  let f (γ : Bool × Bool × Bool) (i : Fin h) (V : Config Lattice n) :=
    inner ℝ (tang (V Y : Amb n) (V (Y + toLattice (sqMap γ (d i).1)) : Amb n))
      (tang (V Y : Amb n) (V (Y + toLattice (sqMap γ (d i).2)) : Amb n))
  have hf γ (hγ : γ ∈ R.sym) i : JetAt 8 u (f γ i) q (Q*(D*(4*u*N))^2) := by
    have h₁ := hrel Lattice q Y _ u (4*u*N) hu hu₁ huN (hpoly γ hγ i).1
    have h₂ := hrel Lattice q Y _ u (4*u*N) hu hu₁ huN (hpoly γ hγ i).2
    convert jetAt_inner h₁ h₂ using 1
    dsimp [Q]
    ring
  have hp γ (hγ : γ ∈ R.sym) : JetAt 8 u (fun V => ∏ i, f γ i V) q
      ((A*u^2*N^2)^h) := by
    have hp := spin_jet_prod Finset.univ (f γ) (by positivity)
      (fun i _ => hf γ hγ i)
    convert hp using 1
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 1
    dsimp [Q, A]
    ring
  have hav := average_jet R.sym (fun γ V => ∏ i, f γ i V) (by positivity) hp
  have hdp : 1 ≤ ExpPolynomialTerms.displacementProduct d := by
    unfold ExpPolynomialTerms.displacementProduct
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun i _ =>
          one_le_mul_of_one_le_of_one_le
            (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hmain : (A*u^2*N^2)^h ≤ A^3*u^(2*h)*N^6 *
      ExpPolynomialTerms.displacementProduct d := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h₁ := pow_le_pow_right₀ hA hh'
    have h₂ := pow_le_pow_right₀ hN (show 2*h ≤ 6 by omega)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
      (by positivity) (by positivity)).trans (le_mul_of_one_le_right (by positivity) hdp)
  have ht : JetAt 8 u (fun V => unitSquare (Periods.plane.extend V) (toPlane Y)) q
      (Q*(D*(4*u))^2) := by
    apply unit_square_jet
    intro i
    exact ⟨hrel Lattice q Y _ u (4*u) hu hu₁ (by linarith) (hunits i).1,
      hrel Lattice q Y _ u (4*u) hu hu₁ (by linarith) (hunits i).2⟩
  simp only [polyTermOn, tangent_read]
  change JetAt 8 u (fun V => (∑ γ ∈ R.sym, ∏ i, f γ i V) / R.sym.card -
    if h = 1 then (∑ i, dispInner (d i).1 (d i).2) *
      unitSquare (Periods.plane.extend V) (toPlane Y) else 0) q _
  by_cases he : h = 1
  · subst h
    simp only [ite_true, Fin.sum_univ_one]
    have hc := jetAt_smul ht (dispInner (d 0).1 (d 0).2)
    have hj := jetAt_sub hav hc
    refine jetAt_mono hj ?_
    have hd := ExpPolynomialTerms.dispInner_le (d 0).1 (d 0).2
    have hd' : |dispInner (d 0).1 (d 0).2| ≤
        2 * ExpPolynomialTerms.displacementProduct d := by
      simpa [ExpPolynomialTerms.displacementProduct, mul_assoc] using hd
    calc
      _ ≤ A^3*u^(2*1)*N^6 * ExpPolynomialTerms.displacementProduct d +
          (2 * ExpPolynomialTerms.displacementProduct d) * (Q*(D*(4*u))^2) := by gcongr
      _ ≤ C*u^(2*1)*N^6 * ExpPolynomialTerms.displacementProduct d := by
        have hn6 : 1 ≤ N^6 := one_le_pow₀ hN
        dsimp [C]
        have hh := mul_le_mul_of_nonneg_left hn6
          (show 0 ≤ 2*Q*(4*D)^2*u^2*ExpPolynomialTerms.displacementProduct d by positivity)
        nlinarith only [hh]
  · simp only [he, ite_false, sub_zero]
    exact jetAt_mono hav (hmain.trans (by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_add_of_nonneg_right (by positivity)))

end SigmaModel.Nominal
