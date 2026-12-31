module

public import Phi44Eps.Proofs.S9.LinearEquation.Laws
import Phi44Eps.Proofs.S9.LinearEquation.ForcingTerm
import Phi44Eps.Proofs.S9.LinearEquation.BlurMass
import Phi44Eps.Proofs.S9.LinearEquation.HeatJets
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The bound of the forcing

Paper `paper/phi44eps.tex`, e.src.sources (line 3267): in units of `r` the forcing `F_{ℓ,r}` is bounded by a function of the centres with the integral `C ∑_{j=2}^ℓ ḡ_r^{⌊j/2⌋} ‖T_{ℓ+1-j,r}‖` (`exists_forcing_bound`). It is the sum of the terms of `ForcingTerm`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r K c : ℝ}

/-! ### Sums of functionals -/

theorem IsBoundedBy.sum {ι : Type*} (s : Finset ι) {Φ : ι → (Space → ℝ) → (Fin l → Space → ℝ) → ℝ} {G : ι → (Fin l → Space) → ℝ≥0∞} (h : ∀ i ∈ s, IsBoundedBy ε r (Φ i) (G i)) (hG : ∀ i ∈ s, Measurable (G i)) :
    IsBoundedBy ε r (fun f v => ∑ i ∈ s, Φ i f v) fun b => ∑ i ∈ s, G i b := by
  intro f hf a q haq
  have h1 (b : Fin l → Space) : (∏ i, ENNReal.ofReal |a i (b i)|) * ((∑ i ∈ s, G i b) * amp f b) = ∑ i ∈ s, (∏ i, ENNReal.ofReal |a i (b i)|) * (G i b * amp f b) := by rw [sum_mul, mul_sum]
  simp only [h1]
  have hw : Measurable fun b : Fin l → Space => ∏ i, ENNReal.ofReal |a i (b i)| := Finset.measurable_prod _ fun s _ => ((haq.measurable_weight s).comp (measurable_pi_apply s)).norm.ennreal_ofReal
  rw [lintegral_finsetSum' (f := fun i b => (∏ i, ENNReal.ofReal |a i (b i)|) * (G i b * amp f b)) _ fun i hi => (hw.mul ((hG i hi).mul (measurable_amp hf))).aemeasurable]
  refine (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact sum_le_sum fun i hi => h i hi f hf a q haq

theorem IsBoundedBy.add {Φ Φ' : (Space → ℝ) → (Fin l → Space → ℝ) → ℝ} {G G' : (Fin l → Space) → ℝ≥0∞} (h : IsBoundedBy ε r Φ G) (h' : IsBoundedBy ε r Φ' G') (hG : Measurable G) (hG' : Measurable G') :
    IsBoundedBy ε r (fun f v => Φ f v + Φ' f v) fun b => G b + G' b := by
  have h1 := IsBoundedBy.sum (ε := ε) (r := r) (univ : Finset (Fin 2)) (Φ := ![Φ, Φ']) (G := ![G, G']) (fun i _ => by fin_cases i; exacts [h, h']) fun i _ => by fin_cases i; exacts [hG, hG']
  simpa [Fin.sum_univ_two] using h1

private theorem mass_sum {ι : Type*} (s : Finset ι) {G : ι → (Fin l → Space) → ℝ≥0∞} (hG : ∀ i ∈ s, Measurable (G i)) : mass (fun b => ∑ i ∈ s, G i b) = ∑ i ∈ s, mass (G i) := by
  simp only [mass, mul_sum]
  exact lintegral_finsetSum' _ fun i hi => (measurable_weight.mul (hG i hi)).aemeasurable

theorem mass_add {G G' : (Fin l → Space) → ℝ≥0∞} (hG : Measurable G) : mass (fun b => G b + G' b) = mass G + mass G' := by
  simp only [mass, mul_add]
  exact lintegral_add_left (measurable_weight.mul hG) _

theorem mass_const_mul {L : ℝ≥0∞} (hL : L ≠ ⊤) (G : (Fin l → Space) → ℝ≥0∞) : mass (fun b => L * G b) = L * mass G := by
  simp only [mass, mul_left_comm _ L]
  exact lintegral_const_mul' _ _ hL

/-! ### The forcing -/

private theorem forcing_eq (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (h : Space → ℝ) (v : Fin l → Space → ℝ) :
    twoLawForcing ε N g lam O r h v = ∑ I : Finset (Fin l) with 2 ≤ I.card, twoLawValue ε N g lam O r h (Fin.snoc (α := fun _ => Space → ℝ) (on Iᶜ v) (twoLawPush ε N g lam O r h v I)) := by
  refine sum_congr rfl fun I _ => ?_
  have h1 (i : Fin 2) : (fun j => lawSource ε N O i ((Fin.snoc (α := fun _ => Space → ℝ) (on Iᶜ v) (twoLawPush ε N g lam O r h v I) : Fin (Iᶜ.card + 1) → Space → ℝ) j)) =
      subfamilySnoc (fun j => lawSource ε N O i (v j)) Iᶜ (lawSource ε N O i (twoLawPush ε N g lam O r h v I)) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [subfamilySnoc, Fin.snoc_last, Fin.snoc_last]
    · rw [subfamilySnoc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl
  rw [twoLawValue, h1, h1, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  ring

/-- `α d_1` is bounded. -/
theorem exists_mass_const : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), |alphaExp ε * cutMass ε 1| ≤ κ := by
  obtain ⟨c, hc, C, h⟩ := InsertionMass.exists_cutMass_bounds le_rfl
  refine ⟨2 * |C|, by positivity, fun ε hε => ?_⟩
  obtain ⟨h1, h2⟩ := h ε hε
  rw [abs_mul, abs_of_nonneg (hc.le.trans h1)]
  have h3 : |alphaExp ε| ≤ 2 := by
    rw [alphaExp, abs_le]
    constructor <;> linarith [hε.1, hε.2]
  exact mul_le_mul h3 (h2.trans (le_abs_self C)) (hc.le.trans h1) (by norm_num)

/-- **The bound of the forcing** (e.src.sources). -/
theorem exists_forcing_bound (hl : 1 ≤ l) (hl8 : l ≤ 8) (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r c : ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space), JetSeriesIntegral.Stmt → ε ∈ Set.Icc (0 : ℝ) (1 / 5) →
    IsGoodLength ε N g lam r → HasCumulants ε N g lam r K c →
    ∃ G : (Fin l → Space) → ℝ≥0∞, Measurable G ∧ Invariant G ∧ IsBoundedBy ε r (twoLawForcing ε N g lam O r) G ∧
      mass G ≤ ENNReal.ofReal C * ∑ j ∈ Icc 2 l, ENNReal.ofReal (coupling ε N g lam r ^ (j / 2)) * norms ε N g lam O (l + 1 - j) r := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  obtain ⟨Ch, hCh0, hCh⟩ := exists_heat_jets
  obtain ⟨κ, hκ, hκe⟩ := exists_mass_const
  have hP : 0 ≤ P := (hψ.jet 0).nonneg
  choose! Q hQ hQe using exists_mass_blur_le
  let Λ : ℝ := 12 * (κ * (12 * Ch * P)) * P
  have hΛ : 0 ≤ Λ := by positivity
  let D : ℝ := Λ * ((∑ k ∈ range 9, Q k) * K)
  have hQ0 : 0 ≤ ∑ k ∈ range 9, Q k := sum_nonneg fun k hk => hQ k (by have := mem_range.1 hk; omega)
  have hD : 0 ≤ D := by positivity
  refine ⟨(2 ^ l : ℕ) * D, by positivity, fun {ε N g lam r c} O HJ hε H hC => ?_⟩
  let γ : ℕ → ℝ := fun j => coupling ε N g lam r ^ (j / 2)
  have hγ (j : ℕ) : 0 ≤ γ j := pow_nonneg hC.coupling_nonneg _
  let G (I : Finset (Fin l)) (b : Fin l → Space) : ℝ≥0∞ := ENNReal.ofReal (12 * (|alphaExp ε * cutMass ε 1| * (12 * Ch * P)) * P) *
    joined I (pushBound K c (γ I.card) (40 * (Iᶜ.card + 1))) (formSup (twoLawForm ε N g lam O (Iᶜ.card + 1) r)) b
  have hS (I : Finset (Fin l)) : Measurable (formSup (twoLawForm ε N g lam O (Iᶜ.card + 1) r)) := measurable_formSup O H (Nat.le_add_left 1 _)
  have hGm (I : Finset (Fin l)) : Measurable (G I) := (measurable_joined (measurable_pushBound _ _ _ _) (hS I)).const_mul _
  have hGi (I : Finset (Fin l)) : Invariant (G I) := fun b x => by
    simp only [G]
    rw [joined_shift (pushBound_shift _ _ _ _) (formSup_shift _)]
  have hmass (I : Finset (Fin l)) (hI : 2 ≤ I.card) : mass (G I) ≤ ENNReal.ofReal D * ∑ j ∈ Icc 2 l, ENNReal.ofReal (γ j) * norms ε N g lam O (l + 1 - j) r := by
    have hcard : I.card + Iᶜ.card = l := by rw [card_add_card_compl, Fintype.card_fin]
    simp only [G]
    rw [mass_const_mul ENNReal.ofReal_ne_top]
    have h1 := mass_joined_le (I := I) hl (measurable_pushBound K c (γ I.card) (40 * (Iᶜ.card + 1))) (hS I) (pushBound_shift _ _ _ _) (formSup_shift _)
    have h2 : mass (pushBound K c (γ I.card) (40 * (Iᶜ.card + 1)) : (Fin (I.card + 1) → Space) → ℝ≥0∞) ≤ ENNReal.ofReal (Q I.card * (K * γ I.card)) := hQe I.card (by omega) hK (hγ _) _ (by omega)
    have h3 : Q I.card ≤ ∑ k ∈ range 9, Q k := single_le_sum (f := Q) (fun k hk => hQ k (by have := mem_range.1 hk; omega)) (mem_range.2 (by omega))
    have h4 : mass (formSup (twoLawForm ε N g lam O (Iᶜ.card + 1) r)) = norms ε N g lam O (l + 1 - I.card) r := by
      rw [← formNorm_eq_mass, show l + 1 - I.card = Iᶜ.card + 1 by omega]
      rfl
    rw [h4] at h1
    have h5 : ENNReal.ofReal (12 * (|alphaExp ε * cutMass ε 1| * (12 * Ch * P)) * P) * ENNReal.ofReal (Q I.card * (K * γ I.card)) ≤ ENNReal.ofReal D * ENNReal.ofReal (γ I.card) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hD]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : 12 * (|alphaExp ε * cutMass ε 1| * (12 * Ch * P)) * P ≤ Λ := by
        have := hκe ε hε
        simp only [Λ]
        gcongr
      have h7 : Q I.card * (K * γ I.card) ≤ (∑ k ∈ range 9, Q k) * (K * γ I.card) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hK (hγ _))
      calc _ ≤ Λ * ((∑ k ∈ range 9, Q k) * (K * γ I.card)) := mul_le_mul h6 h7 (mul_nonneg (hQ _ (by omega)) (mul_nonneg hK (hγ _))) hΛ
        _ = _ := by
          simp only [D]
          ring
    calc _ ≤ ENNReal.ofReal (12 * (|alphaExp ε * cutMass ε 1| * (12 * Ch * P)) * P) * (ENNReal.ofReal (Q I.card * (K * γ I.card)) * norms ε N g lam O (l + 1 - I.card) r) := mul_le_mul_right (h1.trans (mul_le_mul_left h2 _)) _
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (γ I.card) * norms ε N g lam O (l + 1 - I.card) r := by
        rw [← mul_assoc]
        exact mul_le_mul_left h5 _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_right (single_le_sum (f := fun j => ENNReal.ofReal (γ j) * norms ε N g lam O (l + 1 - j) r) (fun _ _ => zero_le) (mem_Icc.2 ⟨hI, by omega⟩)) _
  refine ⟨fun b => ∑ I : Finset (Fin l) with 2 ≤ I.card, G I b, Finset.measurable_sum _ fun I _ => hGm I, fun b x => sum_congr rfl fun I _ => hGi I b x, ?_, ?_⟩
  · have h1 := IsBoundedBy.sum (ε := ε) (r := r) (univ.filter fun I : Finset (Fin l) => 2 ≤ I.card) (G := G) (fun I hI => forcing_term O H hC HJ hε hl8 (mem_filter.1 hI).2 hψ hCh) fun I _ => hGm I
    intro f hf a q haq
    rw [forcing_eq]
    exact h1 f hf a q haq
  · rw [mass_sum _ fun I _ => hGm I]
    refine (sum_le_card_nsmul _ _ _ fun I hI => hmass I (mem_filter.1 hI).2).trans ?_
    have h1 : (univ.filter fun I : Finset (Fin l) => 2 ≤ I.card).card ≤ 2 ^ l := (card_le_univ _).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc, nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.2 h1) _

end Phi44Eps.Proofs.LinearEq
