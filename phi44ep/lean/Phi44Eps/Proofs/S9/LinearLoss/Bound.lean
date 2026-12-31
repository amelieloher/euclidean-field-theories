module

public import Phi44Eps.Proofs.S9.LinearLoss.Forcing
import Phi44Eps.Proofs.S10.LateLaw.JetForms

/-!
# Summing the terms of the forcing

Paper `paper/phi44eps.tex`, lines 3266–3276. Every nonempty term with at
least two derivatives on the drift has a coupling factor. The forcing
from `S` is its jet norm.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

open KernelNorm

variable {l : ℕ}

private theorem mass_add {A B : (Fin l → Space) → ℝ≥0∞} (hA : Measurable A) :
    mass (fun b => A b + B b) = mass A + mass B := by
  simp only [mass, mul_add]
  exact lintegral_add_left (measurable_weight.mul hA) _

private theorem mass_const_mul (C : ℝ≥0∞) {A : (Fin l → Space) → ℝ≥0∞} (hA : Measurable A) :
    mass (fun b => C * A b) = C * mass A := by
  simp only [mass, mul_left_comm (weight _)]
  exact lintegral_const_mul _ (measurable_weight.mul hA)

private theorem mass_sum {ι : Type*} (s : Finset ι) (G : ι → (Fin l → Space) → ℝ≥0∞) (hm : ∀ i ∈ s, Measurable (G i)) :
    mass (fun b => ∑ i ∈ s, G i b) = ∑ i ∈ s, mass (G i) := by
  classical
  simp only [mass, mul_sum]
  exact lintegral_finsetSum _ fun i hi => measurable_weight.mul (hm i hi)

private theorem term_meas {I : Finset (Fin l)} (K c γ : ℝ) {G : (Fin (Iᶜ.card + 1) → Space) → ℝ≥0∞} (hm : Measurable G) :
    Measurable (forcingMajorant I K c γ G) :=
  measurable_joined (((continuous_configDiam.measurable.const_add 1).pow_const _).ennreal_ofReal.mul (measurable_blur _ _ _)) hm

private theorem term_invariant {I : Finset (Fin l)} (K c γ : ℝ) {G : (Fin (Iᶜ.card + 1) → Space) → ℝ≥0∞} (hi : Invariant G) :
    Invariant (forcingMajorant I K c γ G) := joined_shift (pushBound_shift K c γ _) hi

/-- The uniform version of e.src.sources for the solution of the loss equation. -/
theorem exists_forcing_bound {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ε : ℝ} {g : ℝ≥0∞} {lam r c : ℝ}, HasCumulants ε g lam r K c → ε ∈ Set.Icc (0 : ℝ) (1 / 5) →
    ∀ {l : ℕ}, 1 ≤ l → l ≤ 4 → ∀ {T S : ℝ → SourceJet}, IsGoodJet ε r (T r) → IsGoodJet ε r (S r) →
      HasForcingBound ε g lam T S C l r := by
  obtain ⟨C₀, hC₀, hterm⟩ := exists_term_bound
  have hex (k : ℕ) (hk : k ≤ 4) := exists_mass_blur_le k (by omega)
  choose! P hP0 hP using hex
  set P₀ := ∑ k ∈ range 5, P k
  have hP₀ : 0 ≤ P₀ := sum_nonneg fun k hk => hP0 k (by simpa using Nat.lt_succ_iff.1 (mem_range.1 hk))
  set D := C₀ * (P₀ * K)
  have hD : 0 ≤ D := by positivity
  refine ⟨16 * D + 1, by linarith, ?_⟩
  intro ε g lam r c HC hε l hl hl4 T S HT HS
  classical
  let J := (univ : Finset (Finset (Fin l))).filter fun I => 2 ≤ I.card
  let F (I : Finset (Fin l)) := formSup (jetForm ε r (T r) (Iᶜ.card + 1))
  let A (I : Finset (Fin l)) := fun b => ENNReal.ofReal C₀ * forcingMajorant I K c
    (runningCoupling ε g lam r ^ (I.card / 2)) (F I) b
  let B := formSup (jetForm ε r (S r) l)
  let G := fun b => (∑ I ∈ J, A I b) + B b
  have hmF (I : Finset (Fin l)) : Measurable (F I) := LateFixed.jetForm_measurable HT.jet (by omega) HT.one_le
  have hmA (I : Finset (Fin l)) : Measurable (A I) := (term_meas _ _ _ (hmF I)).const_mul _
  have hiA (I : Finset (Fin l)) : Invariant (A I) := fun b x => by
    dsimp only [A]
    rw [term_invariant _ _ _ (formSup_shift _) b x]
  have hmB : Measurable B := LateFixed.jetForm_measurable HS.jet hl HS.one_le
  have hiB : Invariant B := formSup_shift (jetForm ε r (S r) l)
  refine ⟨G, (Finset.measurable_fun_sum _ fun I _ => hmA I).add hmB, ?_, ?_, ?_⟩
  · intro b x
    dsimp only [G]
    rw [hiB]
    congr 1
    exact sum_congr rfl fun I _ => hiA I b x
  · intro f hf a q haq
    have hb := jetSeries_bounded hε HS.one_le hl (fun h hh => HS.jet.linear l hl h hh) (HS.norm l hl) f hf a q haq
    have ha (I : Finset (Fin l)) (hI : I ∈ J) := hterm HC hε hl4 ((mem_filter.1 hI).2) HT f hf a q haq
    have hbound := ENNReal.ofReal_le_ofReal (abs_add_le
      (jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (unitSource ε r f) (latticeDirection ε r a q))
      (jetSeries (S r) (unitSource ε r f) (latticeDirection ε r a q)))
    have hFValue : ENNReal.ofReal |jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (unitSource ε r f) (latticeDirection ε r a q)| ≤
        ∑ I ∈ J, ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal |a i (b i)|) * (A I b * amp f b) := by
      rw [jetForcing]
      refine (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      exact sum_le_sum ha
    refine (hbound.trans (ENNReal.ofReal_add_le.trans (add_le_add hFValue hb))).trans ?_
    have hmeas (I : Finset (Fin l)) : Measurable fun b : Fin l → Space =>
          (∏ i, ENNReal.ofReal |a i (b i)|) * (A I b * amp f b) :=
        (measurable_weights haq.measurable_weight).mul ((hmA I).mul (measurable_amp hf))
    rw [← lintegral_finsetSum _ (fun I _ => hmeas I), ← lintegral_add_left (Finset.measurable_fun_sum _ fun I _ => hmeas I)]
    refine le_of_eq (lintegral_congr fun b => ?_)
    simp only [G, add_mul, mul_add, sum_mul, mul_sum]
    rfl
  · have hmSum : Measurable (fun b => ∑ I ∈ J, A I b) := Finset.measurable_fun_sum _ fun I _ => hmA I
    dsimp only [G]
    rw [mass_add hmSum, mass_sum J A (fun I _ => hmA I), ← formNorm_eq_mass]
    have htermMass (I : Finset (Fin l)) (hI : I ∈ J) : mass (A I) ≤ ENNReal.ofReal D *
        ∑ j ∈ Icc 2 l, ENNReal.ofReal (runningCoupling ε g lam r ^ (j / 2)) * norms ε T (l + 1 - j) r := by
      have hI0 := (mem_filter.1 hI).2
      have hIl : I.card ≤ l := by simpa using card_le_univ I
      have hI4 := hIl.trans hl4
      have hcomp : Iᶜ.card + 1 = l + 1 - I.card := by
        have hcard : I.card + Iᶜ.card = l := by rw [card_add_card_compl, Fintype.card_fin]
        omega
      have hkP : P I.card ≤ P₀ := single_le_sum (f := P) (fun k hk => hP0 k (Nat.lt_succ_iff.1 (mem_range.1 hk))) (mem_range.2 (by omega))
      set γ := runningCoupling ε g lam r ^ (I.card / 2)
      let H : (Fin (I.card + 1) → Space) → ℝ≥0∞ := fun b => ENNReal.ofReal ((1 + configDiam b) ^ (40 * (Iᶜ.card + 1))) * blur K c γ b
      have hmH : Measurable H := (((continuous_configDiam.measurable.const_add 1).pow_const _).ennreal_ofReal.mul (measurable_blur _ _ _))
      have hiH : Invariant H := fun b x => by dsimp [H]; rw [configDiam_add, blur_shift]
      have h1 := mass_joined_le (I := I) hl hmH (hmF I) hiH (formSup_shift _)
      have h2 := hP I.card hI4 (c := c) (γ := γ) hK (pow_nonneg HC.coupling_nonneg (I.card / 2)) (40 * (Iᶜ.card + 1)) (by omega)
      have hγ : 0 ≤ γ := pow_nonneg HC.coupling_nonneg _
      have h3 : mass H ≤ ENNReal.ofReal (P₀ * (K * γ)) := h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkP (mul_nonneg hK hγ)))
      dsimp only [A]
      rw [mass_const_mul _ (term_meas _ _ _ (hmF I))]
      refine (mul_le_mul_right (h1.trans (mul_le_mul_left h3 _)) _).trans ?_
      rw [← formNorm_eq_mass]
      have he : ENNReal.ofReal C₀ * (ENNReal.ofReal (P₀ * (K * γ)) * formNorm (jetForm ε r (T r) (Iᶜ.card + 1))) =
          ENNReal.ofReal D * (ENNReal.ofReal γ * norms ε T (l + 1 - I.card) r) := by
        rw [← hcomp, norms, jetNorm, ← mul_assoc, ← ENNReal.ofReal_mul hC₀.le]
        rw [show C₀ * (P₀ * (K * γ)) = D * γ by dsimp [D]; ring, ENNReal.ofReal_mul hD, mul_assoc]
      rw [he]
      exact mul_le_mul_right (single_le_sum (f := fun j => ENNReal.ofReal (runningCoupling ε g lam r ^ (j / 2)) * norms ε T (l + 1 - j) r) (fun _ _ => zero_le) (mem_Icc.2 ⟨hI0, hIl⟩)) _
    have hcard : J.card ≤ 16 := by
      refine (card_filter_le _ _).trans ?_
      simp only [card_univ, Fintype.card_finset, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) hl4
    set Z := ∑ j ∈ Icc 2 l, ENNReal.ofReal (runningCoupling ε g lam r ^ (j / 2)) * norms ε T (l + 1 - j) r
    have hsum : ∑ I ∈ J, mass (A I) ≤ ENNReal.ofReal (16 * D) * Z := by
      refine (sum_le_sum htermMass).trans ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD)) _
    refine (add_le_add hsum le_rfl).trans ?_
    rw [bracket, ENNReal.ofReal_add (by positivity : 0 ≤ 16 * D) zero_le_one, add_mul]
    simp only [ENNReal.ofReal_one, one_mul]
    exact add_le_add (mul_le_mul_right le_self_add _) le_add_self

end Phi44Eps.Proofs.LinearLoss
