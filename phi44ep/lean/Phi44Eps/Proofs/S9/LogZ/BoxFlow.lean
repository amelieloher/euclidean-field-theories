module

public import Phi44Eps.Statements.S9.Forms
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S7.FiniteFlow.PairCumulant
import Phi44Eps.Proofs.S9.LogZ.Box
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# The flow equation of `log Z` in a box, at every source

Paper `paper/phi44eps.tex`, lines 201–206 and 3171: the derivatives of the equation of `log Z` in the source follow in finite volume from the heat equation. Here they are computed directly for the cumulants:
along a path of matrices with the derivative `Q` the derivative of `cum(F)` is `cum(F, ½⟨φ,Qφ⟩)`, this is linear in the last entry, and
`cum(F, φ(a)φ(b)) = cum(F, φ(a), φ(b)) + ∑_I cum(F_I, φ(a)) cum(F_{Iᶜ}, φ(b))`. The law in a box is regarded as a law of fields on `ℤ³` that vanish outside the box, so the sums over the box are sums over `ℤ³`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LogZ

open GrowingSource

/-- A cumulant with an entry `0` vanishes. -/
private theorem jointCumulant_eq_zero {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] (μ : Measure Ω) {F : κ → Ω → ℝ} (k : κ)
    (hk : ∀ ω, F k ω = 0) : jointCumulant μ F = 0 := by
  refine sum_eq_zero fun π _ => mul_eq_zero_of_right _ (prod_eq_zero (π.part_mem.mpr (mem_univ k)) ?_)
  have h (ω : Ω) : ∏ i ∈ π.part k, F i ω = 0 := prod_eq_zero (π.mem_part_self.mpr (mem_univ k)) (hk ω)
  simp only [h, integral_zero]

/-- Two more directions, as indices `none` and `some none`. -/
private theorem logZDeriv_snoc_snoc (μ : Measure Field) {l : ℕ} (q : Fin l → Field) (r s : Field) :
    logZDeriv μ (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q r) s) =
      jointCumulant μ fun o : Option (Option (Fin l)) => o.elim (fieldPairing s) fun o' => o'.elim (fieldPairing r) fun i => fieldPairing (q i) := by
  rw [logZDeriv_snoc, ← LogLaplace.jointCumulant_equiv μ (Equiv.optionCongr (finSuccEquivLast (n := l)).symm)]
  congr 1
  funext o φ
  rcases o with _ | _ | i
  · rfl
  · change fieldPairing ((Fin.snoc q r : Fin (l + 1) → Field) (finSuccEquivLast.symm none)) φ = fieldPairing r φ
    simp
  · change fieldPairing ((Fin.snoc q r : Fin (l + 1) → Field) (finSuccEquivLast.symm (some i))) φ = fieldPairing (q i) φ
    simp

section Ferro

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ}

/-- The derivative of a cumulant along a path of matrices, for a family of local functions. -/
private theorem ferro_hasDerivAt (hgb : IsFerroParam g b) {J : ℝ → Matrix X X ℝ} {Q : Matrix X X ℝ} {t₀ : ℝ}
    (hJ : ∀ x y, HasDerivAt (fun t => J t x y) (Q x y) t₀) (h : X → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : ι → (X → ℝ) → ℝ}
    (hF : ∀ i, IsLocal (F i)) :
    HasDerivAt (fun t => jointCumulant (ferroLaw g b (J t) h) F)
      (∑ p : X × X, Q p.1 p.2 / 2 * (jointCumulant (ferroLaw g b (J t₀) h) (fun o : Option (Option ι) => o.elim (fun φ => φ p.2) fun o' => o'.elim (fun φ => φ p.1) F) +
        ∑ I : Finset ι, jointCumulant (ferroLaw g b (J t₀) h) (fun o : Option I => o.elim (fun φ => φ p.1) fun i => F i) *
          jointCumulant (ferroLaw g b (J t₀) h) (fun o : Option (Iᶜ : Finset ι) => o.elim (fun φ => φ p.2) fun i => F i))) t₀ := by
  have hP := isProbabilityMeasure_ferroLaw hgb.1 b (J t₀) h
  have hE := hasExpMoments_ferroLaw hgb.1 b (J t₀) h
  have key := jointCumulantFamilyDerivative (X → ℝ) (fun t => ferroLaw g b (J t) h) ι F (ferroExponent Q 0) Set.univ t₀ fun B _ => by
    have hB := isLocal_prod B hF
    have h1 := ferroLawDerivative X g b J (fun _ => h) Q 0 t₀ hgb hJ (fun _ => hasDerivAt_const _ _) _ hB.continuous hB.expBounded
    rw [covariance_ferroLaw hgb.1 b _ _ hB.continuous hB.expBounded (continuous_ferroExponent Q 0) (expBounded_ferroExponent Q 0)] at h1
    exact h1.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at key
  refine key.congr_deriv ?_
  have hW : ferroExponent Q 0 = fun φ : X → ℝ => ∑ p : X × X, Q p.1 p.2 / 2 * (φ p.1 * φ p.2) := by
    funext φ
    rw [Fintype.sum_prod_type]
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sum_div]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  rw [hW, FiniteFlow.jointCumulant_sum_entry]
  · refine sum_congr rfl fun p _ => congrArg _ (FiniteFlow.jointCumulant_mul _ F (fun φ => φ p.1) (fun φ => φ p.2) fun B => ?_)
    refine (isLocal_prod B fun o => ?_).integrable hE
    rcases o with _ | _ | i
    · exact isLocal_apply p.2
    · exact isLocal_apply p.1
    · exact hF i
  · intro p B
    refine (isLocal_prod B fun o => ?_).integrable hE
    rcases o with _ | i
    · exact (isLocal_apply p.1).mul (isLocal_apply p.2)
    · exact hF i

end Ferro

section Box

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {Λ : Finset Site}

theorem measurable_fieldPairing {q : Field} (hq : q.support.Finite) : Measurable (fieldPairing q) := (isLocal_fieldPairing hq).continuous.measurable

private theorem pairing_single_extend (x : Site) (φ : Λ → ℝ) : fieldPairing (Pi.single x 1) (extendZero Λ φ) = extendZero Λ φ x := fieldPairing_single x _

/-- The cumulants with an entry `φ(x)`, `x ∉ Λ`, vanish. -/
private theorem logZDeriv_eq_zero (h : Field) {n : ℕ} {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (i : Fin n) {x : Site} (hx : x ∉ Λ)
    (hi : q i = Pi.single x 1) : logZDeriv (boxLaw g b J Λ h) q = 0 := by
  rw [logZDeriv, jointCumulant_boxLaw h fun i => measurable_fieldPairing (hq i)]
  refine jointCumulant_eq_zero _ i fun φ => ?_
  rw [hi, pairing_single_extend]
  simp [extendZero, hx]

private theorem forall_subfamily {l : ℕ} {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) (I : Finset (Fin l)) (x : Site) (i : Fin (#I + 1)) :
    (subfamilySnoc q I (Pi.single x 1) i).support.Finite :=
  forall_snoc (P := fun v => v.support.Finite) (fun _ => hq _) (finite_support_single x) i

/-- The term of the loop in the equation, for the law `μ`. -/
@[expose] noncomputable def traceTerm (K : Site → ℝ) (μ : Measure Field) {l : ℕ} (q : Fin l → Field) (p : Site × Site) : ℝ :=
  K (p.1 - p.2) * logZDeriv μ (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single p.1 1)) (Pi.single p.2 1))

/-- The term of the products in the equation, for the law `μ` and the set `I`. -/
@[expose] noncomputable def driftTerm (K : Site → ℝ) (μ : Measure Field) {l : ℕ} (q : Fin l → Field) (I : Finset (Fin l)) (p : Site × Site) : ℝ :=
  K (p.1 - p.2) * logZDeriv μ (subfamilySnoc q I (Pi.single p.1 1)) * logZDeriv μ (subfamilySnoc q Iᶜ (Pi.single p.2 1))

private theorem tsum_box {G : Site × Site → ℝ} (hG : ∀ p, p.1 ∉ Λ ∨ p.2 ∉ Λ → G p = 0) : ∑' p, G p = ∑ p : Λ × Λ, G (p.1, p.2) := by
  rw [tsum_eq_sum (s := Λ ×ˢ Λ) fun p hp => hG p (by rwa [mem_product, not_and_or] at hp), sum_product, Fintype.sum_prod_type, ← sum_coe_sort Λ]
  exact sum_congr rfl fun x _ => (sum_coe_sort Λ fun y => G (x, y)).symm

/-- **The flow equation in a box at every source.** -/
theorem box_hasDerivAt (hgb : IsFerroParam g b) {J : ℝ → Site → ℝ} {K : Site → ℝ} {t₀ : ℝ} (hJ : ∀ z, HasDerivAt (fun t => J t z) (K z) t₀) (Λ : Finset Site)
    (h : Field) {l : ℕ} (hl : 1 ≤ l) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun t => logZDeriv (boxLaw g b (J t) Λ h) q)
      ((∑' p, traceTerm K (boxLaw g b (J t₀) Λ h) q p) / 2 + (∑ I : Finset (Fin l), ∑' p, driftTerm K (boxLaw g b (J t₀) Λ h) q I p) / 2) t₀ := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hm (i : Fin l) := measurable_fieldPairing (hq i)
  have hs (x : Site) := measurable_fieldPairing (finite_support_single x)
  have hF (i : Fin l) : IsLocal fun φ : Λ → ℝ => fieldPairing (q i) (extendZero Λ φ) := by
    have e : (fun φ : Λ → ℝ => fieldPairing (q i) (extendZero Λ φ)) = linearSum univ fun x : Λ => q i x := by
      funext φ
      rw [fieldPairing_extendZero, fieldPairing_eq_linearSum (s := univ) (by simp)]
    rw [e]
    exact isLocal_linearSum _ _
  have key := ferro_hasDerivAt hgb (J := fun t => kernelMatrix (J t) Λ) (Q := kernelMatrix K Λ) (t₀ := t₀) (fun x y => hJ _) (fun x => h x) hF
  simp only [logZDeriv, jointCumulant_boxLaw h hm]
  refine key.congr_deriv ?_
  have h1 : ∑' p, traceTerm K (boxLaw g b (J t₀) Λ h) q p = ∑ p : Λ × Λ, traceTerm K (boxLaw g b (J t₀) Λ h) q (p.1, p.2) := tsum_box fun p hp => by
    have hq2 := forall_snoc (P := fun v => v.support.Finite) (forall_snoc (P := fun v => v.support.Finite) hq (finite_support_single p.1)) (finite_support_single p.2)
    rcases hp with hp | hp
    · exact mul_eq_zero_of_right _ (logZDeriv_eq_zero h hq2 (Fin.castSucc (Fin.last _)) hp (by rw [Fin.snoc_castSucc, Fin.snoc_last]))
    · exact mul_eq_zero_of_right _ (logZDeriv_eq_zero h hq2 (Fin.last _) hp (by rw [Fin.snoc_last]))
  have h2 (I : Finset (Fin l)) : ∑' p, driftTerm K (boxLaw g b (J t₀) Λ h) q I p = ∑ p : Λ × Λ, driftTerm K (boxLaw g b (J t₀) Λ h) q I (p.1, p.2) :=
    tsum_box fun p hp => by
      rcases hp with hp | hp
      · rw [driftTerm, logZDeriv_eq_zero h (forall_subfamily hq I p.1) (Fin.last _) hp (by rw [subfamilySnoc, Fin.snoc_last]), mul_zero, zero_mul]
      · rw [driftTerm, logZDeriv_eq_zero h (forall_subfamily hq Iᶜ p.2) (Fin.last _) hp (by rw [subfamilySnoc, Fin.snoc_last]), mul_zero]
  simp only [h1, h2]
  rw [sum_comm, sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have e1 : logZDeriv (boxLaw g b (J t₀) Λ h) (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single p.1.1 1)) (Pi.single p.2.1 1)) =
      jointCumulant (ferroLaw g b (kernelMatrix (J t₀) Λ) fun x => h x) fun o : Option (Option (Fin l)) =>
        o.elim (fun φ => φ p.2) fun o' => o'.elim (fun φ => φ p.1) fun i φ => fieldPairing (q i) (extendZero Λ φ) := by
    rw [logZDeriv_snoc_snoc, jointCumulant_boxLaw h]
    · congr 1
      funext o φ
      rcases o with _ | _ | i
      · simp [fieldPairing_single, extendZero]
      · simp [fieldPairing_single, extendZero]
      · rfl
    · rintro (_ | _ | i)
      · exact hs _
      · exact hs _
      · exact hm i
  have e2 (I : Finset (Fin l)) (x : Λ) : logZDeriv (boxLaw g b (J t₀) Λ h) (subfamilySnoc q I (Pi.single x.1 1)) =
      jointCumulant (ferroLaw g b (kernelMatrix (J t₀) Λ) fun x => h x) fun o : Option I => o.elim (fun φ => φ x) fun i φ => fieldPairing (q i) (extendZero Λ φ) := by
    rw [logZDeriv_subfamilySnoc, jointCumulant_boxLaw h]
    · congr 1
      funext o φ
      rcases o with _ | i
      · simp [fieldPairing_single, extendZero]
      · rfl
    · rintro (_ | i)
      · exact hs _
      · exact hm i
  simp only [traceTerm, driftTerm, e1, e2, mul_assoc, ← mul_sum]
  simp only [kernelMatrix]
  ring

end Box

end Phi44Eps.Proofs.LogZ
