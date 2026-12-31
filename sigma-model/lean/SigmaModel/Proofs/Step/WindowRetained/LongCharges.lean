module

public import SigmaModel.Proofs.Step.WindowRetained.TermCharge
public import SigmaModel.Proofs.Step.WindowRetained.ShortPolySupport
public import SigmaModel.Proofs.Step.WindowRetained.PolyChargeTail

/-! Only long old-polynomial displacements can carry a nonzero charge beyond
the short support buffer, LowWindowRetainedBound, L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpMatrixTerms ExpPolynomialTerms LocSiteSums

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn ℝ n G G')

theorem long_local_charge_zero (o : G') (P : Finset G')
    (h : ¬ X.supp (.term .loc o P 0) ⊆ wide X.g X.T' X.M 22 {o}) :
    termCharge X .loc o P = 0 := by
  have hP : P ≠ ∅ := by
    intro he
    apply h
    have hs : X.supp (.term .loc o P 0) = wide X.g X.T' X.M 20 {o} := by
      simp [StepOn.supp,StepLabel.IsMark,StepOn.place,he]
    rw [hs]
    exact IntegralBase.wide_mono X.g X.T' X.M (by norm_num : (20:ℝ) ≤ 22)
      (Finset.Subset.refl ({o}:Finset G'))
  simp [termCharge,hP]

theorem long_matrix_charge_zero (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100*(X.g.side:ℝ) ≤ X.M) (o : G') (P : Finset G')
    (h : ¬ X.supp (.term (.mat 0) o P 0) ⊆ wide X.g X.T' X.M 22 {o}) :
    termCharge X (.mat 0) o P = 0 := by
  have h₂ : walkCount X 2 o P = 0 := by
    by_contra h'
    exact h (short_walk_support X hg hc hM (by decide) o P 0 h')
  have h₃ : walkCount X 3 o P = 0 := by
    by_contra h'
    exact h (short_walk_support X hg hc hM (by decide) o P 0 h')
  simp [termCharge,h₂,h₃]

theorem long_poly_charge (B : Finset G') (L : Finset (G' × Finset G')) (K C : ℝ)
    (hK : 1 ≤ K) (hcoef : CoefBound X.poly (fun _ _ => K⁻¹) K)
    (hshort : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (polyRadius r:ℝ) ≤ X.M/C →
      X.supp (.term (.poly 0) (key X r x).1 (key X r x).2 0) ⊆
        wide X.g X.T' X.M 22 {(key X r x).1})
    (hL : ∀ l ∈ L, l.1 ∈ B ∧
      ¬ X.supp (.term (.poly 0) l.1 l.2 0) ⊆ wide X.g X.T' X.M 22 {l.1}) :
    ∑ l ∈ L, termCharge X (.poly 0) l.1 l.2 ≤
      5*((X.sites B).card:ℝ)*(Real.exp 1*K)*Real.exp (-K⁻¹*(X.M/C)/2) := by
  simp only [termCharge]
  rw [sum_comm]
  let A := ((X.sites B).card:ℝ)*(Real.exp 1*K)*Real.exp (-K⁻¹*(X.M/C)/2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hterm (p : ℕ × ℕ) (hp : p ∈ polyOrders.filter (·.1 = (0:Fin 2).val+1)) :
      ∑ l ∈ L, grouped X p l ≤ A := by
    have hpp := (mem_filter.mp hp).1
    let S : Set (Fin p.2 → Site 0 0 × Site 0 0) := {r | X.M/C < polyRadius r}
    have hh := regional_grouped_restricted X B L p S (charge_summable hcoef p hpp)
      (fun l hl => (hL l hl).1) (fun l hl r hr => by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have he := (mem_filter.mp hx).2
        apply (hL l hl).2
        rw [← he]
        exact hshort r x (le_of_not_gt hr))
    have ht := (charge_radius_tail hcoef p hpp (X.M/C)).2
    refine hh.trans (le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_)
    dsimp [A]
    have hexp : Real.exp K⁻¹ ≤ Real.exp 1 := Real.exp_le_exp.mpr (inv_le_one_of_one_le₀ hK)
    calc
      _ ≤ ((X.sites B).card:ℝ)*(Real.exp (-K⁻¹*(X.M/C)/2)*(Real.exp 1*K)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc' : ((polyOrders.filter (·.1 = (0:Fin 2).val+1)).card:ℝ) ≤ 5 := by
    exact_mod_cast (card_filter_le polyOrders _).trans (by decide : polyOrders.card ≤ 5)
  exact (mul_le_mul_of_nonneg_right hc' hA).trans_eq (by dsimp [A]; ring)


theorem long_kind_charge : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepOn ℝ n G G') (B : Finset G')
      (L : Finset (G' × Finset G')) (k : TermKind) (K : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 100*(X.g.side:ℝ) ≤ X.M → C ≤ X.M →
      1 ≤ K → CoefBound X.poly (fun _ _ => K⁻¹) K →
      k.order = 2 →
      (∀ l ∈ L, l.1 ∈ B ∧
        ¬ X.supp (.term k l.1 l.2 0) ⊆ wide X.g X.T' X.M 22 {l.1}) →
      ∑ l ∈ L, termCharge X k l.1 l.2 ≤
        5*((X.sites B).card:ℝ)*(Real.exp 1*K)*Real.exp (-K⁻¹*(X.M/C)/2) := by
  obtain ⟨C,hC,hpoly⟩ := short_poly_support
  refine ⟨C,hC,?_⟩
  intro X B L k K hg hc hM hCM hK hcoef hk hL
  have hR : 0 ≤ 5*((X.sites B).card:ℝ)*(Real.exp 1*K)*Real.exp (-K⁻¹*(X.M/C)/2) := by
    positivity
  rw [order_two_kind_iff] at hk
  rcases hk with rfl | rfl | rfl
  · have hz : (∑ l ∈ L, termCharge X .loc l.1 l.2) = 0 :=
      sum_eq_zero fun l hl => long_local_charge_zero X l.1 l.2 (hL l hl).2
    rw [hz]
    exact hR
  · have hz : (∑ l ∈ L, termCharge X (.mat 0) l.1 l.2) = 0 :=
      sum_eq_zero fun l hl => long_matrix_charge_zero X hg hc hM l.1 l.2 (hL l hl).2
    rw [hz]
    exact hR
  · exact long_poly_charge X B L K C hK hcoef
      (fun r x hr => by
        have hm : ¬ (StepLabel.term (.poly 0) (key X r x).1 (key X r x).2 0 :
            StepLabel G G').IsMark := by simp [StepLabel.IsMark]
        rw [StepOn.supp,ite_eq_right hm]
        simpa only [StepOn.place,ExpPolynomialTerms.key] using hpoly X hg hc hM hCM r x hr) hL

end SigmaModel.WindowRetained
