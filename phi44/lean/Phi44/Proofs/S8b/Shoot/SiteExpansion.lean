module

public import Phi44.Proofs.S8b.Shoot.SiteCoupling
import Phi44.Proofs.S8b.Shoot.SiteTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! The second-order remainder for the perturbation in the coupling in
(e.site), paper lines 2280–2289. -/

namespace Phi44.Proofs

open Set Finset MeasureTheory
open scoped Topology

private theorem shooting_mean_value_Ici {f F : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ t ≥ 0, HasDerivWithinAt f (F t) (Ici 0) t) :
    ∃ t ∈ Ioo 0 a, f a - f 0 = a * F t := by
  have hc : ContinuousOn f (Icc 0 a) :=
    fun t ht => (h t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f F ha hc (fun t ht =>
    (h t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
  rw [sub_zero, eq_div_iff ha.ne'] at he
  exact ⟨t, ht, by rw [← he, mul_comm]⟩

private theorem shooting_site_taylor_error {f F G : ℝ → ℝ} {a C : ℝ}
    (ha : 0 < a)
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (F t) (Ici 0) t)
    (hF : ∀ t ≥ 0, HasDerivWithinAt F (G t) (Ici 0) t)
    (hG : ∀ t ∈ Ioo 0 a, |G t| ≤ C) :
    |f a - f 0 - a * F 0| ≤ C * a ^ 2 := by
  obtain ⟨t, ht, he⟩ := shooting_mean_value_Ici ha hf
  obtain ⟨s, hs, he'⟩ := shooting_mean_value_Ici ht.1 hF
  rw [he, ← mul_sub, he', abs_mul, abs_mul, abs_of_pos ha, abs_of_pos ht.1]
  have h2 := mul_le_mul ht.2.le (hG s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _) ha.le
  calc
    _ ≤ a * (a * C) := mul_le_mul_of_nonneg_left h2 ha.le
    _ = _ := by ring

/-- Taylor expansion of a posterior cumulant in the nonnegative coupling.
The derivative at zero is the cumulant with the inserted quartic
potential and the sign displayed in the subtraction. -/
public theorem shooting_site_cumulant_expansion
    (hs : FirstObservationPosterior.site.Stmt) (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ}, -1 ≤ mass → 0 < g → g ≤ 1 →
      let P (t : ℝ) := singleSiteFirstPosterior mass t u
      let F (i : Fin l) (s : ℝ) := c i * s ^ d i
      |jointCumulant (P g) F - jointCumulant (P 0) F +
        g * jointCumulant (P 0) (Fin.cons (fun s : ℝ => s ^ 4 / 4) F)| ≤
        C * g ^ 2 * (1 + |u|) ^ (8 + ∑ i, if d i = 1 then 0 else d i) := by
  let c₁ : Fin (l + 1) → ℝ := Fin.cons (1 / 4 : ℝ) c
  let d₁ : Fin (l + 1) → ℕ := Fin.cons (4 : ℕ) d
  let c₂ : Fin (l + 1 + 1) → ℝ := Fin.cons (1 / 4 : ℝ) c₁
  let d₂ : Fin (l + 1 + 1) → ℕ := Fin.cons (4 : ℕ) d₁
  obtain ⟨C, hC, hbound⟩ := shooting_site_cumulant_monomial_bound (l + 1 + 1) (by omega) c₂ d₂
  refine ⟨C, hC, ?_⟩
  intro mass g u hmass hg hg₁ P F
  let W (s : ℝ) := s ^ 4 / 4
  let F₁ : Fin (l + 1) → ℝ → ℝ := Fin.cons W F
  let F₂ : Fin (l + 1 + 1) → ℝ → ℝ := Fin.cons W F₁
  have hq1 : (fun i (s : ℝ) => c₁ i * s ^ d₁ i) = F₁ := by
    funext i s
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c₁, d₁, F₁, Fin.cons_zero, W]; ring
    · rfl
  have hq2 : (fun i (s : ℝ) => c₂ i * s ^ d₂ i) = F₂ := by
    funext i s
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c₂, d₂, F₂, Fin.cons_zero, W]; ring
    · exact congrFun (congrFun hq1 j) s
  have hfirst (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => jointCumulant (P s) F) (-jointCumulant (P t) F₁) (Ici 0) t :=
    (shooting_site_coupling_deriv hc hmass ht hl c d (u := u)).2
  have hsecond (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => -jointCumulant (P s) F₁) (jointCumulant (P t) F₂) (Ici 0) t := by
    have hh := (shooting_site_coupling_deriv hc hmass ht (by omega) c₁ d₁ (u := u)).2
    rw [hq1] at hh
    change HasDerivWithinAt (-(fun s => jointCumulant (P s) F₁)) _ _ _
    simpa only [neg_neg] using hh.neg
  have hpow : (∑ i, if d₂ i = 1 then 0 else d₂ i) = 8 + ∑ i, if d i = 1 then 0 else d i := by
    simp only [Fin.sum_univ_succ, d₂, d₁, Fin.cons_zero, Fin.cons_succ]
    norm_num
    omega
  have hG (t : ℝ) (ht : t ∈ Ioo 0 g) :
      |jointCumulant (P t) F₂| ≤ C * (1 + |u|) ^ (8 + ∑ i, if d i = 1 then 0 else d i) := by
    have hI := ((hs.1 1 mass t ht.1 (fun _ => u) 0).1)
    have : IsProbabilityMeasure (P t) := isProbabilityMeasure_tilted hI
    simpa only [hq2, hpow] using hbound ht.1 (ht.2.le.trans hg₁) hmass (u := u)
  have he := shooting_site_taylor_error hg hfirst hsecond hG
  simpa only [mul_neg, sub_neg_eq_add, mul_right_comm C] using he

end Phi44.Proofs
