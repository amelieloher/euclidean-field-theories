module

public import SigmaModel.Proofs.Euclid.Recursion.ChainRule
public import SigmaModel.Proofs.Euclid.Recursion.MomentTools

/-!
# Local integrable moments of the composed parameter test
P2:L2635. Polynomial growth at fixed volume and uniform path moments provide
the local absolute moments required for differentiation of the mean.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}
variable {V : Set (κ → ℝ)} (P : Ω → (κ → ℝ) → EuclidCoords ι d)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem one_plus_norm (u : κ → ℝ) (q : ℝ≥0) (hq : 1 ≤ q)
    (hm : Measurable (fun z => P z u)) (C : EuclidCoord ι d → ℝ)
    (hC : ∀ c, MemLp (fun z => P z u c) (↑q) ν ∧ euclidLp ν q (fun z => P z u c) ≤ C c) :
    MemLp (fun z => 1 + ‖P z u‖) (↑q) ν ∧
      euclidLp ν q (fun z => 1 + ‖P z u‖) ≤ 1 + ∑ c, C c := by
  classical
  have h₁ : MemLp (fun _ : Ω => (1 : ℝ)) (↑q) ν ∧
      euclidLp ν q (fun _ : Ω => (1 : ℝ)) ≤ 1 := by
    refine ⟨memLp_const _, ?_⟩
    change lpNorm (fun _ : Ω => (1 : ℝ)) (↑q) ν ≤ 1
    rw [lpNorm_const' (by exact_mod_cast (zero_lt_one.trans_le hq).ne') (by simp)]
    simp
  have hsum := moment_sum (μ := ν) (univ : Finset (Option (EuclidCoord ι d))) q
    (fun i z => i.elim 1 (fun c => ‖P z u c‖))
    (fun i => i.elim 1 C) hq (fun i _ => by
      cases i with
      | none => exact h₁
      | some c =>
        refine ⟨(hC c).1.norm, ?_⟩
        exact (show lpNorm (fun z => ‖P z u c‖) (↑q) ν ≤ C c from
          (lpNorm_norm (hC c).1.aestronglyMeasurable _).trans_le (hC c).2))
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hsum
  apply moment_dominate (hm.norm.const_add 1).aestronglyMeasurable _ hsum
  apply Filter.Eventually.of_forall
  intro z
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  apply add_le_add_right
  exact (pi_norm_le_iff_of_nonneg (x := P z u)
    (sum_nonneg fun c _ => norm_nonneg (P z u c))).mpr fun c =>
      single_le_sum (fun c _ => norm_nonneg _) (mem_univ c)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem polynomial_moment (u : κ → ℝ) (q : ℝ≥0) (hq : 1 ≤ q)
    (k : ℕ) (f : Ω → ℝ) (M C : ℝ) (hM : 0 ≤ M)
    (hf : Measurable f) (hpt : ∀ z, |f z| ≤ M * (1 + ‖P z u‖)^k)
    (hP : MemLp (fun z => 1 + ‖P z u‖) (↑(q * ((k+1 : ℕ) : ℝ≥0))) ν ∧
      euclidLp ν (q * ((k+1 : ℕ) : ℝ≥0)) (fun z => 1 + ‖P z u‖) ≤ C) :
    MemLp f (↑q) ν ∧ euclidLp ν q f ≤ M * C^k := by
  have h := budget_product (μ := ν) (q * ((k+1 : ℕ) : ℝ≥0)) q (fun _ : Fin k => 1)
    (fun _ z => 1 + ‖P z u‖) (fun _ => C)
    (by positivity) (zero_lt_one.trans_le hq) (fun _ => zero_lt_one)
    (by simp [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (zero_lt_one.trans_le hq).ne'])
    (fun _ => by simpa using hP.1) (fun _ => by simpa using hP.2)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  apply moment_dominate hf.aestronglyMeasurable (g := fun z => M * (1+‖P z u‖)^k)
  · exact Filter.Eventually.of_forall fun z =>
      (hpt z).trans (le_abs_self _)
  · refine ⟨h.1.const_mul M, ?_⟩
    change lpNorm (M • fun z => (1+‖P z u‖)^k) (↑q) ν ≤ _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left h.2 hM

variable {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
variable (hW : EuclidParamTest U W) (hVU : V ⊆ U)
variable (hPmeas : ∀ u ∈ V, Measurable (P · u))
variable (hMom : ∀ (J : List κ) (q : ℝ≥0), 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ V, ∀ c : EuclidCoord ι d,
      MemLp (fun z => euclidParamPartial (fun w => P z w c) J u) (↑q) ν ∧
      euclidLp ν q (fun z => euclidParamPartial (fun w => P z w c) J u) ≤ C)

include hW hVU hPmeas hMom in
private theorem uniform_jet_moment
    (hpoly : ∀ J : List (κ ⊕ EuclidCoord ι d), ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ u ∈ V, ∀ z, |euclidMixed W J u z| ≤ C * (1+‖z‖)^k)
    (D : List κ) (C : List (EuclidCoord ι d)) (q : ℝ≥0) (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ V,
      MemLp (fun z => euclidJet W D C u (P z u)) (↑q) ν ∧
      euclidLp ν q (fun z => euclidJet W D C u (P z u)) ≤ M := by
  obtain ⟨M,k,hM,hpoly⟩ := hpoly (D.map Sum.inl ++ C.map Sum.inr)
  have hq' : 1 ≤ q * ((k+1 : ℕ) : ℝ≥0) := by
    exact one_le_mul_of_one_le_of_one_le hq (by exact_mod_cast Nat.succ_pos k)
  obtain ⟨B,hB,hMom⟩ := hMom [] _ hq'
  refine ⟨M * (1 + ∑ _ : EuclidCoord ι d, B)^k, by positivity, fun u hu => ?_⟩
  exact polynomial_moment P u q hq k _ M _ hM
    ((jet_continuous hW (hVU hu) D C).measurable.comp (hPmeas u hu))
    (fun z => hpoly u hu (P z u))
    (one_plus_norm P u _ hq' (hPmeas u hu) (fun _ => B) (fun c => hMom u hu c))

include hW hVU hPmeas hMom in
private theorem uniform_root_term
    (hpoly : ∀ J : List (κ ⊕ EuclidCoord ι d), ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ u ∈ V, ∀ z, |euclidMixed W J u z| ≤ C * (1+‖z‖)^k)
    {L : Type} [DecidableEq L] {J : Finset L} (a : DecoratedData J (EuclidCoord ι d))
    (label : L → κ) (k : κ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ V,
      MemLp (fun z => rootTerm W (P z) u k label a) 1 ν ∧
      euclidLp ν 1 (fun z => rootTerm W (P z) u k label a) ≤ M := by
  let q : ℝ≥0 := 1 + a.2.1.parts.card
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  obtain ⟨A₀,hA₀,hjet⟩ := uniform_jet_moment P hW hVU hPmeas hMom hpoly
    (k :: a.1.1.toList.map label) (a.2.1.parts.attach.toList.map a.2.2) q hq
  choose A hA hchild using fun B : a.2.1.parts => hMom (B.1.toList.map label) q hq
  refine ⟨A₀ * ∏ B, A B, mul_nonneg hA₀ (prod_nonneg fun B _ => hA B), fun u hu => ?_⟩
  have h := budget_vertex (μ := ν) q 1 (fun _ : a.2.1.parts => 1)
    (fun z => euclidJet W (k :: a.1.1.toList.map label)
      (a.2.1.parts.attach.toList.map a.2.2) u (P z u))
    (fun B z => euclidParamPartial (fun w => P z w (a.2.2 B)) (B.1.toList.map label) u)
    A₀ A (zero_lt_one.trans_le hq) zero_lt_one (fun _ => zero_lt_one)
    (by simp [q]) (hjet u hu) (fun B => by simpa using hchild B u hu (a.2.2 B))
  simpa only [rootTerm, ENNReal.coe_one] using h

include hW hVU hPmeas hMom in
theorem uniform_composed_moments
    (hpoly : ∀ J : List (κ ⊕ EuclidCoord ι d), ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ u ∈ V, ∀ z, |euclidMixed W J u z| ≤ C * (1+‖z‖)^k)
    (hPs : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (P z) U)
    (k : κ) (J : List κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ V,
      Integrable (fun z => euclidParamPartial
        (fun w => euclidJet W [k] [] w (P z w)) J u) ν ∧
      (∫ z, |euclidParamPartial (fun w => euclidJet W [k] [] w (P z w)) J u| ∂ν) ≤ C := by
  classical
  let n := J.length
  let label (i : Fin n) := J.get i
  let e : Fin n ↪ Fin n := Function.Embedding.refl _
  let I := ValidDecoration n (EuclidCoord ι d)
  choose C hC hterms using fun a : I => uniform_root_term P hW hVU hPmeas hMom hpoly
    (decorationData e a.1.1 a.1.2) label k
  refine ⟨∑ a, C a, sum_nonneg fun a _ => hC a, fun u hu => ?_⟩
  have he (z : Ω) : euclidParamPartial (fun w => euclidJet W [k] [] w (P z w)) J u =
      ∑ a : I, rootTerm W (P z) u k label (decorationData e a.1.1 a.1.2) := by
    have h := root_chain e label (P z) u hW (hVU hu)
      ((hPs z).contDiffAt (hW.1.mem_nhds (hVU hu))) k
    simpa [label,e,n,Function.comp_def] using h
  simp_rw [he]
  have h := moment_sum (μ := ν) (univ : Finset I) 1
    (fun a z => rootTerm W (P z) u k label (decorationData e a.1.1 a.1.2)) C le_rfl
    (fun a _ => by simpa only [ENNReal.coe_one] using hterms a u hu)
  rw [ENNReal.coe_one] at h
  refine ⟨h.1.integrable le_rfl, ?_⟩
  simpa only [euclidLp, toReal_eLpNorm, ENNReal.coe_one,
    lpNorm_one_eq_integral_norm h.1.aestronglyMeasurable, Real.norm_eq_abs] using h.2

end

end SigmaModel.EuclidRecursion
