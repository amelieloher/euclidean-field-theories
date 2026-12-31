module

public import SigmaModel.Proofs.Pred.WeightedInverse.Shifted
public import SigmaModel.Proofs.Pred.WeightedInverse.EdgeEnergy

/-! Weighted plane energy bound and inverse, P2:L2409–2418, L2433. -/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred ObsFold

private theorem remove_weight {X : Type} {p : X → Lattice} {χ : Lattice → ℝ}
    {f : X → ℝ} {m s : ℝ} (hχ : ∀ x, 1 ≤ χ x) (hf : WeightedData p χ f m s) :
    Summable (fun x => f x^2) := by
  refine hf.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun x => ?_
  rw [mul_pow]
  have h : 1 ≤ χ (p x)^2 := by nlinarith [hχ (p x)]
  exact le_mul_of_one_le_left (sq_nonneg _) h

private theorem sqrt_data {X : Type} {p : X → Lattice} {χ : Lattice → ℝ}
    {f : X → ℝ} {m s : ℝ} (hm : 0 ≤ m) (hf : WeightedData p χ f m s) :
    Real.sqrt (∑' x, (χ (p x)*f x)^2) ≤ m := by
  rw [Real.sqrt_le_iff]
  exact ⟨hm, hf.2.1⟩

private theorem test_bound {L : ℕ} {c B rate : ℝ} {A : Lattice → Lattice → ℝ}
    (hA : PlanePrecision L c B rate A) (hB : 0 ≤ B)
    (hL : 0 < (L : ℝ)) {a H : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hH : 0 ≤ H) {z : Lattice} {u f : Lattice → ℝ} {g : Edge → ℝ}
    (hsol : Solves A u f g) {f₂ fSup g₂ gSup : ℝ}
    (hf₂ : 0 ≤ f₂) (hg₂ : 0 ≤ g₂)
    (hf : WeightedData id (weight L a z H) f f₂ fSup)
    (hg : WeightedData Prod.fst (weight L a z H) g g₂ gSup) :
    let χ := weight L a z H
    let v x := χ x * u x
    let W x := χ x * v x
    let U := Real.sqrt (∑' x, v x^2) / L
    let V := Real.sqrt (∑' e : Edge, grad v e^2)
    Summable (fun x => v x^2) ∧ Summable (fun x => W x^2) ∧
      (∑' p : Lattice × Lattice, W p.1 * A p.1 p.2 * u p.2) ≤
        4 * Real.exp 1 * (L * f₂ + g₂) * (U + V) := by
  intro χ v W U V
  have hχ (x : Lattice) : 1 ≤ χ x := Real.one_le_exp (le_min hH (by positivity))
  have hχ' (x : Lattice) : |χ x| ≤ Real.exp H := by
    change |Real.exp (min H (a * stepNorm (x-z) / L))| ≤ Real.exp H
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (min_le_left _ _)
  have hv : Summable (fun x => v x^2) := square_mul_bounded hsol.1 hχ'
  have hW : Summable (fun x => W x^2) := square_mul_bounded hv hχ'
  have hf' := remove_weight hχ hf
  have hg' := remove_weight hχ hg
  rw [test_equation (precision_abs hA hB) hsol hW hf' hg']
  have hF (x : Lattice) : W x * f x = v x * (χ x * f x) := by dsimp [W]; ring
  let b (e : Edge) := grad W e / χ e.1
  have hG (e : Edge) : grad W e * g e = b e * (χ e.1 * g e) := by
    dsimp [b]
    have hne : χ e.1 ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  simp only [hF, hG]
  have hb := weighted_edges hL ha ha' hv b (Or.inr rfl)
  have hfc := square_cauchy hv hf.1
  have hgc := square_cauchy hb.1 hg.1
  have hFsum : (∑' x, v x * (χ x * f x)) ≤ L * f₂ * U := by
    calc
      _ ≤ ∑' x, |v x * (χ x * f x)| :=
        hfc.1.of_abs.tsum_le_tsum (fun _ => le_abs_self _) hfc.1
      _ ≤ Real.sqrt (∑' x, v x^2) * f₂ :=
        hfc.2.trans (mul_le_mul_of_nonneg_left (sqrt_data hf₂ hf) (Real.sqrt_nonneg _))
      _ = _ := by dsimp [U]; field_simp
  have hGsum : (∑' e, b e * (χ e.1 * g e)) ≤ 4 * Real.exp 1 * (U+V) * g₂ := by
    calc
      _ ≤ ∑' e, |b e * (χ e.1 * g e)| :=
        hgc.1.of_abs.tsum_le_tsum (fun _ => le_abs_self _) hgc.1
      _ ≤ Real.sqrt (∑' e, b e^2) * g₂ :=
        hgc.2.trans (mul_le_mul_of_nonneg_left (sqrt_data hg₂ hg) (Real.sqrt_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [U, V]; simpa [add_comm] using hb.2) hg₂
  have hU : 0 ≤ U := div_nonneg (Real.sqrt_nonneg _) hL.le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hD : 1 ≤ 4 * Real.exp 1 := by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]
  refine ⟨hv, hW, (add_le_add hFsum hGsum).trans ?_⟩
  calc
    _ ≤ 4 * Real.exp 1 * (L * f₂) * (U+V) + 4 * Real.exp 1 * (U+V) * g₂ := by
      apply add_le_add _ le_rfl
      calc
        L*f₂*U ≤ L*f₂*(U+V) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right hV) (by positivity)
        _ ≤ (4 * Real.exp 1) * (L*f₂*(U+V)) :=
          le_mul_of_one_le_left (by positivity) hD
        _ = _ := by ring
    _ = _ := by ring

/-- The energy estimate after testing and absorbing the symmetric error. -/
theorem weighted_energy {L : ℕ} {c B rate : ℝ} {A : Lattice → Lattice → ℝ}
    (hA : PlanePrecision L c B rate A) (hc : 0 < c) (hB : 0 ≤ B)
    (hL : 2 ≤ L) {a H : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (har : a ≤ rate)
    (hsmall : a^2 * B ≤ c/2) (hH : 0 ≤ H) {z : Lattice}
    {u f : Lattice → ℝ} {g : Edge → ℝ} (hsol : Solves A u f g)
    {f₂ fSup g₂ gSup : ℝ} (hf₂ : 0 ≤ f₂) (hg₂ : 0 ≤ g₂)
    (hf : WeightedData id (weight L a z H) f f₂ fSup)
    (hg : WeightedData Prod.fst (weight L a z H) g g₂ gSup) :
    let χ := weight L a z H
    Summable (fun x => (χ x * u x)^2) ∧
      Summable (fun e : Edge => (χ e.1 * grad u e)^2) ∧
      Real.sqrt (∑' x, (χ x * u x)^2) / L +
        Real.sqrt (∑' e : Edge, (χ e.1 * grad u e)^2) ≤
      (1 + 4 * Real.exp 1) * (16 * Real.exp 1 / c) * (L * f₂ + g₂) := by
  intro χ
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let w (x : Lattice) := min H (a * stepNorm (x-z) / L)
  let v (x : Lattice) := χ x * u x
  let W (x : Lattice) := χ x * v x
  let U := Real.sqrt (∑' x, v x^2) / L
  let V := Real.sqrt (∑' e : Edge, grad v e^2)
  let M := L * f₂ + g₂
  let D := 4 * Real.exp 1
  obtain ⟨hv, hW, htest⟩ := test_bound hA hB hL' ha ha' hH hsol hf₂ hg₂ hf hg
  have hE := conjugate_error hA (div_nonneg ha hL'.le)
    (div_le_div_of_nonneg_right har hL'.le) (weight_log_lipschitz L a H z
      (div_nonneg ha hL'.le)) hv
  have heq := symmetrize_test (precision_abs hA hB) hA.1 (w := w) hsol.1 hv hW hE.1
  have hco := precision_l2 hA hB hv
  have hV₂ : V^2 = planeDirichlet v := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hU₂ : U^2 = (∑' x, v x^2) / (L : ℝ)^2 := by
    dsimp [U]
    rw [div_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have hUE : (a/L)^2 * B * (∑' x, v x^2) ≤ c/2 * U^2 := by
    rw [hU₂]
    calc
      _ = (a^2*B) * ((∑' x, v x^2) / (L : ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  let E (p : Lattice × Lattice) :=
    v p.1 * (A p.1 p.2 * (Real.cosh (w p.1-w p.2)-1)) * v p.2
  have hEa : Summable (fun p => |E p|) := hE.1
  have hEs : Summable E := (by simpa [Real.norm_eq_abs] using hEa :
    Summable (fun p => ‖E p‖)).of_norm
  have hlow : -(∑' p, |E p|) ≤ ∑' p, E p := by
    rw [← tsum_neg]
    exact hEa.neg.tsum_le_tsum (fun _ => neg_abs_le _) hEs
  have herror : (∑' p, |E p|) ≤ c/2*U^2 := hE.2.trans hUE
  have hU : 0 ≤ U := div_nonneg (Real.sqrt_nonneg _) hL'.le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  change c*(planeDirichlet v + (∑' x, v x^2)/(L : ℝ)^2) ≤ planeQuadratic A v at hco
  rw [← hV₂, ← hU₂] at hco
  change (∑' p : Lattice × Lattice, W p.1*A p.1 p.2*u p.2) =
    planeQuadratic A v + ∑' p, E p at heq
  change (∑' p : Lattice × Lattice, W p.1*A p.1 p.2*u p.2) ≤ D*M*(U+V) at htest
  rw [heq] at htest
  have henergy : c/2*(U^2+V^2) ≤ D*M*(U+V) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg V)]
  have hsum : U+V ≤ 4*D/c*M := by
    by_cases hz : U+V = 0
    · rw [hz]
      positivity
    · have hp : 0 < U+V := lt_of_le_of_ne (add_nonneg hU hV) (Ne.symm hz)
      have h := mul_le_mul_of_nonneg_left (sq_nonneg (U-V)) hc.le
      have h₁ : c*(U+V)^2 ≤ 4*D*M*(U+V) := by nlinarith
      have h₂ : (c*(U+V))*(U+V) ≤ (4*D*M)*(U+V) := by
        nlinarith
      have h₃ := le_of_mul_le_mul_right h₂ hp
      calc
        U+V ≤ (4*D*M)/c := (le_div_iff₀ hc).mpr (by linarith)
        _ = _ := by ring
  have hb := weighted_edges hL' ha ha' hv (fun e => χ e.1 * grad u e) (Or.inl rfl)
  refine ⟨hv, hb.1, ?_⟩
  change U + _ ≤ _
  calc
    _ ≤ U + D * (U + V) :=
      add_le_add le_rfl (by simpa [D, U, V, add_comm] using hb.2)
    _ ≤ (1+D)*(U+V) := by nlinarith
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1+D by dsimp [D]; positivity)
      exact h.trans_eq (by dsimp [D, M]; ring)

end SigmaModel.CutInverse

namespace SigmaModel

open SigmaModel.Pred CutInverse

theorem CutWeightedInverse.proof : CutWeightedInverse.Stmt := by
  intro c B rate hc hB hr
  obtain ⟨a₀, C₀, ha₀, har₀, hC₀, hinv⟩ :=
    CutPlaneShiftedInverse.proof c B rate hc hB hr
  let a := min a₀ (min 1 (Real.sqrt (c / (2 * (B+1)))))
  let C := max (C₀/c) ((1+4*Real.exp 1)*(16*Real.exp 1/c))
  have ha : 0 < a := lt_min ha₀ (lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity)))
  have ha₁ : a ≤ a₀ := min_le_left _ _
  have ha₂ : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a ≤ Real.sqrt (c / (2 * (B+1))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a, C, ha, ha₁.trans_lt har₀, (div_pos hC₀ hc).trans_le (le_max_left _ _), ?_⟩
  intro L hL A hA
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨G, hG, hsym, hdec, hu⟩ := hinv L hL A hA 0 le_rfl
  simp only [zero_smul, add_zero] at hG hu hdec
  have hdec' (x y : Lattice) :
      |G x y| ≤ C₀/c * (L : ℝ)^2 * Real.exp (-a₀ * stepNorm (x-y) / L) := by
    convert hdec x y using 1
    field_simp
  refine ⟨⟨G, hG, hsym, ?_, ?_, hu⟩, ?_⟩
  · intro x y
    refine (hdec' x y).trans ?_
    dsimp [C]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg ha₁) (by positivity)) hL'.le
    · exact (Real.exp_pos _).le
    · positivity
  · intro R hp x y z
    have h := inverse_reindex hG (Equiv.addRight (R • z)) (fun x y => hp x y z)
    have hb (x y : Lattice) : |G x y| ≤ C₀/c * (L : ℝ)^2 :=
      (hdec' x y).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha₀.le) (by positivity)) hL'.le)))
    have he := hu _ h ⟨_, fun x y => hb (x+R•z) (y+R•z)⟩
    exact congrFun (congrFun he x) y
  · intro u f g hs z H a' f₂ fSup g₂ gSup hH ha' ha'a hf₂ _ hg₂ _ χ hf hg M
    have hs' : a'^2*B ≤ c/2 := by
      have hsq : a'^2 ≤ c/(2*(B+1)) := by
        calc
          _ ≤ (Real.sqrt (c/(2*(B+1))))^2 := by gcongr; exact ha'a.trans ha₃
          _ = _ := Real.sq_sqrt (by positivity)
      have hh := (le_div_iff₀ (show 0 < 2*(B+1) by positivity)).mp hsq
      nlinarith [sq_nonneg a']
    obtain ⟨h₁, h₂, h₃⟩ := weighted_energy hA hc hB.le hL ha' (ha'a.trans ha₂)
      (ha'a.trans (ha₁.trans har₀.le)) hs' hH hs hf₂ hg₂ hf hg
    exact ⟨h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by change 0 ≤ (L : ℝ) * f₂ + g₂; positivity))⟩

end SigmaModel


