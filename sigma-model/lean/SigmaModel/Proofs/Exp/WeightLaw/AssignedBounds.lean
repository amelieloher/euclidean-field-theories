module

public import SigmaModel.Proofs.Exp.WeightLaw.RegionalEnergy
public import SigmaModel.Defs.Exp.Weight
public import SigmaModel.Proofs.Exp.TransferBound.Transport

/-! # A uniform lower bound on the compulsory energy without testing the output marks
(L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- All affine rows are bounded by the physical residual and the finite fixed/free row sums. -/
theorem affineAt_value_bound (s : StepState n G G') (K A : ℝ) (hK : 0 ≤ K) (_hA : 0 ≤ A)
    (hrow : ∀ h x, ‖X.rowK h x‖ ≤ K)
    (hphys : ∀ h, ‖X.phys s.B (X.parent s.V) s.V h‖ ≤ A) (h : RowOf G ⊕ G') :
    ‖X.affineAt s (X.coord s.V s.q) h‖ ≤
      A + (X.fixed s.B s.m).card*K + (X.free s.B s.m).card*K := by
  classical
  have hcoord (x : G) : ‖X.coord s.V s.q x‖ ≤ 1 := by
    exact (DensityTransferBound.tang_norm_le (X.parent s.V x) (s.q x)).trans_eq (by simp)
  have hcut (x : G) : ‖X.cutA (X.turnSq s.V s.q x)‖ ≤ 1 := by
    unfold StepOn.cutA Bg.descendingCutoff
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg ((X.turnSq s.V s.q x-(X.Kc*X.u)^2)/
      ((2*X.Kc*X.u)^2-(X.Kc*X.u)^2))]
  have hfree : ‖∑ x ∈ X.free s.B s.m, X.rowK h x • X.coord s.V s.q x‖ ≤
      (X.free s.B s.m).card*K := by
    calc
      _ ≤ ∑ x ∈ X.free s.B s.m, ‖X.rowK h x • X.coord s.V s.q x‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ X.free s.B s.m, K := Finset.sum_le_sum fun x _ => by
        rw [norm_smul]
        exact (mul_le_mul (hrow h x) (hcoord x) (norm_nonneg _) hK).trans_eq (mul_one _)
      _ = _ := by simp
  have hfixed : ‖∑ x ∈ X.fixed s.B s.m,
      (X.rowK h x*X.cutA (X.turnSq s.V s.q x)) • X.coord s.V s.q x‖ ≤
      (X.fixed s.B s.m).card*K := by
    calc
      _ ≤ ∑ x ∈ X.fixed s.B s.m,
        ‖(X.rowK h x*X.cutA (X.turnSq s.V s.q x)) • X.coord s.V s.q x‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ X.fixed s.B s.m, K := Finset.sum_le_sum fun x _ => by
        rw [norm_smul,norm_mul]
        exact (mul_le_mul ((mul_le_mul (hrow h x) (hcut x) (norm_nonneg _) hK).trans_eq
          (mul_one _)) (hcoord x) (norm_nonneg _) hK).trans_eq (mul_one _)
      _ = _ := by simp
  unfold StepOn.affineAt StepOn.affine
  exact ((norm_add_le _ _).trans (add_le_add hfree
    ((norm_add_le _ _).trans (add_le_add (hphys h) hfixed)))).trans_eq (by ring)

/-- The physical row of the parent configuration is bounded by its two constituent
energy vectors. -/
theorem phys_value_bound (B : Finset G') (V : Config G' n) (A : ℝ) (hA : 0 ≤ A)
    (hX : ∀ r, ‖(X.quad B (X.parent V) V).X r‖ ≤ A)
    (hobs : ∀ y, ‖(X.quad B (X.parent V) V).obs y‖ ≤ A)
    (hzw : ∀ r, ‖(X.quad B (X.parent V) V).zw r‖ ≤ A) (h : RowOf G ⊕ G') :
    ‖X.phys B (X.parent V) V h‖ ≤ 2*A := by
  classical
  cases h with
  | inl r =>
    rcases r with ⟨i,e⟩
    by_cases he : e ∈ X.edges B
    · simp only [StepOn.phys, dite_eq_left he]
      exact ((norm_sub_le _ _).trans (add_le_add (hX (i,⟨e,he⟩))
        (hzw (Sum.inl (i,⟨e,he⟩))))).trans_eq (by ring)
    · simp only [StepOn.phys,dite_eq_right he,norm_zero]
      positivity
  | inr y =>
    by_cases hy : y ∈ B
    · simp only [StepOn.phys,dite_eq_left hy]
      exact ((norm_sub_le _ _).trans (add_le_add (hobs ⟨y,hy⟩)
        (hzw (Sum.inr ⟨y,hy⟩)))).trans_eq (by ring)
    · simp only [StepOn.phys,dite_eq_right hy,norm_zero]
      positivity

private theorem within_lower (m : Finset (Mark G G')) (t : ℝ) (x : Lattice)
    (v A : ℝ) (hA : 0 ≤ A) (h : -A ≤ v) : -A ≤ X.within m t x v := by
  classical
  unfold StepOn.within
  split
  · exact h
  · linarith

open Classical in
/-- For the marked density factor only a lower bound is needed. Discard the positive
block, stationary, and defect squares and bound the signed residual terms. -/
theorem assigned_lower (s : StepState n G G') (choice : G' → Option Lattice)
    (A R L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hrow : ∀ h, ‖X.affineAt s (X.coord s.V s.q) h‖ ≤ R) (_hR : 0 ≤ R)
    (hF : ∀ e, -(2*A^2) ≤
      (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen choice s.q)).F e)
    (hC : ∀ f, 0 ≤
      (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen choice s.q)).C f)
    (hU : ∀ f, -(2*A*(L+A)) ≤
      (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen choice s.q)).U f)
    (hZ : ∀ f, -(A*(L+A)) ≤
      (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen choice s.q)).Z f) :
    -( (X.edges s.B).card*(2*A^2+R^2) + s.B.card*R^2/2 +
      (X.T'.bondsIn s.B).card*(3*A*(L+A))) ≤ X.assigned s choice := by
  classical
  let D := X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen choice s.q)
  let sel := fun h : RowOf G ⊕ G' =>
    if h ∈ X.rows s.B s.m then ‖X.affineAt s (X.coord s.V s.q) h‖^2/2 else 0
  have hsel (h : RowOf G ⊕ G') : sel h ≤ R^2/2 := by
    unfold sel
    split
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hrow h) _) (by norm_num)
    · positivity
  have h₁ : -((X.edges s.B).card*(2*A^2+R^2)) ≤
      ∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
        (D.F e - ∑ i, sel (Sum.inl (i,e))) := by
    have h (e : X.edges s.B) : -(2*A^2+R^2) ≤
        X.within s.m 5 (X.T.bondPlace e) (D.F e - ∑ i, sel (Sum.inl (i,e))) := by
      apply within_lower X _ _ _ _ _ (by positivity)
      have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
        (fun i _ => hsel (Sum.inl (i,e)))
      simp only [Fin.sum_univ_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat] at hh
      rw [Fin.sum_univ_two]
      have hf := hF e
      change -(2*A^2) ≤ D.F e at hf
      linarith only [hf,hh]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (X.edges s.B))) (fun e _ => h e)
    simpa only [Fintype.card_coe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg]
      using hh
  have h₂ : -(s.B.card*R^2/2) ≤ ∑ y : s.B, X.within s.m 5
      (X.g.blockPlace (X.T'.lift y)) (D.B y-sel (Sum.inr y)) := by
    have h (y : s.B) : -(R^2/2) ≤ X.within s.m 5 (X.g.blockPlace (X.T'.lift y))
        (D.B y-sel (Sum.inr y)) :=
      within_lower X _ _ _ _ _ (by positivity) (by
        unfold EnergyData.B
        linarith [hsel (Sum.inr y),sq_nonneg ‖D.obs y-D.zw (Sum.inr y)‖])
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset s.B)) (fun y _ => h y)
    simpa only [Fintype.card_coe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,
      mul_div_assoc] using hh
  have h₃ : -((X.T'.bondsIn s.B).card*(3*A*(L+A))) ≤
      ∑ f : X.T'.bondsIn s.B, X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
        (D.C f+D.U f+D.Z f+∑ i, D.N (Sum.inl (i,f))) := by
    have h (f : X.T'.bondsIn s.B) : -(3*A*(L+A)) ≤
        X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
          (D.C f+D.U f+D.Z f+∑ i, D.N (Sum.inl (i,f))) := by
      apply within_lower X _ _ _ _ _ (by positivity)
      have hn : 0 ≤ ∑ i, D.N (Sum.inl (i,f)) := by unfold EnergyData.N; positivity
      have hc := hC f
      have hu := hU f
      have hz := hZ f
      change 0 ≤ D.C f at hc
      change -(2*A*(L+A)) ≤ D.U f at hu
      change -(A*(L+A)) ≤ D.Z f at hz
      linarith only [hc,hu,hz,hn]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (X.T'.bondsIn s.B)))
      (fun f _ => h f)
    simpa only [Fintype.card_coe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg]
      using hh
  have h₄ : 0 ≤ ∑ Y : X.T'.plaquettesIn s.B, X.within s.m 5
      (X.g.plaquettePlace (X.T'.lift Y.1)) (D.N (Sum.inr Y)) := by
    apply Finset.sum_nonneg
    intro Y hY
    unfold StepOn.within EnergyData.N
    split <;> positivity
  have h₅ : 0 ≤ ∑ h ∈ X.rows s.B s.m, X.within s.m 8
      (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) (X.rowStat s h) := by
    apply Finset.sum_nonneg
    intro h hh
    unfold StepOn.within StepOn.rowStat
    split <;> positivity
  change _ ≤ (∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
    (D.F e - ∑ i, sel (Sum.inl (i,e)))) +
    (∑ y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift y)) (D.B y-sel (Sum.inr y))) +
    (∑ f : X.T'.bondsIn s.B, X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
      (D.C f+D.U f+D.Z f+∑ i, D.N (Sum.inl (i,f)))) +
    (∑ Y : X.T'.plaquettesIn s.B, X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1))
      (D.N (Sum.inr Y))) +
    (∑ h ∈ X.rows s.B s.m, X.within s.m 8
      (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) (X.rowStat s h))
  linarith only [h₁,h₂,h₃,h₄,h₅]

end SigmaModel.WeightLaw
