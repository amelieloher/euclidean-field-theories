module

public import SigmaModel.Defs.Obs.Energy
public import SigmaModel.Proofs.Loc.Bonds.Integrand

/-! # Crude finite energy bounds at marked outputs (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

variable {I J Q H : Type} [Fintype I] [Fintype J] [Fintype Q] [Fintype H] {n : ℕ}

/-- Finite weighted sums have a common bound from entrywise and vector bounds. -/
theorem finite_sum_smul_bound {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ι → ℝ) (v : ι → E)
    (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (ha : ∀ i, ‖a i‖ ≤ A) (hv : ∀ i, ‖v i‖ ≤ B) :
    ‖∑ i, a i • v i‖ ≤ (Fintype.card ι : ℝ)*A*B := by
  classical
  calc
    _ ≤ ∑ i, ‖a i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, A*B := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (ha i) (hv i) (norm_nonneg _) hA
    _ = _ := by simp; ring

/-- Lower bounds on the signed energy components require only bounded regional vectors
and matrix entries. Positive square terms may be retained or discarded. -/
theorem energy_components_lower (D : EnergyData I J Q H n) (A : ℝ)
    (hA : 0 ≤ A) (hc : 0 ≤ D.c₀) (hd : 0 ≤ D.d) (hu : 0 ≤ D.u)
    (hc' : 2*D.d ≤ D.c₀) (hu' : 0 ≤ D.u')
    (hmask : ∀ i, 0 ≤ D.mask i)
    (hX : ∀ r, ‖D.X r‖ ≤ A) (hX' : ∀ r, ‖D.X' r‖ ≤ A)
    (hobs : ∀ y, ‖D.obs y‖ ≤ A) (hζ : ∀ r, ‖D.ζ r‖ ≤ A)
    (hzw : ∀ r, ‖D.zw r‖ ≤ A) (hNζ : ∀ h, ‖D.Nζ h‖ ≤ A)
    (hM : ∀ r s, ‖D.isoM r s‖ ≤ A) (hN : ∀ h s, ‖D.isoN h s‖ ≤ A) :
    let L := (2*Fintype.card I + Fintype.card Q + Fintype.card H : ℝ)*A^2
    (∀ e, -(2*A^2) ≤ D.F e) ∧
    (∀ f, 0 ≤ D.C f) ∧
    (∀ y, 0 ≤ D.B y) ∧
    (∀ h, 0 ≤ D.N h) ∧
    (∀ f, -(2*A*(L+A)) ≤ D.U f) ∧
    (∀ f, -(A*(L+A)) ≤ D.Z f) := by
  classical
  intro L
  have hM₁ (s : Fin 2 × J) :
      ‖∑ r : Fin 2 × I, D.isoM (Sum.inl r) s • D.X r‖ ≤
        (2*Fintype.card I : ℝ)*A*A := by
    simpa [Fintype.card_prod,Fintype.card_fin] using
      finite_sum_smul_bound (fun r : Fin 2 × I => D.isoM (.inl r) s) D.X
        A A hA hA (fun _ => hM _ _) hX
  have hM₂ (s : Fin 2 × J) :
      ‖∑ y : Q, D.isoM (Sum.inr y) s • D.obs y‖ ≤ (Fintype.card Q : ℝ)*A*A :=
    finite_sum_smul_bound (fun y : Q => D.isoM (.inr y) s) D.obs A A hA hA
      (fun _ => hM _ _) hobs
  have hM₃ (s : Fin 2 × J) :
      ‖∑ r, D.isoM r s • D.zw r‖ ≤ (2*Fintype.card I+Fintype.card Q : ℝ)*A*A := by
    simpa [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
      finite_sum_smul_bound (fun r => D.isoM r s) D.zw A A hA hA (fun _ => hM _ _) hzw
  have hM₄ (s : Fin 2 × J) :
      ‖∑ h, D.isoN h s • D.Nζ h‖ ≤ (Fintype.card H : ℝ)*A*A :=
    finite_sum_smul_bound (fun h => D.isoN h s) D.Nζ A A hA hA (fun _ => hN _ _) hNζ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hU (f : J) (i : Fin 2) :
      ‖(∑ r : Fin 2 × I, D.isoM (.inl r) (i,f) • D.X r) +
        (∑ y : Q, D.isoM (.inr y) (i,f) • D.obs y) - D.X' (i,f)‖ ≤ L+A := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (hX' _)).trans ?_)
    refine (add_le_add (add_le_add (hM₁ _) (hM₂ _)) le_rfl).trans ?_
    dsimp [L]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card H)) (sq_nonneg A)]
  have hZ (f : J) (i : Fin 2) :
      ‖D.ζ (i,f) - (∑ r, D.isoM r (i,f) • D.zw r) -
        (∑ h, D.isoN h (i,f) • D.Nζ h)‖ ≤ L+A := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (hζ _) (hM₃ _)) (hM₄ _)).trans ?_
    dsimp [L]
    ring_nf
    exact le_rfl
  have hinner (v w : Amb n) (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ L+A) :
      -(A*(L+A)) ≤ inner ℝ v w := by
    have hh := (norm_inner_le_norm (𝕜 := ℝ) v w).trans
      (mul_le_mul hv hw (norm_nonneg _) hA)
    rw [Real.norm_eq_abs] at hh
    linarith [neg_abs_le (inner ℝ v w)]
  refine ⟨?_,?_,fun _ => by unfold EnergyData.B; positivity,
    fun _ => by unfold EnergyData.N; positivity,?_,?_⟩
  · intro e
    unfold EnergyData.F
    have hsur := LocBonds.surrogate_nonneg hc hd hu (norm_nonneg (D.grad e))
    have hsum : (∑ i, inner ℝ (D.zw (Sum.inl (i,e))) (D.X (i,e))) ≤ 2*A^2 := by
      calc
        _ ≤ ∑ _ : Fin 2, A*A := Finset.sum_le_sum fun i _ =>
          (le_abs_self _).trans (by
            rw [← Real.norm_eq_abs]
            exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
              (mul_le_mul (hzw _) (hX _) (norm_nonneg _) hA))
        _ = _ := by simp; ring
    linarith [mul_nonneg (hmask e) (show 0 ≤ ‖D.X (1,e)‖^2/2 by positivity),
      show 0 ≤ (∑ i, ‖D.zw (Sum.inl (i,e))‖^2)/2 by positivity]
  · intro f
    unfold EnergyData.C
    split
    · rename_i hf
      have ht := hf.2
      have hh := mul_le_mul_of_nonneg_left ht.le
        (mul_nonneg (show 0 ≤ D.c₀-D.d by linarith) hu')
      have he := mul_nonneg (sub_nonneg.mpr hc') (sq_nonneg D.u')
      nlinarith only [hh,he]
    · rfl
  · intro f
    unfold EnergyData.U
    calc
      _ = ∑ _ : Fin 2, -(A*(L+A)) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hinner _ _ (hζ _) (hU _ _)
  · intro f
    unfold EnergyData.Z
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (fun i _ => hinner _ _ (hζ (i,f)) (hZ f i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    linarith

end SigmaModel.WeightLaw
