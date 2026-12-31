module

public import SigmaModel.Proofs.Exp.WeightLaw.MeanJets

/-! # Jets of the linear physical vectors in the affine sampling mean (L1323–L1328, L7073). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The two kinds of linear rows, applied to a vector of bond differences. -/
@[expose] noncomputable def linearRow {ι : Type*} [Fintype ι] (c : ℝ) (A : ι → ι → ℝ)
    (f : ι → W) (r : Fin 2 × ι) : W :=
  if r.1 = 0 then c • f r.2 else ∑ i, A r.2 i • f i

/-- Uniform row jets and their change under a change of the root matrix. -/
theorem linearRow_jets {ι : Type*} [Fintype ι] {r : ℕ} {x : P}
    (c : ℝ) (A A' : ι → ι → ℝ) (f : P → ι → W) (B J t : ℝ)
    (hB : 0 ≤ B) (hJ : 0 ≤ J) (ht : 0 ≤ t) (hc : ‖c‖ ≤ B)
    (hA : ∀ i j, ‖A i j‖ ≤ B) (hD : ∀ i j, ‖A i j-A' i j‖ ≤ t)
    (hf : ∀ i, JetAt r (fun z => f z i) x J) (h : Fin 2 × ι) :
    JetAt r (fun z => linearRow c A (f z) h) x ((1+Fintype.card ι : ℝ)*B*J) ∧
    JetAt r (fun z => linearRow c A (f z) h - linearRow c A' (f z) h) x
      ((Fintype.card ι : ℝ)*t*J) := by
  by_cases hh : h.1 = 0
  · refine ⟨?_, ?_⟩
    · simp only [linearRow,hh,ite_true]
      apply ((hf h.2).smul c).mono
      calc
        _ ≤ B*J := mul_le_mul_of_nonneg_right hc hJ
        _ ≤ _ := by nlinarith [mul_nonneg hB hJ, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
    · simp only [linearRow,hh,ite_true,sub_self]
      exact (JetAt.const r (0 : W) x).mono (by simp; positivity)
  · simp only [linearRow,hh,ite_false]
    refine ⟨(weighted_sum_jet hJ (hA h.2) hf).mono ?_, ?_⟩
    · nlinarith [mul_nonneg hB hJ]
    · have he : (fun z => (∑ i, A h.2 i • f z i) - ∑ i, A' h.2 i • f z i) =
          fun z => ∑ i, (A h.2 i - A' h.2 i) • f z i := by
        funext z
        rw [← Finset.sum_sub_distrib]
        simp only [sub_smul]
      rw [he]
      exact weighted_sum_jet hJ (hD h.2) hf

/-- The physical vector on the parent field has the linear fine row and the
coarse isometry contraction, with zero observation residual at a block. -/
@[expose] noncomputable def linearPhysical {I J Q : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (A : I → I → ℝ) (D : J → J → ℝ)
    (M : (Fin 2 × I) ⊕ Q → Fin 2 × J → ℝ)
    (f : I → W) (g : J → W) (h : (Fin 2 × I) ⊕ Q) : W :=
  Sum.elim (linearRow c A f) (fun _ => 0) h -
    ∑ y, M h y • linearRow c D g y

/-- Uniform jets of those vectors and their difference for nearby kernels. -/
theorem linearPhysical_jets {I J Q : Type*} [Fintype I] [Fintype J]
    {r : ℕ} {x : P} (B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀
      (c : ℝ) (A A' : I → I → ℝ) (D D' : J → J → ℝ)
      (M M' : (Fin 2 × I) ⊕ Q → Fin 2 × J → ℝ)
      (f : P → I → W) (g : P → J → W) (t : ℝ), 0 ≤ t → ‖c‖ ≤ B →
      (∀ i j, ‖A i j‖ ≤ B ∧ ‖A i j-A' i j‖ ≤ t) →
      (∀ i j, ‖D i j‖ ≤ B ∧ ‖D i j-D' i j‖ ≤ t) →
      (∀ i j, ‖M i j‖ ≤ B ∧ ‖M' i j‖ ≤ B ∧ ‖M i j-M' i j‖ ≤ t) →
      (∀ i, JetAt r (fun z => f z i) x H) →
      (∀ i, JetAt r (fun z => g z i) x H) →
      ∀ h, JetAt r (fun z => linearPhysical c A D M (f z) (g z) h) x K ∧
        JetAt r (fun z => linearPhysical c A D M (f z) (g z) h -
          linearPhysical c A' D' M' (f z) (g z) h) x (K*t) := by
  let E := (1+Fintype.card I : ℝ)*B*H
  let E' := (1+Fintype.card J : ℝ)*B*H
  let D₁ := (Fintype.card I : ℝ)*H
  let D₂ := (Fintype.card J : ℝ)*H
  let N := (Fintype.card (Fin 2 × J) : ℝ)
  let K := 1+E+N*B*E'+D₁+N*(E'+B*D₂)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  refine ⟨K, by dsimp [K,N]; positivity, ?_⟩
  intro c A A' D D' M M' f g t ht hc hA hd hM hf hg h
  have hX (y : Fin 2 × I) := linearRow_jets c A A' f B H t hB hH ht hc
    (fun i j => (hA i j).1) (fun i j => (hA i j).2) hf y
  have hY (y : Fin 2 × J) := linearRow_jets c D D' g B H t hB hH ht hc
    (fun i j => (hd i j).1) (fun i j => (hd i j).2) hg y
  let v := fun z => Sum.elim (linearRow c A (f z)) (fun _ => 0) h
  let v' := fun z => Sum.elim (linearRow c A' (f z)) (fun _ => 0) h
  have hv : JetAt r v x E := by
    cases h
    · exact (hX _).1
    · exact (JetAt.const r (0 : W) x).mono (by simp [hE])
  have hv' : JetAt r (fun z => v z-v' z) x (D₁*t) := by
    cases h
    · convert (hX _).2 using 1
      · rfl
      · dsimp [D₁]
        ring
    · simpa only [v,v',Sum.elim_inr,sub_self] using
        (JetAt.const r (0:W) x).mono (by rw [norm_zero]; exact mul_nonneg hD₁ ht)
  have hw := weighted_sum_jet hE' (fun y => (hM h y).1) (fun y => (hY y).1)
  have hw' := weighted_sum_difference_jet hE' (mul_nonneg hD₂ ht)
    (fun y => (hM h y).2.1) (fun y => (hM h y).2.2)
    (fun y => (hY y).1) (fun y => by
      convert (hY y).2 using 1
      dsimp [D₂]
      ring)
  refine ⟨(hv.sub hw).mono ?_, ?_⟩
  · change E+N*B*E' ≤ K
    dsimp [K]
    linarith [mul_nonneg (show 0 ≤ N by dsimp [N]; positivity)
      (add_nonneg hE' (mul_nonneg hB hD₂))]
  have he : (fun z => linearPhysical c A D M (f z) (g z) h -
      linearPhysical c A' D' M' (f z) (g z) h) = fun z =>
      (v z-v' z) - ((∑ y, M h y • linearRow c D (g z) y) -
        ∑ y, M' h y • linearRow c D' (g z) y) := by
    funext z
    dsimp [linearPhysical,v,v']
    abel
  rw [he]
  refine (hv'.sub hw').mono ?_
  change D₁*t+N*(t*E'+B*(D₂*t)) ≤ K*t
  dsimp [K]
  nlinarith [mul_nonneg ht (show 0 ≤ 1+E+N*B*E' by positivity)]

end SigmaModel.WeightLaw
