module

public import Phi44.Proofs.S9.Pressure.Tiling

/-! # The cut cube is the zero-exterior box of paper line 2750 -/

public noncomputable section

open MeasureTheory

namespace Phi44.Proofs.Pressure

private abbrev side (r : ℕ) := 2 * r + 1

private theorem mem_box {r : ℕ} {x : Site} :
    x ∈ box r ↔ ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ r := by
  simp [box, Fintype.mem_piFinset]

private def boxEquiv (r : ℕ) : TorusSite (side r) ≃ box r where
  toFun x := ⟨fun i => ((x i).val : ℤ) - r, mem_box.mpr fun i => by
    have hh := ZMod.val_lt (x i)
    simp only [side] at hh
    omega⟩
  invFun x i := ((x.val i + (r : ℤ) : ℤ) : ZMod (side r))
  left_inv x := by
    funext i
    change ((((x i).val : ℤ) - r + r : ℤ) : ZMod (side r)) = x i
    rw [sub_add_cancel, Int.cast_natCast, ZMod.natCast_zmod_val]
  right_inv x := by
    apply Subtype.ext
    funext i
    change (((x.val i + (r : ℤ) : ℤ) : ZMod (side r)).val : ℤ) - r = x.val i
    have hh := mem_box.mp x.property i
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by simp [side]; omega)]
    omega

private theorem boxEquiv_apply (r : ℕ) (x : TorusSite (side r)) (i : Fin 4) :
    (boxEquiv r x).val i = ((x i).val : ℤ) - r := rfl

private abbrev inside {r : ℕ} (x : TorusSite (side r)) (i : Fin 4) :=
  (x i).val + 1 < side r

private theorem forward_mem (r : ℕ) (x : TorusSite (side r)) (i : Fin 4) :
    (boxEquiv r x).val + unitVec i ∈ box r ↔ inside x i := by
  rw [mem_box]
  constructor
  · intro hm
    have hi := (hm i).2
    simp only [Pi.add_apply, boxEquiv_apply, unitVec, Pi.single_eq_same] at hi
    change (x i).val + 1 < 2 * r + 1
    omega
  · intro h j
    have hm := mem_box.mp (boxEquiv r x).property j
    by_cases hj : j = i
    · subst j
      change (x i).val + 1 < 2 * r + 1 at h
      simp only [Pi.add_apply, unitVec, Pi.single_eq_same, boxEquiv_apply] at hm ⊢
      omega
    · simpa [Pi.add_apply, unitVec, Pi.single_eq_of_ne hj] using hm

private theorem forward_shift (r : ℕ) (x : TorusSite (side r)) (i : Fin 4) (hx : inside x i) :
    (boxEquiv r (x + unitSite i)).val = (boxEquiv r x).val + unitVec i := by
  funext j
  by_cases hj : j = i
  · subst j
    have : Fact (1 < side r) := ⟨by omega⟩
    simp only [boxEquiv_apply, Pi.add_apply, unitSite, unitVec, Pi.single_eq_same]
    rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hx]
    push_cast
    ring
  · simp [boxEquiv_apply, Pi.add_apply, unitSite, unitVec, Pi.single_eq_of_ne hj]

private theorem backward_mem (r : ℕ) (x : TorusSite (side r)) (i : Fin 4) :
    (boxEquiv r x).val - unitVec i ∈ box r ↔ inside (x - unitSite i) i := by
  constructor
  · intro hm
    let y := (boxEquiv r).symm ⟨(boxEquiv r x).val - unitVec i, hm⟩
    have hy : (boxEquiv r y).val = (boxEquiv r x).val - unitVec i :=
      congrArg Subtype.val ((boxEquiv r).apply_symm_apply _)
    have hi : inside y i := (forward_mem r y i).mp (by rw [hy, sub_add_cancel]; exact (boxEquiv r x).property)
    have he : y + unitSite i = x := by
      apply (boxEquiv r).injective
      apply Subtype.ext
      rw [forward_shift r y i hi, hy, sub_add_cancel]
    rwa [eq_sub_of_add_eq he] at hi
  · intro hi
    have he := forward_shift r (x - unitSite i) i hi
    rw [sub_add_cancel] at he
    rw [← eq_sub_of_add_eq he.symm]
    exact (boxEquiv r (x - unitSite i)).property

private theorem glue_forward (r : ℕ) (ζ : box r → ℝ) (x : TorusSite (side r)) (i : Fin 4) :
    glue (box r) ζ 0 ((boxEquiv r x).val + unitVec i) =
      if inside x i then ζ (boxEquiv r (x + unitSite i)) else 0 := by
  by_cases hi : inside x i
  · rw [ite_eq_left hi]
    unfold glue
    rw [dite_eq_left ((forward_mem r x i).mpr hi)]
    exact congrArg ζ (Subtype.ext (forward_shift r x i hi).symm)
  · rw [ite_eq_right hi]
    unfold glue
    rw [dite_eq_right (mt (forward_mem r x i).mp hi)]
    rfl

private theorem sum_forward_squares (r : ℕ) (φ : TorusField (side r)) :
    (∑ x, ∑ i : Fin 4, ((if inside x i then φ (x + unitSite i) else 0) ^ 2 / 2 +
      if inside (x - unitSite i) i then 0 else φ x ^ 2 / 2)) =
      ∑ x, 2 * φ x ^ 2 := by
  rw [Finset.sum_comm, ← Finset.mul_sum]
  have hs (i : Fin 4) :
      ∑ x, (if inside x i then φ (x + unitSite i) else 0) ^ 2 / 2 =
        ∑ x, (if inside (x - unitSite i) i then φ x else 0) ^ 2 / 2 := by
    convert Equiv.sum_comp (Equiv.addRight (unitSite i))
        (fun x => (if inside (x - unitSite i) i then φ x else 0) ^ 2 / 2) using 1
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have he (i : Fin 4) :
      (∑ x, ((if inside (x - unitSite i) i then φ x else 0) ^ 2 / 2 +
        if inside (x - unitSite i) i then 0 else φ x ^ 2 / 2)) = ∑ x, φ x ^ 2 / 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp_all
  have hi (i : Fin 4) :
      ∑ x, ((if inside x i then φ (x + unitSite i) else 0) ^ 2 / 2 +
        if inside (x - unitSite i) i then 0 else φ x ^ 2 / 2) = ∑ x, φ x ^ 2 / 2 := by
    rw [Finset.sum_add_distrib, hs, ← Finset.sum_add_distrib, he]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.sum_div]
  ring

private theorem box_energy (r : ℕ) (g mass h : ℝ) (ζ : box r → ℝ) :
    zeroBoxEnergy g mass h r ζ =
      dataTorusEnergy (side r) g (retain (side r) mass h (cubeBonds (side r))) (ζ ∘ boxEquiv r) := by
  classical
  let φ : TorusField (side r) := ζ ∘ boxEquiv r
  let ψ := glue (box r) ζ 0
  have hψ (x : TorusSite (side r)) : ψ (boxEquiv r x).val = φ x := by simp [ψ, glue, φ]
  have hback (x : TorusSite (side r)) (i : Fin 4) :
      (if (boxEquiv r x).val - unitVec i ∈ box r then 0 else
        latticeGrad i ψ ((boxEquiv r x).val - unitVec i) ^ 2 / 2) =
      if inside (x - unitSite i) i then 0 else φ x ^ 2 / 2 := by
    by_cases hi : inside (x - unitSite i) i
    · rw [ite_eq_left hi, ite_eq_left ((backward_mem r x i).mpr hi)]
    · have hnot := mt (backward_mem r x i).mp hi
      simp only [ite_eq_right hi, ite_eq_right hnot, latticeGrad, sub_add_cancel, hψ]
      have hzero : ψ ((boxEquiv r x).val - unitVec i) = 0 := by simp [ψ, glue, hnot]
      rw [hzero, sub_zero]
  have hforward (x : TorusSite (side r)) (i : Fin 4) :
      latticeGrad i ψ (boxEquiv r x).val ^ 2 / 2 =
        (if inside x i then φ (x + unitSite i) else 0) ^ 2 / 2 + φ x ^ 2 / 2 -
          (if inside x i then φ x * φ (x + unitSite i) else 0) := by
    rw [latticeGrad, hψ]
    change (glue (box r) ζ 0 (_ + _) - _) ^ 2 / 2 = _
    rw [glue_forward]
    change ((if inside x i then φ (x + unitSite i) else 0) - φ x) ^ 2 / 2 = _
    split <;> ring
  change localEnergy g mass h (box r) ψ = _
  unfold localEnergy
  rw [← Finset.sum_attach]
  change (∑ x : box r, _) = _
  rw [← Equiv.sum_comp (boxEquiv r)]
  simp only [retain_energy, hψ, hback, hforward]
  have hcross :
      (∑ b ∈ cubeBonds (side r), φ b.1 * φ (b.1 + unitSite b.2)) =
        ∑ x, ∑ i : Fin 4, if inside x i then φ x * φ (x + unitSite i) else 0 := by
    rw [cubeBonds, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hcross]
  change _ = (∑ x, onsite g mass h (φ x)) - _
  have hs (a b c d : ℝ) : a + b - c + d = (a + d) + b - c := by ring
  simp_rw [hs]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsq := sum_forward_squares r φ
  simp only [Finset.sum_add_distrib] at hsq
  simp only [onsite, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [← Finset.mul_sum] at hsq
  have hc' (a : ℝ) : 4 * (a ^ 2 / 2) = 2 * a ^ 2 := by ring
  simp only [hc', ← Finset.mul_sum]
  linarith only [hsq]

/-- All the same spin integrals occur after changing labels from the box to the cut torus. -/
theorem zeroBoxPressure_eq_cut (g mass h : ℝ) (r : ℕ) :
    zeroBoxPressure g mass h r = cutCubePressure (2 * r + 1) g mass h := by
  change _ = cutCubePressure (side r) g mass h
  unfold zeroBoxPressure cutCubePressure cutLog
  have hc : (box r).card = side r ^ 4 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (boxEquiv r)]
    simp [TorusSite, ZMod.card]
  rw [hc, Nat.cast_pow]
  congr 2
  simp_rw [box_energy]
  exact (volume_measurePreserving_piCongrLeft (fun _ : box r => ℝ) (boxEquiv r)).symm.integral_comp'
    (fun φ => Real.exp (-dataTorusEnergy (side r) g (retain (side r) mass h (cubeBonds (side r))) φ))

/-- The probability law of the cut torus gives the box normaliser by relabelling. -/
theorem zeroBox_density (h1 : GibbsMoments.Stmt) (g mass h : ℝ) (hg : 0 < g) (r : ℕ) :
    HasGibbsDensity (zeroBoxEnergy g mass h r) := by
  let D := retain (side r) mass h (cubeBonds (side r))
  have hd : D.IsIn {(mass, h)} := by
    refine ⟨fun _ => rfl, fun x i => ?_⟩
    simp only [D, retain]
    split <;> norm_num
  obtain ⟨_, _, hm, _, _⟩ := h1 g hg {(mass, h)} isCompact_singleton
  have hp := density_of_probability _ (hm (side r) D hd ∅).1
  let e := (MeasurableEquiv.piCongrLeft (fun _ : box r => ℝ) (boxEquiv r)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : box r => ℝ) (boxEquiv r)).symm
  let w : TorusField (side r) → ℝ := fun φ => Real.exp (-dataTorusEnergy (side r) g D φ)
  have hew : (fun ζ => Real.exp (-zeroBoxEnergy g mass h r ζ)) = w ∘ e := by
    funext ζ
    exact congrArg (fun z => Real.exp (-z)) (box_energy r g mass h ζ)
  unfold HasGibbsDensity
  rw [hew]
  exact ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr hp.1,
    (he.integral_comp' w).symm ▸ hp.2⟩

end Phi44.Proofs.Pressure
