module

public import SigmaModel.Defs.Step.Restore

/-! Affine-test contributions to restoration mask changes (L7023–L7027). -/

public section

namespace SigmaModel

/-- The two single-axis chord squares are uniformly bounded on all spin
configurations. -/
theorem axisSquare_le_two {n : ℕ} (μ : Fin 2) (Y : Lattice) (V : Config Lattice n) :
    0 ≤ axisSquare μ Y V ∧ axisSquare μ Y V ≤ 2 := by
  have ht (q : Config (Site 0 0) n) (x y : Site 0 0) : ‖tangAt q x y‖ ≤ 2 := by
    unfold tangAt tang
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hx : ‖(q x : Amb n)‖ = 1 := by simp
    have hy : ‖(q y : Amb n)‖ = 1 := by simp
    rw [hx, hy, mul_one]
    have hi := abs_real_inner_le_norm (q x : Amb n) (q y : Amb n)
    rw [hx, hy, one_mul] at hi
    linarith
  unfold axisSquare
  constructor
  · positivity
  · have h₁ := ht (Periods.plane.extend V) (toPlane Y) (toPlane Y + step 0 0 μ)
    have h₂ := ht (Periods.plane.extend V) (toPlane Y) (toPlane Y - step 0 0 μ)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith [norm_nonneg (tangAt (Periods.plane.extend V) (toPlane Y)
      (toPlane Y + step 0 0 μ)), norm_nonneg (tangAt (Periods.plane.extend V) (toPlane Y)
      (toPlane Y - step 0 0 μ))]

section Affine

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The value and two slope terms in the mask change at a single raw key. -/
@[expose] noncomputable def Restoration.affineChangeContribution (R : Restoration 𝕜 n)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) : 𝕜 :=
  R.testValue (R.raw Y P E) * (1 - Periods.plane.short R.u E V) +
    ∑ μ, R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜) *
      (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V)

/-- Subtracting two affine mask changes only uses the differences of the
aligned value and the two affine coefficients. -/
theorem Restoration.affineChangeContribution_sub_le (R S : Restoration 𝕜 n)
    (hs : R.sym = S.sym) (hu : R.u = S.u)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) :
    ‖R.affineChangeContribution Y P E V - S.affineChangeContribution Y P E V‖ ≤
      ‖R.testValue (R.raw Y P E) - S.testValue (S.raw Y P E)‖ +
        2 * ∑ μ, ‖R.slopeRest μ Y P E - S.slopeRest μ Y P E‖ := by
  classical
  have hstar : R.star Y = S.star Y := by
    simp only [Restoration.star, Restoration.graph, hs]
  let a (T : Restoration 𝕜 n) := T.testValue (T.raw Y P E)
  let b (T : Restoration 𝕜 n) (μ : Fin 2) := T.slopeRest μ Y P E
  let c : 𝕜 := 1 - Periods.plane.short R.u E V
  let d : 𝕜 := Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V
  have hc : ‖c‖ ≤ 1 := by
    unfold c Periods.short
    split_ifs <;> simp
  have hd : ‖d‖ ≤ 1 := by
    unfold d Periods.short
    split_ifs <;> simp
  unfold Restoration.affineChangeContribution
  rw [← hu, ← hstar]
  change ‖(a R * c + ∑ μ, b R μ * (axisSquare μ Y V : 𝕜) * d) -
      (a S * c + ∑ μ, b S μ * (axisSquare μ Y V : 𝕜) * d)‖ ≤ _
  rw [add_sub_add_comm, ← sub_mul, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans ?_
  apply add_le_add
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro μ _
    rw [← sub_mul, ← sub_mul]
    have haxis : ‖(axisSquare μ Y V : 𝕜)‖ ≤ 2 := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (axisSquare_le_two μ Y V).1]
      exact (axisSquare_le_two μ Y V).2
    calc
      _ ≤ ‖(b R μ - b S μ) * (axisSquare μ Y V : 𝕜)‖ * ‖d‖ := norm_mul_le _ _
      _ ≤ ‖(b R μ - b S μ) * (axisSquare μ Y V : 𝕜)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hd
      _ ≤ ‖b R μ - b S μ‖ * ‖(axisSquare μ Y V : 𝕜)‖ := norm_mul_le _ _
      _ ≤ ‖b R μ - b S μ‖ * 2 := mul_le_mul_of_nonneg_left haxis (norm_nonneg _)
      _ = _ := by ring

/-- An absolute affine contribution has the same bound with respect to
the zero raw family. -/
theorem Restoration.affineChangeContribution_abs_le (R : Restoration 𝕜 n)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) :
    ‖R.affineChangeContribution Y P E V‖ ≤
      ‖R.testValue (R.raw Y P E)‖ + 2 * ∑ μ, ‖R.slopeRest μ Y P E‖ := by
  let S : Restoration 𝕜 n := { R with raw := 0 }
  have h := R.affineChangeContribution_sub_le S rfl rfl Y P E V
  have hv (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
      S.testValue (S.raw o P E) = 0 := by simp [S, Restoration.testValue]
  have ht (μ : Fin 2) (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
      S.testSlope μ o (S.raw o P E) = 0 := by
    simp [S, Restoration.testSlope]
  have hs : S.shift = 0 := by simp [Restoration.shift, ht]
  have hsl (μ : Fin 2) (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
      S.slopeRest μ o P E = 0 := by simp [Restoration.slopeRest, ht, hs]
  have hz : S.affineChangeContribution Y P E V = 0 := by
    simp [Restoration.affineChangeContribution, hv, hsl]
  simpa only [hv, hsl, hz, sub_zero] using h

/-- The absolute affine and kinetic differences control the entire change
list before folding. -/
theorem Restoration.restChange_sub_sum_le (R S : Restoration 𝕜 n)
    (Y : Lattice) (V : Config Lattice n)
    (hF : Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.affineChangeContribution Y p.1 p.2 V‖)
    (hG : Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖S.affineChangeContribution Y p.1 p.2 V‖)
    (hR : Summable fun P => ‖R.energyChange Y P V‖)
    (hS : Summable fun P => ‖S.energyChange Y P V‖) :
    (Summable fun P => ‖R.restChange Y P V - S.restChange Y P V‖) ∧
      (∑' P, ‖R.restChange Y P V - S.restChange Y P V‖) ≤
      (∑' p : Finset Lattice × Finset (EdgeOf Lattice),
        ‖R.affineChangeContribution Y p.1 p.2 V - S.affineChangeContribution Y p.1 p.2 V‖) +
      ‖R.shift - S.shift‖ * (∑' P, ‖R.energyChange Y P V‖) +
      ‖S.shift‖ * (∑' P, ‖R.energyChange Y P V - S.energyChange Y P V‖) := by
  let f := fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
    R.affineChangeContribution Y p.1 p.2 V
  let g := fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
    S.affineChangeContribution Y p.1 p.2 V
  let d := fun p => ‖f p - g p‖
  have hdiff : Summable d := (hF.add hG).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  let a : Finset Lattice → ℝ := fun P => ∑' E, d (P, E)
  let b : Finset Lattice → ℝ := fun P => ‖R.shift - S.shift‖ * ‖R.energyChange Y P V‖
  let c : Finset Lattice → ℝ := fun P => ‖S.shift‖ *
    ‖R.energyChange Y P V - S.energyChange Y P V‖
  have ha : Summable a := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hdiff |>.2
  have hb : Summable b := hR.mul_left _
  have he : Summable fun P => ‖R.energyChange Y P V - S.energyChange Y P V‖ :=
    (hR.add hS).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hc : Summable c := he.mul_left _
  have hdom (P : Finset Lattice) :
      ‖R.restChange Y P V - S.restChange Y P V‖ ≤ a P + b P + c P := by
    have hfr := hF.prod_factor P
    have hgr := hG.prod_factor P
    have hdr := hdiff.prod_factor P
    unfold Restoration.restChange
    change ‖((∑' E, f (P, E)) + R.shift * R.energyChange Y P V) -
      ((∑' E, g (P, E)) + S.shift * S.energyChange Y P V)‖ ≤ _
    rw [add_sub_add_comm, ← hfr.of_norm.tsum_sub hgr.of_norm]
    refine (norm_add_le _ _).trans ?_
    have hkin : R.shift * R.energyChange Y P V - S.shift * S.energyChange Y P V =
        (R.shift - S.shift) * R.energyChange Y P V +
          S.shift * (R.energyChange Y P V - S.energyChange Y P V) := by ring
    rw [hkin, add_assoc]
    exact add_le_add (norm_tsum_le_tsum_norm hdr)
      ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
  have hh := ((ha.add hb).add hc).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨hh, (hh.tsum_le_tsum hdom ((ha.add hb).add hc)).trans_eq ?_⟩
  rw [(ha.add hb).tsum_add hc, ha.tsum_add hb]
  change (∑' P, a P) + (∑' P, b P) + (∑' P, c P) = _
  rw [hdiff.tsum_prod]
  simp only [b, c, hR.tsum_mul_left, he.tsum_mul_left]
  rfl

/-- The counterterms have a summable difference as soon as the aligned
values, slope remainders, kinetic terms and polynomial terms have summable
differences. This estimate is on the entire plane row before folding. -/
theorem Restoration.counter_sub_sum_le (R S : Restoration 𝕜 n)
    (Y : Lattice) (V : Config Lattice n) :
    let a := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.testValue (R.raw Y k.1 k.2) - S.testValue (S.raw Y k.1 k.2)‖
    let b := fun (μ : Fin 2) (k : Finset Lattice × Finset (EdgeOf Lattice)) =>
      ‖R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2‖
    let c := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.energyRaw Y k.1 k.2 V‖
    let d := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.energyRaw Y k.1 k.2 V - S.energyRaw Y k.1 k.2 V‖
    let f := fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.polyRaw R.strength Y k.1 k.2 V - S.polyRaw S.strength Y k.1 k.2 V‖
    Summable a → (∀ μ, Summable (b μ)) → Summable c → Summable d → Summable f →
    (Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.counter Y k.1 k.2 V - S.counter Y k.1 k.2 V‖) ∧
      (∑' k : Finset Lattice × Finset (EdgeOf Lattice),
        ‖R.counter Y k.1 k.2 V - S.counter Y k.1 k.2 V‖) ≤
        (∑' k, a k) + 2 * (∑ μ, ∑' k, b μ k) +
          ‖R.shift - S.shift‖ * (∑' k, c k) + ‖S.shift‖ * (∑' k, d k) +
          ∑' k, f k := by
  intro a b c d f ha hb hc hd hf
  let g (k : Finset Lattice × Finset (EdgeOf Lattice)) :=
    a k + 2 * (∑ μ, b μ k) + ‖R.shift - S.shift‖ * c k + ‖S.shift‖ * d k + f k
  have hdom (k : Finset Lattice × Finset (EdgeOf Lattice)) :
      ‖R.counter Y k.1 k.2 V - S.counter Y k.1 k.2 V‖ ≤ g k := by
    unfold Restoration.counter
    rw [add_sub_add_comm, add_sub_add_comm, add_sub_add_comm, ← Finset.sum_sub_distrib]
    have hkin : R.shift * R.energyRaw Y k.1 k.2 V - S.shift * S.energyRaw Y k.1 k.2 V =
        (R.shift - S.shift) * R.energyRaw Y k.1 k.2 V +
          S.shift * (R.energyRaw Y k.1 k.2 V - S.energyRaw Y k.1 k.2 V) := by ring
    rw [hkin]
    have hb' :
        ‖∑ μ, (R.slopeRest μ Y k.1 k.2 * (axisSquare μ Y V : 𝕜) -
          S.slopeRest μ Y k.1 k.2 * (axisSquare μ Y V : 𝕜))‖ ≤ 2 * ∑ μ, b μ k := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro μ _
      rw [← sub_mul]
      have hx : ‖(axisSquare μ Y V : 𝕜)‖ ≤ 2 := by
        rw [RCLike.norm_ofReal, abs_of_nonneg (axisSquare_le_two μ Y V).1]
        exact (axisSquare_le_two μ Y V).2
      exact (norm_mul_le _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hk' :
        ‖(R.shift - S.shift) * R.energyRaw Y k.1 k.2 V +
          S.shift * (R.energyRaw Y k.1 k.2 V - S.energyRaw Y k.1 k.2 V)‖ ≤
        ‖R.shift - S.shift‖ * c k + ‖S.shift‖ * d k :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hb')) hk')) le_rfl).trans_eq ?_
    unfold g
    ring
  have hs : Summable (fun k => ∑ μ, b μ k) := summable_sum (fun μ _ => hb μ)
  have hs' := hs.mul_left 2
  have hc' := hc.mul_left ‖R.shift - S.shift‖
  have hd' := hd.mul_left ‖S.shift‖
  have hg : Summable g := (((ha.add hs').add hc').add hd').add hf
  have h := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨h, (h.tsum_le_tsum hdom hg).trans_eq ?_⟩
  change (∑' k, (a k + 2 * (∑ μ, b μ k) + ‖R.shift - S.shift‖ * c k +
    ‖S.shift‖ * d k + f k)) = _
  rw [(((ha.add hs').add hc').add hd').tsum_add hf,
    ((ha.add hs').add hc').tsum_add hd', (ha.add hs').tsum_add hc', ha.tsum_add hs',
    hs.tsum_mul_left, hc.tsum_mul_left, hd.tsum_mul_left,
    Summable.tsum_finsetSum (fun μ _ => hb μ)]

end Affine

end SigmaModel
