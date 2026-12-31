module

public import SigmaModel.Proofs.Drift.Ward.Energy
public import SigmaModel.Proofs.Drift.Ward.Finite
public import SigmaModel.Proofs.Drift.Ward.Localization
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Ward identities of the finite energy coefficients

Match orders zero and one of L2183–2191 with the jets in L2350.
-/

public section

namespace SigmaModel.DriftWard

noncomputable section

open Filter
open scoped Topology

theorem summable_convRow {h : ℝ} {K : Lattice → Lattice → ℝ} (hh : 0 < h)
    (hK : ∃ k, K = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    (p : Lattice) : Summable (fun y => |K p y|) := by
  obtain ⟨k, rfl, hk⟩ := hK
  have hs : Summable (fun x => |k x|) := hk.of_norm_bounded fun x => by
    rw [Real.norm_eq_abs, abs_abs]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hh.le (Real.sqrt_nonneg _)))
  exact (Equiv.subRight p).summable_iff.mpr hs

private def seriesCoeff {d : ℕ} {X : Type} (T : DriftSeries d X) (j : Fin 3) :
    DriftTensors d X :=
  ⟨T.K j, if h : (j : ℕ) < 2 then T.F ⟨j, h⟩ else 0, if j = 0 then T.G else 0⟩

private theorem fold_eval_K {d : ℕ} (T : DriftSeries d Lattice) {h : ℝ}
    (hh : 0 < h)
    (hK : ∀ j, ∃ k, T.K j = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ) (x y : X) :
    ((T.eval t).fold P).K x y = ∑ j : Fin 3, t ^ (j : ℕ) * ((seriesCoeff T j).fold P).K x y := by
  change (∑' z : {z : Lattice // P.proj z = y}, ∑ j : Fin 3, t ^ (j : ℕ) * T.K j (P.lift x) z) =
    ∑ j : Fin 3, t ^ (j : ℕ) * ∑' z : {z : Lattice // P.proj z = y}, T.K j (P.lift x) z
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · intro j _
    exact (((summable_convRow hh (hK j) (P.lift x)).of_abs).subtype _).mul_left _

private theorem fold_eval_F {d : ℕ} (T : DriftSeries d Lattice) {h : ℝ}
    (hh : 0 < h) (hF : ∀ j, IsDriftTensor h (T.F j))
    {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ) (I : Fin 4 → X) (w : Fin 4 → Amb d) :
    ((T.eval t).fold P).F I w = ∑ j : Fin 3, t ^ (j : ℕ) * ((seriesCoeff T j).fold P).F I w := by
  let Z := (i : Fin 3) → {z : Lattice // P.proj z = I i.succ}
  let J (z : Z) : Fin 4 → Lattice := Fin.cons (P.lift (I 0)) (fun i => (z i).val)
  change (∑' z : Z, ∑ j : Fin 2, t ^ (j : ℕ) * T.F j (J z) w) = _
  rw [Summable.tsum_finsetSum]
  · rw [Fin.sum_univ_two, Fin.sum_univ_three]
    simp [seriesCoeff, DriftTensors.fold, driftFoldTensor, J, Z, tsum_mul_left]
  · intro j _
    let L (z : Fin 3 → Lattice) : Fin 4 → Lattice := Fin.cons (P.lift (I 0)) z
    have hs := summable_anchored hh (hF j) w L 0 (P.lift (I 0))
      Fin.succ (fun _ => rfl) (fun _ _ => rfl)
    have hsub := hs.of_abs.comp_injective (i := fun z : Z => fun i => (z i).val) (by
      intro b c he
      funext i
      exact Subtype.ext (congrFun he i))
    exact hsub.mul_left _

private theorem fold_eval_entry {d : ℕ} (T : DriftSeries d Lattice) {h : ℝ}
    (hh : 0 < h)
    (hK : ∀ j, ∃ k, T.K j = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    (hF : ∀ j, IsDriftTensor h (T.F j))
    {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → X) (w : Fin m → Amb d) :
    ((T.eval t).fold P).entry m I w =
      ∑ j : Fin 3, t ^ (j : ℕ) * ((seriesCoeff T j).fold P).entry m I w := by
  rcases hm with rfl | rfl | rfl
  · simp only [DriftTensors.entry, fold_eval_K T hh hK, Finset.sum_mul, mul_assoc]
  · exact fold_eval_F T hh hF P t I w
  · simp [DriftTensors.entry, DriftTensors.fold, driftFoldTensor, DriftSeries.eval,
      seriesCoeff, Fin.sum_univ_three]

private theorem driftDerivative_coeffs {d m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (E : Fin 3 → (X → Amb d) → ℝ) (hE : ∀ j, ContDiffAt ℝ m (E j) 0)
    (t : ℝ) (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (fun v => ∑ j : Fin 3, t ^ (j : ℕ) * E j v) I w =
      ∑ j : Fin 3, t ^ (j : ℕ) * driftDerivative (E j) I w := by
  unfold driftDerivative
  rw [iteratedFDeriv_fun_sum_apply (fun j _ => contDiffAt_const.mul (hE j)), sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change iteratedFDeriv ℝ m (fun z => t ^ (j : ℕ) • E j z) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' (hE j)]
  rfl

private theorem series_deriv_zero (a : Fin 3 → ℝ) :
    iteratedDeriv 0 (fun t : ℝ => ∑ j : Fin 3, t ^ (j : ℕ) * a j) 0 = a 0 := by
  simp [iteratedDeriv_zero, Fin.sum_univ_three]

private theorem series_deriv_one (a : Fin 3 → ℝ) :
    iteratedDeriv 1 (fun t : ℝ => ∑ j : Fin 3, t ^ (j : ℕ) * a j) 0 = a 1 := by
  rw [iteratedDeriv_one]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  have h := ((hasDerivAt_const (0 : ℝ) (a 0)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (a 1))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (a 2))
  have hx : HasDerivAt (fun t : ℝ => a 0 + t * a 1 + t ^ 2 * a 2) _ 0 := h
  simpa using hx.deriv

private theorem energy_jet_coeff {d : ℕ} {T : DriftSeries d Lattice}
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C h : ℝ}
    (ha : CoefBound a σ C) (hh : 0 < h)
    (hK : ∀ j, ∃ k, T.K j = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    (hF : ∀ j, IsDriftTensor h (T.F j)) (hjet : IsDriftEnergyJet Finset.univ κ a T)
    (s : ℕ) [NeZero s] (hs : 3 ≤ s) (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) (hj' : (j : ℕ) < 4 - m / 2) :
    let P := Periods.square s s
    ((seriesCoeff T j).fold P).entry m =
      driftDerivative (gramEnergyCoeff P Finset.univ κ a j ∘ chartGram) := by
  let P := Periods.square s s
  let E (i : Fin 3) := gramEnergyCoeff P Finset.univ κ a i ∘ (chartGram (d := d))
  have hE (i : Fin 3) : ContDiffAt ℝ ⊤ (E i) 0 :=
    (gramEnergyCoeff_smooth P _ κ a i).contDiffAt.comp 0
      (chartGram_smooth (by intro x; simp))
  funext I w
  have h := hjet s hs m hm I w j hj'
  have he (t : ℝ) : (fun v : Site s s → Amb d =>
      driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t) =ᶠ[𝓝 0]
        fun v => ∑ i : Fin 3, t ^ (i : ℕ) * E i v := by
    filter_upwards [eventually_small_field (d := d) (X := Site s s)] with v hv
    rw [formalEnergy_gram_coeffs P _ κ a ha]
    simp_rw [chartSpin_val (hv _), ambient_inner_chart]
    rfl
  have hd (t : ℝ) : driftDerivative (fun v : Site s s → Amb d =>
      driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t) I w =
      ∑ i : Fin 3, t ^ (i : ℕ) * driftDerivative (E i) I w := by
    unfold driftDerivative
    rw [((he t).iteratedFDeriv ℝ m).eq_of_nhds]
    exact driftDerivative_coeffs E (fun i => (hE i).of_le le_top) t I w
  change iteratedDeriv (j : ℕ) (fun t => ((T.eval t).fold P).entry m I w) 0 =
    iteratedDeriv (j : ℕ) (fun t => driftDerivative (fun v : Site s s → Amb d =>
      driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t) I w) 0 at h
  simp_rw [fold_eval_entry T hh hK hF P _ m hm I w, hd] at h
  change ((seriesCoeff T j).fold P).entry m I w = driftDerivative (E j) I w
  rcases hj with rfl | rfl
  · simpa only [Fin.val_zero, series_deriv_zero] using h
  · simpa only [Fin.val_one, series_deriv_one] using h

private theorem squareWard {d : ℕ} {T : DriftSeries d Lattice}
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C h : ℝ}
    (ha : CoefBound a σ C) (hh : 0 < h)
    (hK : ∀ j, ∃ k, T.K j = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    (hF : ∀ j, IsDriftTensor h (T.F j)) (hjet : IsDriftEnergyJet Finset.univ κ a T)
    (s : ℕ) [NeZero s] (hs : 3 ≤ s) :
    let P := Periods.square s s
    HasDriftWard ((seriesCoeff T 0).fold P) ∧ HasDriftWardAt ((seriesCoeff T 1).fold P) 3 := by
  let P := Periods.square s s
  have hw (j : Fin 3) (hj : j = 0 ∨ j = 1) (k : ℕ) (hk : k = 3 ∨ k = 5)
      (hk' : k = 5 → j = 0) : HasDriftWardAt ((seriesCoeff T j).fold P) k := by
    intro I u w
    let F := gramEnergyCoeff P Finset.univ κ a j
    have hF' : ContDiff ℝ ⊤ F := gramEnergyCoeff_smooth P _ _ _ _
    refine finite_ward_of_energy (hF'.contDiffAt.comp 0
      (chartGram_smooth (by intro x; simp))) ?_ (infinitesimal_gram_energy F hF' w) hk ?_ I u
    · exact Filter.Eventually.of_forall fun v => congrArg F (chartGram_eventually_neg v)
    · intro l hl
      have hmem : l = 1 ∨ l = 3 ∨ l = 5 := by omega
      have hdeg : l + 1 = 2 ∨ l + 1 = 4 ∨ l + 1 = 6 := by omega
      have hjdeg : (j : ℕ) < 4 - (l + 1) / 2 := by
        rcases hmem with rfl | rfl | rfl
        · exact lt_of_lt_of_le j.isLt (by decide)
        · rcases hj with rfl | rfl <;> decide
        · rw [hk' (by omega)]
          decide
      exact energy_jet_coeff ha hh hK hF hjet s hs _ hdeg j hj hjdeg
  exact ⟨⟨hw 0 (Or.inl rfl) 3 (Or.inl rfl) (fun _ => rfl),
    hw 0 (Or.inl rfl) 5 (Or.inr rfl) (fun _ => rfl)⟩,
    hw 1 (Or.inr rfl) 3 (Or.inl rfl) (by omega)⟩

theorem squareWardSlices {d : ℕ} {T : DriftSeries d Lattice}
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C h : ℝ}
    (ha : CoefBound a σ C) (hh : 0 < h)
    (hK : ∀ j, ∃ k, T.K j = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    (hF : ∀ j, IsDriftTensor h (T.F j)) (hjet : IsDriftEnergyJet Finset.univ κ a T)
    (s : ℕ) [NeZero s] (hs : 3 ≤ s) :
    let P := Periods.square s s
    HasDriftWard ((⟨T.K 0, T.F 0, T.G⟩ : DriftTensors d Lattice).fold P) ∧
      HasDriftWardAt ((⟨T.K 1, T.F 1, 0⟩ : DriftTensors d Lattice).fold P) 3 := by
  simpa [seriesCoeff] using squareWard ha hh hK hF hjet s hs

end

end SigmaModel.DriftWard
