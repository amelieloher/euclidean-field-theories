module

public import SigmaModel.Proofs.Del.DiskChange.Children

/-!
# Tools for p.del.insert
The insertion map is local and jointly measurable; exchange of the averages.
P2:L3898-3912, L3997-4001.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.DelDiskChange
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelInsertion

variable {R : ℕ} [NeZero R]

theorem mem_testSquare_ball {D s : ℝ} {p x : Site R R} (h : x ∈ testSquare D s p) :
    x ∈ Compact.ball p (2*(Nat.ceil (20*D*s)+1)) := by
  have h1 := (Finset.mem_filter.1 h).2
  have a := h1 0
  have b := h1 1
  refine mem_ball_of_dist ?_
  simp only [faceOffset,faceSite] at a b
  have key : ∀ z : ℤ, |(z:ℝ)+1/2| ≤ (Nat.ceil (20*D*s) : ℝ) → z.natAbs ≤ Nat.ceil (20*D*s)+1 := by
    intro z hz
    have h2 := abs_le.1 hz
    have h3 : z ≤ (Nat.ceil (20*D*s) : ℤ) := by
      have : (z:ℝ) ≤ ((Nat.ceil (20*D*s) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h4 : -(Nat.ceil (20*D*s) : ℤ)-1 ≤ z := by
      have : ((-(Nat.ceil (20*D*s) : ℤ)-1 : ℤ) : ℝ) ≤ z := by push_cast; linarith
      exact_mod_cast this
    omega
  have a' := key _ (by simpa using a)
  have b' := key _ (by simpa using b)
  unfold siteDist
  omega

theorem mem_testSquare_of_norm {D s : ℝ} (h1 : 1 ≤ D*s) {p x : Site R R}
    (h : ‖faceOffset p x‖ ≤ 4*D*s) : x ∈ testSquare D s p := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _,fun i => ?_⟩
  have h2 : |faceOffset p x i| ≤ ‖faceOffset p x‖ := by
    have := PiLp.norm_apply_le (faceOffset p x) i
    simpa using this
  refine h2.trans (h.trans (le_trans ?_ (Nat.le_ceil _)))
  nlinarith

theorem event_measurable (D s : ℝ) (p : Site R R) : MeasurableSet (insertionEvent D s p) := by
  have h : insertionEvent D s p = ⋂ e : Bond R, {q : Spins R 3 | e.1 ∈ testSquare D s p →
      e.tip ∈ testSquare D s p → chord q e < s^(-4 : ℝ)} := by
    ext q; simp [insertionEvent]
  rw [h]
  refine MeasurableSet.iInter fun e => ?_
  by_cases h1 : e.1 ∈ testSquare D s p
  · by_cases h2 : e.tip ∈ testSquare D s p
    · simp only [h1,h2,forall_const]
      refine measurableSet_lt ?_ measurable_const
      unfold chord
      exact (Continuous.norm (by fun_prop)).measurable
    · simp [h2]
  · simp [h1]

theorem event_local {D s : ℝ} {p : Site R R} {q r : Spins R 3}
    (h : ∀ x ∈ testSquare D s p, r x = q x) :
    r ∈ insertionEvent D s p ↔ q ∈ insertionEvent D s p := by
  unfold insertionEvent
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  unfold chord
  rw [h _ h1,h _ h2]

omit [NeZero R] in
theorem insertion_local (ψ : ℝ → ℝ) (rad t : ℝ) (frame : Sph 3 → Sph 3) (p b : Site R R)
    (v : Sph 2) (sign : Fin 2) {q r : Spins R 3} (hb : r b = q b) {x : Site R R}
    (hx : r x = q x) :
    insertionMap ψ rad t frame p b v sign r x = insertionMap ψ rad t frame p b v sign q x := by
  unfold insertionMap
  simp only [hb,hx]

/-- Exchange of the averages over phase and sign with the integral over fields. -/
theorem average_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (I : Set α)
    (μ : Measure α) [SFinite μ] (σ : Measure β) [SFinite σ] (G : Fin 2 → α → β → ℝ≥0∞)
    (hG : ∀ s, Measurable (Function.uncurry (G s))) :
    ∫⁻ q in I, (∑ s, ∫⁻ v, G s q v ∂σ)/2 ∂μ = (∑ s, ∫⁻ v, ∫⁻ q in I, G s q v ∂μ ∂σ)/2 := by
  simp only [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (by simp)]
  congr 1
  refine (lintegral_finsetSum _ fun s _ => (hG s).lintegral_prod_right').trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  exact lintegral_lintegral_swap (hG s).aemeasurable

omit [NeZero R] in
theorem jump_measurable {T : Fin 2 → Sph 2 → Spins R 3 → Spins R 3}
    (hT : Measurable (fun z : Spins R 3 × Sph 2 × Fin 2 => T z.2.2 z.2.1 z.1))
    {f : Spins R 3 → ℂ} (hf : Measurable f) (s : Fin 2) :
    Measurable (Function.uncurry fun (q : Spins R 3) (v : Sph 2) =>
      ENNReal.ofReal (‖f (T s v q)-f q‖^2)) := by
  have h1 : Measurable fun z : Spins R 3 × Sph 2 => T s z.2 z.1 :=
    hT.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (((hf.comp h1).sub (hf.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal

/-- The insertion cost of one face with the averages outside. -/
theorem cost_swap {ψ : ℝ → ℝ} {D s : ℝ} {frame : Sph 3 → Sph 3} {p : Site R R}
    (T : Fin 2 → Sph 2 → Spins R 3 → Spins R 3)
    (hTd : ∀ sign v q, insertionMap ψ (D*s) s frame p (baseSite D s p) v sign q = T sign v q)
    (hT : Measurable (fun z : Spins R 3 × Sph 2 × Fin 2 => T z.2.2 z.2.1 z.1))
    (μ : Measure (Spins R 3)) (_ : SFinite μ) {f : Spins R 3 → ℂ} (hf : Measurable f) :
    insertionCostOn ψ D s frame (baseSite D s) μ f {p} =
      (∑ sign : Fin 2, ∫⁻ v, ∫⁻ q in insertionEvent D s p, ENNReal.ofReal
        (‖f (T sign v q)-f q‖^2) ∂μ ∂sphUnif 2)/2 := by
  unfold insertionCostOn
  rw [Finset.sum_singleton]
  simp only [hTd]
  have := isProbabilityMeasure_sphUnif (n := 2) (by norm_num)
  exact average_swap _ μ (sphUnif 2) _ fun s => jump_measurable hT hf s

/-- An affine bound passes through the averages. -/
theorem average_le {β : Type*} [MeasurableSpace β] (σ : Measure β) [IsProbabilityMeasure σ]
    {X Y : Fin 2 → β → ℝ≥0∞} {B c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ s w, X s w ≤ B+c*Y s w) :
    (∑ s, ∫⁻ w, X s w ∂σ)/2 ≤ B+c*((∑ s, ∫⁻ w, Y s w ∂σ)/2) := by
  have h1 : ∀ s, ∫⁻ w, X s w ∂σ ≤ B+c*∫⁻ w, Y s w ∂σ := by
    intro s
    refine (lintegral_mono (h s)).trans (le_of_eq ?_)
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ hc]
  simp only [Fin.sum_univ_two,ENNReal.div_eq_inv_mul]
  calc _ ≤ 2⁻¹*((B+c*∫⁻ w, Y 0 w ∂σ)+(B+c*∫⁻ w, Y 1 w ∂σ)) :=
        mul_le_mul_right (add_le_add (h1 0) (h1 1)) _
    _ = 2⁻¹*2*B+c*(2⁻¹*(∫⁻ w, Y 0 w ∂σ+∫⁻ w, Y 1 w ∂σ)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

theorem cost_sum {ψ : ℝ → ℝ} {D s : ℝ} {frame : Sph 3 → Sph 3} (μ : Measure (Spins R 3))
    (f : Spins R 3 → ℂ) : insertionCostOn ψ D s frame (baseSite D s) μ f Finset.univ =
      ∑ p, insertionCostOn ψ D s frame (baseSite D s) μ f {p} := by
  unfold insertionCostOn
  exact Finset.sum_congr rfl fun p _ => (Finset.sum_singleton _ _).symm

theorem omitted_sfinite {t : Tests} {b : ℝ} {U : Spins R 3 → ℝ} {E : Finset (Site R R)} :
    SFinite (omittedLaw t b U E) := by
  have : IsProbabilityMeasure (productUnif (Site R R) 3) := by
    have := isProbabilityMeasure_sphUnif (n := 3) (by norm_num)
    unfold productUnif; infer_instance
  unfold omittedLaw
  infer_instance

theorem sfinite_of_probability {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (_ : IsProbabilityMeasure μ) : SFinite μ := inferInstance

theorem collect_constants {a b c m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (S : ℝ≥0∞) : ENNReal.ofReal (a*m)*S+6*(ENNReal.ofReal (b*m)*(ENNReal.ofReal c*S)) =
      ENNReal.ofReal ((a+6*b*c)*m)*S := by
  rw [show (a+6*b*c)*m = a*m+6*((b*m)*c) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 6) (by norm_num),ENNReal.ofReal_mul (p := b*m) (by positivity),
    show ENNReal.ofReal 6 = 6 by norm_num]
  ring

end SigmaModel.DelInsertion
