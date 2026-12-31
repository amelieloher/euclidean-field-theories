module

public import SigmaModel.Proofs.Del.ReverseHistoryBias.Covariance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Hist.InverseEnergy.Measure
import Mathlib.Probability.Kernel.WithDensity

/-!
# Facts at a fixed state and in the residual variable (for `DelReverseHistoryBias`),
P2:L3810–3823: the history kernel, the history bias of a density as a covariance, the
integrability of the removal form, the integration of a fibrewise square bound, and the decay of
the deletion differences from a size bound near `o` and a difference bound far from `o`.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open MeasureTheory ProbabilityTheory Compact Hist
open scoped ENNReal ComplexConjugate

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The history laws of a step form an s-finite kernel. -/
theorem exists_historyKernel (p : StepData X Y (Site R R) J n) (E : Set p.Word)
    [IsFiniteMeasure (p.weights E).reference]
    (hw : Measurable (fun z : State X Y n × p.Collection => p.weight E z.1 z.2)) :
    ∃ K : Kernel (State X Y n) p.Collection, IsSFiniteKernel K ∧ ∀ r, K r = p.π E r := by
  have hZ : Measurable (p.Z E) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (p.weights E).reference)).measurable
  let k : State X Y n → p.Collection → ℝ≥0∞ := fun r γ =>
    ENNReal.ofReal (p.weight E r γ / p.Z E r)
  have hk : Measurable (Function.uncurry k) :=
    (Measurable.div hw (hZ.comp measurable_fst)).ennreal_ofReal
  let K : Kernel (State X Y n) p.Collection :=
    (Kernel.const _ (p.weights E).reference).withDensity k
  refine ⟨K, Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top,
    fun r => ?_⟩
  change Kernel.withDensity _ _ r = _
  rw [Kernel.withDensity_apply _ hk, Kernel.const_apply]
  rfl

/-- The covariance form of the history bias of a density which is bounded almost surely. -/
theorem bias_eq_histCov {S : Type} [MeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π]
    {ρ : S → ℝ} {H F : S → ℂ} {M MF : ℝ} (hHm : Measurable H) (hFm : Measurable F)
    (hHb : ∀ s, ‖H s‖ ≤ M) (hFb : ∀ s, ‖F s‖ ≤ MF) (hreal : ∀ s, conj (H s) = H s)
    (hae : (fun s => (ρ s : ℂ)) =ᵐ[π] H) :
    (∫ s, (ρ s : ℂ) * F s ∂π) - ((∫ s, ρ s ∂π : ℝ) : ℂ) * (∫ s, F s ∂π) =
      histCov π H F := by
  have hHi : Integrable H π := Integrable.of_bound hHm.aestronglyMeasurable M (.of_forall hHb)
  have hFi : Integrable F π := Integrable.of_bound hFm.aestronglyMeasurable MF (.of_forall hFb)
  have hHF : Integrable (fun s => H s * F s) π :=
    hFi.bdd_mul (c := M) hHm.aestronglyMeasurable (.of_forall hHb)
  have hmass : ((∫ s, ρ s ∂π : ℝ) : ℂ) = ∫ s, H s ∂π := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae hae
  have h1 : ∫ s, (ρ s : ℂ) * F s ∂π = ∫ s, H s * F s ∂π := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with s h
    rw [h]
  rw [h1, hmass]
  have hconj : ∀ s, conj (H s - ∫ y, H y ∂π) = H s - ∫ y, H y ∂π := by
    intro s
    rw [map_sub, ← integral_conj]
    simp only [hreal]
  unfold histCov
  simp only [hconj]
  set mH := ∫ y, H y ∂π with hmH
  set mF := ∫ y, F y ∂π with hmF
  have e : ∀ s, (H s - mH) * (F s - mF) =
      (H s * F s - H s * mF) - (mH * F s - mH * mF) := fun s => by ring
  simp only [e]
  have i1 : Integrable (fun s => H s * F s - H s * mF) π := hHF.sub (hHi.mul_const _)
  have i2 : Integrable (fun s => mH * F s - mH * mF) π :=
    (hFi.const_mul _).sub (integrable_const _)
  rw [integral_sub i1 i2, integral_sub hHF (hHi.mul_const _),
    integral_sub (hFi.const_mul _) (integrable_const _), integral_mul_const, integral_const_mul,
    integral_const, probReal_univ, one_smul, ← hmH, ← hmF]
  ring

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The deletion form of a jointly measurable bounded test is integrable in the parameter. -/
theorem integrable_form {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) [IsFiniteMeasure μ]
    (p : StepData X Y (Site R R) J n) (K : Kernel Q p.Collection) [IsSFiniteKernel K]
    (r : Q → State X Y n) (hK : ∀ q, K q = p.π ∅ (r q))
    (hprob : ∀ᵐ q ∂μ, IsProbabilityMeasure (p.π ∅ (r q)))
    {t : p.Word → ℝ} (htm : Measurable t) (ht0 : ∀ w, 0 ≤ t w) (ht1 : ∀ w, t w ≤ 1)
    {F : Q × p.Collection → ℂ} (hF : Measurable F) {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) :
    Integrable (fun q => p.form ∅ (r q) t (fun γ => F (q, γ))) μ := by
  let S : Q × p.Collection → ℝ := fun z => ∑ j : J,
    Sum.elim (fun _ => 0) (fun w => t w * ‖F z - F (z.1, Collection.erase z.2 j)‖ ^ 2) (z.2 j)
  have hSm : Measurable S := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have h : Measurable fun y : (Unit ⊕ p.Word) × (Q × p.Collection) =>
        Sum.elim (fun _ => (0 : ℝ))
          (fun w => t w * ‖F y.2 - F (y.2.1, Collection.erase y.2.2 j)‖ ^ 2) y.1 := by
      have h2 : Measurable fun y : p.Word × (Q × p.Collection) =>
          t y.1 * ‖F y.2 - F (y.2.1, Collection.erase y.2.2 j)‖ ^ 2 := by
        have he : Measurable fun y : p.Word × (Q × p.Collection) =>
            (y.2.1, Collection.erase y.2.2 j) :=
          (measurable_fst.comp measurable_snd).prodMk
            ((HistoryInverseEnergy.measurable_erase j).comp (measurable_snd.comp measurable_snd))
        exact (htm.comp measurable_fst).mul
          (((hF.comp measurable_snd).sub (hF.comp he)).norm.pow_const 2)
      have hm := ((measurable_const : Measurable
        fun _ : Unit × (Q × p.Collection) => (0 : ℝ)).sumElim h2).comp
        (MeasurableEquiv.sumProdDistrib Unit p.Word (Q × p.Collection)).measurable
      convert hm using 1
      funext ⟨x, y⟩
      cases x <;> rfl
    exact h.comp (((measurable_pi_apply j).comp measurable_snd).prodMk
      (measurable_id : Measurable (id : Q × p.Collection → Q × p.Collection)))
  have hSb : ∀ z, ‖S z‖ ≤ Fintype.card J * (2 * M) ^ 2 := by
    intro z
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((2 * M) ^ 2)
      fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
    cases z.2 j with
    | inl _ => simpa using sq_nonneg (2 * M)
    | inr w =>
      simp only [Sum.elim_inr]
      rw [Real.norm_of_nonneg (mul_nonneg (ht0 w) (sq_nonneg _))]
      refine (mul_le_of_le_one_left (sq_nonneg _) (ht1 w)).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2)
      rw [two_mul]
      exact add_le_add (hM _) (hM _)
  have hES : ∀ q, p.form ∅ (r q) t (fun γ => F (q, γ)) = ∫ γ, S (q, γ) ∂K q := by
    intro q
    rw [hK]
    unfold StepData.form
    refine integral_congr_ae (.of_forall fun γ => ?_)
    dsimp only [S]
    refine Eq.trans ?_ (sum_members_eq (d := p)
      (fun w j γ => t w * ‖F (q, γ) - F (q, Collection.erase γ j)‖ ^ 2) γ)
    refine Finset.sum_congr rfl fun j _ => ?_
    cases γ j <;> rfl
  have hm : AEStronglyMeasurable (fun q => p.form ∅ (r q) t (fun γ => F (q, γ))) μ := by
    have h := hSm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
    exact h.aestronglyMeasurable.congr (.of_forall fun q => (hES q).symm)
  refine Integrable.of_bound hm (Fintype.card J * (2 * M) ^ 2) ?_
  filter_upwards [hprob] with q hq
  have : IsProbabilityMeasure (K q) := by rwa [hK]
  rw [hES q]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun γ => hSb (q, γ))).trans_eq
    (by rw [probReal_univ, mul_one])

/-- From bounds of the squares to the square of the integral. -/
theorem sq_norm_integral_le {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    [IsProbabilityMeasure μ] {F : Q → ℂ} {E : Q → ℝ} {A : ℝ} (hA : 0 ≤ A) (hE : ∀ q, 0 ≤ E q)
    (hEi : Integrable E μ) (h : ∀ᵐ q ∂μ, ‖F q‖ ^ 2 ≤ A * E q) :
    ‖∫ q, F q ∂μ‖ ^ 2 ≤ A * ∫ q, E q ∂μ := by
  refine sq_le_of_forall_young (norm_nonneg _) hA (integral_nonneg hE) fun l hl => ?_
  have hi : Integrable (fun q => (l * A + E q / l) / 2) μ :=
    ((integrable_const _).add (hEi.div_const l)).div_const 2
  have hb : ‖∫ q, F q ∂μ‖ ≤ ∫ q, (l * A + E q / l) / 2 ∂μ := by
    refine norm_integral_le_of_norm_le hi ?_
    filter_upwards [h] with q hq
    have h0 : 0 ≤ E q / l := div_nonneg (hE q) hl.le
    have h1 : (l * A) * (E q / l) = A * E q := by field_simp
    have h2 : (2 * ‖F q‖) ^ 2 ≤ (l * A + E q / l) ^ 2 := by
      nlinarith [sq_nonneg (l * A - E q / l)]
    have h3 := abs_le_of_sq_le_sq h2 (add_nonneg (mul_nonneg hl.le hA) h0)
    rw [abs_of_nonneg (by positivity)] at h3
    linarith
  refine hb.trans_eq ?_
  rw [integral_div, integral_add (integrable_const _) (hEi.div_const l), integral_const,
    probReal_univ, one_smul, integral_div]

omit [NeZero R] in
private theorem sup_le_setDistance_add (o : Site R R) (A : Finset (Site R R)) :
    A.sup (siteDist o) ≤ setDistance {o} A + setDiameter A := by
  refine Finset.sup_le fun y hy => ?_
  have hne : (({o} : Finset (Site R R)) ×ˢ A).Nonempty :=
    (Finset.singleton_nonempty o).product ⟨y, hy⟩
  obtain ⟨⟨o', x⟩, hax, heq⟩ := Finset.exists_mem_eq_inf' hne fun p => siteDist p.1 p.2
  obtain ⟨ho, hx⟩ := Finset.mem_product.1 hax
  obtain rfl := Finset.mem_singleton.1 ho
  have hd : setDistance {o'} A = siteDist o' x := by
    unfold setDistance
    rw [dite_eq_left hne]
    exact heq
  have hxy : siteDist x y ≤ setDiameter A :=
    (Finset.le_sup (f := fun y => siteDist x y) hy).trans
      (Finset.le_sup (f := fun x => A.sup fun y => siteDist x y) hx)
  rw [hd]
  exact (Bg.PathGeometry.dist_triangle o' x y).trans (by omega)

omit [NeZero R] in
/-- The decay of the reciprocally weighted squared differences, from the size bound near `o` and
the difference bound far from `o`. -/
theorem decay_of_near_far {o : Site R R} {A : Finset (Site R R)} {u α M Δ a b : ℝ} {N m : ℕ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (huα : u ≤ α)
    (ha : 0 ≤ a) (haM : a ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hfar : N < setDistance {o} A →
      |a - b| ≤ Δ * Real.exp (-α * ((setDistance {o} A : ℝ) - m))) :
    Real.exp (u * ((A.sup (siteDist o) : ℕ) : ℝ)) * |a - b| ^ 2 ≤
      (Real.exp ((1 + α) * N) * M ^ 2 + Δ ^ 2 * Real.exp (2 * α * m)) *
        (Real.exp (setDiameter A) * Real.exp (-α * setDistance {o} A)) := by
  have hα : 0 ≤ α := hu.trans huα
  have hsup := sup_le_setDistance_add o A
  set δ := setDistance {o} A
  set ρ := setDiameter A
  have hsupR : ((A.sup (siteDist o) : ℕ) : ℝ) ≤ (δ : ℝ) + ρ := by exact_mod_cast hsup
  have hexp : u * ((A.sup (siteDist o) : ℕ) : ℝ) ≤ ρ + u * δ := by
    have h1 := mul_le_mul_of_nonneg_left hsupR hu
    have h2 : u * (ρ : ℝ) ≤ ρ := mul_le_of_le_one_left (Nat.cast_nonneg _) hu1
    linarith
  have hsq : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := fun x => by
    rw [sq, ← Real.exp_add, two_mul]
  have hK1 : 0 ≤ Real.exp ((1 + α) * N) * M ^ 2 := by positivity
  have hK2 : 0 ≤ Δ ^ 2 * Real.exp (2 * α * m) := by positivity
  rcases le_or_gt δ N with hnear | hfar'
  · have hab : |a - b| ≤ M := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hδ : (δ : ℝ) ≤ N := by exact_mod_cast hnear
    have h1 : Real.exp (u * ((A.sup (siteDist o) : ℕ) : ℝ)) ≤
        Real.exp ((1 + α) * N) * (Real.exp ρ * Real.exp (-α * δ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 (hexp.trans ?_)
      have h2 : u * (δ : ℝ) ≤ N := (mul_le_of_le_one_left (Nat.cast_nonneg _) hu1).trans hδ
      have h3 := mul_le_mul_of_nonneg_left hδ hα
      linarith
    refine (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hab 2) (sq_nonneg _)
      (by positivity)).trans ?_
    calc Real.exp ((1 + α) * N) * (Real.exp ρ * Real.exp (-α * δ)) * M ^ 2
        = (Real.exp ((1 + α) * N) * M ^ 2) * (Real.exp ρ * Real.exp (-α * δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK2) (by positivity)
  · have hab := hfar hfar'
    have h1 := Real.exp_le_exp.2 hexp
    refine (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hab 2) (sq_nonneg _)
      (by positivity)).trans ?_
    have h3 : Real.exp (ρ + u * δ) * Real.exp (2 * (-α * ((δ : ℝ) - m))) ≤
        Real.exp (2 * α * m) * (Real.exp ρ * Real.exp (-α * δ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_right huα (Nat.cast_nonneg (α := ℝ) δ)
      linarith
    have h2 : Real.exp (ρ + u * δ) * (Δ * Real.exp (-α * ((δ : ℝ) - m))) ^ 2 ≤
        (Δ ^ 2 * Real.exp (2 * α * m)) * (Real.exp ρ * Real.exp (-α * δ)) := by
      rw [mul_pow, hsq]
      calc Real.exp (ρ + u * δ) * (Δ ^ 2 * Real.exp (2 * (-α * ((δ : ℝ) - m))))
          = Δ ^ 2 * (Real.exp (ρ + u * δ) * Real.exp (2 * (-α * ((δ : ℝ) - m)))) := by ring
        _ ≤ Δ ^ 2 * (Real.exp (2 * α * m) * (Real.exp ρ * Real.exp (-α * δ))) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = _ := by ring
    exact h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK1) (by positivity))

end SigmaModel.DelReverseHistoryBias
