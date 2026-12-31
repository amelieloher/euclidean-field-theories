module

public import SigmaModel.Defs.Loc.Tiles
public import Mathlib.MeasureTheory.Integral.Pi

/-! The two independent half-observations in `LocObservationReflection` (L2799). -/

public section

open MeasureTheory

namespace SigmaModel.LocReflectionProof

variable {n : ℕ} {S T : Type} [Fintype T]

theorem measurable_reflect (r : S → S) :
    Measurable (fun q : Config S n => q ∘ r) :=
  Measurable.of_eval fun x => measurable_pi_apply (r x)

theorem product_reflect [Fintype S] (hn : 0 < n) {r : S → S} (hr : Function.Involutive r) :
    MeasurePreserving (fun q : Config S n => q ∘ r) (productUnif S n) (productUnif S n) := by
  let _ := isProbabilityMeasure_sphUnif hn
  let e : S ≃ S := ⟨r, r, hr, hr⟩
  let E := MeasurableEquiv.piCongrLeft (fun _ : S => Sph n) e
  have hE (q : Config S n) (x : S) : E q x = q (r x) := by
    change (Equiv.piCongrLeft (fun _ : S => Sph n) e) q x = _
    have h := Equiv.piCongrLeft_apply_apply (fun _ : S => Sph n) e q (r x)
    simpa only [show e (r x) = x from hr x] using h
  rw [show (fun q : Config S n => q ∘ r) = E from
    funext fun q => funext fun x => (hE q x).symm]
  exact measurePreserving_piCongrLeft (fun _ : S => sphUnif n) e

private noncomputable def label (A : Set T) (r : T → T) (hr : Function.Involutive r)
    (hA : ∀ x, r x ∈ A ↔ x ∉ A) : A ⊕ A ≃ T := by
  classical
  let e : A ≃ {x : T // x ∉ A} :=
    { toFun := fun x => ⟨r x, fun h => (hA x).mp h x.property⟩
      invFun := fun x => ⟨r x, (hA x).mpr x.property⟩
      left_inv := fun x => Subtype.ext (hr x)
      right_inv := fun x => Subtype.ext (hr x) }
  exact ((Equiv.refl A).sumCongr e).trans (Equiv.sumCompl (· ∈ A))

private noncomputable def join {A : Set T} {r : T → T} (hr : Function.Involutive r)
    (hA : ∀ x, r x ∈ A ↔ x ∉ A) : Config A n × Config A n ≃ᵐ Config T n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ A => Sph n)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : T => Sph n) (label A r hr hA))

omit [Fintype T] in
private theorem join_left {A : Set T} {r : T → T} (hr : Function.Involutive r)
    (hA : ∀ x, r x ∈ A ↔ x ∉ A) (p : Config A n × Config A n) (x : A) :
    join hr hA p x = p.1 x :=
  Equiv.piCongrLeft_apply_apply (fun _ : T => Sph n) (label A r hr hA) _ (.inl x)

omit [Fintype T] in
private theorem join_right {A : Set T} {r : T → T} (hr : Function.Involutive r)
    (hA : ∀ x, r x ∈ A ↔ x ∉ A) (p : Config A n × Config A n) (x : A) :
    join hr hA p (r x) = p.2 x :=
  Equiv.piCongrLeft_apply_apply (fun _ : T => Sph n) (label A r hr hA) _ (.inr x)

private theorem join_preserving (hn : 0 < n) {A : Set T} {r : T → T}
    (hr : Function.Involutive r) (hA : ∀ x, r x ∈ A ↔ x ∉ A) [Fintype A] :
    MeasurePreserving (join (n := n) hr hA)
      ((productUnif A n).prod (productUnif A n)) (productUnif T n) := by
  let _ := isProbabilityMeasure_sphUnif hn
  exact (measurePreserving_piCongrLeft (fun _ : T => sphUnif n) (label A r hr hA)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ A => sphUnif n))

variable (K : T → Config S n → Sph n → ℝ)

private noncomputable def halfDensity (A : Set T) [Fintype A]
    (q : Config S n) (u : Config A n) : ℝ :=
  ∏ x : A, K x q (u x)

omit [Fintype T] in
private theorem half_expectation_bound (hn : 0 < n) (A : Set T) [Fintype A]
    (q : Config S n) (hpos : ∀ x v, 0 ≤ K x q v)
    (hint : ∀ x, Integrable (K x q) (sphUnif n))
    (hmass : ∀ x, ∫ v, K x q v ∂sphUnif n = 1)
    {g : Config A n → ℝ} {C : ℝ} (hC : ∀ u, |g u| ≤ C) :
    |∫ u, g u * halfDensity K A q u ∂productUnif A n| ≤ C := by
  let _ := isProbabilityMeasure_sphUnif hn
  have hi : Integrable (halfDensity K A q) (productUnif A n) :=
    Integrable.fintype_prod fun x => hint x
  have hp (u : Config A n) : 0 ≤ halfDensity K A q u :=
    Finset.prod_nonneg fun x _ => hpos x (u x)
  have hm : ∫ u, halfDensity K A q u ∂productUnif A n = 1 := by
    unfold halfDensity productUnif
    rw [integral_fintype_prod_eq_prod]
    simp [hmass]
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ u, g u * halfDensity K A q u ∂productUnif A n‖
        ≤ ∫ u, ‖g u * halfDensity K A q u‖ ∂productUnif A n :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u, C * halfDensity K A q u ∂productUnif A n :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.const_mul C)
        (ae_of_all _ fun u => by
          change ‖g u * halfDensity K A q u‖ ≤ C * halfDensity K A q u
          rw [norm_mul, Real.norm_of_nonneg (hp u), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC u) (hp u))
    _ = C := by rw [integral_const_mul, hm, mul_one]

theorem factor_reflected_test (hn : 0 < n) (A : Set S) (B : Set T)
    {r : S → S} {s : T → T} (hs : Function.Involutive s) (hB : ∀ x, s x ∈ B ↔ x ∉ B)
    (hK : ∀ x, Measurable (fun p : Config S n × Sph n => K x p.1 p.2))
    (hpos : ∀ x q v, 0 ≤ K x q v)
    (hint : ∀ x q, Integrable (K x q) (sphUnif n))
    (hmass : ∀ x q, ∫ v, K x q v ∂sphUnif n = 1)
    (hequiv : ∀ x q v, K (s x) q v = K x (q ∘ r) v)
    (hdep : ∀ x ∈ B, ∀ v, DependsOn (fun q => K x q v) A)
    {f : Config T n → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ V, |f V| ≤ C)
    (hF : DependsOn f B) :
    ∃ F : Config S n → ℝ, Measurable F ∧ (∀ q, |F q| ≤ C) ∧ DependsOn F A ∧
      ∀ q, (∫ V, (f V * f (V ∘ s)) * (∏ x, K x q (V x)) ∂productUnif T n) =
        F q * F (q ∘ r) := by
  classical
  let _ := isProbabilityMeasure_sphUnif (n := n) hn
  let : IsProbabilityMeasure (productUnif B n) := by unfold productUnif; infer_instance
  let e := join (n := n) hs hB
  let g (u : Config B n) := f (e (u, u))
  have hg : Measurable g := hf.comp (e.measurable.comp (measurable_id.prodMk measurable_id))
  let F (q : Config S n) := ∫ u, g u * halfDensity K B q u ∂productUnif B n
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply (StronglyMeasurable.integral_prod_right (f := fun q u =>
      g u * halfDensity K B q u) ?_).measurable
    refine Measurable.stronglyMeasurable ((hg.comp measurable_snd).mul ?_)
    refine Finset.measurable_prod _ fun x _ => ?_
    exact (hK x).comp (measurable_fst.prodMk ((measurable_pi_apply x).comp measurable_snd))
  · intro q
    exact half_expectation_bound K hn B q (fun x => hpos x q) (fun x => hint x q)
      (fun x => hmass x q) (fun u => hC (e (u, u)))
  · intro q q' h
    apply integral_congr_ae
    exact ae_of_all _ fun u => congrArg (g u * ·) <|
      Finset.prod_congr rfl fun x _ => hdep x x.property (u x) h
  · intro q
    rw [← (join_preserving hn hs hB).integral_comp' (f := e) (fun V =>
      (f V * f (V ∘ s)) * (∏ x, K x q (V x)))]
    change _ = (∫ u, g u * halfDensity K B q u ∂productUnif B n) *
      (∫ u, g u * halfDensity K B (q ∘ r) u ∂productUnif B n)
    rw [← integral_prod_mul (fun u => g u * halfDensity K B q u)
      (fun u => g u * halfDensity K B (q ∘ r) u)]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    have hl : f (e p) = g p.1 := hF fun x hx => by
      rw [show e p x = p.1 ⟨x, hx⟩ from join_left hs hB p ⟨x, hx⟩,
        show e (p.1, p.1) x = p.1 ⟨x, hx⟩ from join_left hs hB (p.1, p.1) ⟨x, hx⟩]
    have hr' : f (e p ∘ s) = g p.2 := hF fun x hx => by
      rw [show (e p ∘ s) x = p.2 ⟨x, hx⟩ from join_right hs hB p ⟨x, hx⟩,
        show e (p.2, p.2) x = p.2 ⟨x, hx⟩ from join_left hs hB (p.2, p.2) ⟨x, hx⟩]
    have hp : (∏ x, K x q (e p x)) =
        halfDensity K B q p.1 * halfDensity K B (q ∘ r) p.2 := by
      rw [← (label B s hs hB).prod_comp (fun x => K x q (e p x)), Fintype.prod_sum_type]
      unfold halfDensity
      congr 1
      · exact Finset.prod_congr rfl fun x _ => congrArg (K x q) (join_left hs hB p x)
      · exact Finset.prod_congr rfl fun x _ => by
          change K (s x) q (e p (s x)) = _
          rw [show e p (s x) = p.2 x from join_right hs hB p x, hequiv]
    change (f (e p) * f (e p ∘ s)) * (∏ x, K x q (e p x)) = _
    rw [hl, hr', hp]
    ring

end SigmaModel.LocReflectionProof
