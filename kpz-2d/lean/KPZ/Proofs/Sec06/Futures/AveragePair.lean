module

public import KPZ.Proofs.Sec06.Futures.TrialAverage
public import KPZ.Proofs.Sec06.Futures.Marginals
import Mathlib.MeasureTheory.Integral.Prod

/-! Pairing the two normalized trial averages over a single field
(the proof of Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

private theorem represented_sum_test {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {F : (B → ℝ) → A → ℝ} (hF : Represented F) (s : Finset I)
    (g : I → B → ℝ) (hm : ∀ i ∈ s, Measurable (g i))
    (hb : ∀ i ∈ s, ∃ M, ∀ X, |g i X| ≤ M) (a : A) :
    F (fun X => ∑ i ∈ s, g i X) a = ∑ i ∈ s, F (g i) a := by
  classical
  obtain ⟨κ,ρ,_,_,he⟩ := hF
  choose M hM using hb
  have hh : ∀ X, |∑ i ∈ s, g i X| ≤ ∑ i ∈ s.attach, M i i.2 := by
    intro X
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_attach s]
    exact Finset.sum_le_sum fun i _ => hM i i.2 X
  rw [he _ (Finset.measurable_sum _ hm) ⟨_,hh⟩ a]
  rw [integral_finsetSum s (fun i hi => Trial.integrable_bounded (hm i hi) (hM i hi)),
    integral_finsetSum s (fun i hi => Trial.integrable_bounded (hm i hi) (hM i hi)),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => (he _ (hm i hi) ⟨_,hM i hi⟩ a).symm

/-- At fixed input height, the trial product has a row for each pair of insertion counts. -/
public theorem futureTrialAverage_product (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ r₁ r₂ K : ℕ)
    (κ : (j : ℕ) → Kernel Height (Fin j → Plane)) [∀ j, IsMarkovKernel (κ j)]
    (μ : Measure Plane) [IsProbabilityMeasure μ] (h : Height)
    (hκ : ∀ j, κ j h = Measure.pi (fun _ : Fin j => μ))
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : Measurable f) (hf₁ : ∀ X, |f X| ≤ 1) :
    (∫ Y₀, futureTrialAverage η d v l D₁ T n₁ r₁ K κ (fun Y₁ =>
      futureTrialAverage η d v l D₂ T n₂ r₂ K κ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h) h ∂κ n₀ h) =
    ∑ q₁ ∈ Finset.range (K+1), ∑ q₂ ∈ Finset.range (K+1),
      ((∏ j ∈ Finset.range q₁, trialStrength η d v (D₁ j)) *
       (∏ j ∈ Finset.range q₂, trialStrength η d v (D₂ j))) *
      ∫ Z, futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl f Z
        ∂Measure.pi (fun _ => μ) := by
  let S := Finset.range (K+1)
  let A₀ := Fin n₀ → Plane
  let A₁ := Fin n₁ → Plane
  let A₂ := Fin n₂ → Plane
  let γ₁ q := ∏ j ∈ Finset.range q, trialStrength η d v (D₁ j)
  let γ₂ q := ∏ j ∈ Finset.range q, trialStrength η d v (D₂ j)
  let P₁ q (f : A₁ → ℝ) := profileTrialTest η d l 1 D₁ f q T r₁
  let P₂ q (f : A₂ → ℝ) := profileTrialTest η d l 1 D₂ f q T r₂
  let F (z : A₀ × (A₁ × A₂)) := f (joinBlocks z)
  have hFm : Measurable F := hf.comp (measurable_joinBlocks _ _ _)
  have hFb (z : A₀ × (A₁ × A₂)) : |F z| ≤ 1 := hf₁ _
  have hp₁ (q : ℕ) : Represented (P₁ q) :=
    profileTrial_represented η hd hd₁ hl hlt one_pos hT D₁ hD₁ n₁ q r₁
  have hp₂ (q : ℕ) : Represented (P₂ q) :=
    profileTrial_represented η hd hd₁ hl hlt one_pos hT D₂ hD₂ n₂ q r₂
  let F₂ q (f : A₂ → ℝ) (h : Height) := ∫ X, P₂ q f X ∂κ (n₂+2*q) h
  have hF₂ (q : ℕ) : Represented (F₂ q) := (hp₂ q).integrate (κ (n₂+2*q))
  let G₂ q (Y₀ : A₀) (Y₁ : A₁) := F₂ q (fun Y₂ => F (Y₀,Y₁,Y₂)) h
  have hg (q : ℕ) (Y₀ : A₀) : Measurable (G₂ q Y₀) :=
    represented_slice_measurable (hF₂ q) (hFm.comp (measurable_const.prodMk measurable_id))
      (fun z => hFb (Y₀,z)) h
  have hgb (q : ℕ) : ∃ M, ∀ Y₀ Y₁, |G₂ q Y₀ Y₁| ≤ M := by
    obtain ⟨p,m,_,_,he⟩ := hF₂ q
    refine ⟨p.bound.toReal + m.bound.toReal, fun X Y => ?_⟩
    change |F₂ q (fun Z => F (X,Y,Z)) h| ≤ _
    rw [he (fun Z => F (X,Y,Z)) (hFm.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))) ⟨1,fun Z => hFb (X,Y,Z)⟩]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    all_goals
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1)
        (ae_of_all _ fun Z => (Real.norm_eq_abs _).trans_le (hFb (X,Y,Z)))).trans ?_
      rw [one_mul]
      exact ENNReal.toReal_mono (Kernel.bound_ne_top _) (Kernel.measure_le_bound _ _ _)
  have hlin (Y₀ : A₀) (q₁ : ℕ) (X₁ : Fin (n₁+2*q₁) → Plane) :
      P₁ q₁ (fun Y₁ => futureTrialAverage η d v l D₂ T n₂ r₂ K κ
        (fun Y₂ => F (Y₀,Y₁,Y₂)) h) X₁ =
        ∑ q₂ ∈ S, γ₂ q₂ * P₁ q₁ (G₂ q₂ Y₀) X₁ := by
    change P₁ q₁ (fun Y₁ => ∑ q₂ ∈ S, γ₂ q₂ * G₂ q₂ Y₀ Y₁) X₁ = _
    have hb (q₂ : ℕ) : ∃ M, ∀ Y₁, |γ₂ q₂ * G₂ q₂ Y₀ Y₁| ≤ M := by
      obtain ⟨M,hM⟩ := hgb q₂
      exact ⟨|γ₂ q₂| * M, fun Y₁ => (abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hM Y₀ Y₁) (abs_nonneg _))⟩
    rw [represented_sum_test (hp₁ q₁) S (fun i X => γ₂ i * G₂ i Y₀ X)
      (fun i _ => measurable_const.mul (hg i Y₀)) (fun i _ => hb i)]
    apply Finset.sum_congr rfl
    intro q₂ _
    obtain ⟨M,hM⟩ := hgb q₂
    exact represented_smul_test (hp₁ q₁) _ (hg q₂ Y₀) (hM Y₀) X₁
  let R (q₁ q₂ : ℕ) := futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl f
  have hR (q₁ q₂ : ℕ) : Represented
      (futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl) :=
    represented_futureProfileRow η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT
      n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl
  -- The remaining identities use Fubini on three finite product measures.
  have hrow (q₁ q₂ : ℕ) :
      (∫ Y₀, ∫ X₁, P₁ q₁ (G₂ q₂ Y₀) X₁ ∂κ (n₁+2*q₁) h ∂κ n₀ h) =
      ∫ Z, R q₁ q₂ Z ∂Measure.pi (fun _ => μ) := by
    let join (Z : A₀ × ((Fin (n₁+2*q₁) → Plane) × (Fin (n₂+2*q₂) → Plane))) :
        Fin (n₀+n₁+n₂+2*(q₁+q₂)) → Plane :=
      fun i => joinBlocks Z ⟨i, by omega⟩
    have hjm : Measurable join := by
      refine measurable_pi_iff.mpr fun i => ?_
      exact (measurable_pi_apply (⟨i, by omega⟩ : Fin (n₀+(n₁+2*q₁)+(n₂+2*q₂)))).comp
        (measurable_joinBlocks _ _ _)
    have hproj :
        ((κ n₀ h).prod ((κ (n₁+2*q₁) h).prod (κ (n₂+2*q₂) h))).map join =
          Measure.pi (fun _ => μ) := by
      simp only [hκ]
      let e : Fin (n₀+n₁+n₂+2*(q₁+q₂)) ↪ Fin (n₀+(n₁+2*q₁)+(n₂+2*q₂)) :=
        Fin.castLEEmb (by omega)
      have hh : join = (fun (Z : Fin (n₀+(n₁+2*q₁)+(n₂+2*q₂)) → Plane) i => Z (e i)) ∘
          joinBlocks := rfl
      rw [hh, ← Measure.map_map (measurable_pi_iff.mpr fun i => measurable_pi_apply (e i))
        (measurable_joinBlocks _ _ _)]
      have hh' := joinBlocks_law (n₀ := n₀) (n₁ := n₁+2*q₁) (n₂ := n₂+2*q₂) (fun _ => μ)
      rw [hh']
      exact pi_injective_sample μ e
    have hm := represented_measurable (hR q₁ q₂) hf ⟨1,hf₁⟩
    obtain ⟨M,hM⟩ := represented_bounded (hR q₁ q₂) hf ⟨1,hf₁⟩
    rw [← hproj, integral_map hjm.aemeasurable hm.aestronglyMeasurable]
    have hj : Measurable (fun z => R q₁ q₂ (join z)) := hm.comp hjm
    rw [integral_prod _ (Trial.integrable_bounded hj (fun z => hM (join z)))]
    apply integral_congr_ae
    filter_upwards with Y₀
    have hm' : Measurable (fun z => R q₁ q₂ (join (Y₀,z))) :=
      hj.comp ((measurable_const (a := Y₀)).prodMk measurable_id)
    rw [integral_prod _ (Trial.integrable_bounded hm' (fun z => hM (join (Y₀,z))))]
    apply integral_congr_ae
    filter_upwards with X₁
    -- Exchange the second position average with the first signed kernel.
    let φ (Y₁ : A₁) (X₂ : Fin (n₂+2*q₂) → Plane) :=
      P₂ q₂ (fun Y₂ => F (Y₀,Y₁,Y₂)) X₂
    obtain ⟨kp,km,hkp,hkm,hpEq⟩ := hp₁ q₁
    have hφm : Measurable (Function.uncurry φ) := by
      obtain ⟨kp₂,km₂,_,_,h⟩ := hp₂ q₂
      have hh (Y₁ : A₁) (X₂ : Fin (n₂+2*q₂) → Plane) :
          φ Y₁ X₂ = (∫ Y₂, F (Y₀,Y₁,Y₂) ∂kp₂ X₂) - ∫ Y₂, F (Y₀,Y₁,Y₂) ∂km₂ X₂ :=
        h _ (hFm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          ⟨1,fun _ => hFb _⟩ _
      change Measurable (fun z : A₁ × (Fin (n₂+2*q₂) → Plane) => φ z.1 z.2)
      simp_rw [hh]
      have hfm : Measurable (fun z : (A₁ × (Fin (n₂+2*q₂) → Plane)) × A₂ =>
          F (Y₀,z.1.1,z.2)) :=
        hFm.comp (measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd))
      exact (hfm.stronglyMeasurable.integral_kernel_prod_right
        (κ := kp₂.comap Prod.snd measurable_snd)).measurable.sub
        (hfm.stronglyMeasurable.integral_kernel_prod_right
          (κ := km₂.comap Prod.snd measurable_snd)).measurable
    have hφb : ∃ M, ∀ Y₁ X₂, |φ Y₁ X₂| ≤ M := by
      obtain ⟨kp₂,km₂,_,_,he⟩ := hp₂ q₂
      refine ⟨kp₂.bound.toReal + km₂.bound.toReal,fun Y₁ X₂ => ?_⟩
      change |P₂ q₂ (fun Y₂ => F (Y₀,Y₁,Y₂)) X₂| ≤ _
      rw [he (fun Y₂ => F (Y₀,Y₁,Y₂)) (hFm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))) ⟨1,fun Y₂ => hFb (_,_,Y₂)⟩ _]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      all_goals
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun Z => (Real.norm_eq_abs _).trans_le (hFb (Y₀,Y₁,Z)))).trans ?_
        rw [one_mul]
        exact ENNReal.toReal_mono (Kernel.bound_ne_top _) (Kernel.measure_le_bound _ _ _)
    obtain ⟨Mφ,hMφ⟩ := hφb
    let m₂ := κ (n₂+2*q₂) h
    have hpoint (X₂ : Fin (n₂+2*q₂) → Plane) :
        R q₁ q₂ (join (Y₀,X₁,X₂)) = P₁ q₁ (fun Y₁ => φ Y₁ X₂) X₁ := by
      have he₀ : block (o := 0) (n := n₀) (m := n₀+n₁+n₂+2*(q₁+q₂)) (by omega)
          (join (Y₀,X₁,X₂)) = Y₀ := block_joinBlocks_initial (Y₀,X₁,X₂)
      have he₁ : block (o := n₀) (n := n₁+2*q₁) (m := n₀+n₁+n₂+2*(q₁+q₂)) (by omega)
          (join (Y₀,X₁,X₂)) = X₁ := block_joinBlocks_first (Y₀,X₁,X₂)
      have he₂ : block (o := n₀+n₁+2*q₁) (n := n₂+2*q₂) (m := n₀+n₁+n₂+2*(q₁+q₂)) (by omega)
          (join (Y₀,X₁,X₂)) = X₂ := by
        funext i
        have hi : (⟨n₀+n₁+2*q₁+i, by omega⟩ : Fin (n₀+(n₁+2*q₁)+(n₂+2*q₂))) =
            Fin.natAdd (n₀+(n₁+2*q₁)) i := Fin.ext (by simp only [Fin.val_natAdd]; omega)
        exact (congrArg (joinBlocks (Y₀,X₁,X₂)) hi).trans (Fin.append_right _ _ i)
      simp only [R, futureProfileRow, he₀,he₁,he₂, P₁, φ, P₂, F]
      rfl
    simp_rw [hpoint]
    rw [hpEq _ (hg q₂ Y₀) (by obtain ⟨M,hM⟩ := hgb q₂; exact ⟨M,hM Y₀⟩)]
    change (∫ Y₁, (∫ X₂, φ Y₁ X₂ ∂m₂) ∂kp X₁) -
      (∫ Y₁, (∫ X₂, φ Y₁ X₂ ∂m₂) ∂km X₁) =
      ∫ X₂, P₁ q₁ (fun Y₁ => φ Y₁ X₂) X₁ ∂m₂
    have hi (m : Measure A₁) [IsFiniteMeasure m] : Integrable (Function.uncurry φ) (m.prod m₂) :=
      Trial.integrable_bounded hφm (fun z => hMφ z.1 z.2)
    rw [integral_integral_swap (hi (kp X₁)), integral_integral_swap (hi (km X₁))]
    have hp' : Integrable (fun X₂ => ∫ Y₁, φ Y₁ X₂ ∂kp X₁) m₂ :=
      (hi (kp X₁)).integral_prod_right
    have hm' : Integrable (fun X₂ => ∫ Y₁, φ Y₁ X₂ ∂km X₁) m₂ :=
      (hi (km X₁)).integral_prod_right
    rw [← integral_sub hp' hm']
    exact integral_congr_ae (ae_of_all _ fun X₂ => (hpEq _
      (hφm.comp (measurable_id.prodMk measurable_const)) ⟨Mφ,fun Y₁ => hMφ Y₁ X₂⟩ X₁).symm)
  -- Distribute the finite sums before averaging the common height.
  have hmrow (q₁ q₂ : ℕ) :
      Measurable (fun Y₀ : A₀ => ∫ X₁, P₁ q₁ (G₂ q₂ Y₀) X₁ ∂κ (n₁+2*q₁) h) := by
    have hrep := (hp₁ q₁).integrate (κ (n₁+2*q₁))
    obtain ⟨M,hM⟩ := hgb q₂
    have hh : Measurable (Function.uncurry (G₂ q₂)) :=
      represented_slice_measurable (hF₂ q₂)
        (f := fun z : (A₀ × A₁) × A₂ => F (z.1.1,z.1.2,z.2))
        (hFm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
        (fun z => hFb (z.1.1,z.1.2,z.2)) h
    exact represented_slice_measurable hrep hh (fun z => hM z.1 z.2) h
  have hbrow (q₁ q₂ : ℕ) :
      ∃ M, ∀ Y₀ X₁, |P₁ q₁ (G₂ q₂ Y₀) X₁| ≤ M := by
    obtain ⟨M,hM⟩ := hgb q₂
    obtain ⟨p,m,_,_,he⟩ := hp₁ q₁
    refine ⟨|M| * (p.bound.toReal + m.bound.toReal), fun Y₀ X₁ => ?_⟩
    rw [he _ (hg q₂ Y₀) ⟨M,hM Y₀⟩]
    refine (abs_sub _ _).trans ?_
    rw [mul_add]
    apply add_le_add
    all_goals
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := |M|)
        (ae_of_all _ fun Z => (Real.norm_eq_abs _).trans_le ((hM Y₀ Z).trans (le_abs_self _)))).trans ?_
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (Kernel.bound_ne_top _)
        (Kernel.measure_le_bound _ _ _)) (abs_nonneg _)
  choose M hM using hbrow
  have hbavg (q₁ q₂ : ℕ) (Y₀ : A₀) :
      |∫ X₁, P₁ q₁ (G₂ q₂ Y₀) X₁ ∂κ (n₁+2*q₁) h| ≤ M q₁ q₂ := by
    rw [← Real.norm_eq_abs]
    have hh := norm_integral_le_of_norm_le_const (μ := κ (n₁+2*q₁) h)
      (ae_of_all _ fun X₁ => (Real.norm_eq_abs _).trans_le (hM q₁ q₂ Y₀ X₁))
    rwa [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hh
  have hinner (q₁ q₂ : ℕ) (Y₀ : A₀) :
      Integrable (P₁ q₁ (G₂ q₂ Y₀)) (κ (n₁+2*q₁) h) :=
    Trial.integrable_bounded (represented_measurable (hp₁ q₁) (hg q₂ Y₀)
      (by obtain ⟨M,hM⟩ := hgb q₂; exact ⟨M,hM Y₀⟩)) (hM q₁ q₂ Y₀)
  have hout (q₁ q₂ : ℕ) : Integrable (fun Y₀ => ∫ X₁, P₁ q₁ (G₂ q₂ Y₀) X₁ ∂κ (n₁+2*q₁) h) (κ n₀ h) :=
    Trial.integrable_bounded (hmrow q₁ q₂) (hbavg q₁ q₂)
  change (∫ Y₀, ∑ q₁ ∈ S, γ₁ q₁ * ∫ X₁, P₁ q₁
      (fun Y₁ => futureTrialAverage η d v l D₂ T n₂ r₂ K κ (fun Y₂ => F (Y₀,Y₁,Y₂)) h) X₁
        ∂κ (n₁+2*q₁) h ∂κ n₀ h) = _
  simp_rw [hlin, integral_finsetSum S (fun q₂ _ => (hinner _ q₂ _).const_mul _),
    integral_const_mul, Finset.mul_sum]
  rw [integral_finsetSum S (fun q₁ _ => integrable_finsetSum S (fun q₂ _ =>
    ((hout q₁ q₂).const_mul _).const_mul _))]
  apply Finset.sum_congr rfl
  intro q₁ _
  rw [integral_finsetSum S (fun q₂ _ => ((hout q₁ q₂).const_mul _).const_mul _)]
  apply Finset.sum_congr rfl
  intro q₂ _
  rw [integral_const_mul, integral_const_mul, hrow, mul_assoc]

end KPZ.Futures
