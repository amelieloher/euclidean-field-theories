module

public import KPZ.Statements.Weak.Lemmas.Contacts
import KPZ.Proofs.Sec05.Contacts
import KPZ.Proofs.Sec05.Contacts.Laplacian
import KPZ.Proofs.Sec05.Contacts.Profile
import KPZ.Proofs.Sec05.Contacts.Iteration
import KPZ.Proofs.Sec05.Contacts.Scale
import KPZ.Proofs.Sec05.Interval.Constants

/-!
# Paper 1, Lemma 5.7, from Lemma 5.7 of the original paper

Let `c_j = √(2 a_j) ∈ [1/2, 1]`. If `G` solves the paper-1 equation with constants `a_j`, then
`G'(t, y, z, z') = G(t, (c_j y_j)_j, z, z')` solves the original paper's equation with all constants `1/2`
(`i = 0`), in the cylinder of the same radius about `y⁰' = (y⁰_j / c_j)_j`. The stretch maps that
cylinder into the original one, and the cylinder of radius `2δ` about `y⁰'` onto a set containing
the original cylinder of radius `δ`. So Lemma 5.7 of the original paper (`KPZ.twoContacts`) at radii `2δ ≤ ϱ`
gives the paper-1 bound with the constant multiplied by `2^θ`; for `2δ > ϱ` the bound is trivial.
-/

open Metric Set Laplacian

namespace KPZ.Weak

variable {k : ℕ}

/-- The stretch `(y, z, z') ↦ ((c_j y_j)_j, z, z')`. -/
private def stretch (c : Fin k → ℝ) (p : (Fin k → Plane) × Plane × Plane) :
    (Fin k → Plane) × Plane × Plane :=
  (fun j => c j • p.1 j, p.2)

private def stretchT (c : Fin k → ℝ) (q : ℝ × (Fin k → Plane) × Plane × Plane) :
    ℝ × (Fin k → Plane) × Plane × Plane :=
  (q.1, stretch c q.2)

private theorem stretch_contDiff (c : Fin k → ℝ) : ContDiff ℝ 2 (stretch c) := by
  have h1 : ContDiff ℝ 2 (fun p : (Fin k → Plane) × Plane × Plane => fun j => c j • p.1 j) := by
    refine contDiff_pi.2 fun j => ?_
    have hj : ContDiff ℝ 2 (fun p : (Fin k → Plane) × Plane × Plane => p.1 j) :=
      (contDiff_apply ℝ Plane j).comp contDiff_fst
    exact hj.const_smul (c j)
  exact h1.prodMk contDiff_snd

private theorem stretchT_continuous (c : Fin k → ℝ) : Continuous (stretchT c) := by
  unfold stretchT
  exact continuous_fst.prodMk ((stretch_contDiff c).continuous.comp continuous_snd)

private theorem stretch_update (c : Fin k → ℝ) (p : (Fin k → Plane) × Plane × Plane) (j : Fin k)
    (y : Plane) :
    stretch c (Function.update p.1 j y, p.2.1, p.2.2) =
      (Function.update (stretch c p).1 j (c j • y), (stretch c p).2.1, (stretch c p).2.2) := by
  unfold stretch
  refine Prod.ext ?_ rfl
  funext i
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]

/-- The `y_j`-slice of the stretched function is the dilated slice. -/
private theorem slice_laplacian (c : Fin k → ℝ) {G : (Fin k → Plane) × Plane × Plane → ℝ}
    {p : (Fin k → Plane) × Plane × Plane} (hG : ContDiffAt ℝ 2 G (stretch c p)) (j : Fin k) :
    Δ (fun y => G (stretch c (Function.update p.1 j y, p.2.1, p.2.2))) (p.1 j) =
      c j ^ 2 * Δ (fun y => G (Function.update (stretch c p).1 j y, (stretch c p).2.1,
        (stretch c p).2.2)) ((stretch c p).1 j) := by
  let g := fun y : Plane => G (Function.update (stretch c p).1 j y, (stretch c p).2.1,
    (stretch c p).2.2)
  have hfun : (fun y => G (stretch c (Function.update p.1 j y, p.2.1, p.2.2))) =
      fun y => g (0 + c j • y) := by
    funext y
    rw [zero_add, stretch_update]
  have hpt : (0 : Plane) + c j • p.1 j = (stretch c p).1 j := by
    rw [zero_add]
    rfl
  have hg : ContDiffAt ℝ 2 g ((0 : Plane) + c j • p.1 j) := by
    rw [hpt]
    have hin : ContDiff ℝ 2 (fun y : Plane =>
        ((Function.update (stretch c p).1 j y, (stretch c p).2.1, (stretch c p).2.2) :
          (Fin k → Plane) × Plane × Plane)) :=
      (contDiff_update 2 (stretch c p).1 j).prodMk contDiff_const
    have hG' : ContDiffAt ℝ 2 G ((Function.update (stretch c p).1 j ((stretch c p).1 j),
        (stretch c p).2.1, (stretch c p).2.2) : (Fin k → Plane) × Plane × Plane) := by
      rw [Function.update_eq_self]
      exact hG
    exact hG'.comp ((stretch c p).1 j) hin.contDiffAt
  rw [hfun, Contacts.contact_laplacian_affine (c j) hg, hpt]

private theorem operator_stretch {η : Mollifier} {d v : ℝ} {a c : Fin k → ℝ}
    (hc : ∀ j, c j ^ 2 = 2 * a j) {G : ℝ × (Fin k → Plane) × Plane × Plane → ℝ} {t : ℝ}
    {p : (Fin k → Plane) × Plane × Plane}
    (hG : ContDiffAt ℝ 2 (fun q => G (t, q)) (stretch c p)) :
    contactOperator η d v 0 (fun q => G (stretchT c q)) t p =
      contactOperatorRates η d v a G t (stretch c p) := by
  have hsum : (∑ j : Fin k, (if (j : ℕ) < 0 then (1 / 4 : ℝ) else 1 / 2) *
      Δ (fun y => G (t, stretch c (Function.update p.1 j y, p.2.1, p.2.2))) (p.1 j)) =
      ∑ j : Fin k, a j * Δ (fun y => G (t, Function.update (stretch c p).1 j y,
        (stretch c p).2.1, (stretch c p).2.2)) ((stretch c p).1 j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0 : ¬((j : ℕ) < 0) := Nat.not_lt_zero _
    simp only [hj0, ↓reduceIte]
    rw [slice_laplacian c (G := fun q => G (t, q)) hG j, hc j]
    ring
  unfold contactOperator contactOperatorRates
  simp only [stretchT]
  rw [hsum]
  rfl

private theorem stretch_mapsTo {c : Fin k → ℝ} (hc0 : ∀ j, 0 < c j) (hc1 : ∀ j, c j ≤ 1)
    (y₀ : Fin k → Plane) (r : ℝ) :
    MapsTo (stretch c) (contactBalls r fun j => (c j)⁻¹ • y₀ j) (contactBalls r y₀) := by
  intro p hp
  refine ⟨mem_univ_pi.mpr fun j => ?_, hp.2⟩
  have hj := mem_univ_pi.mp hp.1 j
  rw [mem_ball, dist_eq_norm] at hj ⊢
  have he : c j • p.1 j - y₀ j = c j • (p.1 j - (c j)⁻¹ • y₀ j) := by
    rw [smul_sub, smul_inv_smul₀ (hc0 j).ne']
  change ‖c j • p.1 j - y₀ j‖ < r
  rw [he, norm_smul, Real.norm_of_nonneg (hc0 j).le]
  calc c j * ‖p.1 j - (c j)⁻¹ • y₀ j‖ ≤ 1 * ‖p.1 j - (c j)⁻¹ • y₀ j‖ :=
        mul_le_mul_of_nonneg_right (hc1 j) (norm_nonneg _)
    _ < r := by rw [one_mul]; exact hj

private theorem stretchT_mapsTo {c : Fin k → ℝ} (hc0 : ∀ j, 0 < c j) (hc1 : ∀ j, c j ≤ 1)
    (y₀ : Fin k → Plane) (r : ℝ) :
    MapsTo (stretchT c) (contactCylinder r fun j => (c j)⁻¹ • y₀ j) (contactCylinder r y₀) :=
  fun _ hq => ⟨hq.1, stretch_mapsTo hc0 hc1 y₀ r hq.2⟩

private theorem stretchT_cover {c : Fin k → ℝ} (hc0 : ∀ j, 0 < c j) (hc2 : ∀ j, 1 / 2 ≤ c j)
    (y₀ : Fin k → Plane) {δ : ℝ} (hδ : 0 < δ) :
    contactCylinder δ y₀ ⊆ stretchT c '' contactCylinder (2 * δ) fun j => (c j)⁻¹ • y₀ j := by
  intro q hq
  refine ⟨(q.1, fun j => (c j)⁻¹ • q.2.1 j, q.2.2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨lt_of_le_of_lt ?_ hq.1.1, hq.1.2⟩
    nlinarith
  · refine mem_univ_pi.mpr fun j => ?_
    have hj := mem_univ_pi.mp hq.2.1 j
    rw [mem_ball, dist_eq_norm] at hj ⊢
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc0 j).le)]
    have hinv : (c j)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (hc0 j) two_pos]
      linarith [hc2 j]
    calc (c j)⁻¹ * ‖q.2.1 j - y₀ j‖ ≤ 2 * ‖q.2.1 j - y₀ j‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ < 2 * δ := by linarith
  · exact ball_subset_ball (by linarith) hq.2.2.1
  · exact ball_subset_ball (by linarith) hq.2.2.2
  · simp only [stretchT, stretch, smul_inv_smul₀ (hc0 _).ne']

/-- **Lemma 5.7 of paper 1** (`KPZ.Weak.TwoClosePairs.Stmt`), from Lemma 5.7 of the original paper. -/
public theorem twoClosePairs : TwoClosePairs.Stmt := by
  intro η k
  obtain ⟨u₁, ω, C, hu₁, hω, H⟩ := twoContacts η k
  obtain ⟨u₂, hu₂, hprof⟩ := Contacts.small_contact_profile η
  refine ⟨min u₁ u₂, ω, max C 1 * 2 ^ ω, lt_min hu₁ hu₂, hω, ?_⟩
  intro d v hw χ hχ δ ϱ hδ hδϱ hϱ y₀ a ha G hGb hG hsp ht U
  have hϱ0 : 0 < ϱ := hδ.trans_le hδϱ
  -- the stretch factors
  let c : Fin k → ℝ := fun j => Real.sqrt (2 * a j)
  have hcsq (j : Fin k) : c j ^ 2 = 2 * a j := Real.sq_sqrt (by linarith [(ha j).1])
  have hc0 (j : Fin k) : 0 < c j := Real.sqrt_pos.mpr (by linarith [(ha j).1])
  have hc1 (j : Fin k) : c j ≤ 1 := Real.sqrt_le_one.mpr (by linarith [(ha j).2])
  have hc2 (j : Fin k) : 1 / 2 ≤ c j := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [(ha j).1])
  let y₀' : Fin k → Plane := fun j => (c j)⁻¹ • y₀ j
  -- `U` is bounded on the large cylinder
  have hUb : Bornology.IsBounded (U '' contactCylinder ϱ y₀) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hGb
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hr₁ : ϱ ≤ 1 := hϱ.trans (by norm_num)
    have hz₁ : ‖p.2.2.1‖ < 1 := (mem_ball_zero_iff.mp hp.2.2.1).trans_le hr₁
    have hz₂ : ‖p.2.2.2‖ < 1 := (mem_ball_zero_iff.mp hp.2.2.2).trans_le hr₁
    have hw₂ := Interval.weakCoupling_mono hw (min_le_right u₁ u₂)
    have hden := one_le_mul_of_one_le_of_one_le (hprof hw₂ hχ _ hz₁).1 (hprof hw₂ hχ _ hz₂).1
    have hnon := zero_le_one.trans hden
    have hh : ‖U p‖ ≤ ‖G p‖ := by
      change ‖G p / (χ p.2.2.1 * χ p.2.2.2)‖ ≤ ‖G p‖
      rw [norm_div, Real.norm_of_nonneg hnon]
      exact div_le_self (norm_nonneg _) hden
    exact hh.trans (hM _ (mem_image_of_mem _ hp))
  have hsub : contactCylinder δ y₀ ⊆ contactCylinder ϱ y₀ := Contacts.contact_cylinder_mono y₀ hδ hδϱ
  by_cases h2 : 2 * δ ≤ ϱ
  · -- the stretched solution
    let G' := fun q => G (stretchT c q)
    have hmaps := stretchT_mapsTo hc0 hc1 y₀ ϱ
    have hb' : Bornology.IsBounded (G' '' contactCylinder ϱ y₀') :=
      hGb.subset (by rintro _ ⟨q, hq, rfl⟩; exact ⟨_, hmaps hq, rfl⟩)
    have hc' : ContinuousOn G' (contactCylinder ϱ y₀') :=
      hG.comp (stretchT_continuous c).continuousOn hmaps
    have hsp' : ∀ t ∈ Ioo (-ϱ ^ 2) 0,
        ContDiffOn ℝ 2 (fun p => G' (t, p)) (contactBalls ϱ y₀') := fun t htm =>
      (hsp t htm).comp (stretch_contDiff c).contDiffOn (stretch_mapsTo hc0 hc1 y₀ ϱ)
    have hd' : ∀ t ∈ Ioo (-ϱ ^ 2) 0, ∀ p ∈ contactBalls ϱ y₀',
        HasDerivAt (fun t' => G' (t', p)) (contactOperator η d v 0 G' t p) t := by
      intro t htm p hp
      have hp' := stretch_mapsTo hc0 hc1 y₀ ϱ hp
      have hat : ContDiffAt ℝ 2 (fun q => G (t, q)) (stretch c p) :=
        (hsp t htm).contDiffAt ((Contacts.contact_balls_open ϱ y₀).mem_nhds hp')
      rw [operator_stretch hcsq hat]
      exact ht t htm (stretch c p) hp'
    have HH := H d v (Interval.weakCoupling_mono hw (min_le_left u₁ u₂)) χ hχ (2 * δ) ϱ
      (by positivity) h2 hϱ 0 (Nat.zero_le k) y₀' G' hb' hc' hsp' hd'
    have HH' : Metric.diam ((fun q => U (stretchT c q)) '' contactCylinder (2 * δ) y₀') ≤
        C * (2 * δ / ϱ) ^ ω * Metric.diam ((fun q => U (stretchT c q)) '' contactCylinder ϱ y₀') :=
      HH
    have hbig : (fun q => U (stretchT c q)) '' contactCylinder ϱ y₀' ⊆ U '' contactCylinder ϱ y₀ := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hmaps hq, rfl⟩
    have hmid : (fun q => U (stretchT c q)) '' contactCylinder (2 * δ) y₀' ⊆
        U '' contactCylinder ϱ y₀ :=
      (image_mono (Contacts.contact_cylinder_mono y₀' (by positivity) h2)).trans hbig
    have hsmall : U '' contactCylinder δ y₀ ⊆
        (fun q => U (stretchT c q)) '' contactCylinder (2 * δ) y₀' := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q', hq', rfl⟩ := stretchT_cover hc0 hc2 y₀ hδ hq
      exact ⟨q', hq', rfl⟩
    have hpow : (2 * δ / ϱ) ^ ω = 2 ^ ω * (δ / ϱ) ^ ω := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (div_nonneg hδ.le hϱ0.le)]
    have hD := Metric.diam_nonneg (s := U '' contactCylinder ϱ y₀)
    have hP : 0 ≤ (δ / ϱ) ^ ω := Real.rpow_nonneg (div_nonneg hδ.le hϱ0.le) _
    have hT : 0 ≤ (2 : ℝ) ^ ω := Real.rpow_nonneg (by norm_num) _
    calc Metric.diam (U '' contactCylinder δ y₀)
        ≤ Metric.diam ((fun q => U (stretchT c q)) '' contactCylinder (2 * δ) y₀') :=
          diam_mono hsmall (hUb.subset hmid)
      _ ≤ C * (2 * δ / ϱ) ^ ω *
            Metric.diam ((fun q => U (stretchT c q)) '' contactCylinder ϱ y₀') := HH'
      _ ≤ max C 1 * (2 * δ / ϱ) ^ ω *
            Metric.diam ((fun q => U (stretchT c q)) '' contactCylinder ϱ y₀') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (by positivity) _)) diam_nonneg
      _ ≤ max C 1 * (2 * δ / ϱ) ^ ω * Metric.diam (U '' contactCylinder ϱ y₀) :=
          mul_le_mul_of_nonneg_left (diam_mono hbig hUb)
            (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
              (Real.rpow_nonneg (by positivity) _))
      _ = max C 1 * 2 ^ ω * (δ / ϱ) ^ ω * Metric.diam (U '' contactCylinder ϱ y₀) := by
          rw [hpow]
          ring
  · replace h2 := not_le.mp h2
    have hge : 1 ≤ (2 * δ / ϱ) ^ ω :=
      Real.one_le_rpow (by rw [le_div_iff₀ hϱ0]; linarith) hω.le
    have hpow : (2 * δ / ϱ) ^ ω = 2 ^ ω * (δ / ϱ) ^ ω := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (div_nonneg hδ.le hϱ0.le)]
    have hD := Metric.diam_nonneg (s := U '' contactCylinder ϱ y₀)
    have hfac : 1 ≤ max C 1 * 2 ^ ω * (δ / ϱ) ^ ω := by
      rw [mul_assoc, ← hpow]
      exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hge
    calc Metric.diam (U '' contactCylinder δ y₀) ≤ Metric.diam (U '' contactCylinder ϱ y₀) :=
          diam_mono (image_mono hsub) hUb
      _ = 1 * Metric.diam (U '' contactCylinder ϱ y₀) := (one_mul _).symm
      _ ≤ max C 1 * 2 ^ ω * (δ / ϱ) ^ ω * Metric.diam (U '' contactCylinder ϱ y₀) :=
          mul_le_mul_of_nonneg_right hfac hD

end KPZ.Weak
