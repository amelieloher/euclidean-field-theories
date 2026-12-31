module

public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.SampledPath.Affine
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Sec08.SampledPath.Increments
import KPZ.Proofs.Sec08.SampledPath.Chaining

/-!
# Lemma 8.3: the sampled path

The first estimate is the affine tilt bound of the proof. For the second,
standardize the coordinate increments of the bridge after subtracting the chord and chain
along dyadic grids.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace unitInterval

namespace KPZ

open SampledPath

private theorem abs_coord_controls_norm (v : Plane) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, |v i| ≤ R / 2) : ‖v‖ ≤ R := by
  have hh (i : Fin 2) : v i ^ 2 ≤ (R / 2) ^ 2 := by
    rw [← sq_abs (v i)]
    gcongr
    exact h i
  have hs : ‖v‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hh 0, hh 1, sq_nonneg R]
  nlinarith [norm_nonneg v, mul_nonneg (norm_nonneg v) hR]

private theorem coordinate_grid_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure (Ω × Path)}
    {s t : ℝ} (hst : s < t) (x y : Plane) {A C c : ℝ} (hA : 0 < A)
    (hAff : ∀ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ),
      (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge s t x y) = 0 →
      (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge s t x y) = 1 →
      ∀ z : ℝ, 0 ≤ z →
        μ {p | z * Real.sqrt A < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|} ≤
          ENNReal.ofReal (C * Real.exp (-c * z ^ 2)))
    {z : ℝ} (hz : 0 ≤ z) (i : Fin 2) (n : ℕ) (k : Fin (16 ^ (n + 1) + 1)) :
    μ {p | z * Real.sqrt ((t - s) * A) / 4 * (1 / 2) ^ n <
      |centeredPath s t x y p.2 (gridTime (n + 1) k.val) i -
        centeredPath s t x y p.2 (gridTime n (k.val / 16)) i|} ≤
      ENNReal.ofReal (C * Real.exp (-((c / 16) * (z * 2 ^ n) ^ 2))) := by
  obtain ⟨hu₀, huw, hw₁, hwidth⟩ := gridTime_edges n k
  let u : unitInterval := ⟨gridTime n (k.val / 16), hu₀, huw.trans hw₁⟩
  let w : unitInterval := ⟨gridTime (n + 1) k.val, hu₀.trans huw, hw₁⟩
  let D : Path → ℝ := fun X => centeredPath s t x y X w i - centeredPath s t x y X u i
  change μ {p | z * Real.sqrt ((t - s) * A) / 4 * (1 / 2) ^ n < |D p.2|} ≤ _
  rcases huw.eq_or_lt with he | hlt
  · have hD (X : Path) : D X = 0 := by
      change centeredPath s t x y X (gridTime (n + 1) k.val) i -
        centeredPath s t x y X (gridTime n (k.val / 16)) i = 0
      rw [he, sub_self]
    have hn : 0 ≤ z * Real.sqrt ((t - s) * A) / 4 * (1 / 2 : ℝ) ^ n := by positivity
    simp only [hD, abs_zero, not_lt.mpr hn, Set.ofPred_false, measure_empty, zero_le]
  · have hlt₁ : (w : ℝ) - u < 1 := by
      have hw : (w : ℝ) < 1 ∨ (w : ℝ) = 1 := hw₁.lt_or_eq
      rcases hw with hw | hw
      · have hu : 0 ≤ (u : ℝ) := hu₀
        linarith
      · have hk : k.val = 16 ^ (n + 1) := by
          change (k.val : ℝ) / 16 ^ (n + 1) = 1 at hw
          have h := (div_eq_iff (by positivity : (16 : ℝ) ^ (n + 1) ≠ 0)).mp hw
          exact_mod_cast (show (k.val : ℝ) = 16 ^ (n + 1) by simpa using h)
        have he' : (u : ℝ) = 1 := by
          change gridTime n (k.val / 16) = 1
          rw [hk, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
          simp [gridTime]
        rw [hw, he']
        norm_num
    have hpos : 0 < (w : ℝ) - u := sub_pos.mpr hlt
    let V := (t - s) * ((w : ℝ) - u) * (1 - ((w : ℝ) - u))
    have hV : 0 < V := mul_pos (mul_pos (sub_pos.mpr hst) hpos) (sub_pos.mpr hlt₁)
    let sd := Real.sqrt V
    have hsd : 0 < sd := Real.sqrt_pos.mpr hV
    obtain ⟨hm, hq⟩ := bridge_centered_increment hst x y u w huw i
    change (∫ X, D X ∂bridge s t x y) = 0 at hm
    change (∫ X, D X ^ 2 ∂bridge s t x y) = V at hq
    obtain ⟨r, a, b, hb⟩ := centered_increment_affine s t x y (u : ℝ) (w : ℝ) i sd⁻¹
    change (∀ X : Path, b + ∑ k, ⟪a k, X (r k)⟫_ℝ = sd⁻¹ * D X) at hb
    have hm' : (∫ X, (b + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge s t x y) = 0 := by
      simp_rw [hb, integral_const_mul, hm, mul_zero]
    have hq' : (∫ X, (b + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge s t x y) = 1 := by
      simp_rw [hb, mul_pow, integral_const_mul, hq]
      rw [inv_pow, show sd ^ 2 = V from Real.sq_sqrt hV.le, inv_mul_cancel₀ hV.ne']
    have hv : V ≤ (t - s) * (1 / 16) ^ n := by
      calc
        V ≤ (t - s) * ((w : ℝ) - u) :=
          mul_le_of_le_one_right (by positivity) (sub_le_self _ hpos.le)
        _ ≤ _ := mul_le_mul_of_nonneg_left hwidth (sub_nonneg.mpr hst.le)
    have hsd' : sd ≤ Real.sqrt (t - s) * (1 / 4) ^ n := by
      refine (Real.sqrt_le_sqrt hv).trans_eq ?_
      have hs : Real.sqrt ((1 / 16 : ℝ) ^ n) = (1 / 4) ^ n := by
        apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [Real.sqrt_mul (sub_nonneg.mpr hst.le), hs]
    let q := z * 2 ^ n / 4
    have hqz : 0 ≤ q := by dsimp [q]; positivity
    refine (measure_mono (t := {p | q * Real.sqrt A < |b + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|}) ?_).trans ?_
    · intro p hp
      change z * Real.sqrt ((t - s) * A) / 4 * (1 / 2) ^ n < |D p.2| at hp
      change q * Real.sqrt A < |b + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|
      rw [hb, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsd.le), ← div_eq_inv_mul, lt_div_iff₀ hsd]
      apply lt_of_le_of_lt _ hp
      calc
        _ ≤ (q * Real.sqrt A) * (Real.sqrt (t - s) * (1 / 4) ^ n) :=
          mul_le_mul_of_nonneg_left hsd' (by positivity)
        _ = _ := by
          rw [Real.sqrt_mul (sub_nonneg.mpr hst.le),
            show (1 / 2 : ℝ) ^ n = 2 ^ n * (1 / 4) ^ n by rw [← mul_pow]; norm_num]
          dsimp [q]
          ring
    · convert hAff 2 r a b hm' hq' q hqz using 3
      dsimp [q]
      ring_nf

public theorem sampledPathTails_of (h : KPZ.ConcavityTails.partHeight.Stmt) : KPZ.SampledPathTails.Stmt := by
  obtain ⟨C, c, hC, hc, hAff⟩ := sampledPath_affine h
  let C' := 68 * C + Real.exp 32
  let c' := c / 16
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hCC : C ≤ C' := by dsimp [C']; linarith [Real.exp_pos 32]
  have hcc : c' ≤ c := by dsimp [c']; linarith
  refine ⟨C', c', hC', hc', ?_⟩
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst x y A Pstar
  have ha := hAff η d v l hd hv hdl Ω P ξ hξ s t hst x y
  constructor
  · intro n r a b hm hq z hz
    refine (ha n r a b hm hq z hz).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul hCC (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hcc) (sq_nonneg z))) (Real.exp_pos _).le hC'.le
  · intro z hz
    have hst' : s < t := by linarith
    have hA : 0 < A := by exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
    obtain ⟨K, hmk, he, hK⟩ := sampledPath_fiber (η := η) (x := x) (y := y) hd hv.le hdl
      hξ.toIsWhiteNoise hst
    have he' : Pstar = P ⊗ₘ K := he
    have : IsProbabilityMeasure Pstar := he' ▸ inferInstanceAs (IsProbabilityMeasure (P ⊗ₘ K))
    by_cases hz32 : 32 ≤ c' * z ^ 2
    swap
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      calc
        1 ≤ Real.exp (32 - c' * z ^ 2) := Real.one_le_exp (by linarith)
        _ = Real.exp 32 * Real.exp (-c' * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity : 0 ≤ 68 * C)) (Real.exp_nonneg _)
    let S := Real.sqrt ((t - s) * A)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hends : ∀ᵐ p : Ω × Path ∂Pstar, p.2 s = x ∧ p.2 t = y := by
      rw [he']
      apply Measure.ae_compProd_of_ae_ae
      · exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval s).comp measurable_snd)
          measurable_const).inter
          (measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp measurable_snd) measurable_const)
      · filter_upwards [hK] with ω hω
        rw [hω]
        exact (withDensity_absolutelyContinuous _ _).ae_le (bridge_ae_ends hst' x y)
    let f : Fin 2 → Ω × Path → ℝ → ℝ := fun i p θ => centeredPath s t x y p.2 θ i
    let B : Fin 2 → Set (Ω × Path) := fun i =>
      {p | ∃ θ ∈ Set.Icc (0 : ℝ) 1, z * S / 2 < |f i p θ|}
    have hi (i : Fin 2) : Pstar (B i) ≤ ENNReal.ofReal (34 * C * Real.exp (-(c' * z ^ 2))) := by
      refine sampledPath_chain Pstar (f := f i) ?_ ?_ hC.le hz32 hz hS ?_
      · intro p
        unfold f centeredPath
        fun_prop
      · filter_upwards [hends] with p hp
        simp [f, centeredPath, hp.1, hp.2]
      · intro n k
        exact coordinate_grid_tail hst' x y hA ha hz i n k
    have hsub :
        {p : Ω × Path | ∃ r ∈ Set.Icc s t, z * S <
          ‖p.2 r - x - ((r - s) / (t - s)) • (y - x)‖} ⊆ ⋃ i, B i := by
      rintro p ⟨r, hr, hp⟩
      let θ := (r - s) / (t - s)
      have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hst'.le),
          (div_le_one (sub_pos.mpr hst')).mpr (sub_le_sub_right hr.2 s)⟩
      have htime : s + θ * (t - s) = r := by
        dsimp [θ]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hst'.ne')]
        ring
      by_contra hn
      have hle (i : Fin 2) : |f i p θ| ≤ z * S / 2 :=
        le_of_not_gt fun hlt => hn (Set.mem_iUnion.mpr ⟨i, θ, hθ, hlt⟩)
      have hh := abs_coord_controls_norm (centeredPath s t x y p.2 θ) (mul_nonneg hz hS) hle
      rw [centeredPath, htime] at hh
      exact (not_lt.mpr hh) hp
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le Pstar B).trans ?_)
    rw [Fin.sum_univ_two]
    refine (add_le_add (hi 0) (hi 1)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have heq : -c' * z ^ 2 = -(c' * z ^ 2) := neg_mul _ _
    rw [heq, ← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (show 2 * (34 * C) ≤ C' from by dsimp [C']; linarith [Real.exp_pos 32]) (Real.exp_nonneg _)

end KPZ
