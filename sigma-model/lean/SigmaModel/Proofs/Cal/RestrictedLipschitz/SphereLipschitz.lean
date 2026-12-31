module

public import SigmaModel.Proofs.Moves.Bridge
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A Lipschitz bound on products of spheres from first derivative bounds

A function on spin configurations whose normalized extension is `C¹` and which reads only the
coordinates of `K` is Lipschitz in those coordinates, with a constant given by the first
derivatives along the coordinates of `K`. Used for `CalRestrictedLipschitz` (P2:L4803–4813).
-/

public section

open SigmaModel.Compact Set
open scoped RealInnerProductSpace ContDiff

namespace SigmaModel.CalRestrictedLipschitz

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

private theorem norm_spin (a : Sph n) : ‖(a : Amb n)‖ = 1 := by simp

omit [Fintype I] [DecidableEq I] [NormedSpace ℝ E] in
/-- On unit configurations the normalized extension is the function. -/
theorem ext_ambient (f : Config I n → E) (p : Config I n) :
    normalizedExtension f (Bg.ambientConfig p) = f p := by
  have hne : ∀ i, Bg.ambientConfig p i ≠ 0 := (ambient_mem_chart p).1
  unfold normalizedExtension
  rw [dite_eq_left hne]
  congr 1
  funext i
  apply Subtype.ext
  change ‖(p i : Amb n)‖⁻¹ • (p i : Amb n) = p i
  rw [norm_spin, inv_one, one_smul]

omit [Fintype I] [DecidableEq I] [NormedSpace ℝ E] in
/-- The normalized extension ignores positive factors in each coordinate. -/
private theorem ext_smul (f : Config I n → E) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (v : I → Amb n) : normalizedExtension f (fun i => c i • v i) = normalizedExtension f v := by
  classical
  unfold normalizedExtension
  by_cases h : ∀ i, v i ≠ 0
  · have h' : ∀ i, c i • v i ≠ 0 := fun i => smul_ne_zero (hc i).ne' (h i)
    rw [dite_eq_left h, dite_eq_left h']
    congr 1
    funext i
    apply Subtype.ext
    change hat (c i • v i) = hat (v i)
    unfold hat
    rw [norm_smul, Real.norm_of_nonneg (hc i).le, smul_smul, mul_inv, mul_comm (c i)⁻¹,
      mul_assoc, inv_mul_cancel₀ (hc i).ne', mul_one]
  · have h' : ¬∀ i, c i • v i ≠ 0 := fun h' => h fun i hi => h' i (by rw [hi, smul_zero])
    rw [dite_eq_right h, dite_eq_right h']

private theorem exists_orthogonal (hn : 2 ≤ n) (a b : Sph n) :
    ∃ c : Sph n, ⟪(a : Amb n), (c : Amb n)⟫ = 0 ∧ 0 ≤ ⟪(c : Amb n), (b : Amb n)⟫ := by
  have hfin : Module.finrank ℝ (Amb n) = n := finrank_euclideanSpace_fin
  have ha : (a : Amb n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (a : Amb n))
  rw [finrank_span_singleton ha, hfin] at h1
  have h2 : (ℝ ∙ (a : Amb n))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  have hav : ⟪(a : Amb n), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Amb n, ‖u‖ = 1 ∧ ⟪(a : Amb n), u⟫ = 0 := by
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    · rw [real_inner_smul_right, hav, mul_zero]
  rcases le_total 0 ⟪u, (b : Amb n)⟫ with h | h
  · exact ⟨⟨u, by simpa using hu1⟩, hu2, h⟩
  · refine ⟨⟨-u, by simpa using hu1⟩, ?_, ?_⟩
    · change ⟪(a : Amb n), -u⟫ = 0
      rw [inner_neg_right, hu2, neg_zero]
    · change 0 ≤ ⟪-u, (b : Amb n)⟫
      rw [inner_neg_left]
      linarith

section

variable (f : Config I n → E)
  (hf : ContDiffOn ℝ 1 (normalizedExtension f) (ambientChart Set.univ))
  (i : I) {M : ℝ}
  (hder : ∀ p : Config I n, ∀ h : Amb n, ‖h‖ ≤ 1 →
    ‖fderiv ℝ (normalizedExtension f) (Bg.ambientConfig p) (Pi.single i h)‖ ≤ M)

omit [DecidableEq I] in
include hf in
private theorem differentiableAt_ext {v : I → Amb n} (hv : ∀ j, v j ≠ 0) :
    DifferentiableAt ℝ (normalizedExtension f) v := by
  have hmem : v ∈ ambientChart (Set.univ : Set (Config I n)) := ⟨hv, trivial⟩
  exact (hf.contDiffAt (isOpen_chart.mem_nhds hmem)).differentiableAt one_ne_zero

omit [Fintype I] in
include hder in
private theorem norm_fderiv_single_le (p : Config I n) (w : Amb n) :
    ‖fderiv ℝ (normalizedExtension f) (Bg.ambientConfig p) (Pi.single i w)‖ ≤ M * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h := hder p (‖w‖⁻¹ • w) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])
  rw [Pi.single_smul, map_smul, norm_smul, norm_inv, norm_norm] at h
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [inv_mul_le_iff₀ hw', mul_comm] at h
  exact h

include hf hder in
/-- One straight segment between two spins at an angle at most a right angle. -/
private theorem segment_le (hM : 0 ≤ M) (p : Config I n) (a b : Sph n)
    (hab : 0 ≤ ⟪(a : Amb n), (b : Amb n)⟫) :
    ‖f (Function.update p i b) - f (Function.update p i a)‖ ≤
      2 * M * ‖(b : Amb n) - a‖ := by
  set γ : ℝ → Amb n := fun t => (a : Amb n) + t • ((b : Amb n) - a) with hγ
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖γ t‖ := by
    intro t ht
    have h0 : γ t = (1 - t) • (a : Amb n) + t • (b : Amb n) := by
      simp only [hγ]
      module
    have h1 : ‖γ t‖ ^ 2 = (1 - t) ^ 2 + 2 * ((1 - t) * (t * ⟪(a : Amb n), (b : Amb n)⟫)) +
        t ^ 2 := by
      rw [h0, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
        norm_smul, norm_spin, norm_spin, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    have h2 : 0 ≤ (1 - t) * (t * ⟪(a : Amb n), (b : Amb n)⟫) :=
      mul_nonneg (by linarith [ht.2]) (mul_nonneg ht.1 hab)
    nlinarith [norm_nonneg (γ t), sq_nonneg (1 - 2 * t)]
  set x : ℝ → I → Amb n := fun t => Function.update (Bg.ambientConfig p) i (γ t) with hx
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, x t j ≠ 0 := by
    intro t ht j
    by_cases hj : j = i
    · subst hj
      rw [hx]
      simp only [Function.update_self]
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hnorm t ht))
    · rw [hx]
      simp only [Function.update_of_ne hj]
      exact (ambient_mem_chart p).1 j
  have hxd : ∀ t : ℝ, HasDerivAt x (Pi.single i ((b : Amb n) - a)) t := by
    intro t
    refine hasDerivAt_pi.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      have h1 : HasDerivAt γ ((b : Amb n) - a) t := by
        have h2 := ((hasDerivAt_id t).smul_const ((b : Amb n) - a)).const_add (a : Amb n)
        exact h2.congr_deriv (one_smul ℝ _)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      simp [hx]
    · rw [Pi.single_eq_of_ne hj]
      refine (hasDerivAt_const t (Bg.ambientConfig p j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)
      simp [hx, Function.update_of_ne hj]
  set Φ : ℝ → E := fun t => normalizedExtension f (x t) with hΦ
  have hΦd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt Φ (fderiv ℝ (normalizedExtension f) (x t) (Pi.single i ((b : Amb n) - a)))
        t := fun t ht =>
    (differentiableAt_ext f hf (hne t ht)).hasFDerivAt.comp_hasDerivAt t (hxd t)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (normalizedExtension f) (x t) (Pi.single i ((b : Amb n) - a))‖ ≤
        2 * M * ‖(b : Amb n) - a‖ := by
    intro t ht
    have hγ0 : 0 < ‖γ t‖ := lt_of_lt_of_le (by norm_num) (hnorm t ht)
    set c : I → ℝ := Function.update (fun _ => 1) i ‖γ t‖⁻¹ with hc
    have hcpos : ∀ j, 0 < c j := by
      intro j
      by_cases hj : j = i
      · subst hj
        simpa [hc] using inv_pos.mpr hγ0
      · simp [hc, Function.update_of_ne hj]
    set S : (I → Amb n) →L[ℝ] (I → Amb n) :=
      ContinuousLinearMap.pi fun j => c j • ContinuousLinearMap.proj j with hS
    have hSa : ∀ v j, S v j = c j • v j := fun v j => rfl
    set u : Sph n := ⟨‖γ t‖⁻¹ • γ t, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hγ0.ne']⟩ with hu
    have hSx : S (x t) = Bg.ambientConfig (Function.update p i u) := by
      funext j
      rw [hSa]
      by_cases hj : j = i
      · subst hj
        simp [hc, hx, hu, Bg.ambientConfig]
      · simp [hc, hx, Bg.ambientConfig, Function.update_of_ne hj]
    have hSs : S (Pi.single i ((b : Amb n) - a)) =
        Pi.single i (‖γ t‖⁻¹ • ((b : Amb n) - a)) := by
      funext j
      rw [hSa]
      by_cases hj : j = i
      · subst hj
        simp [hc]
      · simp [Pi.single_eq_of_ne hj]
    have hcomp : normalizedExtension f ∘ S = normalizedExtension f := by
      funext v
      exact ext_smul f c hcpos v
    have hd : fderiv ℝ (normalizedExtension f) (x t) =
        (fderiv ℝ (normalizedExtension f) (S (x t))).comp S := by
      have h1 := (differentiableAt_ext f hf (v := S (x t)) (by
        rw [hSx]
        exact (ambient_mem_chart _).1)).hasFDerivAt.comp (x t) S.hasFDerivAt
      rw [hcomp] at h1
      exact h1.fderiv
    rw [hd, ContinuousLinearMap.comp_apply, hSs, hSx]
    refine (norm_fderiv_single_le f i hder _ _).trans ?_
    rw [norm_smul, norm_inv, norm_norm]
    have h2 : ‖γ t‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hγ0 (by norm_num)]
      have := hnorm t ht
      norm_num at this ⊢
      exact this
    calc M * (‖γ t‖⁻¹ * ‖(b : Amb n) - a‖) ≤ M * (2 * ‖(b : Amb n) - a‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hM
      _ = 2 * M * ‖(b : Amb n) - a‖ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hΦd t ht).hasDerivWithinAt)
    (fun t ht => hbound t (Ico_subset_Icc_self ht))
  have hend : ∀ (t : ℝ) (c : Sph n), γ t = (c : Amb n) → Φ t = f (Function.update p i c) := by
    intro t c hc
    have : x t = Bg.ambientConfig (Function.update p i c) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hx, hc, Bg.ambientConfig]
      · simp [hx, Bg.ambientConfig, Function.update_of_ne hj]
    simp only [hΦ, this, ext_ambient]
  rwa [hend 1 b (by simp [hγ]), hend 0 a (by simp [hγ])] at h

include hf hder in
/-- A change of one coordinate. -/
private theorem update_le (hn : 2 ≤ n) (hM : 0 ≤ M) (p : Config I n) (a b : Sph n) :
    ‖f (Function.update p i b) - f (Function.update p i a)‖ ≤
      4 * M * ‖(b : Amb n) - a‖ := by
  have hsq : ∀ u v : Sph n, ‖(v : Amb n) - u‖ ^ 2 = 2 - 2 * ⟪(u : Amb n), (v : Amb n)⟫ := by
    intro u v
    rw [norm_sub_sq_real, norm_spin, norm_spin, real_inner_comm]
    ring
  by_cases hab : 0 ≤ ⟪(a : Amb n), (b : Amb n)⟫
  · refine (segment_le f hf i hder hM p a b hab).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨c, hac, hcb⟩ := exists_orthogonal hn a b
  have h1 := segment_le f hf i hder hM p a c hac.ge
  have h2 := segment_le f hf i hder hM p c b hcb
  have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hca : ‖(c : Amb n) - a‖ ≤ Real.sqrt 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) hs).mp ?_
    rw [hsq, hac, hs2]
    norm_num
  have hbc : ‖(b : Amb n) - c‖ ≤ Real.sqrt 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) hs).mp ?_
    rw [hsq, hs2]
    linarith
  have hba : Real.sqrt 2 ≤ ‖(b : Amb n) - a‖ := by
    refine (sq_le_sq₀ hs (norm_nonneg _)).mp ?_
    rw [hsq, hs2]
    linarith
  calc ‖f (Function.update p i b) - f (Function.update p i a)‖
      ≤ ‖f (Function.update p i b) - f (Function.update p i c)‖ +
          ‖f (Function.update p i c) - f (Function.update p i a)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * M * Real.sqrt 2 + 2 * M * Real.sqrt 2 := by
        refine add_le_add (h2.trans ?_) (h1.trans ?_)
        · exact mul_le_mul_of_nonneg_left hbc (by positivity)
        · exact mul_le_mul_of_nonneg_left hca (by positivity)
    _ ≤ 4 * M * ‖(b : Amb n) - a‖ := by
        have := mul_le_mul_of_nonneg_left hba (by positivity : (0 : ℝ) ≤ 4 * M)
        linarith

end

/-- **Lipschitz bound from first derivatives**: `f` reads only the coordinates of `K`, and its
derivative along each of them is at most `M` at unit configurations. -/
theorem norm_sub_le_of_derivative (hn : 2 ≤ n) (f : Config I n → E)
    (hf : ContDiffOn ℝ 1 (normalizedExtension f) (ambientChart Set.univ))
    (K : Finset I) (hloc : ∀ p q : Config I n, (∀ i ∈ K, p i = q i) → f p = f q)
    {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ p : Config I n, ∀ i ∈ K, ∀ h : Amb n, ‖h‖ ≤ 1 →
      ‖fderiv ℝ (normalizedExtension f) (Bg.ambientConfig p) (Pi.single i h)‖ ≤ M)
    (p q : Config I n) {δ : ℝ} (hδ : ∀ i ∈ K, ‖(p i : Amb n) - (q i : Amb n)‖ ≤ δ) :
    ‖f p - f q‖ ≤ 4 * M * K.card * δ := by
  have hind : ∀ T ⊆ K, ‖f (T.piecewise q p) - f p‖ ≤
      ∑ i ∈ T, 4 * M * ‖(p i : Amb n) - (q i : Amb n)‖ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      intro hsub
      have hjK : j ∈ K := hsub (Finset.mem_insert_self _ _)
      have h1 := ih ((Finset.subset_insert _ _).trans hsub)
      have h2 := update_le f hf j (fun r h hh => hder r j hjK h hh) hn hM (T.piecewise q p)
        (p j) (q j)
      have h3 : Function.update (T.piecewise q p) j (p j) = T.piecewise q p := by
        rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hj]
      rw [h3, norm_sub_rev (q j : Amb n)] at h2
      rw [Finset.piecewise_insert, Finset.sum_insert hj]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f (T.piecewise q p)) _).trans
        (add_le_add h2 h1)
  have h := hind K subset_rfl
  have hq : f (K.piecewise q p) = f q :=
    hloc _ _ fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi
  rw [hq, norm_sub_rev] at h
  refine h.trans ?_
  refine (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hδ i hi) (by positivity : (0 : ℝ) ≤ 4 * M)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end SigmaModel.CalRestrictedLipschitz
