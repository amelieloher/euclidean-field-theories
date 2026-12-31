module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Jets which vanish to a given order in a scale, for `GradTaylorJetsZero`

P2:L3112–3121. A function `f` of the path parameters vanishes to order `n` in the scale `s`
when the library predicate `JetAt 3` holds for `t ↦ s⁻ⁿ f(s t)`; then its derivative of
order `j ≤ n` is at most a constant times `s^(n-j)`.  Products add the orders, composition
keeps order zero.  The file also contains the two facts on mixed derivatives used to localise
the jets: affine changes of variables, and functions not depending on one parameter.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.LiftFlatScore

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Mixed derivatives of a function after an affine change of variables. -/
theorem iteratedFDeriv_affine_apply {k : ℕ} {f : E → F} (a : E) (L : G →L[ℝ] E) (x : G)
    (hf : ContDiffAt ℝ k f (a + L x)) (m : Fin k → G) :
    iteratedFDeriv ℝ k (fun y => f (a + L y)) x m =
      iteratedFDeriv ℝ k f (a + L x) (fun i => L (m i)) := by
  let g := fun y : E => f (a + y)
  have hg : ContDiffAt ℝ k g (L x) := hf.comp (L x) (contDiffAt_const.add contDiffAt_id)
  have hcomp : ContDiffAt ℝ k (g ∘ L) x := hg.comp x L.contDiff.contDiffAt
  obtain ⟨V, hV, hVF⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOV, hO, hx⟩ := mem_nhds_iff.mp hV
  have hpre := hO.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hVF.mono hOV) hO.uniqueDiffOn
    hpre.uniqueDiffOn hx (i := k) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn hg hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hcomp hx] at h
  change iteratedFDeriv ℝ k (g ∘ L) x m = _
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g, iteratedFDeriv_comp_add_left]

/-- A mixed derivative with one slot in a direction on which the function does not depend
vanishes. -/
theorem deriv_eq_zero_of_indep {j k : ℕ} {f : (Fin j → ℝ) → F} (l : Fin j)
    (hf : ContDiffAt ℝ k f 0) (h : ∀ᶠ t in 𝓝 0, f t = f (Function.update t l 0))
    (m : Fin k → Fin j → ℝ) (i : Fin k) (hm : m i = Pi.single l 1) :
    iteratedFDeriv ℝ k f 0 m = 0 := by
  let L : (Fin j → ℝ) →L[ℝ] (Fin j → ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ) l).smulRight (Pi.single l 1)
  have hL (t : Fin j → ℝ) : L t = Function.update t l 0 := by
    funext i
    by_cases hi : i = l
    · subst i
      simp [L]
    · simp [L, hi]
  have he : f =ᶠ[𝓝 0] fun t => f (0 + L t) := by
    filter_upwards [h] with t ht
    rw [zero_add, hL]
    exact ht
  have h0 : (0 : Fin j → ℝ) + L 0 = 0 := by simp
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_affine_apply 0 L 0 (by rwa [h0])]
  refine ContinuousMultilinearMap.map_coord_zero _ i ?_
  rw [hL, hm]
  funext i'
  by_cases hi : i' = l
  · subst i'
    simp
  · simp [hi]

/-- `f` vanishes to order `n` in the scale `s`: the library jet bound for the rescaled
function. -/
@[expose] def Scaled (s : ℝ) (n : ℕ) (K : ℝ) (f : E → F) : Prop :=
  JetAt 3 (fun t : E => (s ^ n)⁻¹ • f (s • t)) 0 K

theorem norm_deriv_scale {k : ℕ} {f : E → F} {s c : ℝ} (hs : 0 ≤ s)
    (hf : ContDiffAt ℝ k f 0) :
    ‖iteratedFDeriv ℝ k (fun t : E => c • f (s • t)) 0‖ ≤
      ‖c‖ * s ^ k * ‖iteratedFDeriv ℝ k f 0‖ := by
  let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  have h0 : (0 : E) + L 0 = 0 := by simp
  have he : (fun t : E => c • f (s • t)) = c • (fun t => f (0 + L t)) := by
    funext t
    simp [L]
  have hc : ContDiffAt ℝ k (fun t => f (0 + L t)) 0 := by
    have h : ContDiffAt ℝ k f (0 + L 0) := by rwa [h0]
    exact h.comp (0 : E) (contDiffAt_const.add L.contDiff.contDiffAt)
  rw [he, iteratedFDeriv_const_smul_apply hc, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDeriv_affine_apply 0 L 0 (by rwa [h0]), h0]
  have hm : (fun i => L (m i)) = fun i => s • m i := by
    funext i
    simp [L]
  rw [hm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, norm_smul, norm_pow, Real.norm_of_nonneg hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (by positivity)

theorem smooth_scale {f : E → F} {s c : ℝ} (hf : ContDiffAt ℝ 3 f 0) :
    ContDiffAt ℝ 3 (fun t : E => c • f (s • t)) 0 := by
  have h : ContDiffAt ℝ 3 f (s • (0 : E)) := by rwa [smul_zero]
  exact (h.comp (0 : E) (contDiffAt_id.const_smul s)).const_smul c

/-- An unscaled jet bound is a bound of order zero. -/
theorem Scaled.of_jet {s B : ℝ} {f : E → F} (h : JetAt 3 f 0 B) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Scaled s 0 B f := by
  refine ⟨smooth_scale h.smooth, fun k hk => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ (3 : ℕ) := by exact_mod_cast hk
  refine (norm_deriv_scale hs (h.smooth.of_le hk')).trans ?_
  rw [pow_zero, inv_one, norm_one, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs hs1)).trans (h.norm_le k hk)

/-- A jet bound and a small value give a bound of order one. -/
theorem Scaled.of_value {s A B : ℝ} {f : E → F} (h : JetAt 3 f 0 B) (hs : 0 < s) (hs1 : s ≤ 1)
    (hv : ‖f 0‖ ≤ A * s) : Scaled s 1 (max A B) f := by
  refine ⟨smooth_scale h.smooth, fun k hk => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ (3 : ℕ) := by exact_mod_cast hk
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero, smul_zero, pow_one, norm_smul, norm_inv,
      Real.norm_of_nonneg hs.le]
    refine le_trans ?_ (le_max_left _ _)
    rw [inv_mul_le_iff₀ hs, mul_comm s]
    exact hv
  · refine (norm_deriv_scale hs.le (h.smooth.of_le hk')).trans ?_
    have he : ‖(s ^ 1)⁻¹‖ * s ^ (k + 1) = s ^ k := by
      rw [pow_one, norm_inv, Real.norm_of_nonneg hs.le, pow_succ', ← mul_assoc,
        inv_mul_cancel₀ hs.ne', one_mul]
    rw [he]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1)).trans
      ((h.norm_le _ hk).trans (le_max_right _ _))

theorem scaled_zero {s A : ℝ} {f : E → F} :
    Scaled s 0 A f ↔ JetAt 3 (fun t => f (s • t)) 0 A := by
  unfold Scaled
  simp only [pow_zero, inv_one, one_smul]

theorem Scaled.const {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (c : F) :
    Scaled s 0 ‖c‖ (fun _ : E => c) :=
  Scaled.of_jet (JetAt.const 3 c 0) hs hs1

theorem Scaled.map {s A : ℝ} {n : ℕ} {f : E → F} (hf : Scaled s n A f) (L : F →L[ℝ] G)
    (hL : ‖L‖ ≤ 1) : Scaled s n A (fun t => L (f t)) := by
  have h := (JetAt.map hf L).mono (mul_le_of_le_one_left hf.nonneg hL)
  unfold Scaled
  simp only [← map_smul]
  exact h

theorem Scaled.mono {s A B : ℝ} {n : ℕ} {f : E → F} (h : Scaled s n A f) (hAB : A ≤ B) :
    Scaled s n B f :=
  JetAt.mono h hAB

theorem Scaled.nonneg {s A : ℝ} {n : ℕ} {f : E → F} (h : Scaled s n A f) : 0 ≤ A :=
  JetAt.nonneg h

theorem Scaled.congr {s A : ℝ} {n : ℕ} {f g : E → F} (h : Scaled s n A f) (he : g =ᶠ[𝓝 0] f) :
    Scaled s n A g := by
  refine JetAt.congr h ?_
  have ht : Tendsto (fun t : E => s • t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : E))).const_smul s
  filter_upwards [ht.eventually he] with t ht
  rw [ht]

theorem Scaled.add {s A B : ℝ} {n : ℕ} {f g : E → F} (hf : Scaled s n A f)
    (hg : Scaled s n B g) : Scaled s n (A + B) (fun t => f t + g t) := by
  unfold Scaled
  simp only [smul_add]
  exact JetAt.add hf hg

theorem Scaled.sub {s A B : ℝ} {n : ℕ} {f g : E → F} (hf : Scaled s n A f)
    (hg : Scaled s n B g) : Scaled s n (A + B) (fun t => f t - g t) := by
  unfold Scaled
  simp only [smul_sub]
  exact JetAt.sub hf hg

theorem Scaled.const_smul {s A : ℝ} {n : ℕ} {f : E → F} (hf : Scaled s n A f) (c : ℝ) :
    Scaled s n (‖c‖ * A) (fun t => c • f t) := by
  unfold Scaled
  simp only [smul_comm _ c]
  exact JetAt.smul hf c

theorem Scaled.sum {ι : Type*} {s : ℝ} {n : ℕ} {f : ι → E → F} {B : ι → ℝ} (u : Finset ι)
    (h : ∀ i ∈ u, Scaled s n (B i) (f i)) :
    Scaled s n (∑ i ∈ u, B i) (fun t => ∑ i ∈ u, f i t) := by
  unfold Scaled
  simp only [Finset.smul_sum]
  exact JetAt.sum u h

/-- A bounded bilinear map adds the orders. -/
theorem Scaled.bilinear {s A B : ℝ} {n m : ℕ} {f : E → F} {g : E → G}
    (hf : Scaled s n A f) (hg : Scaled s m B g) (L : F →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1) :
    Scaled s (n + m) (8 * A * B) (fun t => L (f t) (g t)) := by
  have h := JetAt.bilinear hf hg L
  have he : (fun t : E => (s ^ (n + m))⁻¹ • L (f (s • t)) (g (s • t))) =
      fun t => L ((s ^ n)⁻¹ • f (s • t)) ((s ^ m)⁻¹ • g (s • t)) := by
    funext t
    rw [map_smul, map_smul, smul_apply, smul_smul, pow_add, mul_inv,
      mul_comm (s ^ n)⁻¹]
  unfold Scaled
  rw [he]
  refine h.mono ?_
  calc
    _ ≤ 2 ^ 3 * 1 * A * B := by gcongr <;> first | exact hf.nonneg | exact hg.nonneg
    _ = _ := by ring

theorem Scaled.mul {s A B : ℝ} {n m : ℕ} {f g : E → ℝ} (hf : Scaled s n A f)
    (hg : Scaled s m B g) : Scaled s (n + m) (8 * A * B) (fun t => f t * g t) := by
  have hl : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      simp [norm_mul]
  exact hf.bilinear hg (ContinuousLinearMap.mul ℝ ℝ) hl

theorem Scaled.inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s A B : ℝ} {n m : ℕ} {f g : E → V} (hf : Scaled s n A f) (hg : Scaled s m B g) :
    Scaled s (n + m) (8 * A * B) (fun t => Inner.inner ℝ (f t) (g t)) :=
  hf.bilinear hg (innerSL ℝ) (norm_innerSL_le ℝ)

theorem Scaled.smul_fun {s A B : ℝ} {n m : ℕ} {f : E → ℝ} {g : E → F} (hf : Scaled s n A f)
    (hg : Scaled s m B g) : Scaled s (n + m) (8 * A * B) (fun t => f t • g t) := by
  have hl : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      simp [norm_smul]
  exact hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ) hl

/-- The order may be lowered. -/
theorem Scaled.lower {s A : ℝ} {n m : ℕ} {f : E → F} (hf : Scaled s n A f) (h : m ≤ n)
    (hs : 0 < s) (hs1 : s ≤ 1) : Scaled s m A f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have he : (fun t : E => (s ^ m)⁻¹ • f (s • t)) =
      fun t => s ^ k • ((s ^ (m + k))⁻¹ • f (s • t)) := by
    funext t
    rw [smul_smul, pow_add, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),
      mul_one]
  unfold Scaled
  rw [he]
  refine (JetAt.smul hf (s ^ k)).mono (mul_le_of_le_one_left hf.nonneg ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hs.le _)]
  exact pow_le_one₀ hs.le hs1

theorem Scaled.value {s A : ℝ} {n : ℕ} {f : E → F} (hf : Scaled s n A f) (hs : 0 < s) :
    ‖f 0‖ ≤ A * s ^ n := by
  have h := hf.norm_le 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, smul_zero, norm_smul, norm_inv, norm_pow,
    Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ (pow_pos hs n), mul_comm] at h
  exact h

theorem Scaled.smooth {s A : ℝ} {n : ℕ} {f : E → F} (hf : Scaled s n A f) (hs : 0 < s) :
    ContDiffAt ℝ 3 f 0 := by
  have he : f = fun y => s ^ n • (fun t : E => (s ^ n)⁻¹ • f (s • t)) (s⁻¹ • y) := by
    funext y
    simp only [smul_inv_smul₀ hs.ne', smul_inv_smul₀ (pow_ne_zero n hs.ne')]
  rw [he]
  exact smooth_scale (JetAt.smooth hf)

/-- The derivative of order `j ≤ n` of a function of order `n`. -/
theorem Scaled.jet_le {s A : ℝ} {n j : ℕ} {f : E → F} (hf : Scaled s n A f) (hs : 0 < s)
    (hj : j ≤ 3) (hjn : j ≤ n) : ‖iteratedFDeriv ℝ j f 0‖ ≤ A * s ^ (n - j) := by
  have he : f = fun y => s ^ n • (fun t : E => (s ^ n)⁻¹ • f (s • t)) (s⁻¹ • y) := by
    funext y
    simp only [smul_inv_smul₀ hs.ne', smul_inv_smul₀ (pow_ne_zero n hs.ne')]
  have hj' : (j : WithTop ℕ∞) ≤ (3 : ℕ) := by exact_mod_cast hj
  have h := norm_deriv_scale (c := s ^ n) (inv_nonneg.mpr hs.le) ((JetAt.smooth hf).of_le hj')
  rw [← he] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (hf.norm_le j hj) (by positivity)).trans_eq ?_)
  have hp : s ^ n = s ^ (n - j) * s ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [Real.norm_of_nonneg (pow_nonneg hs.le _), hp, inv_pow,
    mul_inv_cancel_right₀ (pow_ne_zero _ hs.ne'), mul_comm]

end SigmaModel.GradTaylorJetsZero
