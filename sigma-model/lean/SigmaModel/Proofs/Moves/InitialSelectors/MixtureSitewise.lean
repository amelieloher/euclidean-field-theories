module

public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSmooth
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Maps which act site by site (P2:L1710, L1722)

The fine maps of the flows and of the replacements act on each spin by itself, with a parameter
in a compact set. Their jets are bounded, and their area Jacobians are bounded from both sides by
a power of the number of moved sites (P2:L1722, "bounded durations and supports give uniform
bounds on speeds and inverse Jacobians").
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.MovesMixture

/-- A family of diffeomorphisms of the sphere with an ambient formula which does not see the
length of its argument. -/
structure SiteFamily (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (n : ℕ) where
  /-- The map of one spin. -/
  g : P → Sph n ≃ Sph n
  /-- Its ambient formula. -/
  G : P × Amb n → Amb n
  /-- The domain of the formula. -/
  V : Set (P × Amb n)
  /-- The parameters. -/
  K : Set P
  isOpen_V : IsOpen V
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) G V
  compact : IsCompact K
  spec : ∀ p ∈ K, ∀ u : Amb n, ∀ hu : u ≠ 0, (p, u) ∈ V ∧ G (p, u) = g p (unitSpin u hu)
  inverse : ∀ p ∈ K, ∃ p' ∈ K, g p' = (g p).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} (F : SiteFamily P n)

theorem unitSpin_spin (s : Sph n) (h : (s : Amb n) ≠ 0) : unitSpin (s : Amb n) h = s := by
  apply Subtype.ext
  change ‖(s : Amb n)‖⁻¹ • (s : Amb n) = s
  rw [norm_eq_of_mem_sphere, inv_one, one_smul]

theorem spin_ne (s : Sph n) : (s : Amb n) ≠ 0 := fun h => by
  have h1 := norm_eq_of_mem_sphere s
  rw [h] at h1
  simp at h1

/-- A vector of maps has bounded jets if its components have. -/
theorem smoothBound_pi {X Z E : Type*} [Fintype X] [Fintype Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Config X n → Z → E} {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, smoothBound (fun r => f r z) m C) : smoothBound f m C := by
  have he : ∀ z v, normalizedExtension f v z = normalizedExtension (fun r => f r z) v := by
    intro z v
    unfold normalizedExtension
    split_ifs
    · rfl
    · rfl
  have hs : IsOpen (ambientChart (Set.univ : Set (Config X n))) := isOpen_ambientChart_univ'
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart Set.univ) :=
    contDiffOn_pi.mpr fun z => (h z).1.congr fun v _ => he z v
  refine ⟨hc, fun q k hk => ?_⟩
  have hv := coe_mem_ambientChart q
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun w => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
  intro z
  let L : (Z → E) →L[ℝ] E := ContinuousLinearMap.proj z
  have h1 := L.iteratedFDerivWithin_comp_left (i := k) (x := fun x => (q x : Amb n))
    (hc.contDiffWithinAt hv) hs.uniqueDiffOn hv (by exact_mod_cast le_top)
  have h2 : EqOn (L ∘ normalizedExtension f) (normalizedExtension fun r => f r z)
      (ambientChart Set.univ) := fun v _ => he z v
  rw [iteratedFDerivWithin_congr h2 hv, iteratedFDerivWithin_of_isOpen k hs hv,
    iteratedFDerivWithin_of_isOpen k hs hv] at h1
  have h3 : iteratedFDeriv ℝ k (normalizedExtension f) (fun x => (q x : Amb n)) w z =
      iteratedFDeriv ℝ k (normalizedExtension fun r => f r z) (fun x => (q x : Amb n)) w := by
    rw [h1]
    rfl
  rw [h3]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((h z).2 q k hk)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))

namespace SiteFamily

theorem mapsTo_V {p : P} (hp : p ∈ F.K) (s : Sph n) : (p, (s : Amb n)) ∈ F.V :=
  (F.spec p hp s (spin_ne s)).1

theorem G_spin {p : P} (hp : p ∈ F.K) (s : Sph n) : F.G (p, (s : Amb n)) = F.g p s := by
  rw [(F.spec p hp s (spin_ne s)).2, unitSpin_spin]

/-- The configuration of the moved spins. -/
theorem normalizedExtension_site {Z : Type*} {Φ : Config Z n → Config Z n} {p : Z → P}
    (hp : ∀ z, p z ∈ F.K) (hΦ : ∀ r z, Φ r z = F.g (p z) (r z)) (z : Z) {v : Z → Amb n}
    (hv : v ∈ ambientChart (Set.univ : Set (Config Z n))) :
    normalizedExtension (fun r => (Φ r z : Amb n)) v = F.G (p z, v z) := by
  obtain ⟨h, -⟩ := hv
  rw [normalizedExtension, dite_eq_left h, hΦ, (F.spec (p z) (hp z) (v z) (h z)).2]

/-- Jets of a sitewise map, uniformly in the sites and the parameters. -/
theorem exists_smoothBound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : Type*) [Fintype Z] (Φ : Config Z n → Config Z n) (p : Z → P),
      (∀ z, p z ∈ F.K) → (∀ r z, Φ r z = F.g (p z) (r z)) →
      smoothBound (fun r z => (Φ r z : Amb n)) m C := by
  have hK : IsCompact (F.K ×ˢ Metric.sphere (0 : Amb n) 1) :=
    F.compact.prod (isCompact_sphere _ _)
  have hKV : F.K ×ˢ Metric.sphere (0 : Amb n) 1 ⊆ F.V := fun w hw =>
    F.mapsTo_V hw.1 ⟨w.2, hw.2⟩
  obtain ⟨C, hC, h⟩ := smoothBound_of_local F.isOpen_V F.smooth hK hKV m
  refine ⟨C, hC, fun Z _ Φ p hp hΦ => smoothBound_pi hC fun z => ?_⟩
  refine h Z n (ContinuousLinearMap.proj z) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by rw [one_mul]; exact norm_le_pi_norm v z) (p z) _
    (fun q => ⟨hp z, (q z).2⟩) fun v hv => ⟨?_, F.normalizedExtension_site hp hΦ z hv⟩
  exact (F.spec (p z) (hp z) (v z) (hv.1 z)).1

/-- The radial lift of the map of one spin. -/
@[expose] noncomputable def lift (p : P) (u : Amb n) : Amb n := ‖u‖ • F.G (p, u)

theorem contDiffAt_lift {p : P} (hp : p ∈ F.K) {u : Amb n} (hu : u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (F.lift p) u := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) F.G (p, u) :=
    F.smooth.contDiffAt (F.isOpen_V.mem_nhds (F.spec p hp u hu).1)
  exact (contDiffAt_norm ℝ hu).smul (h1.comp u (contDiffAt_const.prodMk contDiffAt_id))

theorem radialMap_eq {Z : Type*} {Φ : Config Z n → Config Z n} {p : Z → P}
    (hp : ∀ z, p z ∈ F.K) (hΦ : ∀ r z, Φ r z = F.g (p z) (r z)) {v : Z → Amb n}
    (hv : v ∈ ambientChart (Set.univ : Set (Config Z n))) :
    radialMap Φ v = fun z => F.lift (p z) (v z) := by
  funext z
  unfold radialMap lift
  have h : normalizedExtension (fun q z => (Φ q z : Amb n)) v z =
      normalizedExtension (fun q => (Φ q z : Amb n)) v := by
    unfold normalizedExtension
    split_ifs <;> rfl
  have h' : normalizedExtension (fun q => (Φ q z : Amb n)) v = F.G (p z, v z) :=
    F.normalizedExtension_site hp hΦ z hv
  rw [← h', ← h]

theorem contDiffOn_radialMap {Z : Type*} [Fintype Z] {Φ : Config Z n → Config Z n} {p : Z → P}
    (hp : ∀ z, p z ∈ F.K) (hΦ : ∀ r z, Φ r z = F.g (p z) (r z)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialMap Φ) (ambientChart Set.univ) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun (v : Z → Amb n) z => F.lift (p z) (v z))
      (ambientChart (Set.univ : Set (Config Z n))) := by
    refine contDiffOn_pi.mpr fun z v hv => ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (F.lift (p z)) (v z) := F.contDiffAt_lift (hp z) (hv.1 z)
    exact h1.comp v (f := fun w : Z → Amb n => w z)
      (contDiff_apply (n := (⊤ : ℕ∞)) ℝ (Amb n) z).contDiffAt
  exact h.congr fun v hv => F.radialMap_eq hp hΦ hv

/-- The area Jacobian is the product of those of the single spins. -/
theorem areaJac_eq_prod {Z : Type*} [Fintype Z] {Φ : Config Z n → Config Z n} {p : Z → P}
    (hp : ∀ z, p z ∈ F.K) (hΦ : ∀ r z, Φ r z = F.g (p z) (r z)) (q : Config Z n) :
    areaJac Φ q = ∏ z, |LinearMap.det (fderiv ℝ (F.lift (p z)) (q z : Amb n)).toLinearMap| := by
  have hv := coe_mem_ambientChart q
  have hev : radialMap Φ =ᶠ[nhds (fun x => (q x : Amb n))]
      fun v z => F.lift (p z) (v z) :=
    Filter.eventually_of_mem (isOpen_ambientChart_univ'.mem_nhds hv) fun v hv =>
      F.radialMap_eq hp hΦ hv
  have hd : HasFDerivAt (fun (v : Z → Amb n) z => F.lift (p z) (v z))
      (ContinuousLinearMap.pi fun z => (fderiv ℝ (F.lift (p z)) (q z : Amb n)).comp
        (ContinuousLinearMap.proj (R := ℝ) z)) (fun x => (q x : Amb n)) := by
    refine hasFDerivAt_pi.mpr fun z => ?_
    have h1 : HasFDerivAt (F.lift (p z)) (fderiv ℝ (F.lift (p z)) (q z : Amb n))
        ((fun x => (q x : Amb n)) z) :=
      ((F.contDiffAt_lift (hp z) (spin_ne (q z))).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp (fun x => (q x : Amb n)) (f := fun w : Z → Amb n => w z)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z => Amb n) z).hasFDerivAt
  unfold areaJac
  rw [hev.fderiv_eq, hd.fderiv, ← Finset.abs_prod]
  congr 1
  exact LinearMap.det_pi fun z => (fderiv ℝ (F.lift (p z)) (q z : Amb n)).toLinearMap

theorem exists_det_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ F.K, ∀ s : Sph n,
      C⁻¹ ≤ |LinearMap.det (fderiv ℝ (F.lift p) (s : Amb n)).toLinearMap| ∧
      |LinearMap.det (fderiv ℝ (F.lift p) (s : Amb n)).toLinearMap| ≤ C := by
  let D : P × Amb n → ℝ := fun w =>
    |(fderiv ℝ (F.lift w.1) w.2).det|
  have hcont : ContinuousOn D (F.K ×ˢ Metric.sphere (0 : Amb n) 1) := by
    intro w hw
    have hw2 : w.2 ≠ 0 := spin_ne (⟨w.2, hw.2⟩ : Sph n)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : (P × Amb n) × Amb n => F.lift z.1.1 z.2) (w, w.2) := by
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) F.G (w.1, w.2) :=
        F.smooth.contDiffAt (F.isOpen_V.mem_nhds (F.spec w.1 hw.1 w.2 hw2).1)
      have h5 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (P × Amb n) × Amb n => z.2) (w, w.2) :=
        contDiff_snd.contDiffAt
      refine (ContDiffAt.norm ℝ h5 hw2).smul ?_
      have h4 : ContDiff ℝ (⊤ : ℕ∞) fun z : (P × Amb n) × Amb n => (z.1.1, z.2) :=
        (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
      exact h2.comp (w, w.2) h4.contDiffAt
    have h3 : ContDiffAt ℝ 0 (fun z : P × Amb n => fderiv ℝ (F.lift z.1) z.2) w :=
      ContDiffAt.fderiv (f := fun z u => F.lift z.1 u) (g := Prod.snd) (n := (⊤ : ℕ∞)) h1
        contDiffAt_snd (by exact_mod_cast le_top)
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp h3.continuousAt).abs
      |>.continuousWithinAt
  have hK : IsCompact (F.K ×ˢ Metric.sphere (0 : Amb n) 1) :=
    F.compact.prod (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have hup : ∀ p ∈ F.K, ∀ s : Sph n,
      |LinearMap.det (fderiv ℝ (F.lift p) (s : Amb n)).toLinearMap| ≤ max C 1 := by
    intro p hp s
    have h := hC (p, (s : Amb n)) ⟨hp, s.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  refine ⟨max C 1, le_max_right _ _, fun p hp s => ⟨?_, hup p hp s⟩⟩
  obtain ⟨p', hp', he⟩ := F.inverse p hp
  have hs : (s : Amb n) ≠ 0 := spin_ne s
  have hls : F.lift p (s : Amb n) = F.g p s := by
    rw [lift, F.G_spin hp, norm_eq_of_mem_sphere, one_smul]
  have hcomp : (F.lift p' ∘ F.lift p) =ᶠ[nhds (s : Amb n)] id := by
    filter_upwards [isOpen_ne.mem_nhds hs] with u hu
    have h1 : F.lift p u = ‖u‖ • (F.g p (unitSpin u hu) : Amb n) := by
      rw [lift, (F.spec p hp u hu).2]
    have hne : F.lift p u ≠ 0 := by
      rw [h1]
      exact smul_ne_zero (norm_ne_zero_iff.mpr hu) (spin_ne _)
    have hn : ‖F.lift p u‖ = ‖u‖ := by
      rw [h1, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm]
    have hunit : unitSpin (F.lift p u) hne = F.g p (unitSpin u hu) := by
      apply Subtype.ext
      change ‖F.lift p u‖⁻¹ • F.lift p u = _
      rw [hn, h1, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    change F.lift p' (F.lift p u) = u
    rw [lift, (F.spec p' hp' _ hne).2, hn, hunit, he, Equiv.symm_apply_apply]
    change ‖u‖ • (‖u‖⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  have h1 : DifferentiableAt ℝ (F.lift p) (s : Amb n) :=
    (F.contDiffAt_lift hp hs).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (F.lift p') (F.lift p (s : Amb n)) := by
    rw [hls]
    exact (F.contDiffAt_lift hp' (spin_ne _)).differentiableAt (by simp)
  have hd : (fderiv ℝ (F.lift p') (F.g p s : Amb n)).comp (fderiv ℝ (F.lift p) (s : Amb n)) =
      ContinuousLinearMap.id ℝ (Amb n) := by
    rw [← hls, ← fderiv_comp _ h2 h1, hcomp.fderiv_eq, fderiv_id]
  have hdet : LinearMap.det (fderiv ℝ (F.lift p') (F.g p s : Amb n)).toLinearMap *
      LinearMap.det (fderiv ℝ (F.lift p) (s : Amb n)).toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    exact (congrArg (fun L : Amb n →L[ℝ] Amb n => LinearMap.det L.toLinearMap) hd).trans
      LinearMap.det_id
  have h3 := congrArg abs hdet
  rw [abs_mul, abs_one] at h3
  have h4 := hup p' hp' (F.g p s)
  have h5 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [inv_le_iff_one_le_mul₀' h5]
  calc (1 : ℝ) = _ := h3.symm
    _ ≤ max C 1 * _ := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)

/-- Area Jacobians from both sides, when at most `N` sites move. -/
theorem exists_areaJac_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Z : Type*) [Fintype Z] (Φ : Config Z n → Config Z n) (p : Z → P),
      (∀ z, p z ∈ F.K) → (∀ r z, Φ r z = F.g (p z) (r z)) →
      ∀ (S : Finset Z) (N : ℕ), (∀ z ∉ S, F.g (p z) = Equiv.refl _) → S.card ≤ N →
      ∀ q, (C ^ N)⁻¹ ≤ areaJac Φ q ∧ areaJac Φ q ≤ C ^ N := by
  obtain ⟨C, hC, h⟩ := F.exists_det_bounds
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  refine ⟨C, hC, fun Z _ Φ p hp hΦ S N hS hN q => ?_⟩
  have h1 : ∀ z ∉ S, |LinearMap.det (fderiv ℝ (F.lift (p z)) (q z : Amb n)).toLinearMap| = 1 := by
    intro z hz
    have hev : F.lift (p z) =ᶠ[nhds (q z : Amb n)] id := by
      filter_upwards [isOpen_ne.mem_nhds (spin_ne (q z))] with u hu
      rw [lift, (F.spec (p z) (hp z) u hu).2, hS z hz]
      change ‖u‖ • (‖u‖⁻¹ • u) = u
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    rw [hev.fderiv_eq, fderiv_id]
    change |LinearMap.det (LinearMap.id : Amb n →ₗ[ℝ] Amb n)| = 1
    rw [LinearMap.det_id, abs_one]
  have hprod : areaJac Φ q =
      ∏ z ∈ S, |LinearMap.det (fderiv ℝ (F.lift (p z)) (q z : Amb n)).toLinearMap| := by
    rw [F.areaJac_eq_prod hp hΦ q]
    exact (Finset.prod_subset (Finset.subset_univ S) fun z _ hz => h1 z hz).symm
  have hup : areaJac Φ q ≤ C ^ N := by
    rw [hprod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun z _ => (h _ (hp z) _).2).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hC hN
  have hlow : (C ^ N)⁻¹ ≤ areaJac Φ q := by
    rw [hprod]
    have h2 : (C⁻¹) ^ S.card ≤
        ∏ z ∈ S, |LinearMap.det (fderiv ℝ (F.lift (p z)) (q z : Amb n)).toLinearMap| := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun z _ => (h _ (hp z) _).1
    refine le_trans ?_ h2
    rw [inv_pow]
    exact inv_anti₀ (pow_pos hC0 _) (pow_le_pow_right₀ hC hN)
  exact ⟨hlow, hup⟩

end SiteFamily

end SigmaModel.MovesMixture
