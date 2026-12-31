module

public import SigmaModel.Statements.Stiff.Disk
public import SigmaModel.Proofs.Stiff.DiskExtension.Cut
public import SigmaModel.Proofs.Stiff.DiskExtension.Energy
public import SigmaModel.Proofs.Stiff.DiskExtension.Growth
public import SigmaModel.Proofs.Compact.MinimumMatch.WeightedHessian
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity

/-!
# The truncated potential: convexity, weighted range and jets (P2:L2789–2796)

`W(z) = F(Cut z) + ½ ⟨E z, A E z⟩` where `F` is the energy without its Gaussian part. The
second derivative of `F ∘ Cut` is `O(τ)` with exponential range, so `W` keeps the Gaussian
lower bound and the weighted second moment of `A`.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Compact Stiff Finset
open scoped RealInnerProductSpace

variable {g : Grid} {n d : ℕ}

/-- The truncation applied to every site. -/
@[expose] noncomputable def cutSites {X : Type*} (χ : PassProfile (1/32) (1/16)) (τ : ℝ)
    (w : X → Amb d) : X → Amb d := fun x => cutCoord χ τ (w x)

/-- The site vectors of the Euclidean coordinates, as a linear map. -/
noncomputable def siteL (X : Type) [Fintype X] (d : ℕ) : EuclidCoords X d →L[ℝ] (X → Amb d) :=
  ContinuousLinearMap.pi fun x =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (R := ℝ) (x, a))

theorem siteL_apply {X : Type} [Fintype X] (z : EuclidCoords X d) (x : X) :
    siteL X d z x = euclidSite z x := (rfl)

/-- The vector `v` placed at the site `x`, in Euclidean coordinates. -/
noncomputable def embed {X : Type} [DecidableEq X] (x : X) (v : Amb d) : EuclidCoords X d :=
  ∑ i, v i • Pi.single (x, i) (1 : ℝ)

theorem siteL_embed {X : Type} [Fintype X] [DecidableEq X] (x : X) (v : Amb d) :
    siteL X d (embed x v) = Pi.single x v := by
  funext y
  rw [siteL_apply]
  ext a
  change embed x v (y, a) = (Pi.single x v : X → Amb d) y a
  rw [embed, Finset.sum_apply]
  by_cases h : y = x
  · subst y
    rw [Pi.single_eq_same, sum_eq_single a]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · rw [Pi.single_eq_of_ne h, sum_eq_zero]
    · simp
    · intro i _
      simp [h]

theorem sum_norm_site {X : Type} [Fintype X] (p : EuclidCoords X d) :
    ∑ x, ‖siteL X d p x‖ ^ 2 = ∑ c, p c ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

variable (D : Data g n d) (χ : PassProfile (1/32) (1/16)) (τ : ℝ)

/-- The extended potential. -/
@[expose] noncomputable def pot (w : g.X → Amb d) : ℝ :=
  D.F (cutSites χ τ w) + quadForm (g.A D.φ D.K) (D.frameL w)

variable {D χ τ} {C Km K0 R1 Ch : ℝ} {Γ ξ : g.X → g.X → ℝ}

theorem cutSites_mem_box (hτ : 0 < τ) (w : g.X → Amb d) :
    cutSites χ τ w ∈ Data.box (g := g) (d := d) τ := fun x =>
  (norm_cut_le χ hτ (w x)).trans_lt (by linarith)

theorem contDiff_cutSites (hτ : 0 < τ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutSites (X := g.X) (d := d) χ τ) :=
  contDiff_pi.mpr fun x => (contDiff_cut χ hτ).comp (contDiff_apply ℝ (Amb d) x)

theorem contDiff_F_cut (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => D.F (cutSites χ τ w)) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  exact (Data.contDiffAt_F H (cutSites_mem_box H.τ_pos w)).comp w
    (contDiff_cutSites H.τ_pos).contDiffAt

theorem contDiff_quad_frame : ContDiff ℝ (⊤ : ℕ∞)
    (fun w => quadForm (g.A D.φ D.K) (D.frameL w)) :=
  (contDiff_quadForm (g.A D.φ D.K)).comp D.frameL.contDiff

theorem contDiff_pot (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (pot D χ τ) :=
  (contDiff_F_cut H).add contDiff_quad_frame

/-- The second derivative of `F ∘ Cut` in two site directions is `O(τ)`. -/
theorem abs_hess_F_cut_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {Mc Kc S0 Z : ℝ}
    {E : g.X → g.X → ℝ} (hMc : 0 < Mc)
    (hcut : ∀ w a b : Amb d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖fderiv ℝ (cutCoord χ τ) w a‖ ≤ Mc ∧ ‖hess (cutCoord χ τ) w a b‖ ≤ Mc / τ)
    (hE : ∀ x y, 0 ≤ E x y) (hEd : ∀ x, E x x = 1)
    (hker : ∀ x y, D.kernel C Km R1 Ch Γ ξ x y ≤ Kc * E x y)
    (hrow : ∀ x, ∑ y, D.kernel C Km R1 Ch Γ ξ y x ≤ Kc * S0)
    (hG : 0 ≤ Data.gradConst C K0 R1 Ch + Kc * S0)
    (hZ : Mc ^ 2 * Kc + (Data.gradConst C K0 R1 Ch + Kc * S0) * Mc ≤ Z)
    (w : g.X → Amb d) (x y : g.X) {a b : Amb d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |hess (fun w => D.F (cutSites χ τ w)) w (Pi.single x a) (Pi.single y b)| ≤
      τ * (Z * E x y) := by
  have hτ := H.τ_pos
  set G1 : ℝ := Data.gradConst C K0 R1 Ch + Kc * S0 with hG1
  set u := cutSites χ τ w with hu
  have hub : u ∈ Data.box (g := g) (d := d) τ := cutSites_mem_box hτ w
  have htop : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hc (z : g.X) : ContDiffAt ℝ 2 (cutCoord χ τ) (w z) :=
    ((contDiff_cut χ hτ).of_le htop).contDiffAt
  have hQ : ContDiffAt ℝ 2 (cutSites (X := g.X) (d := d) χ τ) w :=
    ((contDiff_cutSites hτ).of_le htop).contDiffAt
  have hF : ContDiffAt ℝ 2 D.F (cutSites χ τ w) := (Data.contDiffAt_F H hub).of_le htop
  have h := hess_comp hF hQ (Pi.single x a) (Pi.single y b)
  have h1 (z : g.X) (v : Amb d) :
      fderiv ℝ (cutSites χ τ) w (Pi.single z v) =
        Pi.single z (fderiv ℝ (cutCoord χ τ) (w z) v) := by
    funext z'
    refine (fderiv_sites (fun _ => cutCoord χ τ) hc (Pi.single z v) z').trans ?_
    by_cases hz : z' = z
    · subst z'
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hz, Pi.single_eq_of_ne hz, map_zero]
  have h2 : hess (cutSites χ τ) w (Pi.single x a) (Pi.single y b) =
      if x = y then Pi.single x (hess (cutCoord χ τ) (w x) a b) else 0 := by
    funext z
    refine (hess_sites (fun _ => cutCoord χ τ) hc (Pi.single x a) (Pi.single y b) z).trans ?_
    by_cases hzx : z = x
    · subst z
      by_cases hxy : x = y
      · subst y
        simp
      · simp [hxy]
    · rw [Pi.single_eq_of_ne hzx, map_zero]
      split_ifs <;> simp [hzx]
  change |hess (D.F ∘ cutSites χ τ) w (Pi.single x a) (Pi.single y b)| ≤ _
  rw [h, h1, h1, h2]
  refine (abs_add_le _ _).trans ?_
  have t1 : |hess D.F u (Pi.single x (fderiv ℝ (cutCoord χ τ) (w x) a))
      (Pi.single y (fderiv ℝ (cutCoord χ τ) (w y) b))| ≤ τ * (Mc ^ 2 * Kc * E x y) := by
    set B := (hess D.F u).bilinearComp
      (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) x)
      (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) y) with hB
    have h3 (p q : Amb d) : B p q = hess D.F u (Pi.single x p) (Pi.single y q) := (rfl)
    have h4 := bilin_bound B (C := τ * (Kc * E x y)) (fun p q hp hq => by
      rw [h3]
      exact (Data.abs_hess_F_le H hub x y hp hq).trans
        (mul_le_mul_of_nonneg_left (hker x y) hτ.le))
      (fderiv ℝ (cutCoord χ τ) (w x) a) (fderiv ℝ (cutCoord χ τ) (w y) b)
    rw [h3] at h4
    refine h4.trans ?_
    have h5 : 0 ≤ τ * (Kc * E x y) := by
      have h6 := (abs_nonneg _).trans (Data.abs_hess_F_le H hub x y (a := 0) (b := 0)
        (by simp) (by simp))
      exact h6.trans (mul_le_mul_of_nonneg_left (hker x y) hτ.le)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hcut (w x) a b ha hb).1 h5)
      (hcut (w y) b a hb ha).1 (norm_nonneg _) (mul_nonneg h5 hMc.le)).trans_eq ?_
    ring
  have t2 : |fderiv ℝ D.F u (if x = y then Pi.single x (hess (cutCoord χ τ) (w x) a b) else 0)|
      ≤ τ * (G1 * Mc * E x y) := by
    split_ifs with hxy
    · subst y
      set B := (fderiv ℝ D.F u).comp (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) x)
      have h3 (p : Amb d) : B p = fderiv ℝ D.F u (Pi.single x p) := (rfl)
      have h4 := lin_bound B (C := G1 * τ ^ 2) (fun p hp => by
        rw [h3]
        exact Data.abs_fderiv_F_le H hrow hub x hp) (hess (cutCoord χ τ) (w x) a b)
      rw [h3] at h4
      refine h4.trans ?_
      refine (mul_le_mul_of_nonneg_left (hcut (w x) a b ha hb).2
        (mul_nonneg hG (sq_nonneg _))).trans_eq ?_
      rw [hEd]
      field_simp
    · rw [map_zero, abs_zero]
      exact mul_nonneg hτ.le (mul_nonneg (mul_nonneg hG hMc.le) (hE x y))
  refine (add_le_add t1 t2).trans ?_
  rw [← mul_add, ← add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ (hE x y)) hτ.le

/-- The second derivative of the potential splits into the Gaussian and the remainder. -/
theorem hess_pot (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (w a b : g.X → Amb d) :
    hess (pot D χ τ) w a b = hess (fun w => D.F (cutSites χ τ w)) w a b +
      hess (quadForm (g.A D.φ D.K)) (D.frameL w) (D.frameL a) (D.frameL b) := by
  have htop : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h1 : ContDiffAt ℝ 2 (fun w => D.F (cutSites χ τ w)) w :=
    ((contDiff_F_cut H).of_le htop).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun w => quadForm (g.A D.φ D.K) (D.frameL w)) w :=
    (contDiff_quad_frame.of_le htop).contDiffAt
  have h3 := hess_add h1 h2 a b
  have h4 := hess_comp_clm (f := quadForm (g.A D.φ D.K)) D.frameL (u := w)
    ((contDiff_quadForm (g.A D.φ D.K) (m := 2)).contDiffAt) a b
  exact h3.trans (by rw [h4])

theorem hess_quad_site (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (w : g.X → Amb d) (x y : g.X)
    (a b : Amb d) :
    hess (quadForm (g.A D.φ D.K)) (D.frameL w) (D.frameL (Pi.single x a))
        (D.frameL (Pi.single y b)) = g.A D.φ D.K x y * ⟪D.T.e x a, D.T.e y b⟫ := by
  rw [D.frameL_single, D.frameL_single]
  exact hess_quadForm (g.A D.φ D.K) (Data.A_symm H) _ x y _ _

/-- The jets of the potential grow polynomially. -/
theorem jets_pot (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) :
    Bg.HasPolynomialJets (fun z => pot D χ τ (siteL g.X d z)) := by
  have hτ := H.τ_pos
  refine ⟨(contDiff_pot H).comp (siteL g.X d).contDiff, fun r => ?_⟩
  have hr : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  set K : Set (g.X → Amb d) := Set.univ.pi fun _ => Metric.closedBall 0 (τ / 16) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hKt : K ⊆ Data.box (g := g) (d := d) τ := by
    intro u hu x
    have h := hu x (Set.mem_univ x)
    rw [mem_closedBall_zero_iff] at h
    linarith
  have hQK (w : g.X → Amb d) : cutSites χ τ w ∈ K := fun x _ => by
    rw [mem_closedBall_zero_iff]
    exact norm_cut_le χ hτ (w x)
  obtain ⟨C1, hC1, h1⟩ := bounded_jets_comp (f := D.F) (Q := cutSites χ τ) (Data.isOpen_box τ)
    (fun u hu => (Data.contDiffAt_F H hu).contDiffWithinAt) (contDiff_cutSites hτ) hKc hKt hQK
    (fun i _ => bounded_jets_sites (contDiff_cut χ hτ) (hasCompactSupport_cut χ hτ) i) r
  set M := g.A D.φ D.K with hM
  set B : (g.X → Amb n) →L[ℝ] (g.X → Amb n) →L[ℝ] ℝ :=
    ∑ x, ∑ y, ((2 : ℝ)⁻¹ * M x y) • (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).bilinearComp
      (ContinuousLinearMap.proj x) (ContinuousLinearMap.proj y) with hB
  have hBq (p : g.X → Amb n) : B p p = quadForm M p := by
    have h : B p p = ∑ x, ∑ y, (2 : ℝ)⁻¹ * M x y * ⟪p x, p y⟫ := by
      rw [hB]
      simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      rfl
    rw [h, quadForm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun y _ => by ring
  obtain ⟨C2, hC2, h2⟩ := quadratic_growth B (D.frameL.comp (siteL g.X d)) r
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun z => D.F (cutSites χ τ (siteL g.X d z))) :=
    (contDiff_F_cut H).comp (siteL g.X d).contDiff
  have hf2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun z => quadForm M (D.frameL (siteL g.X d z))) :=
    contDiff_quad_frame.comp (siteL g.X d).contDiff
  set P : ℝ := ∏ _i : Fin r, ‖siteL g.X d‖ with hP
  have hP0 : 0 ≤ P := prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨C1 * P + C2, 2, add_nonneg (mul_nonneg hC1 hP0) hC2, fun z => ?_⟩
  have he : (fun z => pot D χ τ (siteL g.X d z)) =
      (fun z => D.F (cutSites χ τ (siteL g.X d z))) +
        fun z => quadForm M (D.frameL (siteL g.X d z)) := rfl
  rw [he, iteratedFDeriv_add (hf1.of_le hr) (hf2.of_le hr), Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  have hz : 1 ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have b1 : ‖iteratedFDeriv ℝ r (fun z => D.F (cutSites χ τ (siteL g.X d z))) z‖ ≤ C1 * P := by
    have h := (siteL g.X d).iteratedFDeriv_comp_right (f := fun w => D.F (cutSites χ τ w))
      (contDiff_F_cut H) z hr
    change ‖iteratedFDeriv ℝ r ((fun w => D.F (cutSites χ τ w)) ∘ siteL g.X d) z‖ ≤ _
    rw [h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (h1 _) hP0
  have b2 : ‖iteratedFDeriv ℝ r (fun z => quadForm M (D.frameL (siteL g.X d z))) z‖ ≤
      C2 * (1 + ‖z‖) ^ 2 := by
    have h : (fun z => quadForm M (D.frameL (siteL g.X d z))) =
        fun z => B (D.frameL.comp (siteL g.X d) z) (D.frameL.comp (siteL g.X d) z) :=
      funext fun z => (hBq _).symm
    rw [h]
    exact h2 z
  refine (add_le_add (b1.trans (le_mul_of_one_le_right (mul_nonneg hC1 hP0) hz)) b2).trans_eq ?_
  ring

/-- Constants and majorant used for the bounds of the potential. -/
structure RangeData (D : Data g n d) (χ : PassProfile (1/32) (1/16))
    (τ C Km K0 R1 Ch : ℝ) (Γ ξ : g.X → g.X → ℝ) (c B a cstar : ℝ) (E : g.X → g.X → ℝ)
    (Mc Kc S0 S2 Z : ℝ) : Prop where
  bounds : D.Bounds τ C Km K0 R1 Ch Γ ξ
  Mc_pos : 0 < Mc
  cut : ∀ w a b : Amb d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    ‖fderiv ℝ (cutCoord χ τ) w a‖ ≤ Mc ∧ ‖hess (cutCoord χ τ) w a b‖ ≤ Mc / τ
  E_nonneg : ∀ x y, 0 ≤ E x y
  E_symm : ∀ x y, E x y = E y x
  E_diag : ∀ x, E x x = 1
  ker : ∀ x y, D.kernel C Km R1 Ch Γ ξ x y ≤ Kc * E x y
  Kc_nonneg : 0 ≤ Kc
  row : ∀ x, ∑ y, E x y ≤ S0
  G_nonneg : 0 ≤ Data.gradConst C K0 R1 Ch + Kc * S0
  Z_ge : Mc ^ 2 * Kc + (Data.gradConst C K0 R1 Ch + Kc * S0) * Mc ≤ Z
  cstar_pos : 0 < cstar
  cstar_c : cstar ≤ c / 2
  cstar_a : cstar ≤ a
  coer : ∀ f : g.X → ℝ, c / (g.L : ℝ) ^ 2 * ∑ x, f x ^ 2 ≤ quadratic (g.A D.φ D.K) f
  moment : ∀ x, ∑ y, |g.A D.φ D.K x y| * (siteDist x y : ℝ) ^ 2 *
    Real.exp (a * siteDist x y / g.L) ≤ B
  weight : ∀ x, ∑ y, E x y * (siteDist x y : ℝ) ^ 2 *
    Real.exp (cstar * siteDist x y / g.L) ≤ S2
  small_low : τ * (Z * S0) ≤ c / (2 * (g.L : ℝ) ^ 2)
  small_range : τ * (Z * S2) ≤ 1
  L_pos : 0 < g.L

variable {c B a cstar : ℝ} {E : g.X → g.X → ℝ} {Mc Kc S0 S2 Z : ℝ}

theorem Z_nonneg (H : RangeData D χ τ C Km K0 R1 Ch Γ ξ c B a cstar E Mc Kc S0 S2 Z) :
    0 ≤ Z :=
  (add_nonneg (mul_nonneg (sq_nonneg _) H.Kc_nonneg)
    (mul_nonneg H.G_nonneg H.Mc_pos.le)).trans H.Z_ge

theorem abs_hess_remainder_le
    (H : RangeData D χ τ C Km K0 R1 Ch Γ ξ c B a cstar E Mc Kc S0 S2 Z)
    (w : g.X → Amb d) (x y : g.X) (a' b : Amb d) :
    |hess (fun w => D.F (cutSites χ τ w)) w (Pi.single x a') (Pi.single y b)| ≤
      τ * (Z * E x y) * ‖a'‖ * ‖b‖ := by
  set Bl := (hess (fun w => D.F (cutSites χ τ w)) w).bilinearComp
    (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) x)
    (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) y)
  have h3 (p q : Amb d) : Bl p q =
      hess (fun w => D.F (cutSites χ τ w)) w (Pi.single x p) (Pi.single y q) := (rfl)
  have h := bilin_bound Bl (C := τ * (Z * E x y)) (fun p q hp hq => by
    rw [h3]
    refine abs_hess_F_cut_le H.bounds H.Mc_pos H.cut H.E_nonneg H.E_diag H.ker (fun z => ?_)
      H.G_nonneg H.Z_ge w x y hp hq
    have h1 (y : g.X) : D.kernel C Km R1 Ch Γ ξ y z ≤ Kc * E z y :=
      (H.ker y z).trans_eq (by rw [H.E_symm])
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (H.row z) H.Kc_nonneg) a' b
  rwa [h3] at h

/-- The Gaussian lower bound survives the remainder. -/
theorem lower_pot (H : RangeData D χ τ C Km K0 R1 Ch Γ ξ c B a cstar E Mc Kc S0 S2 Z)
    (w p : g.X → Amb d) :
    cstar / (g.L : ℝ) ^ 2 * ∑ x, ‖p x‖ ^ 2 ≤ hess (pot D χ τ) w p p := by
  have hτ := H.bounds.τ_pos
  have hL : (0 : ℝ) < g.L := by exact_mod_cast H.L_pos
  have hZ := Z_nonneg H
  rw [hess_pot H.bounds]
  have hq : c / (g.L : ℝ) ^ 2 * ∑ x, ‖p x‖ ^ 2 ≤
      hess (quadForm (g.A D.φ D.K)) (D.frameL w) (D.frameL p) (D.frameL p) := by
    have h := CompactMinimumComparison.vector_coercivity (g.A D.φ D.K) H.coer
      (fun x => D.T.e x (p x))
    simp only [D.T.norm_e] at h
    refine h.trans_eq ?_
    rw [CompactMinimumComparison.bilinear_site_sum
      (hess (quadForm (g.A D.φ D.K)) (D.frameL w)) (D.frameL p) (D.frameL p)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hess_quadForm (g.A D.φ D.K) (Data.A_symm H.bounds), D.frameL_apply, D.frameL_apply]
  have hr : -(τ * (Z * S0)) * ∑ x, ‖p x‖ ^ 2 ≤
      hess (fun w => D.F (cutSites χ τ w)) w p p := by
    rw [CompactMinimumComparison.bilinear_site_sum
      (hess (fun w => D.F (cutSites χ τ w)) w) p p]
    have h1 := CompactMinimumComparison.sum_pair_le_sq (fun x y => τ * (Z * E x y))
      (τ * (Z * S0)) (fun x y => mul_nonneg hτ.le (mul_nonneg hZ (H.E_nonneg x y)))
      (fun x => by
        rw [← mul_sum, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.row x) hZ) hτ.le)
      (fun y => by
        rw [← mul_sum, ← mul_sum]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hZ) hτ.le
        exact (sum_congr rfl fun x _ => H.E_symm x y).trans_le (H.row y))
      (fun x => ‖p x‖)
    rw [neg_mul]
    refine (neg_le_neg h1).trans ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_neg_distrib]
    exact sum_le_sum fun y _ => neg_le_of_abs_le (abs_hess_remainder_le H w x y (p x) (p y))
  refine le_trans ?_ (add_le_add hr hq)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => sq_nonneg _)
  have h1 : cstar / (g.L : ℝ) ^ 2 ≤ c / (2 * (g.L : ℝ) ^ 2) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right H.cstar_c (sq_nonneg _)
  have h2 : c / (g.L : ℝ) ^ 2 = c / (2 * (g.L : ℝ) ^ 2) + c / (2 * (g.L : ℝ) ^ 2) := by
    field_simp
    ring
  linarith [H.small_low]

/-- Convexity, weighted range of the second derivative, and polynomial jets. -/
theorem potential_bounds (H : RangeData D χ τ C Km K0 R1 Ch Γ ξ c B a cstar E Mc Kc S0 S2 Z)
    {W : EuclidCoords g.X d → ℝ} (hW : W = fun z => pot D χ τ (siteL g.X d z)) :
    EuclidPotential W (cstar / (g.L : ℝ) ^ 2) ∧ ConditionalRange cstar (B + 1) W := by
  have hτ := H.bounds.τ_pos
  have hL : (0 : ℝ) < g.L := by exact_mod_cast H.L_pos
  have hZ := Z_nonneg H
  have htop : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hpot : ContDiff ℝ 2 (pot D χ τ) := (contDiff_pot H.bounds).of_le htop
  have hW2 : ContDiff ℝ 2 W := by
    rw [hW]
    exact hpot.comp (siteL g.X d).contDiff
  have hhess (z p q : EuclidCoords g.X d) : hess W z p q =
      hess (pot D χ τ) (siteL g.X d z) (siteL g.X d p) (siteL g.X d q) := by
    rw [hW]
    exact hess_comp_clm (f := pot D χ τ) (siteL g.X d) (u := z) hpot.contDiffAt p q
  have heu (z : EuclidCoords g.X d) (a' b : EuclidCoord g.X d) :
      euclidHess W z a' b = hess W z (Pi.single b 1) (Pi.single a' 1) :=
    (hess_eq_fderiv hW2.contDiffAt _ _).symm
  set Hk : g.X → g.X → ℝ := fun x y => |g.A D.φ D.K x y| + τ * (Z * E x y) with hHk
  have hHk0 (x y : g.X) : 0 ≤ Hk x y :=
    add_nonneg (abs_nonneg _) (mul_nonneg hτ.le (mul_nonneg hZ (H.E_nonneg x y)))
  have hHks (x y : g.X) : Hk x y = Hk y x := by
    simp only [hHk]
    rw [Data.A_symm H.bounds x y, H.E_symm x y]
  have hsite (w : g.X → Amb d) (x y : g.X) (a' b : Amb d) :
      |hess (pot D χ τ) w (Pi.single x a') (Pi.single y b)| ≤ Hk x y * ‖a'‖ * ‖b‖ := by
    rw [hess_pot H.bounds, hess_quad_site H.bounds, hHk]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_hess_remainder_le H w x y a' b
    have h2 : |g.A D.φ D.K x y * ⟪D.T.e x a', D.T.e y b⟫| ≤
        |g.A D.φ D.K x y| * ‖a'‖ * ‖b‖ := by
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans_eq ?_
      rw [D.T.norm_e, D.T.norm_e]
    refine (add_le_add h1 h2).trans_eq ?_
    ring
  have hrange (z : EuclidCoords g.X d) (x y : g.X) (v w : Amb d) :
      |∑ i, ∑ j, v i * euclidHess W z (x, i) (y, j) * w j| ≤ Hk x y * ‖v‖ * ‖w‖ := by
    have h : ∑ i, ∑ j, v i * euclidHess W z (x, i) (y, j) * w j =
        hess W z (embed y w) (embed x v) := by
      simp only [embed, map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, heu,
        mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [h, hhess, siteL_embed, siteL_embed]
    refine (hsite _ y x w v).trans_eq ?_
    rw [hHks y x]
    ring
  have hent (z : EuclidCoords g.X d) (a' b : EuclidCoord g.X d) :
      |euclidHess W z a' b| ≤ ∑ x, ∑ y, Hk x y := by
    obtain ⟨x, i⟩ := a'
    obtain ⟨y, j⟩ := b
    have h := hrange z x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have h1 : ∑ i', ∑ j', (EuclideanSpace.single i (1 : ℝ) : Amb d) i' *
        euclidHess W z (x, i') (y, j') * (EuclideanSpace.single j (1 : ℝ) : Amb d) j' =
          euclidHess W z (x, i) (y, j) := by
      simp [PiLp.single_apply, sum_ite_eq']
    rw [h1, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one] at h
    refine h.trans ?_
    exact (single_le_sum (f := fun y => Hk x y) (fun y _ => hHk0 x y) (mem_univ y)).trans
      (single_le_sum (f := fun x => ∑ y, Hk x y)
        (fun x _ => sum_nonneg fun y _ => hHk0 x y) (mem_univ x))
  have hlow (z v : EuclidCoords g.X d) : cstar / (g.L : ℝ) ^ 2 * (∑ a', v a' ^ 2) ≤
      ∑ a', ∑ b, v a' * euclidHess W z a' b * v b := by
    have h : ∑ a', ∑ b, v a' * euclidHess W z a' b * v b = hess W z v v := by
      have hv : ∑ a', v a' • Pi.single a' (1 : ℝ) = v := by
        conv_rhs => rw [← Finset.univ_sum_single v]
        exact sum_congr rfl fun a' _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      conv_rhs => rw [← hv]
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, heu, mul_sum]
      refine sum_congr rfl fun a' _ => sum_congr rfl fun b _ => by ring
    rw [h, hhess, ← sum_norm_site]
    exact lower_pot H _ _
  refine ⟨⟨div_pos H.cstar_pos (pow_pos hL 2), ?_, hlow, _, hent⟩,
    Hk, fun x y => ⟨hHk0 x y, hHks x y⟩, hrange, fun x => ?_⟩
  · rw [hW]
    exact jets_pot H.bounds
  have hA : ∑ y, |g.A D.φ D.K x y| * (siteDist x y : ℝ) ^ 2 *
      Real.exp (cstar * siteDist x y / g.L) ≤ B := by
    refine (sum_le_sum fun y _ => ?_).trans (H.moment x)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right H.cstar_a (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hR : ∑ y, τ * (Z * E x y) * (siteDist x y : ℝ) ^ 2 *
      Real.exp (cstar * siteDist x y / g.L) ≤ τ * (Z * S2) := by
    have h : ∑ y, τ * (Z * E x y) * (siteDist x y : ℝ) ^ 2 *
        Real.exp (cstar * siteDist x y / g.L) = τ * (Z * ∑ y, E x y *
          (siteDist x y : ℝ) ^ 2 * Real.exp (cstar * siteDist x y / g.L)) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [h]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.weight x) hZ) hτ.le
  simp only [hHk, add_mul, sum_add_distrib]
  exact add_le_add hA (hR.trans H.small_range)

end SigmaModel.CentreDiskExtension
