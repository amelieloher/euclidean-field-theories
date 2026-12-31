module

public import SigmaModel.Proofs.Hist.RegularFactor.Kernel
public import SigmaModel.Proofs.Cal.CancelRecursion.Geometry
import SigmaModel.Proofs.Cal.CancelRecursion.Integral
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# The residual average on one grid step, for `CalCancelRecursion`
The unpinned and the pinned residual averages of P2:L4898–4922 as one weighted average over the
whole product, with the free blocks `B` (all blocks in the unpinned case).
-/

public section

open MeasureTheory Set
open scoped Topology

namespace SigmaModel.CalCancelRecursion

open Compact Hist CompactMinimumTools HistoryRegularIntegral

variable {g : Grid} {n : ℕ}

/-- What is used of the data of a step, apart from the fields of `RegularData`. -/
structure Good (A : RegularData g n) : Prop where
  n_pos : 0 < n
  radius : A.ρ = 2 * A.t.τ
  legal : g.Legal
  regular : g.remainder = 0
  ten : 10 ≤ g.L
  bump : IsBump A.φ
  Z_pos : ∀ q V, q ∈ chart A.t.τ → 0 < A.Z (q, V)
  U_rot : ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart A.t.τ, A.U (rotConfig a q) = A.U q
  S_rot : ∀ V ∈ chart (4 * A.t.τ), ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
    A.S (rotConfig a V) = rotConfig a (A.S V)
  Z_rot : ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q V, q ∈ chart A.t.τ →
    A.Z (rotConfig a q, rotConfig a V) = A.Z (q, V)
  U_tr : ∀ a : g.Y, ∀ q ∈ chart A.t.τ, A.U (fun x => q (x + shift g a)) = A.U q
  S_tr : ∀ a : g.Y, ∀ V ∈ chart (4 * A.t.τ), ∀ x,
    A.S (fun Y => V (Y + a)) x = A.S V (x + shift g a)
  Z_tr : ∀ a : g.Y, ∀ q V, q ∈ chart A.t.τ →
    A.Z (fun x => q (x + shift g a), fun Y => V (Y + a)) = A.Z (q, V)

/-- The fine field with the blocks outside `B` fixed at the centres. -/
@[expose] def merge (A : RegularData g n) (B : Finset g.Y) (V : Config g.Y n)
    (q : Config g.X n) : Config g.X n :=
  fun x => if g.index x ∈ B then q x else A.S V x

/-- The regular density with its chart. -/
@[expose] noncomputable def dens (A : RegularData g n) (V : Config g.Y n) (q : Config g.X n) : ℝ :=
  (chart A.t.τ).indicator
    (fun q => g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V) q

@[expose] noncomputable def wt (A : RegularData g n) (B : Finset g.Y) (V : Config g.Y n)
    (q : Config g.X n) : ℝ :=
  dens A V (merge A B V q)

@[expose] noncomputable def mass (A : RegularData g n) (B : Finset g.Y) (V : Config g.Y n) : ℝ :=
  ∫ q, wt A B V q ∂productUnif g.X n

/-- The normalized average with the blocks outside `B` fixed. -/
@[expose] noncomputable def avg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : RegularData g n) (B : Finset g.Y) (V : Config g.Y n) (G : Config g.X n → F) : F :=
  (mass A B V)⁻¹ • ∫ q, wt A B V q • G (merge A B V q) ∂productUnif g.X n

theorem merge_univ (A : RegularData g n) (V : Config g.Y n) (q : Config g.X n) :
    merge A Finset.univ V q = q := by
  funext x
  simp [merge]

/-! ### The ambient kernel -/

private noncomputable def mergeAmb (A : RegularData g n) (B : Finset g.Y)
    (p : Coarse g n × Fine g n) : Fine g n :=
  fun x => if g.index x ∈ B then p.2 x
    else normalizedExtension (fun V y => (A.S V y : Amb n)) p.1 x

private noncomputable def K (A : RegularData g n) (B : Finset g.Y)
    (p : Coarse g n × Fine g n) : ℝ :=
  A.kernel (p.1, mergeAmb A B p)

private def amb (q : Config g.X n) : Fine g n := fun x => (q x : Amb n)

private theorem amb_cont : Continuous (amb (g := g) (n := n)) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

private theorem amb_mem (q : Config g.X n) :
    amb q ∈ ambientChart (univ : Set (Config g.X n)) :=
  chart_ambient_coe _ (mem_univ q)

private theorem open_coarse (A : RegularData g n) :
    IsOpen (ambientChart (chart (R := g.coarse) (n := n) A.ρ)) :=
  isOpen_ambientChart (isOpen_chart _)

private theorem open_fine : IsOpen (ambientChart (univ : Set (Config g.X n))) :=
  isOpen_ambientChart isOpen_univ

private theorem K_smooth (A : RegularData g n) (B : Finset g.Y) :
    ContDiffOn ℝ 1 (K A B)
      (ambientChart (chart A.ρ) ×ˢ ambientChart (univ : Set (Config g.X n))) := by
  have hm : ContDiffOn ℝ 1 (mergeAmb A B)
      (ambientChart (chart A.ρ) ×ˢ ambientChart (univ : Set (Config g.X n))) := by
    rw [contDiffOn_pi]
    intro x
    by_cases hx : g.index x ∈ B
    · simp only [mergeAmb, hx, ite_true]
      exact ((contDiff_apply ℝ (Amb n) x).comp contDiff_snd).contDiffOn
    · simp only [mergeAmb, hx, ite_false]
      have hS := (A.smoothS.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : _)))
      exact (contDiff_apply ℝ (Amb n) x).comp_contDiffOn
        (hS.comp contDiff_fst.contDiffOn fun p hp => hp.1)
  have h := (A.kernel_smooth.of_le
    (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : _)))
  refine h.comp (contDiff_fst.contDiffOn.prodMk hm) fun p hp => ⟨hp.1, ?_⟩
  have hne : ∀ x, mergeAmb A B p x ≠ 0 := by
    intro x
    unfold mergeAmb
    split
    · exact hp.2.choose x
    · rw [normalizedExtension_apply _ _ hp.1.choose]
      exact spin_ne_zero _
  exact ⟨hne, mem_univ _⟩

private theorem K_spin (A : RegularData g n) (B : Finset g.Y) (v : Coarse g n)
    (hv : ∀ Y, v Y ≠ 0) (q : Config g.X n) :
    K A B (v, amb q) = wt A B (fun Y => unitSpin (v Y) (hv Y)) q := by
  have he : mergeAmb A B (v, amb q) =
      fun x => (merge A B (fun Y => unitSpin (v Y) (hv Y)) q x : Amb n) := by
    funext x
    unfold mergeAmb merge amb
    split
    · rfl
    · rw [normalizedExtension_apply _ _ hv]
  unfold K wt dens
  rw [he, A.kernel_spin v hv]

private theorem K_coe (A : RegularData g n) (B : Finset g.Y) (V : Config g.Y n)
    (q : Config g.X n) : K A B (fun Y => (V Y : Amb n), amb q) = wt A B V q := by
  rw [K_spin A B _ (fun Y => spin_ne_zero (V Y))]
  congr 1
  funext Y
  exact Subtype.ext (hat_coe (V Y))

private theorem coe_mem (A : RegularData g n) {V : Config g.Y n} (hV : V ∈ chart A.ρ) :
    (fun Y => (V Y : Amb n)) ∈ ambientChart (chart A.ρ) :=
  chart_ambient_coe _ hV

/-! ### Positivity -/

theorem wt_cont {A : RegularData g n} (B : Finset g.Y) {V : Config g.Y n} (hV : V ∈ chart A.ρ) :
    Continuous (wt A B V) := by
  have h : Continuous (fun q : Config g.X n => K A B (fun Y => (V Y : Amb n), amb q)) :=
    continuousOn_univ.mp ((K_smooth A B).continuousOn.comp
      (continuous_const.prodMk amb_cont).continuousOn fun q _ => ⟨coe_mem A hV, amb_mem q⟩)
  simpa only [K_coe] using h

theorem xi_nonneg (t : Tests) (r : ℝ) : 0 ≤ t.ξ r := by
  unfold Tests.ξ
  split <;> positivity

theorem sigma_pos {t : Tests} (ht : t.Valid) : 0 < t.σ := by
  unfold Tests.Valid at ht
  exact ht.2.2.2.2.2.2.2.2.2.2.1

theorem xi_zero {t : Tests} (ht : t.Valid) : t.ξ 0 = 1 := by
  have hσ := sigma_pos ht
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -⟩ := ht
  have h1 : 0 < t.σ ^ 2 := pow_pos hσ 2
  have h2 : (0 : ℝ) ^ 2 / 2 < 2 * t.σ ^ 2 := by linarith
  rw [Tests.ξ, ite_eq_left h2, hw _ (by linarith), neg_zero, Real.exp_zero]

theorem dens_nonneg {A : RegularData g n} (h : Good A) (V : Config g.Y n) (q : Config g.X n) :
    0 ≤ dens A V q := by
  refine indicator_nonneg (fun q hq => ?_) q
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (h.Z_pos q V hq).le)
    (Finset.prod_nonneg fun _ _ => xi_nonneg _ _)

theorem wt_nonneg {A : RegularData g n} (h : Good A) (B : Finset g.Y) (V : Config g.Y n)
    (q : Config g.X n) : 0 ≤ wt A B V q :=
  dens_nonneg h V _

theorem merge_centre (A : RegularData g n) (B : Finset g.Y) (V : Config g.Y n) :
    merge A B V (A.S V) = A.S V := by
  funext x
  simp [merge]

theorem centre_mem (A : RegularData g n) {V : Config g.Y n} (hV : V ∈ chart A.ρ) :
    A.S V ∈ chart A.t.τ := by
  have hσ := sigma_pos A.valid
  exact fun e => ((A.residual V hV (A.S V) fun x => by
    simp [residualChord, hσ.le]).1 e).trans A.margin

private theorem wt_centre_pos {A : RegularData g n} (h : Good A) (B : Finset g.Y)
    {V : Config g.Y n} (hV : V ∈ chart A.ρ) : 0 < wt A B V (A.S V) := by
  have hc := centre_mem A hV
  rw [wt, merge_centre, dens, indicator_of_mem hc]
  refine mul_pos (mul_pos (Real.exp_pos _) (h.Z_pos _ _ hc))
    (Finset.prod_pos fun x _ => ?_)
  have h0 : residualChord (A.S V) (A.S V) x = 0 := by simp [residualChord]
  rw [h0, xi_zero A.valid]
  exact one_pos

theorem integrable_cont {A : RegularData g n} (h : Good A) {F : Type*} [NormedAddCommGroup F]
    {f : Config g.X n → F} (hf : Continuous f) : Integrable f (productUnif g.X n) := by
  have := isProbabilityMeasure_sphUnif h.n_pos
  have : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mass_pos {A : RegularData g n} (h : Good A) (B : Finset g.Y) {V : Config g.Y n}
    (hV : V ∈ chart A.ρ) : 0 < mass A B V := by
  have hc := wt_cont B hV
  have hs : A.S V ∈ (productUnif g.X n).support := by
    rw [(Bg.SphereUniformSupport.proof n h.n_pos).2 (ι := g.X)]
    exact mem_univ _
  have hl := (Measure.mem_support_iff_forall (A.S V)).mp hs {q | 0 < wt A B V q}
    ((isOpen_lt continuous_const hc).mem_nhds (wt_centre_pos h B hV))
  exact (integral_pos_iff_support_of_nonneg (wt_nonneg h B V) (integrable_cont h hc)).mpr
    (hl.trans_le (measure_mono fun _ hq => ne_of_gt hq))

/-! ### The average -/

section Avg

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : RegularData g n} (h : Good A) (B : Finset g.Y) {V : Config g.Y n} (hV : V ∈ chart A.ρ)
include h hV

theorem norm_avg_le {G : Config g.X n → F} {C : ℝ} (hC : ∀ q, ‖G q‖ ≤ C) :
    ‖avg A B V G‖ ≤ C := by
  have hm := mass_pos h B hV
  have hle : ‖∫ q, wt A B V q • G (merge A B V q) ∂productUnif g.X n‖ ≤
      ∫ q, wt A B V q * C ∂productUnif g.X n := by
    refine norm_integral_le_of_norm_le (integrable_cont h ((wt_cont B hV).mul continuous_const))
      (ae_of_all _ fun q => ?_)
    rw [norm_smul, Real.norm_of_nonneg (wt_nonneg h B V q)]
    exact mul_le_mul_of_nonneg_left (hC _) (wt_nonneg h B V q)
  rw [integral_mul_const] at hle
  rw [avg, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm]
  exact hle

theorem integrable_wt_smul {G : Config g.X n → F} (hG : StronglyMeasurable G) {C : ℝ}
    (hC : ∀ q, ‖G q‖ ≤ C) (hm : Measurable (merge A B V)) :
    Integrable (fun q => wt A B V q • G (merge A B V q)) (productUnif g.X n) := by
  refine (integrable_cont h ((wt_cont B hV).mul (continuous_const (y := C)))).mono'
    ((wt_cont B hV).aestronglyMeasurable.smul (hG.comp_measurable hm).aestronglyMeasurable)
    (ae_of_all _ fun q => ?_)
  rw [norm_smul, Real.norm_of_nonneg (wt_nonneg h B V q)]
  exact mul_le_mul_of_nonneg_left (hC _) (wt_nonneg h B V q)

theorem avg_map [CompleteSpace F] (T : F →L[ℝ] F) {G : Config g.X n → F}
    (hG : StronglyMeasurable G) {C : ℝ} (hC : ∀ q, ‖G q‖ ≤ C)
    (hm : Measurable (merge A B V)) :
    avg A B V (fun q => T (G q)) = T (avg A B V G) := by
  unfold avg
  rw [map_smul, ← T.integral_comp_comm (integrable_wt_smul h B hV hG hC hm)]
  simp only [map_smul]

theorem avg_mem [CompleteSpace F] (S : Submodule ℝ F) (P : F →L[ℝ] F)
    (hP : ∀ x, x ∈ S ↔ P x = x) {G : Config g.X n → F} (hG : StronglyMeasurable G) {C : ℝ}
    (hC : ∀ q, ‖G q‖ ≤ C) (hm : Measurable (merge A B V)) (hmem : ∀ q, G q ∈ S) :
    avg A B V G ∈ S := by
  rw [hP, ← avg_map h B hV P hG hC hm]
  congr 1
  funext q
  exact (hP _).1 (hmem q)

end Avg

theorem measurable_merge (A : RegularData g n) (B : Finset g.Y) (V : Config g.Y n) :
    Measurable (merge A B V) := by
  refine Measurable.of_eval fun x => ?_
  unfold merge
  split
  · exact measurable_pi_apply x
  · exact measurable_const

/-- The average of a test which does not see the fixed blocks is `C¹` in the ambient coarse
field. -/
theorem avg_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : RegularData g n} (h : Good A) (B : Finset g.Y) {G : Config g.X n → F}
    (hG : StronglyMeasurable G) {C : ℝ} (hC : ∀ q, ‖G q‖ ≤ C)
    (hfix : ∀ V q, G (merge A B V q) = G q) :
    ContDiffOn ℝ 1 (normalizedExtension fun V => avg A B V G) (ambientChart (chart A.ρ)) := by
  have := isProbabilityMeasure_sphUnif h.n_pos
  have : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  have hpos : ∀ v ∈ ambientChart (chart (R := g.coarse) (n := n) A.ρ),
      ∫ q, K A B (v, amb q) ∂productUnif g.X n ≠ 0 := by
    intro v hv
    simp only [K_spin A B v hv.choose]
    exact (mass_pos h B hv.choose_spec).ne'
  have hs := contDiffOn_one_normalized_integral (productUnif g.X n) (open_coarse A)
    open_fine (K_smooth A B) amb_cont amb_mem hG.aestronglyMeasurable hC hpos
  refine hs.congr fun v hv => ?_
  rw [normalizedExtension_apply _ _ hv.choose]
  simp only [K_spin A B v hv.choose, avg, mass, hfix]

/-- `avg_smooth` after a relabelling `r` of the coarse sites which lands in the chart. -/
theorem avg_comp_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : RegularData g n} (h : Good A) (B : Finset g.Y) {G : Config g.X n → F}
    (hG : StronglyMeasurable G) {C : ℝ} (hC : ∀ q, ‖G q‖ ≤ C)
    (hfix : ∀ V q, G (merge A B V q) = G q) (r : g.Y → g.Y) (U : Set (Config g.Y n))
    (hU : ∀ V ∈ U, (fun z => V (r z)) ∈ chart A.ρ) :
    ContDiffOn ℝ 1 (normalizedExtension fun V : Config g.Y n => avg A B (fun z => V (r z)) G)
      (ambientChart U) := by
  have hr : ContDiff ℝ 1 fun (v : g.Y → Amb n) (z : g.Y) => v (r z) :=
    contDiff_pi.2 fun z => contDiff_apply ℝ (Amb n) (r z)
  have hmap : MapsTo (fun (v : g.Y → Amb n) (z : g.Y) => v (r z)) (ambientChart U)
      (ambientChart (chart A.ρ)) := by
    rintro v ⟨hv, hvU⟩
    have h1 := hU (fun x => unitSpin (v x) (hv x)) hvU
    exact ⟨fun z => hv (r z), h1⟩
  refine ((avg_smooth h B hG hC hfix).comp hr.contDiffOn hmap).congr fun v hv => ?_
  rw [Function.comp_apply, normalizedExtension_apply _ _ hv.choose,
    normalizedExtension_apply _ _ fun z => hv.choose (r z)]

/-! ### Covariance -/

/-- The average is carried along a measure preserving change of the fine field. -/
private theorem avg_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : RegularData g n) (B B' : Finset g.Y) (V V' : Config g.Y n)
    (T : Config g.X n ≃ᵐ Config g.X n)
    (hT : MeasurePreserving T (productUnif g.X n) (productUnif g.X n))
    (hwt : ∀ q, wt A B' V' (T q) = wt A B V q)
    (hmerge : ∀ q, merge A B' V' (T q) = T (merge A B V q)) (G : Config g.X n → F) :
    avg A B' V' G = avg A B V (fun q => G (T q)) := by
  have h1 : mass A B' V' = mass A B V := by
    unfold mass
    rw [← hT.integral_comp' (g := wt A B' V')]
    simp only [hwt]
  unfold avg
  rw [h1, ← hT.integral_comp' (g := fun q => wt A B' V' q • G (merge A B' V' q))]
  simp only [hwt, hmerge]

private theorem regularIntegrand_rotate {A : RegularData g n} (h : Good A)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) {V : Config g.Y n} (hV : V ∈ chart (4 * A.t.τ))
    {q : Config g.X n} (hq : q ∈ chart A.t.τ) :
    g.regularIntegrand A.φ A.t A.b A.U A.S A.Z (rotConfig a q) (rotConfig a V) =
      g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V := by
  have hres : ∀ x, residualChord (rotConfig a q) (rotConfig a (A.S V)) x =
      residualChord q (A.S V) x := fun x => by
    simp only [residualChord, rotConfig, rotSpin]
    rw [← map_sub, a.norm_map]
  have hmean : ∀ Y, g.mean A.φ (rotConfig a q) Y = a (g.mean A.φ q Y) := fun Y => by
    simp only [Grid.mean, map_sum, map_smul]
    rfl
  have hnoise : ∀ Y, g.noiseChord A.φ (rotConfig a q) (rotConfig a V) Y =
      g.noiseChord A.φ q V Y := fun Y => by
    have he : hat (a (g.mean A.φ q Y)) = a (hat (g.mean A.φ q Y)) := by
      simp [hat, a.norm_map, map_smul]
    change ‖a (V Y : Amb n) - hat (g.mean A.φ (rotConfig a q) Y)‖ = _
    rw [hmean, he, ← map_sub, a.norm_map]
    rfl
  unfold Grid.regularIntegrand Grid.Wzero Tests.Dres
  rw [h.U_rot a q hq, h.S_rot V hV a, h.Z_rot a q V hq]
  simp only [hres, hnoise]

theorem rot_mem_chart {R : ℕ} {a : Amb n ≃ₗᵢ[ℝ] Amb n} {τ : ℝ} {q : Config (Site R R) n} :
    rotConfig a q ∈ chart τ ↔ q ∈ chart τ := by
  have hc : ∀ e, chord (rotConfig a q) e = chord q e := fun e => by
    simp only [chord, rotConfig, rotSpin]
    rw [← map_sub, a.norm_map]
  simp only [chart, mem_ofPred_eq, hc]

private noncomputable def rotEquiv (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Config g.X n ≃ᵐ Config g.X n :=
  MeasurableEquiv.piCongrRight fun _ =>
    { toFun := rotSpin a
      invFun := rotSpin a.symm
      left_inv := fun q => Subtype.ext (a.symm_apply_apply q.1)
      right_inv := fun q => Subtype.ext (a.apply_symm_apply q.1)
      measurable_toFun :=
        ((a.continuous.comp continuous_subtype_val).subtype_mk _).measurable
      measurable_invFun :=
        ((a.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable }

theorem avg_rot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : RegularData g n} (h : Good A) (B : Finset g.Y) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    {V : Config g.Y n} (hV : V ∈ chart A.ρ) (G : Config g.X n → F) :
    avg A B (rotConfig a V) G = avg A B V (fun q => G (rotConfig a q)) := by
  have := isProbabilityMeasure_sphUnif h.n_pos
  have hτ : 0 < A.t.τ := by
    have := A.valid
    unfold Tests.Valid at this
    exact this.2.2.2.2.1
  have hV4 : V ∈ chart (4 * A.t.τ) := fun e =>
    (hV e).trans_le (by rw [h.radius]; linarith)
  have hmp : MeasurePreserving (rotEquiv (g := g) a) (productUnif g.X n) (productUnif g.X n) :=
    measurePreserving_pi _ _ fun _ => Bg.SphereUniform.proof n a
  have hmerge : ∀ q, merge A B (rotConfig a V) (rotConfig a q) =
      rotConfig a (merge A B V q) := by
    intro q
    funext x
    simp only [merge, h.S_rot V hV4 a, rotConfig]
    split <;> rfl
  refine avg_change A B B V (rotConfig a V) (rotEquiv a) hmp (fun q => ?_) hmerge G
  change dens A (rotConfig a V) (merge A B (rotConfig a V) (rotConfig a q)) = _
  rw [hmerge]
  unfold wt dens
  by_cases hq : merge A B V q ∈ chart A.t.τ
  · rw [indicator_of_mem (rot_mem_chart.2 hq), indicator_of_mem hq,
      regularIntegrand_rotate h a hV4 hq]
  · rw [indicator_of_notMem (mt rot_mem_chart.1 hq), indicator_of_notMem hq]

private theorem mean_translate {A : RegularData g n} (h : Good A) (c : g.Y) (q : Config g.X n)
    (Y : g.Y) : g.mean A.φ (fun x => q (x + shift g c)) Y = g.mean A.φ q (Y + c) := by
  unfold Grid.mean
  refine Fintype.sum_equiv (Equiv.addRight (shift g c)) _ _ fun x => ?_
  rw [Equiv.coe_addRight, Q_add A.φ h.legal h.regular]

private theorem regularIntegrand_translate {A : RegularData g n} (h : Good A) (c : g.Y)
    {V : Config g.Y n} (hV : V ∈ chart (4 * A.t.τ)) {q : Config g.X n} (hq : q ∈ chart A.t.τ) :
    g.regularIntegrand A.φ A.t A.b A.U A.S A.Z (fun x => q (x + shift g c))
        (fun Y => V (Y + c)) =
      g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V := by
  have hS : A.S (fun Y => V (Y + c)) = fun x => A.S V (x + shift g c) :=
    funext (h.S_tr c V hV)
  have hW : g.Wzero A.φ (fun x => q (x + shift g c)) (fun Y => V (Y + c)) =
      g.Wzero A.φ q V := by
    unfold Grid.Wzero
    refine Fintype.sum_equiv (Equiv.addRight c) _ _ fun Y => ?_
    simp only [Grid.noiseChord, mean_translate h, Equiv.coe_addRight]
  have hD : A.t.Dres (fun x => q (x + shift g c)) (fun x => A.S V (x + shift g c)) =
      A.t.Dres q (A.S V) := by
    unfold Tests.Dres
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (shift g c)) _ _ fun x => rfl
  have hP : ∏ x, A.t.ξ (residualChord (fun x => q (x + shift g c))
        (fun x => A.S V (x + shift g c)) x) = ∏ x, A.t.ξ (residualChord q (A.S V) x) :=
    Fintype.prod_equiv (Equiv.addRight (shift g c)) _ _ fun x => rfl
  unfold Grid.regularIntegrand
  rw [h.U_tr c q hq, hS, h.Z_tr c q V hq, hW, hD, hP]

private noncomputable def trEquiv (c : g.Y) : Config g.X n ≃ᵐ Config g.X n :=
  (MeasurableEquiv.piCongrLeft (fun _ : g.X => Sph n) (Equiv.addRight (shift g c))).symm

private theorem trEquiv_apply (c : g.Y) (q : Config g.X n) :
    trEquiv c q = fun x => q (x + shift g c) := rfl

private theorem chart_translate_iff {R : ℕ} {τ : ℝ} (q : Config (Site R R) n) (c : Site R R) :
    (fun x => q (x + c)) ∈ chart τ ↔ q ∈ chart τ := by
  refine ⟨fun hq => ?_, fun hq => chart_translate hq c⟩
  have := chart_translate hq (-c)
  simpa only [neg_add_cancel_right] using this

theorem avg_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : RegularData g n} (h : Good A) (B : Finset g.Y) (c : g.Y)
    {V : Config g.Y n} (hV : V ∈ chart A.ρ) (G : Config g.X n → F) :
    avg A (Finset.univ.filter fun Y => Y + c ∈ B) (fun Y => V (Y + c)) G =
      avg A B V (fun q => G fun x => q (x + shift g c)) := by
  have := isProbabilityMeasure_sphUnif h.n_pos
  have hτ : 0 < A.t.τ := by
    have := A.valid
    unfold Tests.Valid at this
    exact this.2.2.2.2.1
  have hV4 : V ∈ chart (4 * A.t.τ) := fun e =>
    (hV e).trans_le (by rw [h.radius]; linarith)
  have hmp : MeasurePreserving (trEquiv (g := g) (n := n) c) (productUnif g.X n)
      (productUnif g.X n) :=
    (measurePreserving_piCongrLeft (fun _ : g.X => sphUnif n)
      (Equiv.addRight (shift g c))).symm _
  have hmerge : ∀ q : Config g.X n,
      merge A (Finset.univ.filter fun Y => Y + c ∈ B) (fun Y => V (Y + c))
        (fun x => q (x + shift g c)) = fun x => merge A B V q (x + shift g c) := by
    intro q
    funext x
    unfold merge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      index_add h.legal h.regular, h.S_tr c V hV4]
  refine avg_change A B _ V _ (trEquiv c) hmp (fun q => ?_) (fun q => ?_) G
  · rw [trEquiv_apply]
    unfold wt
    rw [hmerge]
    unfold dens
    by_cases hq : merge A B V q ∈ chart A.t.τ
    · rw [indicator_of_mem ((chart_translate_iff _ _).2 hq), indicator_of_mem hq,
        regularIntegrand_translate h c hV4 hq]
    · rw [indicator_of_notMem (mt (chart_translate_iff _ _).1 hq), indicator_of_notMem hq]
  · rw [trEquiv_apply, hmerge]
    rfl

end SigmaModel.CalCancelRecursion
