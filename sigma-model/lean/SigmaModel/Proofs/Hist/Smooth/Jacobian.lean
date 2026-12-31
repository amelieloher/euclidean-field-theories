module

public import SigmaModel.Proofs.Hist.Smooth.Jets
public import SigmaModel.Defs.Moves.Rules
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Jets of the area Jacobian of a local map, x.hist.stepdata/smooth (P2:L1714–1724, L1760)

A smooth map of spin configurations which changes only the sites of a finite set `M` has
a smooth area Jacobian, and the jets of the Jacobian are bounded by constants which depend on
the number of components, the order, a bound for `|M|` and a bound for the jets of the map,
but not on the number of sites. The Jacobian is the determinant of the block of the
derivative of the radial lift at the sites of `M`.
-/

public section

open scoped Matrix
open SigmaModel.Compact

namespace SigmaModel.HistoryRuleSmooth

variable {Z : Type} [Fintype Z] {n : ℕ} (G : Config Z n → Config Z n)

/-- The radial projection of every spin. -/
private noncomputable def hats (v : Z → Amb n) : Z → Amb n := fun z => hat (v z)

omit [Fintype Z] in
private theorem radialMap_apply (v : Z → Amb n) (z : Z) :
    radialMap G v z = ‖v z‖ • normalizedExtension (fun q z => (G q z : Amb n)) v z := by
  unfold radialMap normalizedExtension
  split_ifs <;> rfl

omit [Fintype Z] in
private theorem mem_chart_iff (v : Z → Amb n) :
    v ∈ ambientChart (Set.univ : Set (Config Z n)) ↔ ∀ z, v z ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

private theorem norm_hat {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

omit [Fintype Z] in
private theorem radialMap_fixed {v : Z → Amb n} (hv : ∀ z, v z ≠ 0) (z : Z)
    (hz : ∀ q, G q z = q z) : radialMap G v z = v z := by
  unfold radialMap normalizedExtension
  simp only [dite_eq_left hv, hz]
  change ‖v z‖ • (‖v z‖⁻¹ • v z) = v z
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hv z)), one_smul]

/-- One coordinate of the radial lift. -/
private noncomputable def coord (z : Z) (k : Fin n) (v : Z → Amb n) : ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k (radialMap G v z)

omit [Fintype Z] in
private theorem coord_eq (z : Z) (k : Fin n) :
    coord G z k = (EuclideanSpace.proj (𝕜 := ℝ) k) ∘
      fun v => ‖v z‖ • normalizedExtension (fun q z => (G q z : Amb n)) v z := by
  funext v
  simp only [coord, Function.comp_apply, radialMap_apply]

private theorem contDiffOn_norm_apply (z : Z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v : Z → Amb n => ‖v z‖)
      (ambientChart (Set.univ : Set (Config Z n))) :=
  (ContinuousLinearMap.proj z : (Z → Amb n) →L[ℝ] Amb n).contDiff.contDiffOn.norm ℝ
    fun v hv => (mem_chart_iff v).1 hv z

variable (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q z => (G q z : Amb n))
  (ambientChart (Set.univ : Set (Config Z n))))
include hsm

private theorem contDiffOn_radial_apply (z : Z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v => ‖v z‖ • normalizedExtension (fun q z => (G q z : Amb n)) v z)
      (ambientChart (Set.univ : Set (Config Z n))) :=
  (contDiffOn_norm_apply z).smul (contDiffOn_pi.1 hsm z)

/-- The radial lift of a smooth spin map is smooth. -/
theorem contDiffOn_radial :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialMap G) (ambientChart (Set.univ : Set (Config Z n))) := by
  refine contDiffOn_pi.2 fun z => (contDiffOn_radial_apply G hsm z).congr fun v _ => ?_
  exact radialMap_apply G v z

private theorem contDiffOn_coord (z : Z) (k : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coord G z k) (ambientChart (Set.univ : Set (Config Z n))) := by
  rw [coord_eq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
    (contDiffOn_radial_apply G hsm z)

omit hsm

variable [DecidableEq Z] (M : Finset Z)

/-- The coordinate direction of one spin component. -/
private noncomputable def dir (j : Σ _ : Z, Fin n) : Z → Amb n :=
  Pi.single j.1 (EuclideanSpace.single j.2 1)

private theorem norm_dir (j : Σ _ : Z, Fin n) : ‖dir j‖ = 1 := by
  unfold dir
  rw [Pi.norm_single (G := fun _ : Z => Amb n), PiLp.norm_single, norm_one]

/-- The entries of the block of the derivative at the moved sites. -/
private noncomputable def entry (i j : {i : Σ _ : Z, Fin n // i.1 ∈ M}) (w : Z → Amb n) : ℝ :=
  fderiv ℝ (coord G i.1.1 i.1.2) w (dir j.1)

private noncomputable def blockDet (w : Z → Amb n) : ℝ :=
  (Matrix.of fun i j => entry G M i j w).det

include hsm

private theorem contDiffOn_entry (i j : {i : Σ _ : Z, Fin n // i.1 ∈ M}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (entry G M i j) (ambientChart (Set.univ : Set (Config Z n))) :=
  ((contDiffOn_coord G hsm i.1.1 i.1.2).fderiv_of_isOpen isOpen_chart
    (by exact_mod_cast le_refl (⊤ : ℕ∞))).clm_apply contDiffOn_const

private theorem det_fderiv_radial (hfix : ∀ q, ∀ z ∉ M, G q z = q z)
    {w : Z → Amb n} (hw : w ∈ ambientChart (Set.univ : Set (Config Z n))) :
    LinearMap.det (fderiv ℝ (radialMap G) w).toLinearMap = blockDet G M w := by
  have hnhds := (isOpen_chart (X := Z) (n := n)).mem_nhds hw
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hd : DifferentiableAt ℝ (radialMap G) w :=
    ((contDiffOn_radial G hsm).contDiffAt hnhds).differentiableAt htop
  have happly : ∀ z h, fderiv ℝ (radialMap G) w h z =
      fderiv ℝ (fun v => radialMap G v z) w h := by
    intro z h
    have h1 := (hasFDerivAt_pi'.1 hd.hasFDerivAt z).fderiv
    rw [h1]
    rfl
  have hfixed : ∀ z ∉ M, ∀ h, fderiv ℝ (radialMap G) w h z = h z := by
    intro z hz h
    have he : (fun v => radialMap G v z) =ᶠ[nhds w]
        (ContinuousLinearMap.proj z : (Z → Amb n) →L[ℝ] Amb n) := by
      filter_upwards [hnhds] with v hv
      exact radialMap_fixed G ((mem_chart_iff v).1 hv) z fun q => hfix q z hz
    rw [happly, he.fderiv_eq, ContinuousLinearMap.fderiv]
    rfl
  have hentry : ∀ (i : Σ _ : Z, Fin n) (h : Z → Amb n),
      fderiv ℝ (coord G i.1 i.2) w h = fderiv ℝ (radialMap G) w h i.1 i.2 := by
    intro i h
    have h1 : HasFDerivAt (coord G i.1 i.2)
        ((EuclideanSpace.proj (𝕜 := ℝ) i.2).comp
          ((ContinuousLinearMap.proj i.1 : (Z → Amb n) →L[ℝ] Amb n).comp
            (fderiv ℝ (radialMap G) w))) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) i.2).hasFDerivAt.comp w
        (hasFDerivAt_pi'.1 hd.hasFDerivAt i.1)
    rw [h1.fderiv]
    rfl
  set b := Pi.basis fun _ : Z => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  set T := LinearMap.toMatrix b b (fderiv ℝ (radialMap G) w).toLinearMap with hT
  have hTe : ∀ i j, T i j = fderiv ℝ (radialMap G) w (dir j) i.1 i.2 := by
    intro i j
    have hbj : b j = dir j := by
      rw [hb, Pi.basis_apply]
      simp [dir]
    rw [hT, LinearMap.toMatrix_apply, hbj, hb, Pi.basis_repr]
    simp
  rw [← LinearMap.det_toMatrix b, ← hT,
    Matrix.twoBlockTriangular_det T (fun i => i.1 ∈ M)]
  · have h2 : T.toSquareBlockProp (fun i => ¬i.1 ∈ M) = 1 := by
      ext i j
      rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, hTe, hfixed _ i.2,
        Matrix.one_apply]
      obtain ⟨⟨z, k⟩, hi⟩ := i
      obtain ⟨⟨z', k'⟩, hj⟩ := j
      by_cases h : z = z'
      · subst h
        simp [dir]
      · simp [dir, h]
    have h3 : T.toSquareBlockProp (fun i => i.1 ∈ M) =
        Matrix.of fun i j => entry G M i j w := by
      ext i j
      rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.of_apply, hTe, entry, hentry]
    rw [h2, h3, Matrix.det_one, mul_one]
    rfl
  · intro i hi j hj
    have hne : i.1 ≠ j.1 := fun h => hi (h ▸ hj)
    rw [hTe, hfixed _ hi]
    simp [dir, hne]

omit hsm [Fintype Z] [DecidableEq Z] in
private theorem hats_mem {v : Z → Amb n}
    (hv : v ∈ ambientChart (Set.univ : Set (Config Z n))) :
    hats v ∈ ambientChart (Set.univ : Set (Config Z n)) :=
  (mem_chart_iff _).2 fun z => norm_ne_zero_iff.1 (by
    change ‖hat (v z)‖ ≠ 0
    rw [norm_hat ((mem_chart_iff v).1 hv z)]
    exact one_ne_zero)

private theorem extension_areaJac (hfix : ∀ q, ∀ z ∉ M, G q z = q z)
    {v : Z → Amb n} (hv : v ∈ ambientChart (Set.univ : Set (Config Z n))) :
    normalizedExtension (areaJac G) v = |blockDet G M (hats v)| := by
  rw [← det_fderiv_radial G hsm M hfix (hats_mem hv)]
  unfold normalizedExtension
  rw [dite_eq_left ((mem_chart_iff v).1 hv)]
  rfl

variable (hfix : ∀ q, ∀ z ∉ M, G q z = q z) (hpos : ∀ q, 0 < areaJac G q)
include hfix hpos

private theorem blockDet_hats_ne {v : Z → Amb n}
    (hv : v ∈ ambientChart (Set.univ : Set (Config Z n))) :
    blockDet G M (hats v) ≠ 0 := by
  have h := extension_areaJac G hsm M hfix hv
  unfold normalizedExtension at h
  rw [dite_eq_left ((mem_chart_iff v).1 hv)] at h
  exact abs_pos.1 (h ▸ hpos _)

omit hsm hfix hpos [DecidableEq Z] in
private theorem contDiffOn_hats :
    ContDiffOn ℝ (⊤ : ℕ∞) (hats : (Z → Amb n) → Z → Amb n)
      (ambientChart (Set.univ : Set (Config Z n))) := by
  refine contDiffOn_pi.2 fun z => ?_
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun v : Z → Amb n => ‖v z‖⁻¹ • v z) _
  exact ((contDiffOn_norm_apply z).inv fun v hv =>
    norm_ne_zero_iff.2 ((mem_chart_iff v).1 hv z)).smul
    (ContinuousLinearMap.proj z : (Z → Amb n) →L[ℝ] Amb n).contDiff.contDiffOn

omit hfix hpos in
private theorem contDiffOn_blockDet_hats :
    ContDiffOn ℝ (⊤ : ℕ∞) (blockDet G M ∘ hats)
      (ambientChart (Set.univ : Set (Config Z n))) :=
  (contDiffOn_det (contDiffOn_entry G hsm M)).comp contDiffOn_hats fun _ hv => hats_mem hv

/-- The area Jacobian is smooth. -/
theorem contDiffOn_extension_areaJac :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (areaJac G))
      (ambientChart (Set.univ : Set (Config Z n))) :=
  ((contDiffOn_blockDet_hats G hsm M).abs fun _ hv =>
    blockDet_hats_ne G hsm M hfix hpos hv).congr fun _ hv => extension_areaJac G hsm M hfix hv

omit hsm hfix hpos

private theorem norm_iteratedFDeriv_abs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hf : ContinuousAt f x) (hx : f x ≠ 0) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun v => |f v|) x‖ = ‖iteratedFDeriv ℝ m f x‖ := by
  rcases lt_or_gt_of_ne hx with h | h
  · have he : (fun v => |f v|) =ᶠ[nhds x] -f := by
      filter_upwards [hf.eventually (gt_mem_nhds h)] with v hv
      exact abs_of_neg hv
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  · have he : (fun v => |f v|) =ᶠ[nhds x] f := by
      filter_upwards [hf.eventually (lt_mem_nhds h)] with v hv
      exact abs_of_pos hv
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]

private theorem card_moved : Fintype.card {i : Σ _ : Z, Fin n // i.1 ∈ M} = M.card * n := by
  have h : (Finset.univ.filter fun i : Σ _ : Z, Fin n => i.1 ∈ M) =
      M.sigma fun _ => Finset.univ := by
    ext i
    simp
  rw [Fintype.card_subtype, h, Finset.card_sigma]
  simp

/-- **Jets of the area Jacobian**, uniformly in the number of sites (P2:L1714–1724, L1760). -/
theorem exists_areaJac_jet_bound (n m N : ℕ) (D : ℝ) :
    ∃ Φ : ℝ, ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (G : Config Z n → Config Z n)
      (M : Finset Z), M.card ≤ N → (∀ q, ∀ z ∉ M, G q z = q z) → (∀ q, 0 < areaJac G q) →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q z => (G q z : Amb n))
        (ambientChart (Set.univ : Set (Config Z n))) →
      (∀ q : Config Z n, ∀ k ≤ m + 1,
        ‖iteratedFDeriv ℝ k (normalizedExtension fun q z => (G q z : Amb n))
          (fun x => (q x : Amb n))‖ ≤ D) →
      ∀ q : Config Z n,
        ‖iteratedFDeriv ℝ m (normalizedExtension (areaJac G)) (fun x => (q x : Amb n))‖ ≤ Φ := by
  have hsmnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Amb n => ‖y‖) {0}ᶜ :=
    contDiffOn_id.norm ℝ fun _ hy => hy
  have hsmhat : ContDiffOn ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) {0}ᶜ :=
    (hsmnorm.inv fun _ hy => norm_ne_zero_iff.2 hy).smul contDiffOn_id
  obtain ⟨K₁, hK₁, hN₁⟩ := exists_sitewise_jet_bound _ hsmnorm (m + 1)
  obtain ⟨K₂, hK₂, hN₂⟩ := exists_sitewise_jet_bound _ hsmhat m
  set K₃ : ℝ := max 1 (2 ^ (m + 1) * K₁ * |D|) with hK₃
  set Cg : ℝ := ((N * n).factorial : ℝ) * (((N * n : ℕ) : ℝ) + 1) ^ m * K₃ ^ (N * n) with hCg
  refine ⟨(m.factorial : ℝ) * Cg * K₂ ^ m, ?_⟩
  intro Z _ _ G M hM hfix hpos hsm hD q
  set w : Z → Amb n := fun x => (q x : Amb n) with hw
  have hwU : w ∈ ambientChart (Set.univ : Set (Config Z n)) := ambient_mem_chart q
  have hwn : ∀ z, ‖w z‖ = 1 := fun z => norm_eq_of_mem_sphere (q z)
  have hwh : hats w = w := by
    funext z
    change ‖w z‖⁻¹ • w z = w z
    rw [hwn, inv_one, one_smul]
  have ho : IsOpen (ambientChart (Set.univ : Set (Config Z n))) := isOpen_chart
  have hnhds := ho.mem_nhds hwU
  have htop : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    fun k => WithTop.coe_le_coe.2 le_top
  -- the coordinates of the radial lift
  have hcoord : ∀ (z : Z) (k : Fin n), ∀ j ≤ m + 1,
      ‖iteratedFDeriv ℝ j (coord G z k) w‖ ≤ K₃ := by
    intro z k j hj
    have h1 := contDiffOn_radial_apply G hsm z
    rw [coord_eq]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) k).norm_iteratedFDeriv_comp_left
      (h1.contDiffAt hnhds) (htop j)).trans ?_
    have hP : ‖(EuclideanSpace.proj (𝕜 := ℝ) k : Amb n →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        simpa using PiLp.norm_apply_le y k
    refine (mul_le_of_le_one_left (norm_nonneg _) hP).trans ?_
    rw [← iteratedFDerivWithin_of_isOpen j ho hwU]
    refine (norm_iteratedFDerivWithin_smul_le (contDiffOn_norm_apply z) (contDiffOn_pi.1 hsm z)
      ho.uniqueDiffOn hwU (htop j)).trans ?_
    have h2 : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun v : Z → Amb n => ‖v z‖)
            (ambientChart (Set.univ : Set (Config Z n))) w‖ *
          ‖iteratedFDerivWithin ℝ (j - i)
            (fun v => normalizedExtension (fun q z => (G q z : Amb n)) v z)
            (ambientChart (Set.univ : Set (Config Z n))) w‖ ≤ (j.choose i : ℝ) * (K₁ * |D|) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [iteratedFDerivWithin_of_isOpen i ho hwU,
        iteratedFDerivWithin_of_isOpen (j - i) ho hwU, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul (hN₁ Z w hwn z i (hij.trans hj)) ?_ (norm_nonneg _) (by linarith)
      refine ((ContinuousLinearMap.proj z : (Z → Amb n) →L[ℝ] Amb n).norm_iteratedFDeriv_comp_left
        (hsm.contDiffAt hnhds) (htop (j - i))).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le z)).trans ?_
      exact (hD q (j - i) (by omega)).trans (le_abs_self D)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) (by linarith)) (abs_nonneg D)
  have hentry : ∀ i j : {i : Σ _ : Z, Fin n // i.1 ∈ M}, ∀ k ≤ m,
      ‖iteratedFDerivWithin ℝ k (entry G M i j)
        (ambientChart (Set.univ : Set (Config Z n))) w‖ ≤ K₃ := by
    intro i j k hk
    rw [iteratedFDerivWithin_of_isOpen k ho hwU]
    set A := ContinuousLinearMap.apply ℝ ℝ (dir j.1) with hA
    have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (coord G i.1.1 i.1.2)) w :=
      ((contDiffOn_coord G hsm i.1.1 i.1.2).fderiv_of_isOpen ho
        (by exact_mod_cast le_refl (⊤ : ℕ∞))).contDiffAt hnhds
    have hAn : ‖A‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
        have h := L.le_opNorm (dir j.1)
        rw [norm_dir, mul_one] at h
        rw [one_mul]
        exact h
    change ‖iteratedFDeriv ℝ k (A ∘ fderiv ℝ (coord G i.1.1 i.1.2)) w‖ ≤ K₃
    refine (A.norm_iteratedFDeriv_comp_left hf (htop k)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hAn).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact hcoord _ _ _ (by omega)
  have hcard : Fintype.card {i : Σ _ : Z, Fin n // i.1 ∈ M} ≤ N * n := by
    rw [card_moved]
    exact Nat.mul_le_mul_right n hM
  have hg : ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i (blockDet G M)
      (ambientChart (Set.univ : Set (Config Z n))) (hats w)‖ ≤ Cg := by
    intro i hi
    rw [hwh]
    exact norm_iteratedFDerivWithin_det_le ho.uniqueDiffOn hwU (entry G M)
      (contDiffOn_entry G hsm M) (le_max_left _ _) hcard hentry hi
  have hh : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDerivWithin ℝ i (hats : (Z → Amb n) → Z → Amb n)
      (ambientChart (Set.univ : Set (Config Z n))) w‖ ≤ K₂ ^ i := by
    intro i hi1 him
    rw [iteratedFDerivWithin_of_isOpen i ho hwU]
    refine le_trans ?_ (le_self_pow₀ hK₂ (by omega))
    exact norm_iteratedFDeriv_pi_le (by linarith)
      ((contDiffOn_hats.contDiffAt hnhds).of_le (htop i)) fun z => hN₂ Z w hwn z i him
  have hcomp := norm_iteratedFDerivWithin_comp_le (g := blockDet G M)
    (f := (hats : (Z → Amb n) → Z → Amb n)) (n := m)
    (contDiffOn_det (contDiffOn_entry G hsm M)) contDiffOn_hats (htop m) ho.uniqueDiffOn
    ho.uniqueDiffOn (fun _ hv => hats_mem hv) hwU hg hh
  rw [iteratedFDerivWithin_of_isOpen m ho hwU] at hcomp
  have he : normalizedExtension (areaJac G) =ᶠ[nhds w] fun v => |(blockDet G M ∘ hats) v| := by
    filter_upwards [hnhds] with v hv
    exact extension_areaJac G hsm M hfix hv
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_abs
    ((contDiffOn_blockDet_hats G hsm M).continuousOn.continuousAt hnhds)
    (blockDet_hats_ne G hsm M hfix hpos hwU)]
  exact hcomp

end SigmaModel.HistoryRuleSmooth
