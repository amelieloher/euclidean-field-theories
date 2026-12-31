module

public import SigmaModel.Proofs.Compact.LocalCentres.RawPatch
public import SigmaModel.Proofs.Compact.LocalCentres.Radial
public import SigmaModel.Proofs.Compact.LocalCentres.FiniteApprox
public import SigmaModel.Proofs.Loc.Score.GoodCharts

/-!
# Finite approximation on the closed patch chart (P2:L1082)

The approximant is itself a smooth function in the prescribed class, so the
low-order jet and locality estimates survive. Compactness of the finitely
many representative functions supplies the higher-order constants.
-/

public section

open SigmaModel.Compact
open Set Filter
open scoped Topology

namespace SigmaModel.CompactLocalCentres

/-- The class used in the uniform finite approximation. -/
structure PatchMapData (j n : ℕ) (τ C η D ηloc Bnear : ℝ) where
  F : Config (Patch j) n → Sph n
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (F q : Amb n)))
    (ambientChart (patchChart (8 * τ)))
  equivariant : ∀ q ∈ patchChart (8 * τ), ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
    F (rotConfig a q) = rotSpin a (F q)
  jets : ∀ q ∈ patchChart (8 * τ), ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
    ∀ (I : Fin m → Patch j) (v : Fin m → Amb n), (∀ k, ‖v k‖ ≤ 1) →
    ‖jet (fun q => (F q : Amb n)) q I v‖ ≤
      C * Real.exp (-η * diameter (Fin.cons 0 I))
  locality : ∀ q ∈ patchChart (4 * τ), ∀ q' ∈ patchChart (4 * τ), ∀ l : ℕ,
    D ≤ (l : ℝ) → (∀ p, siteDist 0 p ≤ l → q p = q' p) →
    ‖(F q : Amb n) - F q'‖ ≤ D * Real.exp (-ηloc * l)
  near : ∀ q ∈ patchChart (8 * τ), ‖(F q : Amb n) - q 0‖ ≤ Bnear * τ

variable {j n : ℕ} {τ C η D ηloc Bnear : ℝ}

private theorem patchAmbient_ball {q : Config (Patch j) n}
    (hq : q ∈ patchClosedChart (4 * τ)) (_hτ : 0 < τ)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1 / 4) (hd₂ : d ≤ τ / 4)
    (w : Patch j → Amb n) (hw : w ∈ Metric.ball (fun x => (q x : Amb n)) d) :
    w ∈ ambientChart (patchChart (8 * τ)) ∧ ∀ x, (1 / 2 : ℝ) ≤ ‖w x‖ := by
  have hdist (x : Patch j) : ‖w x - (q x : Amb n)‖ ≤ d :=
    (dist_le_pi_dist w (fun x => (q x : Amb n)) x).trans
      (Metric.mem_ball.mp hw).le
  have hnorm (x : Patch j) : ‖(q x : Amb n)‖ = 1 := by
    have h := (q x).property
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hhalf (x : Patch j) : (1 / 2 : ℝ) ≤ ‖w x‖ := by
    have he := norm_sub_norm_le (q x : Amb n) (w x)
    rw [hnorm, norm_sub_rev] at he
    linarith [hdist x]
  have hnz (x : Patch j) : w x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hhalf x])
  refine ⟨⟨hnz, ?_⟩, hhalf⟩
  intro p p' hp
  have hnear (x : Patch j) : ‖hat (w x) - (q x : Amb n)‖ ≤ 2 * d :=
    LocScore.normalize_near_spin (w x) (q x) (hdist x) (by linarith [hhalf x])
  change ‖hat (w p) - hat (w p')‖ < 8 * τ
  have he := norm_sub_le_norm_sub_add_norm_sub (hat (w p)) (q p : Amb n) (hat (w p'))
  have he' := norm_sub_le_norm_sub_add_norm_sub (q p : Amb n) (q p') (hat (w p'))
  rw [norm_sub_rev (q p' : Amb n)] at he'
  linarith [hnear p, hnear p', hq p p' hp]

private theorem uniform_patch_modulus (hτ : 0 < τ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (F : PatchMapData j n τ C η D ηloc Bnear)
      (q q' : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) →
      q' ∈ patchClosedChart (4 * τ) → dist q q' < d →
      dist (F.F q) (F.F q') < ε := by
  let K : ℝ := 2 * Fintype.card (Patch j) * C
  have hK : 0 ≤ K := by positivity
  let d := min (min (1 / 4 : ℝ) (τ / 4)) (ε / (K + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ τ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hd₃ : d ≤ ε / (K + 1) := min_le_right _ _
  refine ⟨d, hd, ?_⟩
  intro F q q' hq _ hdist
  let G := normalizedExtension (fun q => (F.F q : Amb n))
  let a : Patch j → Amb n := fun x => (q x : Amb n)
  let b : Patch j → Amb n := fun x => (q' x : Amb n)
  have ha : a ∈ Metric.ball a d := Metric.mem_ball_self hd
  have hb : b ∈ Metric.ball a d := by
    rw [Metric.mem_ball, dist_comm]
    apply (dist_pi_lt_iff hd).mpr
    intro x
    exact (dist_le_pi_dist q q' x).trans_lt hdist
  have hfirst (q : Config (Patch j) n) (hq : q ∈ patchChart (8 * τ))
      (x : Patch j) (u : Amb n) (hu : ‖u‖ ≤ 1) :
      ‖jet (fun q => (F.F q : Amb n)) q ![x] ![u]‖ ≤ C := by
    refine (F.jets q hq 1 (by norm_num) (by norm_num) ![x] ![u]
      (fun i => by fin_cases i; exact hu)).trans ?_
    exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (Nat.cast_nonneg _)))
  have hder (w : Patch j → Amb n) (hw : w ∈ Metric.ball a d) :
      ‖fderiv ℝ G w‖ ≤ K := by
    obtain ⟨hw', hhalf⟩ := patchAmbient_ball hq hτ hd hd₁ hd₂ w hw
    exact norm_fderiv_of_site_jets_off_sphere _ _ (isOpen_patchChart _) F.smooth
      C hC hfirst w hw' hhalf
  have hdiff (w : Patch j → Amb n) (hw : w ∈ Metric.ball a d) :
      DifferentiableAt ℝ G w := by
    have hw' := (patchAmbient_ball hq hτ hd hd₁ hd₂ w hw).1
    exact (F.smooth.contDiffAt
      ((isOpen_ambientChart _ (isOpen_patchChart _)).mem_nhds hw')).differentiableAt (by simp)
  have hc := (convex_ball a d).norm_image_sub_le_of_norm_fderiv_le hdiff hder ha hb
  change ‖G b - G a‖ ≤ K * ‖b - a‖ at hc
  change ‖normalizedExtension (fun q => (F.F q : Amb n)) (fun x => (q' x : Amb n)) -
    normalizedExtension (fun q => (F.F q : Amb n)) (fun x => (q x : Amb n))‖ ≤ _ at hc
  rw [normalizedExtension_coe, normalizedExtension_coe] at hc
  have hba : ‖b - a‖ < d := by simpa [dist_eq_norm] using Metric.mem_ball.mp hb
  have hd' : K * d < ε := by
    have h := (le_div_iff₀ (by positivity : 0 < K + 1)).mp hd₃
    nlinarith
  change ‖(F.F q : Amb n) - F.F q'‖ < ε
  rw [norm_sub_rev]
  exact hc.trans_lt ((mul_le_mul_of_nonneg_left hba.le hK).trans_lt hd')

theorem exists_finite_patch_maps (hτ : 0 < τ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (PatchMapData j n τ C η D ηloc Bnear),
    ∀ F : PatchMapData j n τ C η D ηloc Bnear,
      ∃ F' ∈ S, ∀ q ∈ patchClosedChart (4 * τ),
        ‖(F.F q : Amb n) - F'.F q‖ < ε := by
  let K := patchClosedChart (j := j) (n := n) (4 * τ)
  have hK := isCompact_patchClosedChart (j := j) (n := n) (4 * τ)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hmod (ε : ℝ) (hε : 0 < ε) :
      ∃ d : ℝ, 0 < d ∧ ∀ (F : PatchMapData j n τ C η D ηloc Bnear)
        (q q' : K), dist q q' < d → dist (F.F q) (F.F q') < ε := by
    obtain ⟨d, hd, h⟩ := uniform_patch_modulus (j := j) (n := n)
      (D := D) (ηloc := ηloc) (Bnear := Bnear) hτ hC hη ε hε
    exact ⟨d, hd, fun F q q' hdist => h F q q' q.property q'.property hdist⟩
  obtain ⟨S, hS⟩ := finite_approx_family
    (fun (F : PatchMapData j n τ C η D ηloc Bnear) (q : K) => F.F q)
    hmod ε hε
  refine ⟨S, fun F => ?_⟩
  obtain ⟨F', hF', h⟩ := hS F
  exact ⟨F', hF', fun q hq => h ⟨q, hq⟩⟩

/-- Every finite family of the smooth patch functions has uniform
ambient jets of all fixed orders on the smaller closed chart. -/
theorem finite_patch_high_jets (hτ : 0 < τ)
    (S : Finset (PatchMapData j n τ C η D ηloc Bnear)) :
    ∃ A : ℕ → ℝ, (∀ m, 0 < A m) ∧
      ∀ (F : PatchMapData j n τ C η D ηloc Bnear), F ∈ S →
      ∀ (q : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) → ∀ m : ℕ,
        ‖iteratedFDeriv ℝ m (normalizedExtension (fun q => (F.F q : Amb n)))
          (fun x => (q x : Amb n))‖ ≤ A m := by
  classical
  let read (q : Config (Patch j) n) : Patch j → Amb n := fun x => (q x : Amb n)
  let K := read '' patchClosedChart (4 * τ)
  have hK : IsCompact K := (isCompact_patchClosedChart _).image
    (continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _))
  have hK' : K ⊆ ambientChart (patchChart (8 * τ)) := by
    rintro _ ⟨q, hq, rfl⟩
    exact ambientChart_coe _ q (patchClosedChart_subset (by linarith) hq)
  have hb (F : PatchMapData j n τ C η D ηloc Bnear) (m : ℕ) :
      ∃ B : ℝ, ∀ w ∈ K, ‖iteratedFDeriv ℝ m
        (normalizedExtension (fun q => (F.F q : Amb n))) w‖ ≤ B := by
    have hc := ContinuousOn.continuousOn_iteratedFDeriv (k := m) F.smooth
      (isOpen_ambientChart _ (isOpen_patchChart _)) (by simp)
    exact hK.exists_bound_of_continuousOn (hc.mono hK')
  choose B hB using hb
  refine ⟨fun m => 1 + ∑ F ∈ S, |B F m|, fun m => by positivity, ?_⟩
  intro F hF q hq m
  calc
    _ ≤ B F m := hB F m (read q) ⟨q, hq, rfl⟩
    _ ≤ |B F m| := le_abs_self _
    _ ≤ ∑ F' ∈ S, |B F' m| := Finset.single_le_sum (f := fun F' => |B F' m|)
      (fun _ _ => abs_nonneg _) hF
    _ ≤ _ := le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)

end SigmaModel.CompactLocalCentres
