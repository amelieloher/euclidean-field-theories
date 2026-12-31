module

public import SigmaModel.Defs.Lift.Chart
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module

/-!
# Frame coefficients for LiftFlatLinear (L3883–L3890)

The formulas factor the quadratic precision error and the cubic error in the
unscaled drift. Their parameters consist of a pole, a scale and two site vectors.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatLinear

open Bg
open Bg.ZonalWeighted (height_proj norm_sq_proj graph_norm)

noncomputable section

abbrev FrameParams (n : ℕ) := Amb n × ℝ × Amb n × Amb n

@[expose] def frameBox (n : ℕ) : Set (FrameParams n) :=
  Metric.closedBall 0 1 ×ˢ (Set.Icc (-(1 / 4)) (1 / 4) ×ˢ
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))

private def heightAt {n : ℕ} (k : ℝ) (u : Amb n) : ℝ :=
  Real.sqrt (1 - ‖k • u‖ ^ 2)

@[expose] def frameDomain (n : ℕ) : Set (FrameParams n) :=
  {p | ‖p.2.1 • spinProj p.1 p.2.2.1‖ < 1 ∧ ‖p.2.1 • spinProj p.1 p.2.2.2‖ < 1}

theorem isCompact_frameBox (n : ℕ) : IsCompact (frameBox n) :=
  (isCompact_closedBall _ _).prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

private theorem proj_norm_bound {n : ℕ} {e u : Amb n} (he : ‖e‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖spinProj e u‖ ≤ 2 := by
  have hi := abs_real_inner_le_norm e u
  calc
    _ ≤ ‖u‖ + |inner ℝ e u| * ‖e‖ := by
      simpa only [spinProj, norm_smul, Real.norm_eq_abs] using
        norm_sub_le u (inner ℝ e u • e)
    _ ≤ (1 : ℝ) + (1 * 1) * 1 := by
      have hu' := hi.trans (mul_le_mul he hu (norm_nonneg _) zero_le_one)
      gcongr
    _ = 2 := by norm_num

theorem frameBox_subset_domain (n : ℕ) : frameBox n ⊆ frameDomain n := by
  intro p hp
  have he : ‖p.1‖ ≤ 1 := by simpa [dist_zero_right] using hp.1
  have hk : |p.2.1| ≤ 1 / 4 := abs_le.mpr hp.2.1
  have hu : ‖p.2.2.1‖ ≤ 1 := by simpa [dist_zero_right] using hp.2.2.1
  have hv : ‖p.2.2.2‖ ≤ 1 := by simpa [dist_zero_right] using hp.2.2.2
  have small (v : Amb n) (h : ‖v‖ ≤ 1) : ‖p.2.1 • spinProj p.1 v‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hk (proj_norm_bound he h) (norm_nonneg _) (by norm_num)).trans_lt
      (by norm_num)
  exact ⟨small _ hu, small _ hv⟩

private theorem smooth_proj {n : ℕ} :
    ContDiff ℝ 4 (fun p : Amb n × Amb n => spinProj p.1 p.2) := by
  exact contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)

theorem isOpen_frameDomain (n : ℕ) : IsOpen (frameDomain n) := by
  have h₁ : Continuous (fun p : FrameParams n => ‖p.2.1 • spinProj p.1 p.2.2.1‖) :=
    (continuous_snd.fst.smul (smooth_proj.continuous.comp
      (continuous_fst.prodMk continuous_snd.snd.fst))).norm
  have h₂ : Continuous (fun p : FrameParams n => ‖p.2.1 • spinProj p.1 p.2.2.2‖) :=
    (continuous_snd.fst.smul (smooth_proj.continuous.comp
      (continuous_fst.prodMk continuous_snd.snd.snd))).norm
  exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)

/-- A coordinate axis projected onto the common tangent plane. -/
@[expose] def poleAxis {n : ℕ} (e : Amb n) (i : Fin n) : Amb n :=
  spinProj e (EuclideanSpace.single i 1)

private theorem smooth_poleAxis {n : ℕ} (i : Fin n) : ContDiff ℝ 4 (fun e => poleAxis e i) :=
  smooth_proj.comp (contDiff_id.prodMk contDiff_const)

private theorem smooth_height {n : ℕ} {p : FrameParams n} {u : FrameParams n → Amb n}
    (hu : ContDiffAt ℝ 4 u p) (ht : ‖p.2.1 • u p‖ < 1) :
    ContDiffAt ℝ 4 (fun q => heightAt q.2.1 (u q)) p := by
  have hh : 0 < 1 - ‖p.2.1 • u p‖ ^ 2 := by nlinarith [norm_nonneg (p.2.1 • u p)]
  apply (Real.contDiffAt_sqrt hh.ne').comp p
  exact contDiffAt_const.sub ((contDiffAt_snd.fst.smul hu).norm_sq ℝ)

private def heightDenom {n : ℕ} (k : ℝ) (u : Amb n) : ℝ := 1 + heightAt k u

private theorem heightDenom_pos {n : ℕ} (k : ℝ) (u : Amb n) : 0 < heightDenom k u :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

def precisionCoeff {n : ℕ} (i j : Fin n) (p : FrameParams n) : ℝ :=
  let e := p.1
  let k := p.2.1
  let u := spinProj e p.2.2.1
  let v := spinProj e p.2.2.2
  let t := poleAxis e i
  let t' := poleAxis e j
  let a := inner ℝ u t
  let b := inner ℝ v t'
  let A := a / heightDenom k u
  let B := b / heightDenom k v
  a * b - A * inner ℝ u t' - B * inner ℝ t v + k ^ 2 * A * B * inner ℝ u v

def driftCoeff {n : ℕ} (i : Fin n) (p : FrameParams n) : ℝ :=
  let e := p.1
  let k := p.2.1
  let u := spinProj e p.2.2.1
  let v := spinProj e p.2.2.2
  inner ℝ u (poleAxis e i) * (‖v‖ ^ 2 / heightDenom k v - inner ℝ u v / heightDenom k u)

@[expose] def linearCoeff {n : ℕ} (i : Fin n) (p : FrameParams n) : ℝ :=
  inner ℝ (poleAxis p.1 i) p.2.2.2

private theorem smooth_first {n : ℕ} :
    ContDiff ℝ 4 (fun p : FrameParams n => spinProj p.1 p.2.2.1) :=
  smooth_proj.comp (contDiff_fst.prodMk contDiff_snd.snd.fst)

private theorem smooth_second {n : ℕ} :
    ContDiff ℝ 4 (fun p : FrameParams n => spinProj p.1 p.2.2.2) :=
  smooth_proj.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)

theorem smooth_precisionCoeff {n : ℕ} (i j : Fin n) :
    ContDiffOn ℝ 4 (precisionCoeff i j) (frameDomain n) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hu := smooth_first.contDiffAt (x := p)
  have hv := smooth_second.contDiffAt (x := p)
  have ht := ((smooth_poleAxis i).comp contDiff_fst).contDiffAt (x := p)
  have ht' := ((smooth_poleAxis j).comp contDiff_fst).contDiffAt (x := p)
  have ha : ContDiffAt ℝ 4 (fun q => heightDenom q.2.1 (spinProj q.1 q.2.2.1)) p :=
    contDiffAt_const.add (smooth_height hu hp.1)
  have hb : ContDiffAt ℝ 4 (fun q => heightDenom q.2.1 (spinProj q.1 q.2.2.2)) p :=
    contDiffAt_const.add (smooth_height hv hp.2)
  have hA := (hu.inner ℝ ht).div ha (heightDenom_pos _ _).ne'
  have hB := (hv.inner ℝ ht').div hb (heightDenom_pos _ _).ne'
  exact (((hu.inner ℝ ht).mul (hv.inner ℝ ht')).sub (hA.mul (hu.inner ℝ ht'))).sub
    (hB.mul (ht.inner ℝ hv)) |>.add (((contDiffAt_snd.fst.pow 2).mul hA).mul hB |>.mul
      (hu.inner ℝ hv))

theorem smooth_driftCoeff {n : ℕ} (i : Fin n) :
    ContDiffOn ℝ 4 (driftCoeff i) (frameDomain n) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hu := smooth_first.contDiffAt (x := p)
  have hv := smooth_second.contDiffAt (x := p)
  have ht := ((smooth_poleAxis i).comp contDiff_fst).contDiffAt (x := p)
  have ha : ContDiffAt ℝ 4 (fun q => heightDenom q.2.1 (spinProj q.1 q.2.2.1)) p :=
    contDiffAt_const.add (smooth_height hu hp.1)
  have hb : ContDiffAt ℝ 4 (fun q => heightDenom q.2.1 (spinProj q.1 q.2.2.2)) p :=
    contDiffAt_const.add (smooth_height hv hp.2)
  exact (hu.inner ℝ ht).mul
    (((hv.norm_sq ℝ).div hb (heightDenom_pos _ _).ne').sub
      ((hu.inner ℝ hv).div ha (heightDenom_pos _ _).ne'))

theorem smooth_linearCoeff {n : ℕ} (i : Fin n) : ContDiff ℝ 4 (linearCoeff i) :=
  ((smooth_poleAxis i).comp contDiff_fst).inner ℝ contDiff_snd.snd.snd

/-- Ambient graph point before the sphere subtype is attached. -/
def framePoint {n : ℕ} (e : Amb n) (k : ℝ) (u : Amb n) : Amb n :=
  heightAt k (spinProj e u) • e + k • spinProj e u

private theorem inner_proj_zero {n : ℕ} (e : Sph n) (u : Amb n) :
    inner ℝ (e : Amb n) (spinProj e u) = 0 := height_proj e u

private theorem framePoint_height {n : ℕ} (e : Sph n) (k : ℝ) (u : Amb n) :
    inner ℝ (e : Amb n) (framePoint e k u) = heightAt k (spinProj e u) := by
  simp [framePoint, inner_add_right, real_inner_smul_right, inner_proj_zero]

theorem outputAt_framePoint {X Y : Type} {n : ℕ} (D : LiftChart X Y n)
    (e : Sph n) (w : Y × Fin n → ℝ) (y : Y) (k : ℝ) (u : Amb n)
    (he : spinNoise D.strength • spinProj e (WithLp.toLp 2 (fun i => w (y, i))) =
      k • spinProj e u) (hu : ‖k • spinProj e u‖ < 1) :
    (D.outputAt e w y : Amb n) = framePoint e k u := by
  have hnorm : ‖framePoint e k u‖ = 1 := graph_norm e
    (by simp [Bg.ZonalWeighted.height, inner_proj_zero, real_inner_smul_right]) hu.le
  have hp : framePoint e k u ∈ Metric.sphere (0 : Amb n) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hnorm
  have hv : Bg.spinGraphChart e (spinNoise D.strength • spinChartProject e w y) =
      framePoint e k u := by
    unfold Bg.spinGraphChart framePoint heightAt
    change Real.sqrt (1 - ‖(spinNoise D.strength •
      spinProj (e : Amb n) (WithLp.toLp 2 (fun i => w (y, i))))‖ ^ 2) • (e : Amb n) +
      spinNoise D.strength • spinProj (e : Amb n) (WithLp.toLp 2 (fun i => w (y, i))) = _
    rw [he]
  unfold LiftChart.outputAt
  rw [dite_eq_left (hv ▸ hp)]
  exact hv

theorem framePoint_nonantipodal {n : ℕ} (e : Sph n) (k : ℝ) (u : Amb n) :
    -1 < inner ℝ (e : Amb n) (framePoint e k u) := by
  rw [framePoint_height]
  exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)

private theorem rotate_axis {n : ℕ} (e : Sph n) (k : ℝ) (u : Amb n) (i : Fin n) :
    shortestRotation e (framePoint e k u) (poleAxis e i) =
      let v := spinProj (e : Amb n) u
      let t := poleAxis (e : Amb n) i
      let a := inner ℝ v t
      t - (k * a) • (e : Amb n) - (k ^ 2 * (a / heightDenom k v)) • v := by
  let v := spinProj (e : Amb n) u
  let t := poleAxis (e : Amb n) i
  let c := heightAt k v
  have ht : inner ℝ (e : Amb n) (poleAxis e i) = 0 := inner_proj_zero e _
  have hh : inner ℝ (e : Amb n) (framePoint e k u) = c := framePoint_height e k u
  have hb : (1 + c) ≠ 0 := (heightDenom_pos k v).ne'
  unfold shortestRotation
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, hh, inner_add_left, ht, zero_smul, smul_zero, add_zero, zero_add]
  change t - (1 + c)⁻¹ • (inner ℝ (c • (e : Amb n) + k • v) t •
      ((e : Amb n) + (c • (e : Amb n) + k • v))) =
    t - (k * inner ℝ v t) • (e : Amb n) -
      (k ^ 2 * (inner ℝ v t / (1 + c))) • v
  simp only [inner_add_left, real_inner_smul_left]
  rw [show inner ℝ (e : Amb n) t = 0 from ht]
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem precisionCoeff_spec {n : ℕ} (e : Sph n) (k : ℝ) (u v : Amb n) (i j : Fin n) :
    inner ℝ (shortestRotation e (framePoint e k u) (poleAxis e i))
      (shortestRotation e (framePoint e k v) (poleAxis e j)) -
      inner ℝ (poleAxis e i) (poleAxis e j) = k ^ 2 * precisionCoeff i j (e, k, u, v) := by
  rw [rotate_axis, rotate_axis]
  dsimp [precisionCoeff]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    poleAxis, inner_proj_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
    one_pow, mul_zero, sub_zero, zero_sub,
    show ∀ z : Amb n, inner ℝ (spinProj e z) (e : Amb n) = 0 from
      fun z => (real_inner_comm _ _).trans (inner_proj_zero e z)]
  ring

theorem driftCoeff_spec {n : ℕ} (e : Sph n) (k : ℝ) (u v : Amb n) (i : Fin n)
    (hv : ‖k • spinProj e v‖ < 1) :
    inner ℝ (shortestRotation e (framePoint e k u) (poleAxis e i)) (framePoint e k v) =
      k * (linearCoeff i (e, k, u, v) - linearCoeff i (e, k, u, u)) +
      k ^ 3 * driftCoeff i (e, k, u, v) := by
  have hp : ∀ z : Amb n, inner ℝ (spinProj e z) (e : Amb n) = 0 :=
    fun z => (real_inner_comm _ _).trans (inner_proj_zero e z)
  have ht : inner ℝ (poleAxis e i) (e : Amb n) = 0 := hp _
  have hproj (z : Amb n) :
      inner ℝ (poleAxis e i) (spinProj e z) = inner ℝ (poleAxis e i) z := by
    rw [spinProj, inner_sub_right, real_inner_smul_right, ht, mul_zero, sub_zero]
  have hh : 1 - heightAt k (spinProj e v) =
      k ^ 2 * ‖spinProj e v‖ ^ 2 / heightDenom k (spinProj e v) := by
    have hsq : heightAt k (spinProj e v) ^ 2 = 1 - k ^ 2 * ‖spinProj e v‖ ^ 2 := by
      have h : 0 ≤ 1 - ‖k • spinProj e v‖ ^ 2 := by
        nlinarith [norm_nonneg (k • spinProj (e : Amb n) v)]
      rw [heightAt, Real.sq_sqrt h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    apply (eq_div_iff (heightDenom_pos k (spinProj e v)).ne').mpr
    unfold heightDenom
    nlinarith only [hsq]
  rw [rotate_axis]
  simp only [framePoint, linearCoeff, driftCoeff, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, inner_proj_zero, ht, hp,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, mul_zero, sub_zero,
    hproj]
  rw [show inner ℝ (spinProj e u) (poleAxis e i) = inner ℝ (poleAxis e i) u from
    (real_inner_comm _ _).trans (hproj u)]
  have he := congrArg (fun q : ℝ => k * inner ℝ (poleAxis e i) u * q) hh
  linear_combination he

end

end SigmaModel.LiftFlatLinear
