module

public import SigmaModel.Statements.Reflection.Edge
import SigmaModel.Proofs.Reflection.Form.Plane
import SigmaModel.Proofs.Reflection.Limits.Symmetry
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!
# PlaneSpinMoments and PlaneTransverseCorrelation

The site and bond cuts at L6599 give Cauchy–Schwarz bounds on the sum of the
coordinate forms. At L6606–L6609 this yields log-convex axial moments, their
root limit, and domination of transverse translates.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel
namespace ReflectionMoments

variable {n : ℕ}

private def spin (x : Site 0 0) (q : Config (Site 0 0) n) : Amb n := q x

private theorem continuous_spin (x : Site 0 0) :
    Continuous (spin (n := n) x) :=
  continuous_subtype_val.comp (continuous_apply x)

private theorem spin_norm (x : Site 0 0) (q : Config (Site 0 0) n) :
    ‖spin x q‖ = 1 := by
  simp [spin]

private theorem integrable_continuous {μ : Measure (Config (Site 0 0) n)}
    [IsFiniteMeasure μ] {f : Config (Site 0 0) n → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private noncomputable def correlation (μ : Measure (Config (Site 0 0) n))
    (x y : Site 0 0) : ℝ :=
  ∫ q, inner ℝ (spin x q) (spin y q) ∂μ

private theorem correlation_translate {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (x y : Site 0 0) :
    correlation μ.1 x y = correlation μ.1 0 (y - x) := by
  have hpres := DyadicPlaneSpatialSymmetry.proof n hn β μ hμ x (false, false, false)
  let f : Config (Site 0 0) n → ℝ := fun q => inner ℝ (spin 0 q) (spin (y - x) q)
  have hf : Continuous f := (continuous_spin 0).inner (continuous_spin (y - x))
  have heq := integral_map (μ := μ.1) hpres.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hpres.map_eq] at heq
  have hsite (a : Site 0 0) : sqMap (false, false, false) a = a := by
    rcases a with ⟨a₁, a₂⟩
    simp [sqMap]
  simpa only [f, hsite, spin, add_zero, add_sub_cancel, correlation] using heq.symm

private theorem correlation_transverse_neg {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (t s : ZMod 0) :
    correlation μ.1 0 (t, -s) = correlation μ.1 0 (t, s) := by
  have hpres := DyadicPlaneSpatialSymmetry.proof n hn β μ hμ 0 (false, false, true)
  let f : Config (Site 0 0) n → ℝ := fun q => inner ℝ (spin 0 q) (spin (t, s) q)
  have hf : Continuous f := (continuous_spin 0).inner (continuous_spin (t, s))
  have heq := integral_map (μ := μ.1) hpres.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hpres.map_eq] at heq
  simpa [f, spin, sqMap, correlation, ← Prod.zero_eq_mk] using heq.symm

private noncomputable def affineSpin (x y : Site 0 0) (c : ℝ)
    (q : Config (Site 0 0) n) : Amb n :=
  spin x q + c • spin y q

private theorem continuous_affineSpin (x y : Site 0 0) (c : ℝ) :
    Continuous (affineSpin (n := n) x y c) :=
  (continuous_spin x).add ((continuous_spin y).const_smul c)

private theorem halfLocal_affineCoord (x y : Site 0 0) (hx : 0 ≤ coordInt x.1)
    (hy : 0 ≤ coordInt y.1) (c : ℝ) (i : Fin n) :
    IsHalfLocal (fun q => (affineSpin x y c q) i) := by
  classical
  have hc : Continuous (fun q => (affineSpin x y c q) i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_affineSpin x y c)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable, ⟨C, fun q => hC q (Set.mem_univ q)⟩, {x, y}, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hx
    · exact (Finset.mem_singleton.mp ha).symm ▸ hy
  · intro q q' h
    have h₁ : q x = q' x := h x (by simp)
    have h₂ : q y = q' y := h y (by simp)
    simp only [affineSpin, spin, h₁, h₂]

private def shiftRows (r : ℕ) (q : Config (Site 0 0) n) :
    Config (Site 0 0) n := fun x => q (x.1 + r, x.2)

private theorem cut_positive_affine {hn : 0 < n} {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (r : ℕ) (hr : r ≤ 1) (x y : Site 0 0) (hx : 0 ≤ coordInt x.1)
    (hy : 0 ≤ coordInt y.1) (c : ℝ) :
    0 ≤ ∫ q, inner ℝ (affineSpin x y c (reflect q)) (affineSpin x y c (shiftRows r q)) ∂μ.1 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let F (i : Fin n) (q : Config (Site 0 0) n) := (affineSpin x y c q) i
  have hF (i : Fin n) : Continuous (F i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_affineSpin x y c)
  have hl : Continuous (reflect (n := n)) := continuous_pi fun _ => continuous_apply _
  have hs : Continuous (shiftRows (n := n) r) := continuous_pi fun _ => continuous_apply _
  have hint (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun q => F i (reflect q) * F i (shiftRows r q)) μ.1 :=
    integrable_continuous (((hF i).comp hl).mul ((hF i).comp hs))
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
  change 0 ≤ ∫ q, ∑ i, F i (reflect q) * F i (shiftRows r q) ∂μ.1
  rw [integral_finsetSum _ hint]
  apply Finset.sum_nonneg
  intro i _
  have h := PlaneCutPositivity.proof n hn β hβ μ hμ (F i) (halfLocal_affineCoord x y hx hy c i)
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · have hz (q : Config (Site 0 0) n) : shiftRows 0 q = q := by
      funext a
      simp [shiftRows]
    simpa only [reflForm, hz] using h.1
  · exact h.2

private noncomputable def cutPair (μ : Measure (Config (Site 0 0) n)) (r : ℕ)
    (x y : Site 0 0) : ℝ :=
  correlation μ (-x.1, x.2) (y.1 + r, y.2)

private theorem cut_affine_expand (μ : Measure (Config (Site 0 0) n)) [IsFiniteMeasure μ]
    (r : ℕ) (x y : Site 0 0) (c : ℝ) :
    (∫ q, inner ℝ (affineSpin x y c (reflect q)) (affineSpin x y c (shiftRows r q)) ∂μ) =
      cutPair μ r y y * (c * c) + (cutPair μ r x y + cutPair μ r y x) * c +
        cutPair μ r x x := by
  let f (a b : Site 0 0) (q : Config (Site 0 0) n) :=
    inner ℝ (spin (-a.1, a.2) q) (spin (b.1 + r, b.2) q)
  have hf (a b : Site 0 0) : Integrable (f a b) μ :=
    integrable_continuous ((continuous_spin _).inner (continuous_spin _))
  calc
    _ = ∫ q, (c * c) * f y y q + c * (f x y q + f y x q) + f x x q ∂μ := by
      congr 1
      funext q
      simp only [affineSpin, spin, reflect, shiftRows, f, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    _ = _ := by
      have h₁ := (hf y y).const_mul (c * c)
      have h₂ := ((hf x y).add (hf y x)).const_mul c
      have hadd := integral_add (h₁.add h₂) (hf x x)
      have hsum := integral_add h₁ h₂
      have hcross := integral_add (hf x y) (hf y x)
      simp only [Pi.add_apply] at hadd hsum hcross
      rw [hadd, hsum, integral_const_mul, integral_const_mul, hcross]
      change (c * c) * cutPair μ r y y + c * (cutPair μ r x y + cutPair μ r y x) +
          cutPair μ r x x = _
      ring

private theorem cutPair_eq {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (r k l : ℕ) (s u : ZMod 0) :
    cutPair μ.1 r (k, s) (l, u) = correlation μ.1 0 ((k + l + r : ℕ), u - s) := by
  rw [cutPair, correlation_translate hμ]
  congr 1
  apply Prod.ext
  · change (l : ZMod 0) + r - -(k : ZMod 0) = ((k + l + r : ℕ) : ZMod 0)
    simp only [Nat.cast_add, sub_neg_eq_add]
    ac_rfl
  · rfl

private theorem cut_moments {hn : 0 < n} {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (r : ℕ) (hr : r ≤ 1) (k l : ℕ) (s : ZMod 0) :
    0 ≤ axialCorr μ.1 (k + k + r) ∧
      correlation μ.1 0 ((k + l + r : ℕ), s) ^ 2 ≤
        axialCorr μ.1 (k + k + r) * axialCorr μ.1 (l + l + r) := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let a := axialCorr μ.1 (k + k + r)
  let b := axialCorr μ.1 (l + l + r)
  let d := correlation μ.1 0 ((k + l + r : ℕ), s)
  have hquad (c : ℝ) : 0 ≤ b * (c * c) + (d + d) * c + a := by
    have h := cut_positive_affine hβ hμ r hr (k, 0) (l, s)
      (Int.natCast_nonneg k) (Int.natCast_nonneg l) c
    rw [cut_affine_expand, cutPair_eq hμ, cutPair_eq hμ, cutPair_eq hμ, cutPair_eq hμ,
      sub_self, sub_self, sub_zero, zero_sub, Nat.add_comm l k,
      correlation_transverse_neg hμ] at h
    exact h
  refine ⟨by simpa [a] using hquad 0, ?_⟩
  have hdisc := discrim_le_zero hquad
  change d ^ 2 ≤ a * b
  simp only [discrim] at hdisc
  nlinarith only [hdisc]

private theorem cut_distance (t : ℕ) : ∃ k r : ℕ, r ≤ 1 ∧ t = k + k + r :=
  ⟨t / 2, t % 2, by omega, by omega⟩

private theorem axial_nonneg {hn : 0 < n} {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (t : ℕ) : 0 ≤ axialCorr μ.1 t := by
  obtain ⟨k, r, hr, rfl⟩ := cut_distance t
  exact (cut_moments hβ hμ r hr k k 0).1

private theorem axial_logConvex {hn : 0 < n} {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (t : ℕ) : axialCorr μ.1 (t + 1) ^ 2 ≤ axialCorr μ.1 t * axialCorr μ.1 (t + 2) := by
  obtain ⟨k, r, hr, ht⟩ := cut_distance t
  have h := (cut_moments hβ hμ r hr k (k + 1) 0).2
  change axialCorr μ.1 (k + (k + 1) + r) ^ 2 ≤
    axialCorr μ.1 (k + k + r) * axialCorr μ.1 ((k + 1) + (k + 1) + r) at h
  rwa [show k + (k + 1) + r = t + 1 by omega, ← ht,
    show (k + 1) + (k + 1) + r = t + 2 by omega] at h

private theorem axial_zero (μ : ProbabilityMeasure (Config (Site 0 0) n)) :
    axialCorr μ.1 0 = 1 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  change (∫ q, inner ℝ (spin (0, 0) q) (spin (0, 0) q) ∂μ.1) = 1
  simp [spin_norm]

private theorem axial_le_one (μ : ProbabilityMeasure (Config (Site 0 0) n)) (t : ℕ) :
    axialCorr μ.1 t ≤ 1 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let f (q : Config (Site 0 0) n) := inner ℝ (spin (0, 0) q) (spin (t, 0) q)
  have hf : Integrable f μ.1 := integrable_continuous
    ((continuous_spin (0, 0)).inner (continuous_spin (t, 0)))
  have hq (q : Config (Site 0 0) n) : f q ≤ (1 : ℝ) := by
    calc
      f q ≤ |f q| := le_abs_self _
      _ ≤ _ := by simpa only [f, spin_norm, mul_one] using
        abs_real_inner_le_norm (spin (0, 0) q) (spin (t, 0) q)
  simpa [axialCorr, f, spin] using integral_mono hf (integrable_const (1 : ℝ)) hq

private theorem antitone_of_bounded_logConvex {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (hle : ∀ j, a j ≤ 1) (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) : Antitone a := by
  have hconv (j : ℕ) : 2 * a (j + 1) ≤ a j + a (j + 2) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 2 * a (j + 1) + (a j + a (j + 2)) by
      linarith only [h, h0 j, h0 (j + 2)])
    nlinarith only [hp, hlog j, sq_nonneg (a j - a (j + 2))]
  apply antitone_nat_of_succ_le
  intro j
  by_contra! h
  have hslope (k : ℕ) : a (j + 1) - a j ≤ a (j + k + 1) - a (j + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hconv (j + k)
      simp only [Nat.add_succ] at *
      linarith only [ih, hk]
  have hgrow (k : ℕ) : a j + (k : ℝ) * (a (j + 1) - a j) ≤ a (j + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← Nat.add_assoc]
      linarith only [ih, hslope k]
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 - a j) / (a (j + 1) - a j))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hk
  linarith only [hk, hgrow k, hle (j + k)]

private theorem positive_roots_mono {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (ha0 : a 0 = 1)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) :
    Monotone (fun j => a (j + 1) ^ (1 / ((j + 1 : ℕ) : ℝ))) := by
  let b (j : ℕ) := Real.log (a j)
  have hconv (j : ℕ) : 2 * b (j + 1) ≤ b j + b (j + 2) := by
    have h := Real.log_le_log (pow_pos (ha (j + 1)) 2) (hlog j)
    rwa [Real.log_pow, Nat.cast_ofNat, Real.log_mul (ha j).ne' (ha (j + 2)).ne'] at h
  have hsecant (j : ℕ) : b j ≤ (j : ℝ) * (b (j + 1) - b j) := by
    induction j with
    | zero => simp [b, ha0]
    | succ j ih =>
      have hstep : b (j + 1) - b j ≤ b (j + 2) - b (j + 1) := by
        linarith only [hconv j]
      push_cast
      calc
        b (j + 1) ≤ ((j : ℝ) + 1) * (b (j + 1) - b j) := by linarith only [ih]
        _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)
  apply monotone_nat_of_le_succ
  intro j
  rw [Real.rpow_def_of_pos (ha _), Real.rpow_def_of_pos (ha _), Real.exp_le_exp,
    mul_one_div, mul_one_div]
  change b (j + 1) / ((j + 1 : ℕ) : ℝ) ≤ b (j + 2) / ((j + 2 : ℕ) : ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := hsecant (j + 1)
  push_cast at h ⊢
  linarith only [h]

private theorem root_limit {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j) (ha0 : a 0 = 1)
    (hle : ∀ j, a j ≤ 1) (hanti : Antitone a)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun j => a (j + 1) ^ (1 / ((j + 1 : ℕ) : ℝ))) atTop (𝓝 ρ) := by
  let root (j : ℕ) := a (j + 1) ^ (1 / ((j + 1 : ℕ) : ℝ))
  rcases (h0 1).eq_or_lt with hzero | hpos
  · have hz (j : ℕ) : root j = 0 := by
      have ha : a (j + 1) = 0 :=
        le_antisymm ((hanti (by omega : 1 ≤ j + 1)).trans hzero.ge) (h0 _)
      change a (j + 1) ^ (1 / ((j + 1 : ℕ) : ℝ)) = 0
      rw [ha, Real.zero_rpow (by positivity)]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun j => (hz j).symm
  · have hp (j : ℕ) : 0 < a (j + 1) := by
      induction j with
      | zero => exact hpos
      | succ j ih => exact pos_of_mul_pos_right ((pow_pos ih 2).trans_le (hlog j)) (h0 j)
    have ha (j : ℕ) : 0 < a j := by
      cases j with
      | zero => simp [ha0]
      | succ j => exact hp j
    have hb (j : ℕ) : root j ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (h0 _) (hle (j + 1)) (by positivity : 0 ≤ 1 / ((j + 1 : ℕ) : ℝ))
    have hbounded : BddAbove (Set.range root) := ⟨1, Set.forall_mem_range.2 hb⟩
    refine ⟨⨆ j, root j, ⟨?_, ciSup_le hb⟩, ?_⟩
    · exact (Real.rpow_nonneg (h0 _) _).trans (le_ciSup hbounded 0)
    · exact tendsto_atTop_ciSup (positive_roots_mono ha ha0 hlog) hbounded

end ReflectionMoments
theorem PlaneSpinMoments.proof : PlaneSpinMoments.Stmt := by
  intro n hn β hβ μ hμ
  have hzero := ReflectionMoments.axial_zero μ
  have hnonneg := ReflectionMoments.axial_nonneg hβ.le hμ
  have hbound := ReflectionMoments.axial_le_one μ
  have hlog := ReflectionMoments.axial_logConvex hβ.le hμ
  have hanti := ReflectionMoments.antitone_of_bounded_logConvex hnonneg hbound hlog
  exact ⟨hzero, hanti, hnonneg, ReflectionMoments.root_limit hnonneg hzero hbound hanti hlog⟩

theorem PlaneTransverseCorrelation.proof : PlaneTransverseCorrelation.Stmt := by
  intro n hn β hβ μ hμ t _ s
  obtain ⟨k, r, hr, rfl⟩ := ReflectionMoments.cut_distance t
  have h := ReflectionMoments.cut_moments hβ.le hμ r hr k k (s : ZMod 0)
  change |ReflectionMoments.correlation μ.1 0 ((k + k + r : ℕ), (s : ZMod 0))| ≤ _
  exact abs_le_of_sq_le_sq (by simpa only [pow_two] using h.2) h.1

end SigmaModel
