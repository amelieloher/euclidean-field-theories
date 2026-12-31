module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.Jets.Chart
import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet

/-!
# Rotation jet estimates for SquareErrorTangent (L1363–L1374)

Use the operator norm on finite rotation pullbacks to apply the mixed product rule.
-/

public section

namespace SigmaModel.ExpSquareTangent

open ContinuousLinearMap ObsJets
open scoped Topology

variable {I : Type} {n : ℕ}
variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth rotation pullback with operator-norm bounds through eight derivatives. -/
def PullbackBound (u : ℝ) (V : Config I n) (f : Config I n → F) (a : ℝ) : Prop :=
  (∀ m (A : Fin m → I → Skew n),
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => f (rotateSpins A z V)) 0) ∧
  ∀ m ≤ 8, ∀ A : Fin m → I → Skew n,
    (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
    ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0‖ ≤ a

theorem PullbackBound.toJetAt {u : ℝ} {V : Config I n} {f : Config I n → F} {a : ℝ}
    (h : PullbackBound u V f a) : JetAt 8 u f V a := by
  refine ⟨fun m A => (h.1 m A).of_le (by simp), fun m hm A hA => ?_⟩
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.2 m hm A hA m hm)
  simp [Pi.norm_single]

theorem PullbackBound.mono {u : ℝ} {V : Config I n} {f : Config I n → F} {a b : ℝ}
    (h : PullbackBound u V f a) (hab : a ≤ b) : PullbackBound u V f b :=
  ⟨h.1, fun m hm A hA j hj => (h.2 m hm A hA j hj).trans hab⟩

theorem PullbackBound.const (u : ℝ) (V : Config I n) (c : F) :
    PullbackBound u V (fun _ => c) ‖c‖ := by
  refine ⟨fun _ _ => contDiffAt_const, fun m hm A hA j hj => ?_⟩
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp [iteratedFDeriv_succ_const]

variable {u : ℝ} {V : Config I n}

theorem PullbackBound.add {f g : Config I n → F} {a b : ℝ}
    (hf : PullbackBound u V f a) (hg : PullbackBound u V g b) :
    PullbackBound u V (fun q => f q + g q) (a + b) := by
  refine ⟨fun m A => (hf.1 m A).add (hg.1 m A), fun m hm A hA j hj => ?_⟩
  rw [show (fun z => f (rotateSpins A z V) + g (rotateSpins A z V)) =
      (fun z => f (rotateSpins A z V)) + (fun z => g (rotateSpins A z V)) by rfl,
    iteratedFDeriv_add_apply ((hf.1 m A).of_le (by simp)) ((hg.1 m A).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 m hm A hA j hj) (hg.2 m hm A hA j hj))

theorem PullbackBound.smul {f : Config I n → F} {a : ℝ}
    (hf : PullbackBound u V f a) (c : ℝ) :
    PullbackBound u V (fun q => c • f q) (|c| * a) := by
  refine ⟨fun m A => (hf.1 m A).const_smul c, fun m hm A hA j hj => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' ((hf.1 m A).of_le (by simp)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 m hm A hA j hj) (abs_nonneg _)

theorem PullbackBound.sub {f g : Config I n → F} {a b : ℝ}
    (hf : PullbackBound u V f a) (hg : PullbackBound u V g b) :
    PullbackBound u V (fun q => f q - g q) (a + b) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem PullbackBound.sum {J : Type*} (s : Finset J) {f : J → Config I n → F}
    {a : J → ℝ} (hf : ∀ i ∈ s, PullbackBound u V (f i) (a i)) :
    PullbackBound u V (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PullbackBound.const u V (0 : F))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem PullbackBound.map {f : Config I n → E} {a : ℝ}
    (hf : PullbackBound u V f a) (L : E →L[ℝ] F) :
    PullbackBound u V (fun q => L (f q)) (‖L‖ * a) := by
  refine ⟨fun m A => L.contDiff.contDiffAt.comp 0 (hf.1 m A), fun m hm A hA j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (L ∘ fun z => f (rotateSpins A z V)) 0‖ ≤ _
  rw [L.iteratedFDeriv_comp_left ((hf.1 m A).of_le (by simp)) le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hf.2 m hm A hA j hj) (norm_nonneg _))

theorem PullbackBound.bilinear {f : Config I n → E} {g : Config I n → F}
    {a b : ℝ} (hf : PullbackBound u V f a) (hg : PullbackBound u V g b)
    (L : E →L[ℝ] F →L[ℝ] W) :
    PullbackBound u V (fun q => L (f q) (g q)) (‖L‖ * 256 * a * b) := by
  refine ⟨fun m A => (L.contDiff.contDiffAt.comp 0 (hf.1 m A)).clm_apply (hg.1 m A),
    fun m hm A hA j hj => ?_⟩
  have ha := (norm_nonneg _).trans (hf.2 m hm A hA 0 (by omega))
  have hb := (norm_nonneg _).trans (hg.2 m hm A hA 0 (by omega))
  obtain ⟨s, hs, hd⟩ := (hf.1 m A).contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨t, ht, hd'⟩ := (hg.1 m A).contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨v, hv, hvo, hv₀⟩ := mem_nhds_iff.mp (Filter.inter_mem hs ht)
  rw [← iteratedFDerivWithin_of_isOpen j hvo hv₀]
  apply (L.norm_iteratedFDerivWithin_le_of_bilinear
    (hd.mono fun z hz => (hv hz).1) (hd'.mono fun z hz => (hv hz).2)
    hvo.uniqueDiffOn hv₀ le_rfl).trans
  simp only [iteratedFDerivWithin_of_isOpen _ hvo hv₀]
  calc
    _ ≤ ‖L‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (a * b) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg L)
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf.2 m hm A hA i (hi'.trans hj))
          (hg.2 m hm A hA (j - i) ((Nat.sub_le _ _).trans hj))
          (norm_nonneg _) ha) (by positivity)
    _ = ‖L‖ * 2 ^ j * a * b := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
      ring
    _ ≤ _ := by
      gcongr
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans (by norm_num)

theorem PullbackBound.inner {f g : Config I n → Amb n} {a b : ℝ}
    (hf : PullbackBound u V f a) (hg : PullbackBound u V g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    PullbackBound u V (fun q => inner ℝ (f q) (g q)) (256 * a * b) := by
  apply (hf.bilinear hg (innerSL ℝ)).mono
  have h : ‖(innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    apply opNorm_le_bound _ (norm_nonneg _)
    intro w
    exact abs_real_inner_le_norm v w
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 256 * a * b by positivity)]

theorem PullbackBound.smulFunction {f : Config I n → ℝ} {g : Config I n → F}
    {a b : ℝ} (hf : PullbackBound u V f a) (hg : PullbackBound u V g b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    PullbackBound u V (fun q => f q • g q) (256 * a * b) := by
  apply (hf.bilinear hg (lsmul ℝ ℝ)).mono
  nlinarith only [mul_le_mul_of_nonneg_right (norm_smul_bilinear (W := F))
    (show 0 ≤ 256 * a * b by positivity)]

private theorem rotation_eq {m : ℕ} (A : Fin m → I → Skew n) (x : I)
    {w : ℝ} (hw : w ≠ 0) (z : Fin m → ℝ) :
    (rotateSpins A z V x : Amb n) =
      rotated w (V x) (parameterGenerator (fun j => A j x) w⁻¹) z := by
  rw [rotateSpins_ambient, rotated, parameterGenerator_apply, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  field_simp

private theorem generator_bound {m : ℕ} (A : Fin m → I → Skew n) (x : I)
    {w : ℝ} (hw : 0 < w) (hm : (m : ℝ) * u ≤ w) (hu : 0 ≤ u)
    (hA : ∀ j y v, ‖Matrix.toEuclideanLin (A j y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    ‖parameterGenerator (fun j => A j x) w⁻¹‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro z
  rw [parameterGenerator_apply, one_mul]
  have hmat (j : Fin m) : ‖matrixEnd n (A j x)‖ ≤ u := by
    apply opNorm_le_bound _ hu
    intro v
    simpa only [matrixEnd_apply] using hA j x v
  calc
    _ ≤ ∑ j, ‖(z j * w⁻¹) • matrixEnd n (A j x)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖z‖ * w⁻¹ * u := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, norm_mul, Real.norm_eq_abs w⁻¹, abs_of_pos (inv_pos.mpr hw)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_le_pi_norm z j)
        (inv_nonneg.mpr hw.le)) (hmat j) (norm_nonneg _) (by positivity)
    _ = ‖z‖ * (((m : ℝ) * u) / w) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      ring
    _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hw).mpr hm)

theorem spinDisplacement (x : I) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (huw : 8 * u ≤ w) (hu : 0 ≤ u) :
    PullbackBound u V (fun q => (q x : Amb n) - V x) w := by
  refine ⟨fun m A => ?_, fun m hm A hA j hj => ?_⟩
  · have he := fun z => rotation_eq (V := V) A x (one_ne_zero : (1 : ℝ) ≠ 0) z
    simp only [he]
    exact ((rotated_smooth 1 (V x) (parameterGenerator (fun j => A j x) (1 : ℝ)⁻¹)).sub
      contDiff_const).contDiffAt
  · let L := parameterGenerator (fun j => A j x) w⁻¹
    have hL : ‖L‖ ≤ 1 := generator_bound A x hw
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hu).trans huw) hu hA
    have he : (fun z => (rotateSpins A z V x : Amb n) - V x) =
        fun z => w • displacement w (V x) L z := by
      funext z
      rw [rotation_eq A x hw.ne']
      simp [displacement, L, smul_smul, hw.ne']
    rw [he, iteratedFDeriv_const_smul_apply' (displacement_smooth w (V x) L).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left (norm_displacement_derivative hw hw' (V x) L hL j)
      hw.le).trans_eq (mul_one _)

theorem spinRelative (x : I) (e : Amb n) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (huw : 8 * u ≤ w) (hu : 0 ≤ u) :
    PullbackBound u V (fun q => (q x : Amb n) - e) (w + ‖(V x : Amb n) - e‖) := by
  have h := (spinDisplacement (V := V) x hw hw' huw hu).add
    (PullbackBound.const u V ((V x : Amb n) - e))
  convert h using 1
  funext q
  abel

theorem PullbackBound.tang {f : Config I n → Amb n} {a : ℝ}
    (hf : PullbackBound u V f a) (ha : 0 ≤ a) (e : Sph n) :
    PullbackBound u V (fun q => tang (e : Amb n) (f q)) a := by
  have h := (hf.map (tangentPart e)).mono
    (mul_le_of_le_one_left ha (tangentPart_norm e))
  simpa only [tangentPart_apply, Bg.spinProj, SigmaModel.tang] using h

/-- Exact graph-chart remainder for two unit vectors (L1365–L1368). -/
theorem chartRemainder (p q : Sph n) :
    (q : Amb n) - p - tang (p : Amb n) q =
      (- (inner ℝ ((q : Amb n) - p) ((q : Amb n) - p)) / 2) • (p : Amb n) := by
  have he : inner ℝ ((q : Amb n) - p) ((q : Amb n) - p) =
      2 - 2 * inner ℝ (p : Amb n) (q : Amb n) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (q : Amb n) p]
    simp only [real_inner_self_eq_norm_sq,
      show ‖(q : Amb n)‖ = 1 by simp, show ‖(p : Amb n)‖ = 1 by simp]
    ring
  rw [he, SigmaModel.tang]
  module

theorem tangentRemainder (p q e : Sph n) :
    tang (e : Amb n) ((q : Amb n) - p - tang (p : Amb n) q) =
      (- (inner ℝ ((q : Amb n) - p) ((q : Amb n) - p)) / 2) •
        tang (e : Amb n) ((p : Amb n) - e) := by
  rw [chartRemainder]
  have h (v : Amb n) : tang (e : Amb n) v = tangentPart e v := by
    simp [tangentPart_apply, Bg.spinProj, SigmaModel.tang]
  rw [h, map_smul, h, map_sub]
  have hz : tangentPart e (e : Amb n) = 0 := by
    simp [tangentPart_apply, Bg.spinProj]
  rw [hz, sub_zero]

theorem siteRemainder (x : I) (q e : Sph n) {w a b : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (huw : 8 * u ≤ w) (hu : 0 ≤ u)
    (ha : w + ‖(V x : Amb n) - q‖ ≤ a) (hb : w + ‖(V x : Amb n) - e‖ ≤ b) :
    PullbackBound u V (fun Z => tang (e : Amb n)
      ((q : Amb n) - Z x - tang (Z x : Amb n) q)) (32768 * a ^ 2 * b) := by
  have ha0 : 0 ≤ a := (by positivity : 0 ≤ w + ‖(V x : Amb n) - q‖).trans ha
  have hb0 : 0 ≤ b := (by positivity : 0 ≤ w + ‖(V x : Amb n) - e‖).trans hb
  have hd := (spinRelative (V := V) x (q : Amb n) hw hw' huw hu).mono ha
  have ht := ((spinRelative (V := V) x (e : Amb n) hw hw' huw hu).mono hb).tang hb0 e
  have hh := (hd.inner hd ha0 ha0).smul (-1 / 2)
  have h := hh.smulFunction ht (by positivity) hb0
  convert h using 1
  · funext Z
    rw [tangentRemainder]
    simp only [smul_eq_mul]
    rw [show ((q : Amb n) - Z x) = -((Z x : Amb n) - q) by abel, inner_neg_left,
      inner_neg_right, neg_neg]
    congr 1
    ring
  · rw [abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
    ring

theorem siteCoord (x : I) (q : Sph n) {w a : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (huw : 8 * u ≤ w) (hu : 0 ≤ u)
    (ha : w + ‖(V x : Amb n) - q‖ ≤ a) :
    PullbackBound u V (fun Z => tang (Z x : Amb n) q) (262145 * a) := by
  have ha0 : 0 ≤ a := (by positivity : 0 ≤ w + ‖(V x : Amb n) - q‖).trans ha
  have hd := ((spinRelative (V := V) x (q : Amb n) hw hw' huw hu).mono ha).smul (-1)
  simp only [abs_neg, abs_one, one_mul, neg_one_smul] at hd
  have hspin := (spinDisplacement (V := V) x hw hw' huw hu).add
    (PullbackBound.const u V (V x : Amb n))
  simp only [sub_add_cancel, show ‖(V x : Amb n)‖ = 1 by simp] at hspin
  have hsp := hspin.mono (show w + 1 ≤ 2 by linarith)
  have hinner := hsp.inner hd (by norm_num) ha0
  have hmul := hinner.smulFunction hsp (by positivity) (by norm_num)
  -- The projection in the moving frame is bounded by the chord and its derivatives.
  have hh := hd.sub hmul
  have he : (fun Z : Config I n => tang (Z x : Amb n) q) =
      fun Z : Config I n => -((Z x : Amb n) - q) -
        inner ℝ (Z x : Amb n) (-((Z x : Amb n) - q)) • (Z x : Amb n) := by
    funext Z
    simp only [SigmaModel.tang, neg_sub, inner_sub_right, real_inner_self_eq_norm_sq,
      show ‖(Z x : Amb n)‖ = 1 by simp]
    module
  rw [he]
  -- The mixed Leibniz estimate in operator norm is sufficient here.
  exact hh.mono (by nlinarith)

theorem norm_tang_le (e : Sph n) (v : Amb n) : ‖tang (e : Amb n) v‖ ≤ ‖v‖ := by
  have h := (tangentPart e).le_opNorm v
  have h' := h.trans (mul_le_of_le_one_left (norm_nonneg v) (tangentPart_norm e))
  simpa only [tangentPart_apply, Bg.spinProj, SigmaModel.tang] using h'

/-- Normalization changes a weighted mean only in its nearly normal direction (L1368). -/
theorem normalizationCorrection {J : Type} (S : Finset J) (c : J → ℝ) (q : J → Sph n)
    (e : Sph n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (hc : ∀ k ∈ S, 0 ≤ c k) (hs : ∑ k ∈ S, c k = 1)
    (hq : ∀ k ∈ S, ‖(q k : Amb n) - e‖ ≤ a) :
    let m := ∑ k ∈ S, c k • (q k : Amb n)
    ‖tang (e : Amb n) (m - ‖m‖⁻¹ • m)‖ ≤ a ^ 3 := by
  classical
  dsimp only
  let m := ∑ k ∈ S, c k • (q k : Amb n)
  change ‖tang (e : Amb n) (m - ‖m‖⁻¹ • m)‖ ≤ _
  have hm : ‖m‖ ≤ 1 := by
    calc
      ‖m‖ ≤ ∑ k ∈ S, ‖c k • (q k : Amb n)‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, c k := Finset.sum_congr rfl fun k hk => by
        simp [norm_smul, abs_of_nonneg (hc k hk)]
      _ = 1 := hs
  have he : ‖m - (e : Amb n)‖ ≤ a := by
    rw [show m - (e : Amb n) = ∑ k ∈ S, c k • ((q k : Amb n) - e) by
      simp [m, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs]]
    calc
      _ ≤ ∑ k ∈ S, ‖c k • ((q k : Amb n) - e)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ S, c k * a := Finset.sum_le_sum fun k hk => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc k hk)]
        exact mul_le_mul_of_nonneg_left (hq k hk) (hc k hk)
      _ = a := by rw [← Finset.sum_mul, hs, one_mul]
  have hinner : 1 - a ^ 2 / 2 ≤ inner ℝ (e : Amb n) m := by
    rw [show inner ℝ (e : Amb n) m = ∑ k ∈ S, c k * inner ℝ (e : Amb n) (q k) by
      simp [m, inner_sum, real_inner_smul_right]]
    calc
      _ = ∑ k ∈ S, c k * (1 - a ^ 2 / 2) := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
        apply mul_le_mul_of_nonneg_left _ (hc k hk)
        have h : ‖(q k : Amb n) - e‖ ^ 2 ≤ a ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hq k hk) 2
        rw [norm_sub_sq_real, show ‖(q k : Amb n)‖ = 1 by simp,
          show ‖(e : Amb n)‖ = 1 by simp, real_inner_comm (e : Amb n) (q k : Amb n)] at h
        linarith
  have hlow : 1 - a ^ 2 / 2 ≤ ‖m‖ :=
    hinner.trans (by simpa using real_inner_le_norm (e : Amb n) m)
  have hpos : 1 / 2 ≤ ‖m‖ := by nlinarith
  have hi : |1 - ‖m‖⁻¹| ≤ a ^ 2 := by
    have hn : 0 < ‖m‖ := by linarith
    have hinv : 1 ≤ ‖m‖⁻¹ := (one_le_inv₀ hn).mpr hm
    rw [abs_of_nonpos (sub_nonpos.mpr hinv), neg_sub]
    calc
      ‖m‖⁻¹ - 1 = (1 - ‖m‖) / ‖m‖ := by field_simp
      _ ≤ a ^ 2 := (div_le_iff₀ hn).mpr (by
        nlinarith [mul_le_mul_of_nonneg_left hpos (sq_nonneg a)])
  have hproj : ‖tang (e : Amb n) m‖ ≤ a := by
    have hp : tangentPart e (e : Amb n) = 0 := by simp [tangentPart_apply, Bg.spinProj]
    have h := norm_tang_le e (m - (e : Amb n))
    simp only [show ∀ v : Amb n, tang (e : Amb n) v = tangentPart e v from
      fun v => by simp [tangentPart_apply, Bg.spinProj, SigmaModel.tang],
      map_sub, hp, sub_zero] at h ⊢
    exact h.trans he
  have heq : tang (e : Amb n) (m - ‖m‖⁻¹ • m) =
      (1 - ‖m‖⁻¹) • tang (e : Amb n) m := by
    simp only [show ∀ v : Amb n, tang (e : Amb n) v = tangentPart e v from
      fun v => by simp [tangentPart_apply, Bg.spinProj, SigmaModel.tang], map_sub, map_smul,
      sub_smul, one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hi hproj (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem jetAdd {f g : Config I n → F} {a b : ℝ}
    (hf : JetAt 8 u f V a) (hg : JetAt 8 u g V b) :
    JetAt 8 u (fun q => f q + g q) V (a + b) := by
  refine ⟨fun m A => (hf.1 m A).add (hg.1 m A), fun m hm A hA => ?_⟩
  rw [show (fun z => f (rotateSpins A z V) + g (rotateSpins A z V)) =
      (fun z => f (rotateSpins A z V)) + (fun z => g (rotateSpins A z V)) by rfl,
    iteratedFDeriv_add_apply ((hf.1 m A).of_le (by exact_mod_cast hm))
      ((hg.1 m A).of_le (by exact_mod_cast hm))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 m hm A hA) (hg.2 m hm A hA))

theorem jetTang {f : Config I n → Amb n} {a : ℝ} (hf : JetAt 8 u f V a) (e : Sph n) :
    JetAt 8 u (fun q => tang (e : Amb n) (f q)) V a := by
  have ht : (fun q => tang (e : Amb n) (f q)) = fun q => tangentPart e (f q) := by
    funext q
    simp [tangentPart_apply, Bg.spinProj, SigmaModel.tang]
  rw [ht]
  refine ⟨fun m A => (tangentPart e).contDiff.contDiffAt.comp 0 (hf.1 m A), fun m hm A hA => ?_⟩
  change ‖iteratedFDeriv ℝ m ((tangentPart e) ∘ fun z => f (rotateSpins A z V)) 0 _‖ ≤ _
  rw [(tangentPart e).iteratedFDeriv_comp_left ((hf.1 m A).of_le (by exact_mod_cast hm)) le_rfl]
  change ‖tangentPart e (iteratedFDeriv ℝ m (fun z => f (rotateSpins A z V)) 0 _)‖ ≤ _
  rw [tangentPart_apply, show ∀ v : Amb n, Bg.spinProj (e : Amb n) v =
    tang (e : Amb n) v from fun _ => rfl]
  exact (norm_tang_le e _).trans (hf.2 m hm A hA)

theorem jetMono {f : Config I n → F} {a b : ℝ} (hf : JetAt 8 u f V a) (h : a ≤ b) :
    JetAt 8 u f V b := ⟨hf.1, fun m hm A hA => (hf.2 m hm A hA).trans h⟩

theorem jetCongr {f g : Config I n → F} {a : ℝ} (hf : JetAt 8 u f V a)
    (he : ∀ m (A : Fin m → I → Skew n),
      (fun z => f (rotateSpins A z V)) =ᶠ[nhds 0] (fun z => g (rotateSpins A z V))) :
    JetAt 8 u g V a := by
  refine ⟨fun m A => (hf.1 m A).congr_of_eventuallyEq (he m A).symm, fun m hm A hA => ?_⟩
  rw [← ((he m A).iteratedFDeriv ℝ m).eq_of_nhds]
  exact hf.2 m hm A hA

theorem spinRotation_zero {m : ℕ} (A : Fin m → I → Skew n) (x : I) :
    (rotateSpins A 0 V x : Amb n) = V x := by
  rw [rotation_eq A x (one_ne_zero : (1 : ℝ) ≠ 0)]
  simp

theorem spinRotation_smooth {m : ℕ} (A : Fin m → I → Skew n) (x : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (rotateSpins A z V x : Amb n)) := by
  simpa only [rotation_eq A x (one_ne_zero : (1 : ℝ) ≠ 0)] using
    rotated_smooth 1 (V x) (parameterGenerator (fun j => A j x) (1 : ℝ)⁻¹)

end SigmaModel.ExpSquareTangent
