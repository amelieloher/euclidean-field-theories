module

public import SigmaModel.Statements.Bg.Sphere.DerivativeRules
public import Mathlib.Data.Nat.Choose.Sum

/-!
# RotWordAmbient

The pointwise conversion needed for the exact rate at L2742 and L3282–L3284.
At each step, the product rule applies to the Fréchet derivative and a linear
site generator. The generator bound uses the sup norm, independently of the
number of sites.
The bilinear evaluation bound uses
Mathlib's `Mathlib/Analysis/Calculus/ContDiff/Bounds.lean` (Apache-2.0).
-/

public section

namespace SigmaModel.Bg

private theorem normSiteGeneratorApply {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (x : ι) (A : Amb n →L[ℝ] Amb n) (p : ι → Amb n) :
    ‖siteGenerator x A p‖ ≤ ‖A‖ * ‖p x‖ := by
  change ‖(Pi.single x (A (p x)) : ι → Amb n)‖ ≤ _
  rw [Pi.norm_single]
  exact A.le_opNorm _

private theorem normIteratedLinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V) (p : V) (hL : ‖L‖ ≤ 1) (hp : ‖L p‖ ≤ 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i L p‖ ≤ 1 := by
  cases i with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hp
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑L) = fun _ => L from
      funext fun _ => L.fderiv]
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL
    | succ i => simp [iteratedFDeriv_succ_const]

private theorem normLinearFieldJet {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : V → E) (L : V →L[ℝ] V) (p : V) (hL : ‖L‖ ≤ 1) (hp : ‖L p‖ ≤ 1)
    (r : ℕ) (N : ℝ) (hF : ContDiffAt ℝ (↑(r + 1) : WithTop ENat) F p)
    (hN : ∀ j, 1 ≤ j → j ≤ r + 1 → ‖iteratedFDeriv ℝ j F p‖ ≤ N) :
    ‖iteratedFDeriv ℝ r (fun v => fderiv ℝ F v (L v)) p‖ ≤ (2 : ℝ) ^ r * N := by
  have hd : ContDiffAt ℝ (r : WithTop ENat) (fderiv ℝ F) p :=
    ContDiffAt.fderiv_right_succ (by exact_mod_cast hF)
  obtain ⟨s, hs, hds⟩ := hd.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUs, hU, hpU⟩ := mem_nhds_iff.mp hs
  let B : (V →L[ℝ] E) →L[ℝ] V →L[ℝ] E :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ E)
  have hB : ‖B‖ ≤ 1 := by
    simp only [B, ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.apply]
    exact ContinuousLinearMap.norm_id_le
  have hball := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hds.mono hUs) L.contDiff.contDiffOn hU.uniqueDiffOn hpU (n := r) le_rfl hB
  rw [iteratedFDerivWithin_of_isOpen r hU hpU] at hball
  refine hball.trans ?_
  have hbinom : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [← hbinom, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [iteratedFDerivWithin_of_isOpen i hU hpU,
    iteratedFDerivWithin_of_isOpen (r - i) hU hpU, norm_iteratedFDeriv_fderiv]
  have hiN := hN (i + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hiN (by positivity))
    (normIteratedLinear L p hL hp (r - i)) (norm_nonneg _)
    (mul_nonneg (by positivity) ((norm_nonneg _).trans hiN))

private theorem rotWordAppendSingleton {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (w : List (ι × (Amb n →L[ℝ] Amb n))) (a : ι × (Amb n →L[ℝ] Amb n))
    (F : (ι → Amb n) → E) :
    rotWord (w ++ [a]) F = rotWord w (rotDeriv a.1 a.2 F) := by
  induction w with
  | nil => cases a; rfl
  | cons c w ih =>
    rcases c with ⟨x, A⟩
    simp only [List.cons_append, rotWord, ih]

private noncomputable def wordConstant : ℕ → ℝ
  | 0 => 1
  | r + 1 => wordConstant r * (2 : ℝ) ^ r

private theorem wordConstantPos (r : ℕ) : 0 < wordConstant r := by
  induction r with
  | zero => exact zero_lt_one
  | succ r ih => exact mul_pos ih (pow_pos zero_lt_two r)

private theorem singleRotationJet {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : ‖A‖ ≤ 1)
    (F : (ι → Amb n) → E) (q : Config ι n) (r : ℕ) (N : ℝ)
    (hF : ContDiffAt ℝ (↑(r + 1) : WithTop ENat) F (ambientConfig q))
    (hN : ∀ j, 1 ≤ j → j ≤ r + 1 → ‖iteratedFDeriv ℝ j F (ambientConfig q)‖ ≤ N) :
    ContDiffAt ℝ (r : WithTop ENat) (rotDeriv x A F) (ambientConfig q) ∧
      ∀ i ≤ r, ‖iteratedFDeriv ℝ i (rotDeriv x A F) (ambientConfig q)‖ ≤ (2 : ℝ) ^ r * N := by
  let L := siteGenerator x A
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    exact (normSiteGeneratorApply x A p).trans
      (mul_le_mul hA (norm_le_pi_norm p x) (norm_nonneg _) zero_le_one)
  have hp : ‖L (ambientConfig q)‖ ≤ 1 := by
    have hnorm : ‖ambientConfig q x‖ = 1 := mem_sphere_zero_iff_norm.mp (q x).property
    exact (normSiteGeneratorApply x A _).trans (by rwa [hnorm, mul_one])
  have hd : ContDiffAt ℝ (r : WithTop ENat) (fderiv ℝ F) (ambientConfig q) :=
    ContDiffAt.fderiv_right_succ (by exact_mod_cast hF)
  refine ⟨hd.clm_apply L.contDiff.contDiffAt, fun i hi => ?_⟩
  have hi' : (↑(i + 1) : WithTop ENat) ≤ ↑(r + 1) := by
    exact_mod_cast Nat.succ_le_succ hi
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 1 le_rfl (Nat.succ_le_succ (Nat.zero_le r)))
  exact (normLinearFieldJet F L _ hL hp i N (hF.of_le hi') fun j hj hji =>
    hN j hj (hji.trans (Nat.succ_le_succ hi))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hN0)

private theorem normWordFromAmbient {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (w : List (ι × (Amb n →L[ℝ] Amb n))) (F : (ι → Amb n) → E) (q : Config ι n) (N : ℝ)
    (hF : ContDiffAt ℝ (w.length : WithTop ENat) F (ambientConfig q))
    (hN : ∀ i ≤ w.length, (w ≠ [] → 1 ≤ i) → ‖iteratedFDeriv ℝ i F (ambientConfig q)‖ ≤ N)
    (hw : ∀ a ∈ w, ‖a.2‖ ≤ 1) :
    ‖rotWord w F (ambientConfig q)‖ ≤ wordConstant w.length * N := by
  induction w using List.reverseRecOn generalizing F N with
  | nil =>
    simpa only [rotWord, List.length_nil, wordConstant, one_mul, norm_iteratedFDeriv_zero]
      using hN 0 (by simp) (by simp)
  | append_singleton w a ih =>
    have hr : (w ++ [a]).length = w.length + 1 := by simp
    rw [hr] at hF hN
    have ha := hw a (List.mem_append_right w (List.mem_singleton_self a))
    have hstep := singleRotationJet a.1 a.2 ha F q w.length N hF
      (fun i hi hir => hN i hir (fun _ => hi))
    rw [rotWordAppendSingleton, hr, wordConstant]
    exact (ih _ _ hstep.1 (fun i hi _ => hstep.2 i hi)
      (fun c hc => hw c (List.mem_append_left [a] hc))).trans_eq (mul_assoc _ _ _).symm

theorem RotWordAmbient.proof : RotWordAmbient.Stmt := by
  intro r hr
  refine ⟨wordConstant r, wordConstantPos r, ?_⟩
  intro ι E _ _ _ _ n F q N hF hN w hw hletters
  subst r
  exact normWordFromAmbient w F q N hF
    (fun i hi hpos => hN i (hpos (by rintro rfl; simp at hr)) hi) hletters

end SigmaModel.Bg
