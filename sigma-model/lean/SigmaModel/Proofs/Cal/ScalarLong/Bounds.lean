module

public import SigmaModel.Proofs.Cal.ScalarLong.Fluct
public import SigmaModel.Proofs.Cal.ScalarLong.Tools
public import SigmaModel.Statements.Cal.Cancel

/-!
# The test and the fluctuation of the long arithmetic error
For `CalScalarLong`, P2:L5041–5062. The posterior bounds in the coordinates of averaged spins,
the hypotheses of `l.cal.cancel` for the conditional mean of the defect, the interpolated bound
of the averaged fluctuation and the split of the defect into these parts.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory hiding average
open ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {z : Fin s.J → ℝ}

/-- Agreement of the coordinate means of averaged spins for two starting fields. -/
@[expose] def AgreeCoord (E : Reference D true) (r : Cal.Rules) (C c : ℝ) (P : ℕ) : Prop :=
  ∀ (k m : Fin (s.J+1)), k ≤ m → letI := s.levelNeZero hs true m
    ∀ (x : s.LevelSite true m) (a : Fin s.n) (V V' : Level s true m),
    V ∈ levelSupport D r.t true m → V' ∈ levelSupport D r.t true m →
    ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood {x} radius) →
      |(∫ v, avgV hs k m x v a ∂E.givenV m V) - ∫ v, avgV hs k m x v a ∂E.givenV m V'| ≤
        C * (D.b m.val)^P * 2^P * Real.exp (-c*radius)

/-- Covariance of the coordinates of averaged spins for one starting field. -/
@[expose] def CovCoord (E : Reference D true) (r : Cal.Rules) (C c : ℝ) (P : ℕ) : Prop :=
  ∀ (k m : Fin (s.J+1)), k ≤ m → ∀ (x y : s.LevelSite true m),
    ∀ V ∈ levelSupport D r.t true m, ∀ a : Fin s.n,
      |(∫ v, avgV hs k m x v a * avgV hs k m y v a ∂E.givenV m V) -
        (∫ v, avgV hs k m x v a ∂E.givenV m V) * ∫ v, avgV hs k m y v a ∂E.givenV m V| ≤
        C * (D.b m.val)^P * 3^P * Real.exp (-c * siteDist x y)

theorem agreeCoord_of {E : Reference D true} (hE : E.Valid r) {C c : ℝ} {P : ℕ}
    (h : ∀ (app : Bool) (i : Fin (s.J+1)), letI := s.levelNeZero hs true i
      ∀ (A : Finset (s.LevelSite true i)), A.Nonempty →
      ∀ j : Target s, j.level ≤ i →
      ∀ f : Level s true j.level → ℝ,
        LocalTest hs true i A j f → FourthBound r E app i j f →
      ∀ V V', V ∈ startSupport D r true app i → V' ∈ startSupport D r true app i →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
        |(∫ z, f (j.field z) ∂E.reverseRun app i V) -
          ∫ z, f (j.field z) ∂E.reverseRun app i V'| ≤
            C * (D.b i.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius)) :
    AgreeCoord E r C c P := by
  intro k m hk
  have _ := s.levelNeZero hs true m
  intro x a V V' hV hV' radius hEq
  have h1 := h false m {x} (Finset.singleton_nonempty x) (some k) hk _ (local_coord k m x a)
    (fourth_coord hE k m x a) V V' hV hV' radius hEq
  rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two] at h1
  exact h1

theorem covCoord_of {E : Reference D true} (hE : E.Valid r) {C c : ℝ} {P : ℕ}
    (h : ∀ (app : Bool) (i : Fin (s.J+1)), letI := s.levelNeZero hs true i
      ∀ (A B : Finset (s.LevelSite true i)), A.Nonempty → B.Nonempty →
      ∀ j k : Target s, j.level ≤ i → k.level ≤ i →
      ∀ (f : Level s true j.level → ℝ) (g : Level s true k.level → ℝ),
        LocalTest hs true i A j f → LocalTest hs true i B k g →
        FourthBound r E app i j f → FourthBound r E app i k g →
      ∀ V ∈ startSupport D r true app i,
        let μ := E.reverseRun app i V
        |(∫ z, f (j.field z) * g (k.field z) ∂μ) -
          (∫ z, f (j.field z) ∂μ)*(∫ z, g (k.field z) ∂μ)| ≤
          C * (D.b i.val)^P * (1+(A.card : ℝ)+B.card)^P *
            Real.exp (-c*Hist.setDistance A B)) :
    CovCoord E r C c P := by
  intro k m hk x y V hV a
  have _ := s.levelNeZero hs true m
  have h1 := h false m {x} {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)
    (some k) (some k) hk hk _ _ (local_coord k m x a) (local_coord k m y a)
    (fourth_coord hE k m x a) (fourth_coord hE k m y a) V hV
  dsimp only at h1
  rw [setDistance_singleton, Finset.card_singleton, Finset.card_singleton, Nat.cast_one,
    show (1:ℝ)+1+1 = 3 by norm_num] at h1
  exact h1

/-- The conditional mean of the defect propagates by one reverse step and one average. -/
theorem test_propagation {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (i : Fin s.J) (hz : |z i| ≤ 3/2) (w0 : Fin (s.J+1)) :
    TestPropagation r E (some false) (fun k a => blockLift k a) 1 i.succ w0
      (fun m x V => vecTensor s.n (testF E z i m x V)) := by
  refine ⟨fun h => by simp at h, fun _ m hm _ x a V hV => ?_, fun k hk _ y V hV => ?_⟩
  · rw [← shiftEquiv_eq]
    exact congrArg (vecTensor s.n) (testF_shift hE hsup i hz m hm x a V hV)
  · have hint : ∀ x, ∫ q, vecTensor s.n (testF E z i k.castSucc x q) ∂stepK E k V =
        (vecTensor s.n).toContinuousLinearMap
          (∫ q, testF E z i k.castSucc x q ∂stepK E k V) :=
      fun x => (vecTensor s.n).integral_comp_comm _
    change vecTensor s.n (testF E z i k.succ y V) =
      average s hs true k.castSucc k.succ
        (fun x => ∫ q, vecTensor s.n (testF E z i k.castSucc x q) ∂stepK E k V) y
    rw [testF_succ hE i hz k hk y hV, funext hint]
    exact (average_clm (hs := hs) (vecTensor s.n).toContinuousLinearMap _ _ _ y).symm

/-- The bounds of the test required by `l.cal.cancel`, with constants relative to the coarse
step. -/
theorem test_bounds {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (hCL : 0 < r.CL) (hsn : s.n = r.n) (i : Fin s.J) (hz : |z i| ≤ 3/2) (w0 : Fin (s.J+1))
    {C c : ℝ} {P : ℕ} (hC : 0 ≤ C) (h : AgreeCoord E r C c P) :
    TestBounds D r 1 i.succ w0 (5/2) (5/2 * (r.n * (C * (r.CL^2)^P * 2^P))) c P
      (fun m x V => vecTensor s.n (testF E z i m x V)) := by
  intro m hm _
  have _ := s.levelNeZero hs true m
  intro x
  refine ⟨(vecTensor s.n).continuous.measurable.comp (measurable_testF E i m x),
    fun V hV => ⟨?_, vecTensor_mem _ _, fun g => ?_⟩, fun V V' hV hV' radius hEq => ?_⟩
  · rw [(vecTensor s.n).norm_map]
    exact norm_testF hE i hz m x V
  · change vecTensor s.n (testF E z i m x (rotConfig g V)) =
      Bg.tensorRot g (vecTensor s.n (testF E z i m x V))
    rw [testF_rot hE hsup i hz g m hm x V hV, tensorRot_vecTensor]
  · rw [← map_sub, (vecTensor s.n).norm_map]
    have hbm : 0 ≤ D.b m.val := zero_le_one.trans (one_le_strength hE m)
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = C * (D.b m.val)^P * 2^P * Real.exp (-c*radius) := ⟨_, rfl⟩
    have h1 : ‖testF E z i m x V - testF E z i m x V'‖ ≤ 5/2 * (s.n * ε) := by
      refine testF_agree hE i hz m x V V' fun k hk a => ?_
      have hkm : k ≤ m := by
        rcases hk with rfl | rfl
        · exact (Fin.castSucc_lt_succ (i := i)).le.trans hm
        · exact hm
      rw [hε]
      exact h k m hkm x a V V' hV hV' radius hEq
    have h2 : (D.b m.val)^P ≤ (r.CL^2)^P * (D.b i.succ.val)^P := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hbm (strength_le hE hCL hm) P
    have h3 : ε ≤ C * ((r.CL^2)^P * (D.b i.succ.val)^P) * 2^P * Real.exp (-c*radius) := by
      rw [hε]
      gcongr
    refine h1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) (by norm_num)).trans_eq ?_)
    rw [hsn]
    ring

/-- The interpolated covariance bound beats every power of the strength, P2:L5055–5058. -/
theorem interpolated_le {A0 X b Lh M N q : ℝ} {P : ℕ} (hA0 : 0 ≤ A0) (hb : 1 ≤ b)
    (hLh : 0 < Lh) (hM : 0 ≤ M) (hq : 2 ≤ q) (hX : X ≤ A0 * b^P / Lh^2)
    (hpow : b^(N * (q-1) + P) ≤ M * Lh) :
    (Real.sqrt X)^((1:ℝ)/(q-1)) * 2^(1-(1:ℝ)/(q-1)) ≤
      2 * (Real.sqrt A0 * M)^((1:ℝ)/(q-1)) * b^(-N) := by
  set a : ℝ := 1/(q-1) with ha
  have ha0 : 0 ≤ a := div_nonneg zero_le_one (by linarith)
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb
  have hbP : 1 ≤ b^P := one_le_pow₀ hb
  have h1 : Real.sqrt X ≤ Real.sqrt A0 * (b^P / Lh) := by
    have h2 : X ≤ (Real.sqrt A0 * (b^P / Lh))^2 := by
      rw [mul_pow, Real.sq_sqrt hA0, div_pow, ← mul_div_assoc]
      refine hX.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hbP two_ne_zero) hA0
    refine (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq ?_)
    positivity
  have h3 : b^P / Lh ≤ M * b^(-(N * (q-1))) := by
    rw [Real.rpow_add hb0, Real.rpow_natCast] at hpow
    rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, div_le_div_iff₀ hLh (Real.rpow_pos_of_pos hb0 _),
      mul_comm (b^P)]
    exact hpow
  have h4 : Real.sqrt X ≤ (Real.sqrt A0 * M) * b^(-(N * (q-1))) := by
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
  have h5 : (Real.sqrt X)^a ≤ (Real.sqrt A0 * M)^a * b^(-N) := by
    refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h4 ha0).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) hM) (Real.rpow_nonneg hb0.le _),
      ← Real.rpow_mul hb0.le]
    congr 2
    rw [ha]
    have : q - 1 ≠ 0 := by linarith
    field_simp
  have h6 : (2:ℝ)^(1-a) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - a ≤ 1)).trans_eq ?_
    exact Real.rpow_one 2
  refine (mul_le_mul h5 h6 (Real.rpow_nonneg zero_le_two _) ?_).trans_eq (by ring)
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) _)
    (Real.rpow_nonneg hb0.le _)

/-- The average over the descendants two long lags up is a convex combination with small
squared weights, P2:L5050–5053. -/
theorem descendant_weights {w0 j : Fin (s.J+1)} (hwj : w0 ≤ j) {h : ℕ}
    (hh : h ≤ j.val - w0.val) (y : s.LevelSite true j) :
    letI := s.levelNeZero hs true w0
    ∃ π : s.LevelSite true w0 → ℝ, (∀ x, 0 ≤ π x) ∧ (∑ x, π x = 1) ∧
      (∑ x, π x^2 ≤ (((s.L : ℝ)^h)^2)⁻¹) ∧
      ∀ f : s.LevelSite true w0 → Amb s.n, average s hs true w0 j f y = ∑ x, π x • f x := by
  have _ := s.levelNeZero hs true w0
  obtain ⟨S, hS⟩ : ∃ S : Finset (s.LevelSite true w0),
      S = descendants s hs true w0 j {y} := ⟨_, rfl⟩
  have hScard : S.card = (s.L^(j.val - w0.val))^2 := hS ▸ card_descendants hwj y
  have hS0 : (0:ℝ) < S.card := by
    rw [hS]
    exact_mod_cast card_descendants_pos hwj y
  have hL : 2 ≤ s.L := hs.2.1
  refine ⟨fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0, fun x => ?_, ?_, ?_, fun f => ?_⟩
  · dsimp only
    split_ifs
    exacts [inv_nonneg.mpr hS0.le, le_rfl]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hS0.ne']
  · have h1 : ∀ x, (if x ∈ S then (S.card : ℝ)⁻¹ else 0)^2 =
        if x ∈ S then ((S.card : ℝ)⁻¹)^2 else 0 := fun x => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, sq, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
    have hLh : (0:ℝ) < (s.L : ℝ)^h := pow_pos (by exact_mod_cast (by omega : 0 < s.L)) _
    refine inv_anti₀ (pow_pos hLh 2) ?_
    rw [hScard]
    push_cast
    refine pow_le_pow_left₀ hLh.le (pow_le_pow_right₀ ?_ hh) 2
    exact_mod_cast (by omega : 1 ≤ s.L)
  · have h1 : ∀ x, (if x ∈ S then (S.card : ℝ)⁻¹ else 0) • f x =
        if x ∈ S then (S.card : ℝ)⁻¹ • f x else 0 := fun x => by
      split_ifs
      exacts [rfl, zero_smul _ _]
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.smul_sum, hS]
    rfl

/-- The averaged fluctuation is smaller than any power of the strength, P2:L5048–5058. -/
theorem fluct_lp (avg : CalWeightedAverage.Stmt.{0}) {cc : ℝ} (hcc : 0 < cc) :
    ∃ CW : ℝ, 0 < CW ∧ ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (r : Cal.Rules)
      (E : Reference D true), E.Valid r → 0 < r.CL → 1 < r.L → s.n = r.n → s.L = r.L →
      ∀ (Cc : ℝ) (P : ℕ), 0 ≤ Cc → CovCoord E r Cc cc P →
      ∀ (i : Fin s.J) (w0 : Fin (s.J+1)), i.succ ≤ w0 → 3 ≤ s.sideAt true w0 →
      ∀ ν : Measure (Level s true w0), Supported ν (levelSupport D r.t true w0) →
      ∀ p : ℝ≥0, 2 ≤ p →
      letI := s.levelNeZero hs true w0
      ∀ π : s.LevelSite true w0 → ℝ, (∀ x, 0 ≤ π x) → (∑ x, π x) = 1 →
      (∑ x, π x^2 ≤ (((s.L : ℝ)^longLag (D.b (i.val+1 : ℕ)))^2)⁻¹) →
      ∀ N : ℝ, 0 ≤ N → ∀ k ≤ w0,
        MemLp (fun v => ∑ x, π x • fluctZ E k w0 v x) p (E.restart w0 ν) ∧
        euclidLp (E.restart w0 ν) p (fun v => ∑ x, π x • fluctZ E k w0 v x) ≤
          2 * (Real.sqrt (CW * (r.n * (Cc * (r.CL^2)^P * 3^P))) *
              Real.exp ((N * ((p:ℝ)-1) + P)^2 / (4 * Real.log r.L)))^((1:ℝ)/((p:ℝ)-1)) *
            (D.b (i.val+1 : ℕ))^(-N) := by
  obtain ⟨CW, hCW, weighted⟩ := fluct_weighted avg hcc
  refine ⟨CW, hCW, ?_⟩
  intro s hs D r E hE hCL hr hsn hsL Cc P hCc hcov i w0 hiw hside ν hν p hp
  have _ := s.levelNeZero hs true w0
  intro π hπ0 hπ1 hπ2 N hN k hk
  have hq2 : (2:ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hb : 1 ≤ D.b (i.val+1 : ℕ) := one_le_strength hE i.succ
  have hb0 : 0 ≤ D.b (i.val+1 : ℕ) := zero_le_one.trans hb
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Cc * (r.CL^2 * D.b (i.val+1 : ℕ))^P * 3^P := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg hCc (pow_nonneg (mul_nonneg (sq_nonneg _) hb0) _))
      (pow_nonneg (by norm_num) _)
  have hcovB : ∀ x y : s.LevelSite true w0, ∀ V ∈ levelSupport D r.t true w0, ∀ c : Fin s.n,
      |(∫ v, avgV hs k w0 x v c * avgV hs k w0 y v c ∂E.givenV w0 V) -
        (∫ v, avgV hs k w0 x v c ∂E.givenV w0 V) *
          ∫ v, avgV hs k w0 y v c ∂E.givenV w0 V| ≤ B * Real.exp (-cc * siteDist x y) := by
    intro x y V hV c
    refine (hcov k w0 hk x y V hV c).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    rw [hB]
    have h2 : D.b w0.val ≤ r.CL^2 * D.b (i.val+1 : ℕ) := strength_le hE hCL hiw
    have h3 : 0 ≤ D.b w0.val := zero_le_one.trans (one_le_strength hE w0)
    gcongr
  obtain ⟨h1, h2⟩ := weighted s hs D r E hE k w0 hside B hB0 hcovB ν hν p hp π hπ0 hπ1
  refine ⟨h1, h2.trans ?_⟩
  have hLh : (0:ℝ) < (r.L : ℝ)^longLag (D.b (i.val+1 : ℕ)) :=
    pow_pos (by exact_mod_cast (by omega : 0 < r.L)) _
  have hpow := rpow_le_pow_longLag (L := (r.L : ℝ)) (b := D.b (i.val+1 : ℕ))
    (E := N * ((p:ℝ)-1) + P) (by exact_mod_cast hr) hb
    (add_nonneg (mul_nonneg hN (by linarith)) (Nat.cast_nonneg _))
  have hA0 : 0 ≤ CW * (r.n * (Cc * (r.CL^2)^P * 3^P)) := by positivity
  refine interpolated_le hA0 hb hLh (Real.exp_nonneg _) hq2 ?_ hpow
  have h3 : CW * (s.n * B) =
      CW * (r.n * (Cc * (r.CL^2)^P * 3^P)) * (D.b (i.val+1 : ℕ))^P := by
    rw [hB, hsn, mul_pow]
    ring
  rw [h3, div_eq_mul_inv, ← hsL]
  exact mul_le_mul_of_nonneg_left hπ2 (mul_nonneg hA0 (pow_nonneg hb0 _))

/-- The defect at `j` is bounded by the averaged fluctuations at `w0` and the tests there,
P2:L5048–5062. -/
theorem defect_lp {E : Reference D true} (hE : E.Valid r) (i : Fin s.J) (hz : |z i| ≤ 3/2)
    {w0 j : Fin (s.J+1)} (hiw : i.succ ≤ w0) (hwj : w0 ≤ j) (y : s.LevelSite true j)
    (μ : Measure (Run s true)) [IsProbabilityMeasure μ] {p p' : ℝ≥0} (hp : 1 ≤ p)
    (hpp : p ≤ p') :
    letI := s.levelNeZero hs true w0
    ∀ π : s.LevelSite true w0 → ℝ, (∀ x, 0 ≤ π x) → (∑ x, π x = 1) →
    (∀ f : s.LevelSite true w0 → Amb s.n, average s hs true w0 j f y = ∑ x, π x • f x) →
    ∀ A B : ℝ, (∀ k ≤ w0, MemLp (fun v => ∑ x, π x • fluctZ E k w0 v x) p' μ ∧
      euclidLp μ p' (fun v => ∑ x, π x • fluctZ E k w0 v x) ≤ A) →
    (∀ x, euclidLp μ p' (fun v => testF E z i w0 x (v.v w0)) ≤ B) →
    euclidLp μ p (fun v => meanDefect hs z i j v y) ≤ 5/2 * A + B := by
  have _ := s.levelNeZero hs true w0
  intro π hπ0 hπ1 havg A B hfl htest
  have hp' : 1 ≤ p' := hp.trans hpp
  have htm : ∀ x : s.LevelSite true w0,
      Measurable (fun v : Run s true => testF E z i w0 x (v.v w0)) := fun x =>
    (measurable_testF E i w0 x).comp (measurable_level w0)
  obtain ⟨hT1, hT2⟩ := memLp_weighted (μ := μ) hp' π hπ0 hπ1
    (fun x v => testF E z i w0 x (v.v w0)) (A := B) fun x =>
      ⟨MemLp.of_bound (htm x).aestronglyMeasurable (5/2)
        (ae_of_all _ fun v => norm_testF hE i hz w0 x _), htest x⟩
  obtain ⟨hA1, hA2⟩ := hfl i.castSucc ((Fin.castSucc_lt_succ (i := i)).le.trans hiw)
  obtain ⟨hB1, hB2⟩ := hfl i.succ hiw
  have hdec : (fun v : Run s true => meanDefect hs z i j v y) =
      (fun v => ∑ x, π x • fluctZ E i.castSucc w0 v x) +
        (-(z i)) • (fun v => ∑ x, π x • fluctZ E i.succ w0 v x) +
        fun v => ∑ x, π x • testF E z i w0 x (v.v w0) := by
    funext v
    rw [meanDefect_trans i hiw hwj, havg]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [testF_eq (hs := hs) hE]
    unfold fluctZ meanDefect avgV
    module
  refine (euclidLp_mono_exponent hpp (MemLp.of_bound
    (measurable_meanDefect i j y).aestronglyMeasurable (5/2)
    (ae_of_all _ fun v => norm_meanDefect i hz j v y))).trans ?_
  rw [hdec]
  have hsm := hB1.const_smul (-(z i))
  refine (euclidLp_add_le hp' (hA1.add hsm) hT1).trans ?_
  refine (add_le_add (euclidLp_add_le hp' hA1 hsm) le_rfl).trans ?_
  rw [euclidLp_const_smul, abs_neg]
  have h1 := mul_le_mul hz hB2 (ENNReal.toReal_nonneg) (by norm_num : (0:ℝ) ≤ 3/2)
  refine (add_le_add (add_le_add hA2 h1) hT2).trans (le_of_eq ?_)
  ring

end SigmaModel.CalScalarLong
