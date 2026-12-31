module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationPath
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Rotation bounds for derivatives along graph dilations (L3282–L3285)
-/

public section

open Set

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

abbrev smoothOrder : WithTop ENat := (⊤ : ENat)

private def aperture : Set ℝ := Ioo (-1) 1

private theorem aperture_open : IsOpen aperture := isOpen_Ioo

private theorem abs_lt_one {s : ℝ} (hs : s ∈ aperture) : |s| < 1 :=
  abs_lt.mpr hs

private theorem halfInterval_subset : Icc (0 : ℝ) (1 / 2) ⊆ aperture := by
  intro s hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private def baseSpeed (s : ℝ) : ℝ := 2 / Real.sqrt (1 - s ^ 2)

private theorem contDiffOn_baseSpeed : ContDiffOn ℝ smoothOrder baseSpeed aperture := by
  intro s hs
  have ha : 0 < 1 - s ^ 2 := by
    have h := abs_lt.mp (abs_lt_one hs)
    nlinarith [mul_pos (show 0 < 1 - s by linarith) (show 0 < 1 + s by linarith)]
  have hd : ContDiffAt ℝ smoothOrder (fun x : ℝ => 1 - x ^ 2) s := by fun_prop
  exact (contDiffAt_const.div ((Real.contDiffAt_sqrt ha.ne').comp s hd)
    (Real.sqrt_pos.2 ha).ne').contDiffWithinAt

private theorem scale_aperture {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    MapsTo (a * ·) aperture aperture := by
  intro s hs
  apply abs_lt.mp
  rw [abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg s) ha.2).trans_lt (abs_lt_one hs)

private theorem scale_halfInterval {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    MapsTo (a * ·) (Icc (0 : ℝ) (1 / 2)) (Icc 0 (1 / 2)) :=
  fun _ hs => ⟨mul_nonneg ha.1 hs.1, (mul_le_of_le_one_left hs.1 ha.2).trans hs.2⟩

private theorem graphSpeed_comp {n : ℕ} (y : Amb n) :
    graphSpeed y = fun s => baseSpeed (‖y‖ * s) := by
  funext s
  simp only [graphSpeed, baseSpeed]
  ring_nf

private theorem graphSpeed_contDiffOn {n : ℕ} {y : Amb n} (hy : ‖y‖ ≤ 1) :
    ContDiffOn ℝ smoothOrder (graphSpeed y) aperture := by
  rw [graphSpeed_comp]
  exact contDiffOn_baseSpeed.comp (by fun_prop) (scale_aperture ⟨norm_nonneg _, hy⟩)

private theorem graphSpeed_uniform (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n : ℕ} {y : Amb n}, ‖y‖ ≤ 1 →
      ∀ j ≤ m, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        ‖iteratedDerivWithin j (graphSpeed y) aperture s‖ ≤ B := by
  have hcb (j : ℕ) : ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ‖iteratedDerivWithin j baseSpeed aperture s‖ ≤ B := by
    refine isCompact_Icc.exists_bound_of_continuousOn
      ((contDiffOn_baseSpeed.continuousOn_iteratedDerivWithin
        (by simp : (j : WithTop ENat) ≤ smoothOrder) aperture_open.uniqueDiffOn).mono
          halfInterval_subset)
  choose B hB using hcb
  let C := 1 + ∑ j ∈ Finset.range (m + 1), max (B j) 0
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  refine ⟨C, hC, fun {n} {y} hy j hj s hs => ?_⟩
  have ha : ‖y‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hy⟩
  rw [graphSpeed_comp, iteratedDerivWithin_comp_const_smul
    (halfInterval_subset hs) aperture_open.uniqueDiffOn (contDiffOn_baseSpeed.of_le (by simp))
    ‖y‖ (scale_aperture ha), norm_smul, Real.norm_of_nonneg (pow_nonneg ha.1 _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.1 ha.2)).trans ?_
  refine (hB j _ (scale_halfInterval ha hs)).trans ((le_max_left (B j) (0 : ℝ)).trans ?_)
  exact (Finset.single_le_sum (f := fun j => max (B j) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans
      (le_add_of_nonneg_left zero_le_one)

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Letter (ι : Type*) (n : ℕ) := ι × (Amb n →L[ℝ] Amb n)

private theorem smooth_rotWord (w : List (Letter ι n)) {F : (ι → Amb n) → E}
    (hF : ContDiff ℝ smoothOrder F) : ContDiff ℝ smoothOrder (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons c w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator c.1 c.2).contDiff

@[expose] def configPath (q : Config ι n) (y : ι → Amb n) (s : ℝ) : ι → Amb n :=
  fun x => graphPath (q x) (y x) s

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem configPath_zero (q : Config ι n) (y : ι → Amb n) :
    configPath q y 0 = ambientConfig q := by
  funext x
  exact graphPath_zero _ _

omit [DecidableEq ι] in
private theorem configPath_contDiffAt (q : Config ι n) {y : ι → Amb n}
    (hy : ∀ x, ‖y x‖ ≤ 1) {s : ℝ} (hs : s ∈ aperture) :
    ContDiffAt ℝ smoothOrder (configPath q y) s :=
  contDiffAt_pi.mpr fun x => graphPath_contDiffAt (q x) (hy x) (abs_lt_one hs) _

private def pathLetter (q : Config ι n) (y : ι → Amb n) (x : ι) : Letter ι n :=
  (x, (1 / 2 : ℝ) • spinGenerator (q x : Amb n) (y x))

omit [Fintype ι] [DecidableEq ι] in
private theorem pathLetter_unit (q : Config ι n) {y : ι → Amb n}
    (hy : ∀ x, ‖y x‖ ≤ 1) (x : ι) :
    SpinSkew (pathLetter q y x).2 ∧ ‖(pathLetter q y x).2‖ ≤ 1 :=
  ⟨halfSpinGenerator_skew _ _, halfSpinGenerator_norm _ (hy x)⟩

private theorem configPath_deriv (q : Config ι n) {y : ι → Amb n}
    (hy : ∀ x, ‖y x‖ ≤ 1) (ho : ∀ x, height (q x) (y x) = 0)
    {s : ℝ} (hs : s ∈ aperture) :
    HasDerivAt (configPath q y) (∑ x, graphSpeed (y x) s •
      siteGenerator x (pathLetter q y x).2 (configPath q y s)) s := by
  apply hasDerivAt_pi.mpr
  intro x
  have he : (∑ i, graphSpeed (y i) s •
      siteGenerator i (pathLetter q y i).2 (configPath q y s)) x =
      graphSpeed (y x) s • (pathLetter q y x).2 (graphPath (q x) (y x) s) := by
    simp only [Finset.sum_apply, Pi.smul_apply, siteGenerator, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.single_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single x]
    · simp [configPath]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  rw [he]
  exact hasDerivAt_graphPath _ (hy x) (ho x) (abs_lt_one hs)

private theorem pathWord_deriv (q : Config ι n) {y : ι → Amb n}
    (hy : ∀ x, ‖y x‖ ≤ 1) (ho : ∀ x, height (q x) (y x) = 0)
    {F : (ι → Amb n) → E} (hF : ContDiff ℝ smoothOrder F)
    (w : List (Letter ι n)) {s : ℝ} (hs : s ∈ aperture) :
    derivWithin (rotWord w F ∘ configPath q y) aperture s =
      ∑ x, graphSpeed (y x) s • rotWord (pathLetter q y x :: w) F (configPath q y s) := by
  have hd := ((smooth_rotWord w hF).differentiable (by simp)).differentiableAt
    (x := configPath q y s)
  have hh := hd.hasFDerivAt.comp_hasDerivAt s (configPath_deriv q hy ho hs)
  rw [hh.hasDerivWithinAt.derivWithin (aperture_open.uniqueDiffWithinAt hs)]
  simp only [map_sum, map_smul, rotWord, rotDeriv, pathLetter]

omit [Fintype ι] [DecidableEq ι] in
private theorem configPath_patch (q : Config ι n) {y : ι → Amb n}
    (hy : ∀ x, ‖y x‖ ≤ 1) (ho : ∀ x, height (q x) (y x) = 0)
    {s ε : ℝ} (hs : s ∈ Icc 0 ε) (hε : ε ≤ 1 / 2) :
    ∃ v : Config ι n, ambientConfig v = configPath q y s ∧
      ∀ x, dist (q x) (v x) ≤ 2 * ε := by
  let v : Config ι n := fun x => ⟨graphPath (q x) (y x) s, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact graphPath_norm _ (hy x) (ho x) (by rw [abs_of_nonneg hs.1]; linarith [hs.2])⟩
  refine ⟨v, rfl, fun x => ?_⟩
  rw [dist_comm (q x) (v x)]
  change ‖graphPath (q x) (y x) s - (q x : Amb n)‖ ≤ 2 * ε
  exact (graphPath_chord _ (hy x) (ho x) hs.1 (hs.2.trans hε)).trans (by linarith [hs.2])

theorem configPath_jetBound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {ι E : Type*} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      (q : Config ι n) (y : ι → Amb n) (F : (ι → Amb n) → E) (ε M : ℝ),
      ε ≤ 1 / 2 → 0 ≤ M → (∀ x, ‖y x‖ ≤ 1 ∧ height (q x) (y x) = 0) →
      ContDiff ℝ smoothOrder F →
      (∀ v : Config ι n, (∀ x, dist (q x) (v x) ≤ 2 * ε) →
        ∀ (w : List (ι × (Amb n →L[ℝ] Amb n))), w.length ≤ m →
          (∀ a ∈ w, SpinSkew a.2 ∧ ‖a.2‖ ≤ 1) → ‖rotWord w F (ambientConfig v)‖ ≤ M) →
      ∀ s ∈ Icc (0 : ℝ) ε,
        ‖iteratedDeriv m (F ∘ configPath q y) s‖ ≤ C * (1 + Fintype.card ι) ^ m * M := by
  obtain ⟨B, hB, hspeed⟩ := graphSpeed_uniform m
  let D := B * (2 : ℝ) ^ m
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))
  refine ⟨D ^ m, pow_pos (zero_lt_one.trans_le hD) _, ?_⟩
  intro n ι E _ _ _ _ q y F ε M hε hM hy hF hpatch s hs
  have hs₀ : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans hε⟩
  have hsa : s ∈ aperture := halfInterval_subset hs₀
  have hy₁ x := (hy x).1
  have hy₂ x := (hy x).2
  obtain ⟨v, hv, hvdist⟩ := configPath_patch q hy₁ hy₂ hs hε
  let A := D * (1 + (Fintype.card ι : ℝ))
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_right (Nat.cast_nonneg _))
  let T := fun w : List (Letter ι n) => rotWord w F ∘ configPath q y
  have hT (w : List (Letter ι n)) (a : ℝ) (ha : a ∈ aperture) :
      ContDiffAt ℝ smoothOrder (T w) a :=
    (smooth_rotWord w hF).contDiffAt.comp a (configPath_contDiffAt q hy₁ ha)
  have hbound (k : ℕ) (w : List (Letter ι n)) (hk : k + w.length ≤ m)
      (hw : ∀ a ∈ w, SpinSkew a.2 ∧ ‖a.2‖ ≤ 1) :
      ‖iteratedDerivWithin k (T w) aperture s‖ ≤ A ^ k * M := by
    induction k using Nat.strong_induction_on generalizing w with
    | h k ih =>
      cases k with
      | zero => simpa [T, ← hv] using hpatch v hvdist w (by simpa using hk) hw
      | succ k =>
        have hdiff : EqOn (derivWithin (T w) aperture)
            (fun a => ∑ x, graphSpeed (y x) a • T (pathLetter q y x :: w) a) aperture :=
          fun a ha => pathWord_deriv q hy₁ hy₂ hF w ha
        rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdiff hsa]
        have hsm (x : ι) : ContDiffWithinAt ℝ (k : ℕ)
            (graphSpeed (y x) • T (pathLetter q y x :: w)) aperture s :=
          ((graphSpeed_contDiffOn (hy₁ x) s hsa).smul
            ((hT _ s hsa).contDiffWithinAt)).of_le (by simp)
        have hsum := iteratedDerivWithin_fun_sum (I := Finset.univ) hsa
          aperture_open.uniqueDiffOn (fun x _ => hsm x)
        simp only [Pi.smul_apply'] at hsum
        rw [hsum]
        have hsite (x : ι) : ‖iteratedDerivWithin k
            (graphSpeed (y x) • T (pathLetter q y x :: w)) aperture s‖ ≤
              (2 : ℝ) ^ k * B * (A ^ k * M) := by
          rw [iteratedDerivWithin_smul hsa aperture_open.uniqueDiffOn
            ((graphSpeed_contDiffOn (hy₁ x) s hsa).of_le (by simp))
            ((hT _ s hsa).contDiffWithinAt.of_le (by simp))]
          calc
            _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (B * (A ^ k * M)) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
              rw [Finset.mem_range] at hj
              have hb := ih (k - j) (by omega) (pathLetter q y x :: w) (by
                simp only [List.length_cons]
                omega) (by
                  intro a ha
                  rcases List.mem_cons.mp ha with rfl | ha
                  · exact pathLetter_unit q hy₁ x
                  · exact hw a ha)
              have hbk : ‖iteratedDerivWithin (k - j) (T (pathLetter q y x :: w)) aperture s‖ ≤
                  A ^ k * M := hb.trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.sub_le _ _)) hM)
              rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
                norm_smul]
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              exact mul_le_mul (hspeed (hy₁ x) j (by omega) s hs₀) hbk (norm_nonneg _)
                (zero_le_one.trans hB)
            _ = _ := by
              rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
              norm_num
              ring
        calc
          _ ≤ ∑ x : ι, (2 : ℝ) ^ k * B * (A ^ k * M) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hsite x)
          _ = (Fintype.card ι : ℝ) * (2 ^ k * B * (A ^ k * M)) := by simp
          _ ≤ (1 + Fintype.card ι) * (2 ^ m * B * (A ^ k * M)) := by
            gcongr <;> first | omega | linarith
          _ = _ := by rw [pow_succ]; dsimp [A, D]; ring
  have h := hbound m [] (by simp) (by simp)
  rw [iteratedDerivWithin_eq_iteratedDeriv aperture_open.uniqueDiffOn
    ((hT [] s hsa).of_le (by simp)) hsa] at h
  simpa only [T, rotWord, A, mul_pow] using h

end

end SigmaModel.Bg.ZonalWeighted
