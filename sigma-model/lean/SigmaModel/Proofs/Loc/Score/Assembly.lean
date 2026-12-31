module

public import SigmaModel.Proofs.Loc.Score.Chart
public import SigmaModel.Proofs.Loc.Score.Contraction

/-! Assembly of the site scores and the truncated free force, L3072–L3076. -/

public section

namespace SigmaModel.LocScore

open Bg

private theorem chartGenerator_zero {n : ℕ} (b : ℝ) (e q : Sph n) :
    chartGenerator b e q 0 = 0 := by
  have h : chartVelocity b e q 0 = 0 := by
    simp [chartVelocity, inner_zero_right]
  simp [chartGenerator, h, spinGenerator]

open Classical in
theorem conditionalScore_site_sum {X : TorusChain} {n : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (e : Sph n)
    (zDir : X.Grp i → Amb n) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    locConditionalScore g b β i e zDir q V = ∑ j,
      (locWordDeriv [(j, chartGenerator (b i) e (q j) (zDir j))] (fun q' =>
        X.locAction g b β i q' - Real.log (X.locTransition g b i q' V)) q -
      inner ℝ (chartCoord (b i) e (q j)) (zDir j) / (b i * inner ℝ (e : Amb n) (q j) ^ 2)) := by
  unfold locConditionalScore chartGenerator chartVelocity chartCoord
  rfl

/-- Sum sitewise score errors on the support of the truncated direction. -/
theorem conditionalScore_sum_bound {X : TorusChain} {n : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (e : Sph n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (C : Lattice → Lattice → ℝ) (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ)
    (d : Amb n) (h : ℝ) (force : X.Grp i → Amb n)
    (hsite : ∀ j, ((X.per i).graphDist x j : ℝ) ≤ r →
      let w := locScoreDirection C i x y r d j
      |locWordDeriv [(j, chartGenerator (b i) e (q j) w)] (fun q' =>
        X.locAction g b β i q' - Real.log (X.locTransition g b i q' V)) q -
        inner ℝ (chartCoord (b i) e (q j)) w / (b i * inner ℝ (e : Amb n) (q j) ^ 2) -
        inner ℝ w (force j)| ≤ h) :
    let T := X.per i
    |locConditionalScore g b β i e (locScoreDirection C i x y r d) q V -
      ∑ j, if (T.graphDist x j : ℝ) ≤ r then
        locRead x y (foldKernel T.lift T.proj C j) * inner ℝ d (force j) else 0| ≤
        ((Finset.univ.filter (fun j => (T.graphDist x j : ℝ) ≤ r)).card : ℝ) * h := by
  classical
  intro T
  rw [conditionalScore_site_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : (T.graphDist x j : ℝ) ≤ r
  · have hw : locScoreDirection C i x y r d j =
        locRead x y (foldKernel T.lift T.proj C j) • d := by
      simp only [locScoreDirection, T, ite_eq_left hj]
    simpa only [hw, real_inner_smul_left, ite_eq_left hj] using hsite j hj
  · have hw : locScoreDirection C i x y r d j = 0 := by
      simp only [locScoreDirection, T, ite_eq_right hj]
    simp only [hw, chartGenerator_zero, wordDeriv_zero, inner_zero_right, zero_div, sub_zero,
      ite_eq_right hj, abs_zero, le_refl]

theorem siteCurve_differentiable {G : Type*} {n : ℕ}
    (j : G) (R : Amb n →L[ℝ] Amb n) (q : Config G n) (F : Config G n → ℝ)
    (h : DifferentiableAt ℝ (fun t : Fin 1 → ℝ => F (locSpinFlow [(j, R)] t q)) 0) :
    DifferentiableAt ℝ (fun t => F (siteCurve j R q t)) 0 := by
  let D : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hh := (show DifferentiableAt ℝ _ (D 0) by rw [map_zero]; exact h).comp 0
    D.differentiableAt
  exact hh

theorem siteScore_combine {X : TorusChain} {n : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (e : Sph n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (j : X.Grp i) (d : Amb n)
    (expo : Config (X.Grp i) n → ℝ) {u v w f t εu εv εw εJ : ℝ}
    (hU : let R := chartGenerator (b i) e (q j) d
      HasDerivAt (fun t => X.locAction g b β i (siteCurve j R q t) + expo (siteCurve j R q t)) u 0)
    (hv : let R := chartGenerator (b i) e (q j) d
      HasDerivAt (fun t => -expo (siteCurve j R q t)) v 0)
    (hw : let R := chartGenerator (b i) e (q j) d
      HasDerivAt (fun s => -Real.log (X.locTransition g b i (siteCurve j R q s) V)) w 0)
    (huB : |u| ≤ εu) (hvB : |v - f| ≤ εv) (hwB : |w - t| ≤ εw)
    (hJ : |inner ℝ (chartCoord (b i) e (q j)) d / (b i * inner ℝ (e : Amb n) (q j) ^ 2)| ≤ εJ) :
    |locWordDeriv [(j, chartGenerator (b i) e (q j) d)] (fun q' =>
        X.locAction g b β i q' - Real.log (X.locTransition g b i q' V)) q -
      inner ℝ (chartCoord (b i) e (q j)) d / (b i * inner ℝ (e : Amb n) (q j) ^ 2) -
      (f + t)| ≤ εu + εv + εw + εJ := by
  let R := chartGenerator (b i) e (q j) d
  have hh : HasDerivAt (fun s => X.locAction g b β i (siteCurve j R q s) -
      Real.log (X.locTransition g b i (siteCurve j R q s) V)) (u + v + w) 0 := by
    convert (hU.add hv).add hw using 1
    funext s
    simp only [R, Pi.add_apply]
    ring
  rw [wordDeriv_singleton j R q _ hh]
  let J := inner ℝ (chartCoord (b i) e (q j)) d / (b i * inner ℝ (e : Amb n) (q j) ^ 2)
  change |u + v + w - J - (f + t)| ≤ _
  rw [show u + v + w - J - (f + t) = u + (v - f) + (w - t) + (-J) by ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add huB hvB)) hwB))
    (by simpa only [abs_neg] using hJ))

theorem chartJacobian_bound {n : ℕ} {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (e q : Sph n) (d : Amb n) (hξ : 1 / 2 ≤ inner ℝ (e : Amb n) q)
    (hz : ‖chartCoord b e q‖ ≤ B) :
    |inner ℝ (chartCoord b e q) d / (b * inner ℝ (e : Amb n) q ^ 2)| ≤
      4 * B * ‖d‖ * b⁻¹ := by
  let ξ := inner ℝ (e : Amb n) q
  have hξ0 : 0 < ξ := by linarith
  have hbd : (1 / 4 : ℝ) ≤ ξ ^ 2 := by nlinarith
  have hbb : b / 4 ≤ b * ξ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hbd hb.le]
  have hpos := mul_pos hb (sq_pos_of_pos hξ0)
  rw [abs_div, abs_of_pos hpos]
  calc
    _ ≤ B * ‖d‖ / (b / 4) := div_le_div₀ (by positivity)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
      (by positivity) hbb
    _ = _ := by ring

theorem chartDistance_of_bound {n : ℕ} {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (e q : Sph n) (hξ : 0 ≤ inner ℝ (e : Amb n) (q : Amb n))
    (hz : ‖chartCoord b e q‖ ≤ B) :
    ‖(q : Amb n) - e‖ ≤ 2 * B / Real.sqrt b ∧
      1 - inner ℝ (e : Amb n) (q : Amb n) ≤ B ^ 2 / b := by
  have hdef := (chartHeight_deficit hb hξ).trans
    (div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hB).mpr hz) hb.le)
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_, hdef⟩
  rw [norm_sub_sq_real, spinNorm, spinNorm, real_inner_comm, div_pow, Real.sq_sqrt hb.le]
  have hsq : 0 ≤ B ^ 2 / b := by positivity
  have ht : (2 * B) ^ 2 / b = 4 * (B ^ 2 / b) := by ring
  rw [ht]
  linarith only [hdef, hsq]

end SigmaModel.LocScore
