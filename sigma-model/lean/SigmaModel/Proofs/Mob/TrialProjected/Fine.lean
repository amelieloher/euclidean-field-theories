module

public import SigmaModel.Proofs.Mob.TrialDifference.Profile
public import SigmaModel.Proofs.Mob.TrialDifference.Rotation
public import SigmaModel.Proofs.Mob.TrialGradient.Local
public import SigmaModel.Proofs.Mob.Matrix.Square
public import SigmaModel.Proofs.Mob.Residual.MatrixBounds
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools

/-! Fine-cell matrix comparison for MobTrialProjected at L5541–L5545 and L5551. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobTrialProjectedProof

open FormCalc CostTuples MobTrialDifference MobTrialGradientProof

private theorem action_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : soNormSq A ≤ 1) (u : Amb n) :
    ‖Matrix.toEuclideanLin A u‖ ≤ 2 * ‖u‖ := by
  have h := MobResidualProof.rotation_sq_le A u
  have h' := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖u‖)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [h, h', sq_nonneg ‖u‖]

private theorem action_sq_compare {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : soNormSq A ≤ 1) (u v : Amb n) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖Matrix.toEuclideanLin A u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A v‖ ^ 2 + 8 * ‖u-v‖ := by
  have hd := norm_sub_norm_le (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin A v)
  rw [← map_sub] at hd
  have h := mul_le_mul_of_nonneg_right (hd.trans (action_le A hA (u-v)))
    (add_nonneg (norm_nonneg (Matrix.toEuclideanLin A u))
      (norm_nonneg (Matrix.toEuclideanLin A v)))
  have h' := mul_le_mul_of_nonneg_left (show
    ‖Matrix.toEuclideanLin A u‖ + ‖Matrix.toEuclideanLin A v‖ ≤ 4 by
      linarith [action_le A hA u, action_le A hA v]) (by positivity : 0 ≤ 2*‖u-v‖)
  nlinarith only [h,h']

/-- The conditional upper bound for a fine-cell constant profile. -/
theorem fine_bound (hComplex : Bg.FormComplexify.Stmt) {R n s d : ℕ} [NeZero R]
    (hn : 3 ≤ n) (hs : 0 < s) (hd : 0 < d) (hfit : 2*(s*d) ≤ R) (hdiv : s ∣ R)
    (β t τ h r : ℝ) (hβ : 0 < β) (ht : 0 < t) (hτ : 0 < τ) (hh : 0 < h)
    (hr : 0 < r) (p : ℝ≥0) (hp : 1 ≤ p) (a : Site R R) (b : Site R R → ℂ)
    {C Cd Cm Cl ε : ℝ} (hC : 0 ≤ C) (hCd : 0 ≤ Cd) (hCm : 0 ≤ Cm)
    (hCl : 0 ≤ Cl) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hlam : |τ/t-1| ≤ Cl*ε) (hside : (s-1 : ℕ)/r ≤ ε)
    (hb : MobProfileBound (square a (s*d)) r C (s*d : ℕ) b)
    (hmat : ∀ o : MobOffset d, MobExteriorBound (n := n) β (square (cellCorner (s := s) a o) s)
      p (Cm*ε) fun η E =>
        ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
          |squareCost β η (cellCorner (s := s) a o) s (β/h^2) A / τ -
            ‖Matrix.toEuclideanLin A (mobRightDir (cellCorner (s := s) a o) s η)‖^2| ≤ E*soNormSq A)
    (hchord : SpinLpLe (torusLaw β R R n) p
      (fun q => MobTrialGradientProof.average fun o : MobOffset d =>
        ‖mobRightDir (cellCorner (s := s) a o) s q - mobRightDir a (s*d) q‖) (Cd*ε)) :
    MobExteriorBound (n := n) β (square a (s*d)) p
      (((1+Cl)*C^2*(Cm+8*Cd)+4*Cl*C^2+32*C^2)*ε) fun η E =>
        let e := mobRightDir a (s*d) η
        ‖mobTrialProjected β t (square a (s*d)) η (mobTrialRotation e)
          (fun x => ((costCellOf a s x).card : ℂ)⁻¹ * ∑ y ∈ costCellOf a s x, b y)‖^2 ≤
          ‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2 *
            ∑ x ∈ square a (s*d), ‖b x‖^2 + E := by
  classical
  let μ := torusLaw β R R n
  let Ω := Config (Site R R) n
  let Q := square a (s*d)
  let I := MobOffset d
  let : NeZero d := ⟨hd.ne'⟩
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let c (o : I) := cellCorner (s := s) a o
  let D (o : I) := square (c o) s
  let u (o : I) := mobProfileMean b (c o) s
  let w (o : I) := (s : ℝ)^2 * ‖u o‖^2
  let T := ∑ x ∈ Q, ‖b x‖^2
  let e (η : Ω) := mobRightDir a (s*d) η
  let f (η : Ω) := MobTrialGradientProof.average fun o : I => ‖mobRightDir (c o) s η-e η‖
  have hR : s*d ≤ R := by omega
  have hpart := child_squares hR hs a
  have hprof := trial_profile_bounds a hs hd hR hr hC hε hside b hb
  have hweights : ∀ o, w o ≤ (Fintype.card I : ℝ)⁻¹*C^2 := hprof.1
  have hcount : |(∑ o, w o)-T| ≤ 8*C^2*ε := hprof.2
  have hNu : 0 < (Fintype.card I : ℝ) := by positivity
  have hwSum : ∑ o, w o ≤ C^2 := by
    calc
      _ ≤ ∑ _o : I, (Fintype.card I : ℝ)⁻¹*C^2 :=
        Finset.sum_le_sum fun o _ => hweights o
      _ = _ := by simp [hNu.ne']
  choose G hG using hmat
  let g (η : Ω) := MobTrialGradientProof.average fun o : I => |G o η|
  have hg : SpinLpLe μ p g (Cm*ε) := average_moment hp _ (by positivity)
    fun o => (show SpinLpLe μ p (G o) (Cm*ε) from
      ⟨(hG o).1.stronglyMeasurable, by
        simpa only [ENNReal.ofReal_coe_nnreal] using (hG o).2.2.1⟩).norm
  have hF := hg.add hp (hchord.smul 8) (by positivity) (by positivity)
  let F (η : Ω) := g η + 8*f η
  have hF' : SpinLpLe μ p F ((Cm+8*Cd)*ε) := by
    convert hF using 1; ring
  have hFnn (η : Ω) : 0 ≤ F η := by
    unfold F g f MobTrialGradientProof.average
    simp only [smul_eq_mul]
    positivity
  obtain ⟨hm, hext, hnorm, hnn⟩ := MobMatrix.discrepancy_average
    (by omega : 0 < n) β Q p ((Cm+8*Cd)*ε) (by exact_mod_cast hp)
    F hF'.1.measurable hFnn (by simpa only [ENNReal.ofReal_coe_nnreal] using hF'.2)
  let X (η : Ω) := ∫ q, F (glue Q q η) ∂condLaw β Q η
  let E (η : Ω) := (1+Cl)*C^2*X η + (4*Cl*C^2+32*C^2)*ε
  have hEnorm : eLpNorm E (ENNReal.ofReal (p : ℝ)) μ ≤
      ENNReal.ofReal (((1+Cl)*C^2*(Cm+8*Cd)+4*Cl*C^2+32*C^2)*ε) := by
    change eLpNorm (( (1+Cl)*C^2) • X + fun _ => (4*Cl*C^2+32*C^2)*ε) _ _ ≤ _
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by exact_mod_cast hp))).trans ?_
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
      eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg (by positivity)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hnorm (by positivity)) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1
    ring
  refine ⟨E, (measurable_const.mul hm).add measurable_const,
    fun η η' he => by
      have hx : X η = X η' := hext η η' he
      simp only [E, hx], hEnorm, ?_⟩
  have ha : ∀ᵐ η ∂μ, ∀ o : I, 0 ≤ G o η ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
        |squareCost β η (c o) s (β/h^2) A / τ -
          ‖Matrix.toEuclideanLin A (mobRightDir (c o) s η)‖^2| ≤ G o η*soNormSq A :=
    ae_all_iff.mpr fun o => (hG o).2.2.2
  have hmem : MemLp F (ENNReal.ofReal (p : ℝ)) μ :=
    memLp_iff.mpr (by
      rw [ENNReal.ofReal_coe_nnreal]
      exact hF'.2.trans_lt ENNReal.ofReal_lt_top)
  have hfi := (Bg.CondLawFubini.proof n R R (by omega) β μ Q
    ((Bg.TorusDisintegration.proof n (by omega) β R R).2 Q) ℝ F
    (hmem.integrable (ENNReal.one_le_ofReal.mpr (by exact_mod_cast hp)))).1
  filter_upwards [CostBudget.ae_glue (Q := Q) (by omega : 0 < n) ha, hfi] with η hη hFi
  let A := mobTrialRotation (e η)
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw (by omega) β Q η
  have hA : A.transpose = -A := by
    simp [A, mobTrialRotation, Matrix.transpose_sub, Matrix.transpose_vecMulVec, neg_sub]
  have hN := trial_rotation_norm (by omega : 0 < n) (e η) (meanDir_norm_le _ _)
  have hE0 : 0 ≤ E η := by
    have hx : 0 ≤ X η := hnn η
    dsimp [E]; positivity
  refine ⟨hE0, ?_⟩
  let bMean := fun x => ((costCellOf a s x).card : ℂ)⁻¹ * ∑ y ∈ costCellOf a s x, b y
  have hf (o : I) (x : Site R R) (hx : x ∈ D o) :
      averagedProfile a (s*d) s b x = u o := by
    rw [averagedProfile, ite_eq_left ((hpart.1 o).1 hx),
      child_cell_eq a hR hs hdiv o hx]
    have hsR : s ≤ R := (Nat.le_mul_of_pos_right s hd).trans hR
    change (((square (c o) s).card : ℂ)⁻¹ * ∑ y ∈ square (c o) s, b y) =
      mobProfileMean b (c o) s
    rw [square_card _ hsR, Nat.cast_pow, profile_mean_eq]
    have hsum : ∑ y ∈ D o, b y = ∑ x : MobOffset s, b (mobSite (c o) x) := by
      rw [← Finset.sum_attach, ← Finset.univ_eq_attach,
        ← (squareEquiv (c o) hsR).sum_comp]
      rfl
    change ((s : ℂ)^2)⁻¹ * (∑ y ∈ D o, b y) = _
    rw [hsum]
    simp [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hz (x : Site R R) (hx : ∀ o : I, x ∉ D o) :
      averagedProfile a (s*d) s b x = 0 := by
    apply ite_eq_right
    exact fun h => (hpart.2.2 x h).elim fun o ho => hx o ho
  have hsub := complex_subdivision hComplex (by omega : 0 < n) β h hβ hh Q η I D
    hpart.2.1 hpart.1 (fun _ => h) (fun _ => ⟨hh, le_rfl⟩)
    u (averagedProfile a (s*d) s b) hf hz A hA
  have hproj := projected_congr β t Q η A bMean (averagedProfile a (s*d) s b)
    (fun x hx => by simp [averagedProfile, Q, hx, bMean])
  change ‖mobTrialProjected β t Q η A bMean‖^2 ≤ _ + E η
  rw [hproj, mobTrialProjected, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt ht.le]
  have hcard (o : I) : (D o).card = s^2 :=
    (SquareGeometry.proof R s (c o) (by
      have := Nat.le_mul_of_pos_right s hd
      omega)).1
  simp_rw [hcard, Nat.cast_pow] at hsub
  have hsub' := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.le)
  have hcostInt := (CostSub.proof n R R (by omega) β h hβ hh Q η I D
    hpart.2.1 hpart.1 (fun _ => h) (fun _ => 0) (fun _ => ⟨hh, le_rfl⟩)
    (fun _ => 0) (fun _ _ _ => rfl) (fun _ _ => rfl) A hA).1
  let cost (o : I) (q : Config Q n) :=
    rotCost (condLaw β (D o) (glue Q q η)) (β / h^2) A
  let aSq := ‖Matrix.toEuclideanLin A (e η)‖^2
  have haSq : aSq ≤ 4 := by
    have := action_le A hN (e η)
    have he : ‖e η‖ ≤ 1 := meanDir_norm_le _ _
    dsimp [aSq]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin A (e η))]
  have hpnt : ∀ᵐ q ∂ν, ∑ o, w o * cost o q ≤ τ*(aSq*∑ o, w o + C^2*F (glue Q q η)) := by
    filter_upwards [hη] with q hq
    have he : e (glue Q q η) = e η := MobMatrix.rightDir_glue hfit a η q
    have ho (o : I) : cost o q ≤ τ *
        (aSq + (|G o (glue Q q η)| + 8*‖mobRightDir (c o) s (glue Q q η)-e (glue Q q η)‖)) := by
      have h := (le_abs_self _).trans ((hq o).2 A hA)
      change cost o q / τ - _ ≤ _ at h
      have hGe := mul_le_of_le_one_right (hq o).1 hN
      have hac := action_sq_compare A hN (mobRightDir (c o) s (glue Q q η)) (e η)
        (meanDir_norm_le _ _) (meanDir_norm_le _ _)
      rw [he]
      rw [mul_comm τ]
      apply (div_le_iff₀ hτ).mp
      linarith [le_abs_self (G o (glue Q q η))]
    calc
      _ ≤ ∑ o, w o * (τ*(aSq+(|G o (glue Q q η)| +
          8*‖mobRightDir (c o) s (glue Q q η)-e (glue Q q η)‖))) :=
        Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ho o) (by positivity)
      _ = τ * (aSq*∑ o,w o + ∑ o,w o *
          (|G o (glue Q q η)| + 8*‖mobRightDir (c o) s (glue Q q η)-e (glue Q q η)‖)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro o _
        ring
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ ∑ o : I, ((Fintype.card I : ℝ)⁻¹*C^2) *
              (|G o (glue Q q η)| + 8*‖mobRightDir (c o) s (glue Q q η)-e (glue Q q η)‖) :=
            Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_right (hweights o) (by positivity)
          _ = _ := by
            unfold F g f MobTrialGradientProof.average
            simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
  have hInt : Integrable (fun q => ∑ o, w o*cost o q) ν :=
    integrable_finsetSum _ fun o _ => (hcostInt o).const_mul _
  have hInt' : Integrable (fun q => τ*(aSq*∑ o,w o + C^2*F (glue Q q η))) ν :=
    ((integrable_const _).add (hFi.const_mul _)).const_mul _
  have hi := integral_mono_ae hInt hInt' hpnt
  rw [integral_finsetSum _ (fun o _ => (hcostInt o).const_mul _), integral_const_mul,
    integral_add (integrable_const _) (hFi.const_mul _), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul] at hi
  simp_rw [integral_const_mul] at hi
  have hsub'' : ‖mobProjectGradient ν (boxCls β Q
      (rotArr (averagedProfile a (s*d) s b) fun _ => A) η)‖^2 ≤
      ∑ o, w o * ∫ q, cost o q ∂ν := by
    apply hsub.trans_eq
    apply Finset.sum_congr rfl
    intro o _
    dsimp [w, cost, ν]
    ring
  refine (mul_le_mul_of_nonneg_left (hsub''.trans hi) (inv_nonneg.mpr ht.le)).trans ?_
  have hlam' : τ/t ≤ 1+Cl := by
    have h := (le_abs_self (τ/t-1)).trans hlam
    nlinarith [mul_le_mul_of_nonneg_left hε₁ hCl]
  have hlambda : τ/t-1 ≤ Cl*ε := (le_abs_self _).trans hlam
  have hx : 0 ≤ X η := hnn η
  have hT := (le_abs_self ((∑ o,w o)-T)).trans hcount
  change t⁻¹ * (τ * (aSq * (∑ o,w o) + C^2*X η)) ≤ aSq*T + E η
  rw [← mul_assoc, inv_mul_eq_div]
  have h1 := mul_le_mul_of_nonneg_right hlambda
    (show 0 ≤ aSq*∑ o,w o by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlam' (show 0 ≤ C^2*X η by positivity)
  have h3 := mul_le_mul_of_nonneg_left hT (show 0 ≤ aSq by positivity)
  have h4 := mul_le_mul_of_nonneg_left hwSum (show 0 ≤ aSq*(Cl*ε) by positivity)
  have h5 := mul_le_mul_of_nonneg_right haSq (show 0 ≤ Cl*ε*C^2 by positivity)
  have h6 := mul_le_mul_of_nonneg_right haSq (show 0 ≤ 8*C^2*ε by positivity)
  dsimp [E]
  nlinarith only [h1,h2,h3,h4,h5,h6]

end SigmaModel.MobTrialProjectedProof



