module

public import SigmaModel.Proofs.Exp.WeightLaw.CompulsoryBudget

/-! # Compulsory-factor bounds on the full output domain (L7080–L7092).
The window normalization proof is adapted from the same repository,
`SigmaModel/Proofs/Exp/MarkedValue/StepBound.lean`. -/

public section

namespace SigmaModel.WeightLaw

open Classical Finset MarkedValue

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜]
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}

private theorem reference_member (X : StepData) (x : Lattice) :
    x ∈ planeBall x (3 * X.range + 3) := by
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    change x i - (⌈(3 : ℝ) * X.range + 3⌉₊ : ℤ) ≤ x i
    omega
  · intro i
    change x i ≤ x i + (⌈(3 : ℝ) * X.range + 3⌉₊ : ℤ)
    omega
  · simp [euclNorm]
    positivity

private theorem normalization_bounds {K Kp D : ℝ} (hn : 1 ≤ n) (hKp : 1 ≤ Kp)
    (hKn : (n : ℝ) * Kp ≤ K)
    (hd : IsSiteDist X.T.dist D) (hd' : IsSiteDist Periods.plane.dist D)
    (hP : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (hP' : IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range) :
    (∀ x : G, |X.nuFree n (X.T.lift x)| ≤ K) ∧
      ∀ x ∈ X.free s.B s.m, |X.nu s.B s.m x| ≤ K := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have hc' : ((n : ℝ) - 1) / 2 ≤ n := by linarith
  have h (v : ℝ) (hv : |v| ≤ Kp) : |((n : ℝ) - 1) / 2 * v| ≤ K := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul hc' hv (abs_nonneg _) (Nat.cast_nonneg _)).trans hKn
  refine ⟨fun x => h _ (window_log_bound hKp hd' hP' (Nat.cast_nonneg _)
    (reference_member X.toStepData _)), fun x hx => h _ (window_log_bound hKp hd hP
      (Nat.cast_nonneg _) hx)⟩

/-- A single regional bound for all drawn marked factors, including outputs which do not
satisfy the sharp marked-output test. -/
theorem marked_uniform (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (K Kp D bmax : ℝ) (hK : 1 ≤ K) (hKp : 1 ≤ Kp) (hbmax : 1 ≤ bmax)
    (hn : 1 ≤ n) :
    ∃ U : ℝ, 0 < U ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G'),
      X.g = X₀.g → X.T = X₀.T → X.T' = X₀.T' → X.M = X₀.M →
      RegionalEntries X K → 0 ≤ X.S.c₀ → 0 ≤ X.S.dStar → 2*X.S.dStar ≤ X.S.c₀ →
      0 ≤ X.u → 0 ≤ X.u' → 0 < X.Kc*X.u → X.Kc*X.u ≤ 1/4 →
      1 ≤ X.b → X.b ≤ bmax →
      IsSiteDist X.T.dist D → IsSiteDist Periods.plane.dist D →
      IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range →
      IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
        Periods.plane.step X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range →
      (∃ A₀, X.g.IsRegular A₀) →
      ∀ V q act choice, (∀ y k, choice y = some k → k ∈ X.g.block) →
        |X.marked ⟨B,m,V,q⟩ act choice| ≤ U := by
  obtain ⟨J,hJ,hAssigned⟩ := assigned_uniform X₀ B m K hK
  let N := (n : ℝ)*Kp
  let V₀ := volumeConst n*(1+bmax)
  let M := ((X₀.sites B).card : ℝ)
  let U := Real.exp (bmax*J+(V₀+3*N+1)*M)
  refine ⟨U,Real.exp_pos _,?_⟩
  intro 𝕜 _ X hg hT hT' hM hEntry hc hd hc' hu hu' hKu hsmall hb hbm hdist hdist'
    hP hP' hGrid V q act choice hchoice
  obtain ⟨A₀,hGrid⟩ := hGrid
  let s : StepState n G G' := ⟨B,m,V,q⟩
  obtain ⟨hsite,_,hf,hfree,_,_⟩ := sampling_sets_eq_of_scales X X₀ hg hT hT' hM B m
  have hV₀ : 0 ≤ V₀ := by dsimp [V₀]; positivity [volumeConst_pos n]
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨hconst,hwin⟩ := normalization_bounds (X := X) (s := s) hn hKp
    (show (n:ℝ)*Kp ≤ N from le_rfl) hdist hdist' hP hP'
  have hbnd : -Real.log (gaussVol n X.b) ≤ V₀ :=
    log_gaussVol_bound hn hb (by linarith) (by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)])
  have hcard : ((X.fixed B m).card:ℝ) ≤ M := by
    dsimp [M]
    rw [← hsite]
    exact_mod_cast Finset.card_filter_le _ _
  have hcard' : ((X.free B m).card:ℝ) ≤ M := by
    dsimp [M]
    rw [← hsite]
    exact_mod_cast Finset.card_filter_le _ _
  have hcard'' (a : ℝ) :
      (((X.free B m).filter fun x => X.Near m a (X.T.sitePlace x)).card:ℝ) ≤ M := by
    refine le_trans ?_ hcard'
    exact_mod_cast Finset.card_filter_le _ _
  have h := factor_bound (s := s) (act := act) (A := choice) hGrid hchoice hKu hsmall
    (zero_lt_one.trans_le hb) (by omega) hV₀ hN hbnd hconst hwin hcard
    (hcard'' 4) (hcard'' 14)
  have ha := hAssigned 𝕜 X hg hT hT' hM hEntry hc hd hc' hu hu' V q choice
  refine h.trans (Real.exp_le_exp.mpr ?_)
  dsimp [U,s] at *
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ X.b by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hbm hJ
  linarith

end SigmaModel.WeightLaw
