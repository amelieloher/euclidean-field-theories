module

public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Proofs.Tilt.Upper.Reference
public import SigmaModel.Proofs.Tilt.Upper.MomentPow
public import SigmaModel.Proofs.Cal.ScalarRelative.Ratio
public import SigmaModel.Proofs.Spin.Accumulation.Weights

/-!
# l.tilt.upper on the actual reference experiment

Target: `TiltUpper.Stmt`, P2:L5232–5241, from the bound for the microscopic spins
`TiltMicroscopicUpper.Stmt` (the same lemma on a torus, proof P2:L5243–5283) and the moment
bound of p.cal.scalar, `CalScalarMoments.Stmt` (P2:L5251).

The microscopic spins of the reference run have the law of the torus, its block spins are the
microscopic averages, the reference torus at level zero has side `m L^J` with `L^J` comparable
with `rBeta` at fixed `H`, and the moments of the block spins after a reverse start from the
terminal level are bounded in terms of `H` and `j`.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt
open scoped ENNReal NNReal

namespace SigmaModel.TiltUpper

/-- The conclusion of `TiltMicroscopicUpper` for fixed data and constants, with the three sides of
the tori as free numbers, so that they can be read as the sides of a schedule. -/
private def Micro (n L : ℕ) (β₀ a b : ℝ) (j : ℕ) (A : Finset (Site 0 0))
    (u : (n : ℕ) → A × Fin n → ℝ) (p : ℕ) (M : ℕ → ℝ) (C c : ℝ) : Prop :=
  ∀ β : ℝ, β₀ ≤ β → ∀ J ≥ j, a * rBeta n β ≤ (L^J : ℕ) → (L^J : ℝ) ≤ b * rBeta n β →
  ∀ m : ℕ, 3 ≤ m → ∀ R0 Rj Rt : ℕ, R0 = m*L^J → Rj = m*L^j → Rt = m →
  ∀ [NeZero R0] [NeZero Rj] [NeZero Rt],
  ∀ X : Config (Site R0 R0) n → Site Rj Rj → Amb n,
  (∀ q z, X q z = (β ^ spinNu n 1 / ((L^(J-j) : ℕ) : ℝ)^2) •
    ∑ y ∈ square (placed L (J-j) z (0 : Site 0 0)) (L^(J-j)), (q y : Amb n)) →
  (∀ z k, Integrable (fun q => ‖X q z‖ ^ k) (torusLaw β R0 R0 n) ∧
    (∫ q, ‖X q z‖ ^ k ∂torusLaw β R0 R0 n) ≤ M k) →
  ∀ (I : Finset (Site Rt Rt)) (sep t : ℝ), 0 ≤ sep → 0 < t → t ≤ 1 →
    (∀ x ∈ I, ∀ y ∈ I, x ≠ y → sep ≤ siteDist x y) →
    Real.log (∫ q, Real.exp (t * ∑ x ∈ I, test L j A X (u n) x q) ∂torusLaw β R0 R0 n) ≤
      (∑ x ∈ I, ∑ k ∈ Finset.Icc 1 p, t^k / (k.factorial : ℝ) *
        Bg.jointCumulant (torusLaw β R0 R0 n) (fun _ : Fin k => test L j A X (u n) x)) +
      C * I.card * (t^(p+1) + Real.exp (-c*sep))

/-- The bound on the sides of a schedule, at the level of the reference run. The block spins and
the law of the microscopic spins are those of `E`. -/
private theorem run_bound {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) {β₀ a b : ℝ} {j : ℕ} {A : Finset (Site 0 0)}
    {u : (n : ℕ) → A × Fin n → ℝ} {p : ℕ} {M : ℕ → ℝ} {C c : ℝ}
    (hmicro : Micro s.n s.L β₀ a b j A u p M C c) (hj : j ≤ s.J) (hβ : β₀ ≤ s.β)
    (ha : a * rBeta s.n s.β ≤ (s.L^s.J : ℕ)) (hb : (s.L^s.J : ℝ) ≤ b * rBeta s.n s.β)
    (hM0 : 1 ≤ M 0)
    (hmom : ∀ k : ℕ, k ≠ 0 → ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      ∀ z : s.LevelSite true (levelAt s j hj),
        ∫ ρ, ‖ρ.X hs (levelAt s j hj) z‖ ^ k ∂E.givenV (Fin.last s.J) V ≤ M k)
    (I : Finset (s.LevelSite true (Fin.last s.J))) (sep t : ℝ)
    (hsep : 0 ≤ sep) (ht : 0 < t) (ht1 : t ≤ 1)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → sep ≤ siteDist x y) :
    Real.log (∫ z, Real.exp (t * ∑ x ∈ I, runTest hs j hj A (u s.n) x z) ∂E.P) ≤
      (∑ x ∈ I, ∑ k ∈ Finset.Icc 1 p, t^k / (k.factorial : ℝ) *
        Bg.jointCumulant E.P (fun _ : Fin k => runTest hs j hj A (u s.n) x)) +
      C * I.card * (t^(p+1) + Real.exp (-c*sep)) := by
  have hE' := hE
  obtain ⟨-, -, -, hMk, -, hlaw, -⟩ := hE'
  have : IsProbabilityMeasure E.P := hMk.1
  let _ : NeZero (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) := s.levelNeZero hs true 0
  let _ : NeZero (s.sideAt true ((levelAt s j hj : Fin (s.J + 1)) : ℕ)) :=
    s.levelNeZero hs true (levelAt s j hj)
  let _ : NeZero (s.sideAt true ((Fin.last s.J : Fin (s.J + 1)) : ℕ)) :=
    s.levelNeZero hs true (Fin.last s.J)
  set m := referenceTerminal s.mesh s.R s.J s.L with hm
  have hR0 : s.sideAt true ((0 : Fin (s.J + 1)) : ℕ) = m * s.L^s.J := by
    rw [CalMeanNorm.sideAt_true, ← hm, Fin.val_zero, Nat.sub_zero]
  have hRj : s.sideAt true ((levelAt s j hj : Fin (s.J + 1)) : ℕ) = m * s.L^j := by
    rw [CalMeanNorm.sideAt_true, ← hm]
    change m * s.L ^ (s.J - (s.J - j)) = m * s.L ^ j
    rw [Nat.sub_sub_self hj]
  have hRt : s.sideAt true ((Fin.last s.J : Fin (s.J + 1)) : ℕ) = m := by
    rw [CalMeanNorm.sideAt_true, ← hm, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
  have hm3 : 3 ≤ m := hRt ▸ hs.2.2.2.2.2.2.2.2.1 true s.J le_rfl
  have : IsProbabilityMeasure (torusLaw s.β (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
      (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) s.n) :=
    isProbabilityMeasure_torusLaw (by have := hs.1; omega) _ _ _
  have hq : Measurable (fun z : Run s true => z.q) := measurable_fst.comp measurable_fst
  have hPq : E.P.map (fun z : Run s true => z.q) = torusLaw s.β
      (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) s.n :=
    hlaw.1
  let X : Level s true 0 → s.LevelSite true (levelAt s j hj) → Amb s.n := fun q z =>
    (s.β ^ spinNu s.n 1 / ((s.L^(s.J-j) : ℕ) : ℝ)^2) •
      ∑ y ∈ square (t := s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
          (w := s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
          (placed s.L (s.J-j) z (0 : Site 0 0)) (s.L^(s.J-j)), (q y : Amb s.n)
  have hXc (z) : Continuous fun q => X q z := by
    change Continuous fun q : Config _ s.n => (_ : ℝ) • ∑ y ∈ _, (q y : Amb s.n)
    fun_prop
  have hX (ρ : Run s true) (z) : ρ.X hs (levelAt s j hj) z = X ρ.q z :=
    run_X_eq hs (levelAt s j hj) z ρ
  have hmoments : ∀ z k,
      Integrable (fun q => ‖X q z‖ ^ k) (torusLaw s.β (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
        (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) s.n) ∧
      (∫ q, ‖X q z‖ ^ k ∂torusLaw s.β (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
        (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) s.n) ≤ M k := by
    intro z k
    have hc : Continuous fun q => ‖X q z‖ ^ k := (hXc z).norm.pow k
    refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [pow_zero, integral_const, probReal_univ, one_smul]
      exact hM0
    rw [← hPq, integral_map hq.aemeasurable hc.aestronglyMeasurable]
    refine integral_q_le hE (Fin.last s.J) _ hc fun V hV => ?_
    simpa only [hX] using hmom k hk V hV z
  have htest (x) : runTest hs j hj A (u s.n) x =
      fun ρ => test s.L j A X (u s.n) x ρ.q := by
    funext ρ
    simp only [runTest, runProfile, test, profile, hX]
  have htc (x : s.LevelSite true (Fin.last s.J)) : Continuous (test s.L j A X (u s.n) x) := by
    unfold test profile
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    exact (PiLp.continuous_apply 2 _ a.2).comp (hXc (placed s.L j x a.1))
  have hexp : ∫ z, Real.exp (t * ∑ x ∈ I, runTest hs j hj A (u s.n) x z) ∂E.P =
      ∫ q, Real.exp (t * ∑ x ∈ I, test s.L j A X (u s.n) x q)
        ∂torusLaw s.β (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
          (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) s.n := by
    have hc : Continuous fun q => Real.exp (t * ∑ x ∈ I, test s.L j A X (u s.n) x q) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ => htc x))
    rw [← hPq, integral_map hq.aemeasurable hc.aestronglyMeasurable]
    simp only [htest]
  have hcum (x) (k : ℕ) :
      Bg.jointCumulant E.P (fun _ : Fin k => runTest hs j hj A (u s.n) x) =
      Bg.jointCumulant (torusLaw s.β (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
        (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) s.n)
        (fun _ : Fin k => test s.L j A X (u s.n) x) := by
    unfold Bg.jointCumulant
    refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.prod_congr rfl fun B _ => ?_)
    have hc : Continuous fun q => ∏ _i ∈ B, test s.L j A X (u s.n) x q :=
      continuous_finsetProd _ fun _ _ => htc x
    rw [← hPq, integral_map hq.aemeasurable hc.aestronglyMeasurable]
    simp only [htest]
  rw [hexp]
  simp only [hcum]
  exact hmicro s.β hβ s.J hj ha hb m hm3 _ _ _ hR0 hRj hRt X (fun _ _ => rfl) hmoments
    I sep t hsep ht ht1 hI

end SigmaModel.TiltUpper

namespace SigmaModel

open Compact Stiff Cal Tilt TiltUpper

/-- l.tilt.upper on the actual reference experiment (P2:L5232–5241), from the bound for the
microscopic spins and the moment bound of p.cal.scalar. -/
theorem TiltUpper.proof_of (micro : TiltMicroscopicUpper.Stmt)
    (moments : CalScalarMoments.Stmt) : TiltUpper.Stmt := by
  unfold CalScalarMoments.Stmt at moments
  refine calRules_mono (fun r hr hmom _ => ?_) moments
  obtain ⟨Hm, hHm, hmom⟩ := hmom
  have hr3 : 3 ≤ r.n := hr.1
  have hrL : 2 ≤ r.L := le_trans (by norm_num) hr.2.1
  obtain ⟨β₀, -, micro⟩ := micro r.n hr3
  refine ⟨max Hm β₀, hHm.trans (le_max_left _ _), fun H hH j A hA u hu p hp => ?_⟩
  have hCL : 0 < r.CL := CalProductRatio.CL_pos hr
  set K : ℝ := max r.CL 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hH1 : 1 ≤ H := hHm.trans ((le_max_left _ _).trans hH)
  set ν : ℝ := spinNu r.n 1 with hν
  have hν0 : 0 ≤ ν := by linarith [(SpinAccumulation.nu_range hr3).1]
  have hmom' : ∀ k : ℕ, k ≠ 0 → ∃ C : ℝ, 0 < C ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), Hm ≤ s.H →
      ∀ E : Reference D true, E.Valid r →
      ∀ (w : Fin (s.J+1)) (V : Level s true w), V ∈ levelSupport D r.t true w →
      ∀ i : Fin (s.J+1), fieldLpLe (E.givenV w V) (k : ℝ≥0) (fun z x => z.X hs i x)
        (C * (D.b (min i.val w.val : ℕ)) ^ spinNu s.n 1) := fun k hk =>
    hmom k (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk)
  choose Cm hCm hmom' using hmom'
  let M : ℕ → ℝ := fun k =>
    if hk : k ≠ 0 then (Cm k hk * (K * (H + j)) ^ ν) ^ k else 1
  set D₀ : ℝ := r.C₁ + 2 with hD₀
  set b : ℝ := Real.exp (-logLength r.n H - D₀) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hrL0 : (0 : ℝ) < r.L := by exact_mod_cast (show 0 < r.L by omega)
  obtain ⟨C, c, hC, hc, hbound⟩ := micro r.L hrL (b / r.L) b (div_pos hb0 hrL0) hb0 M j A hA
    (u r.n) hu p hp
  have hMicro : Micro r.n r.L β₀ (b / r.L) b j A u p M C c := by
    intro β hβ J hJ haJ hbJ m hm R0 Rj Rt hR0 hRj hRt _ _ _ X hX hXM I sep t hsep ht ht1 hI
    subst hR0 hRj hRt
    exact hbound β hβ J hJ haJ hbJ _ hm X hX hXM I sep t hsep ht ht1 hI
  refine ⟨C, c, hC, hc, ?_⟩
  intro s hs D hsH E hE hj I sep t hsep ht ht1 hI Z
  have hE' := hE
  obtain ⟨hchain, -⟩ := hE'
  obtain ⟨hn, hL, -, hsD, -, -, -, -, -, hclock, -⟩ := hchain
  have hβ : β₀ ≤ s.β :=
    (le_max_right _ _).trans (hH.trans (hsH ▸ hs.2.2.2.2.2.1))
  have hMs : Micro s.n s.L β₀ (b / r.L) b j A u p M C c := by
    rw [hn, hL]
    exact hMicro
  have hpow := pow_J_bounds s hs
  rw [hsH, hsD, ← hD₀, hn, hL, ← hb] at hpow
  refine run_bound hE hMs hj hβ (by rw [hn, hL]; exact hpow.1) (by rw [hn, hL]; exact hpow.2)
    (by simp [M]) (fun k hk V hV z => ?_) I sep t hsep ht ht1 hI
  have h := hmom' k hk s hs D (hsH ▸ (le_max_left _ _).trans hH) E hE (Fin.last s.J) V hV
    (levelAt s j hj) z
  refine (integral_norm_pow_le hk h.1 h.2).trans ?_
  have hmin : min (levelAt s j hj).val (Fin.last s.J).val = s.J - j :=
    min_eq_left (Nat.sub_le _ _)
  have hi : s.J - j ≤ s.J := Nat.sub_le _ _
  have hD0 : 0 ≤ D.b (s.J - j : ℕ) := by
    have h1 := hclock.2.2.1 _ hi
    rw [hsH] at h1
    linarith
  have hDK : D.b (s.J - j : ℕ) ≤ K * (H + j) := by
    have h1 := (CalProductRatio.clock_compare D hclock hCL (by rw [hsH]; linarith)).2 _ hi
    rwa [hsH, Nat.sub_sub_self hj] at h1
  have hM : M k = (Cm k hk * (K * (H + j)) ^ ν) ^ k := dite_eq_left hk
  rw [hM, hmin, hn, ← hν]
  have hCk : 0 ≤ Cm k hk := (hCm k hk).le
  refine pow_le_pow_left₀ (mul_nonneg hCk (Real.rpow_nonneg hD0 _)) ?_ k
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD0 hDK hν0) hCk

end SigmaModel
