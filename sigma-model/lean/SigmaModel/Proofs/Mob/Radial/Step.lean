module

public import SigmaModel.Proofs.Mob.Radial.Initial
public import SigmaModel.Proofs.Spin.Contraction.HarmonicRowDerivative
public import SigmaModel.Proofs.Spin.Prediction.Step

/-!
# One centered contraction with a common reference
L5244–L5252. The contraction is applied to the uncut test, then the
aligned coefficient is subtracted against the common normalized reference.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinContraction SpinPredictionBounds SpinGrouped
open scoped ENNReal

/-- The difference of two normalized reference tests is zero on alignment. -/
theorem reference_difference {S : Finset Lattice} {n l : ℕ}
    {b J A : ℝ} {D : S → ℝ} (hn : 2 ≤ n) (o : S)
    (V : ReferenceTest (n := n) (l := l) A D)
    (G : (S → Amb n) → Tensor n l) (hG : ContDiff ℝ 1 G) (heG : SpinEquivariant G)
    (haG : ∀ e : Sph n, G (fun _ => e) = harmonic l e) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ q : Config S n, spinGood b 3 q → ∀ u, SpinVelocity o b q u →
      ‖fderiv ℝ G (ambientConfig q) u‖ + ‖fderiv ℝ V.val (ambientConfig q) u‖ ≤ H) :
    ∃ E : CenteredTest (n := n) (l := l) o b J H, E.val = G - V.val := by
  let E : (S → Amb n) → Tensor n l := G - V.val
  have hnear : SpinTestNear b E := by
    obtain ⟨U,hU,hV,hq⟩ := V.smooth
    exact ⟨U,hU,hG.contDiffOn.sub hV,fun q _ => hq q⟩
  have hder (q : Config S n) (hq : spinGood b 3 q) (u : S → Amb n)
      (hu : SpinVelocity o b q u) : ‖fderiv ℝ E (ambientConfig q) u‖ ≤ H := by
    rw [show E = G - V.val from rfl, fderiv_sub (hG.differentiable (by norm_num) _)
      (cOne_diff V.smooth q), sub_apply]
    exact (norm_sub_le _ _).trans (hd q hq u hu)
  obtain ⟨h₆,h₁₀⟩ := spinSemi_from_derivative hn o E hnear hH hder
  refine ⟨⟨E,hnear,?_,?_,h₆,h₁₀⟩,rfl⟩
  · change SpinEquivariant (fun u => G u - V.val u)
    simpa only [one_smul] using equivariant_sub_smul G V.val heG V.equiv 1
  · intro e
    simp [E, haG e, V.aligned e]

/-- The algebraic end of one centered contraction, with both seminorms tracked. -/
theorem center_step {S S' : Finset Lattice} {n l : ℕ}
    {b b' J d g C H A : ℝ} {D' : S' → ℝ}
    (hn : 2 ≤ n) (hd : 0 ≤ d) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hgb : spinNoise b ≤ g) (hsmall : C*g + 2*C*H*g ≤ 1/6)
    (o : S) (Y : S') (F : CenteredTest (n := n) (l := l) o b J d)
    (V : ReferenceTest (n := n) (l := l) A D')
    (G : (S' → Amb n) → Tensor n l) (hG : ContDiff ℝ 1 G) (heG : SpinEquivariant G)
    (haG : ∀ e : Sph n, G (fun _ => e) = harmonic l e)
    (hGd : ∀ q : Config S' n, spinGood b' 3 q → ∀ u, SpinVelocity Y b' q u →
      ‖fderiv ℝ G (ambientConfig q) u‖ + ‖fderiv ℝ V.val (ambientConfig q) u‖ ≤ H*g)
    (Q : Config S' n → Tensor n l)
    (hcon : ∃ (a : ℝ) (U : (S' → Amb n) → Tensor n l),
      (∀ e : Sph n, Q (fun _ => e) = a • harmonic l e) ∧
      SpinTestNear b' U ∧ SpinEquivariant U ∧
      (∀ q : Config S' n, spinGood b' 3 q →
        U (ambientConfig q) = Q q - a • G (ambientConfig q)) ∧
      ENNReal.ofReal |a| ≤ ENNReal.ofReal C * (spinSemi o b J 10 (spinParallel o F.val) +
        ENNReal.ofReal (spinNoise b) * spinSemi o b J 6 F.val) ∧
      spinSemi Y b' J 6 U ≤ spinSemi o b J 6 F.val / 3 ∧
      spinSemi Y b' J 10 (spinParallel Y U) ≤
        spinSemi o b J 10 (spinParallel o F.val) / 3 +
          ENNReal.ofReal (C * spinNoise b) * spinSemi o b J 6 F.val) :
    ∃ (a : ℝ) (R : CenteredTest (n := n) (l := l) Y b' J (d/2)),
      |a| ≤ C * (1+g) * d ∧
      ∀ q : Config S' n, spinGood b' 3 q →
        Q q = a • V.val (ambientConfig q) + R.val (ambientConfig q) := by
  obtain ⟨a,U,halign,hU,heU,hread,ha,h₆,h₁₀⟩ := hcon
  have haU (e : Sph n) : U (fun _ => e) = 0 := by
    have h := hread (fun _ => e) (aligned_good b' e)
    change U (fun _ => e) = Q (fun _ => e) - a • G (fun _ => e) at h
    rwa [halign, haG, sub_self] at h
  have ha' : |a| ≤ C*(1+g)*d := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    refine ha.trans ?_
    refine (mul_le_mul_right (add_le_add F.parallel
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hgb) F.full)) _).trans ?_
    rw [← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_add hd (by positivity),
      ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    rfl
  have h₆' : spinSemi Y b' J 6 U ≤ ENNReal.ofReal (d/3) := by
    refine h₆.trans ((ENNReal.div_le_div_right F.full _).trans_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3)]
    norm_num
  have h₆eq : ENNReal.ofReal (d/3) = ENNReal.ofReal d / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3)]
    norm_num
  have h₁₀' : spinSemi Y b' J 10 (spinParallel Y U) ≤ ENNReal.ofReal (d/3+C*g*d) := by
    refine h₁₀.trans (add_le_add (ENNReal.div_le_div_right F.parallel _)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgb hC)) F.full))
      |>.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C*g),
      ← h₆eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  obtain ⟨E,hE⟩ := reference_difference hn Y V G hG heG haG _ (by positivity) hGd
  obtain ⟨R,hR⟩ := replace_reference hn Y U E.val hU E.near heU E.equiv haU E.aligned
    hd hg hg₁ hC hH hsmall ha' h₆' h₁₀' E.full E.parallel
  refine ⟨a,R,ha',fun q hq => ?_⟩
  rw [hR, hE]
  change Q q = a • V.val (ambientConfig q) +
    (U (ambientConfig q) + a • (G (ambientConfig q) - V.val (ambientConfig q)))
  rw [hread q hq, smul_sub]
  abel

/-- Average the centered child predictions on their common output window. -/
theorem average_step {S : Finset Lattice} {n l : ℕ} {I : Type*}
    (hn : 2 ≤ n) (Y : S) {b J d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M)
    (V : (S → Amb n) → Tensor n l) (s : Finset I) (Q : I → Config S n → Tensor n l)
    (hstep : ∀ i : I,
      ∃ (a : ℝ) (R : CenteredTest (n := n) (l := l) Y b J d),
        |a| ≤ M ∧ ∀ q : Config S n, spinGood b 3 q →
          Q i q = a • V (ambientConfig q) + R.val (ambientConfig q)) :
    ∃ (a : ℝ) (R : CenteredTest (n := n) (l := l) Y b J d), |a| ≤ M ∧
      ∀ q : Config S n, spinGood b 3 q →
        (s.card : ℝ)⁻¹ • ∑ i ∈ s, Q i q = a • V (ambientConfig q) + R.val (ambientConfig q) := by
  classical
  choose a R ha hR using hstep
  let c : ℝ := (s.card : ℝ)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c * (s.card : ℝ) ≤ 1 := by dsimp [c]; exact inv_mul_le_one
  refine ⟨c * ∑ i ∈ s, a i, CenteredTest.average hn Y hd s R, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc).trans ?_
    calc
      _ ≤ c * (∑ _i ∈ s, M) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i hi => ha i) hc
      _ = c * s.card * M := by simp [mul_assoc]
      _ ≤ M := mul_le_of_le_one_left hM hc'
  · intro q hq
    simp_rw [hR _ q hq, Finset.sum_add_distrib, ← Finset.sum_smul, smul_add, smul_smul]
    change _ = _ + (∑ i ∈ s, c • (R i).val) (ambientConfig q)
    simp [Finset.smul_sum, c]

end SigmaModel.MobRadialBounds

