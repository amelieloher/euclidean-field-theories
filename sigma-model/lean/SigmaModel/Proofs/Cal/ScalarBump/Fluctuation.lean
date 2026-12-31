module

public import SigmaModel.Proofs.Cal.ScalarBump.Estimates

/-!
# The fluctuation term, for `CalScalarBump`

P2:L5120–5124: under the run from a fixed configuration on the level of the cancellation, the
bump average of the centred field is small in `L^p`.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

/-- The conclusion of `CalWeightedAverage` at one decay rate. -/
@[expose] def Weighted (c C : ℝ) : Prop :=
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], ∀ n : ℕ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ p : ℝ≥0, 2 ≤ p → ∀ (B M : ℝ), 0 ≤ B → 0 ≤ M →
    ∀ (Z : Ω → Site R R → Amb n),
      (∀ x, MemLp (fun ω => Z ω x) (2*p : ℝ≥0∞) μ ∧
        euclidLp μ (2*p) (fun ω => Z ω x) ≤ M) →
      (∀ x y, |∫ ω, inner ℝ (Z ω x) (Z ω y) ∂μ| ≤
        B*Real.exp (-c*siteDist x y)) →
    ∀ π : Site R R → ℝ, (∀ x, 0 ≤ π x) → (∑ x, π x) = 1 →
      let f := fun ω => ∑ x, π x • Z ω x
      let a := (1 : ℝ)/((p : ℝ)-1)
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤
        (Real.sqrt (C*B*∑ x, π x^2))^a * M^(1-a)

/-- The centred bump average under the run from `W`. -/
theorem fluctuation (hr : r.Valid) (hE : E.Valid r) {i w j : Fin (s.J+1)} (hiw : i ≤ w)
    (hwj : w ≤ j) {lam C1 C4 C2p Cv c Cw θ : ℝ} {P : ℕ} {p : ℝ≥0} (hp : 2 ≤ p)
    (hlam : |lam| ≤ 2) (h1 : Moments E r 1 C1) (h4 : Moments E r 4 C4)
    (h2p : Moments E r (2*p) C2p) (hCv : 0 ≤ Cv) (hV : Covariance E r Cv c P) (hCw : 0 ≤ Cw)
    (hw : Weighted c Cw) (hθ : 0 ≤ θ) (hQ : ∀ k : Fin s.J, ∀ Y X,
      (s.grid hs true k).Q r.φ Y X ≤ θ)
    (hb : 0 < D.b i.val) (hbw : 0 ≤ D.b w.val)
    (W : Level s true w) (hW : W ∈ levelSupport D r.t true w) (y : s.LevelSite true j) :
    eLpNorm (fun z => bumpAverage s hs true r.φ w j (fun x => Zfield D r i w lam x z -
        (G0 E r i w x W - lam • G1 E r i w x W)) y) p (E.givenV w W) ≤
      ENNReal.ofReal
        ((√(Cw * (s.n * (9 * ((|C4| + 1)^2 * (Cv * (D.b w.val)^P * 3^P)))) *
            θ^(j.val-w.val))) ^ ((1 : ℝ)/((p : ℝ)-1)) *
          (|C2p| + |C1| + 4) ^ (1 - (1 : ℝ)/((p : ℝ)-1))) := by
  have := givenV_prob hE w W
  let := s.levelNeZero hs true w
  have hR : 3 ≤ s.sideAt true w :=
    hs.2.2.2.2.2.2.2.2.1 true w.val (Nat.lt_succ_iff.1 w.isLt)
  have hφ : IsBump r.φ := hr.2.2.2.1
  have hL : 10 ≤ s.L := by rw [hE.1.2.1]; exact hr.2.1
  set μ := E.givenV w W with hμ
  set m : s.LevelSite true w → Amb s.n := fun x => G0 E r i w x W - lam • G1 E r i w x W with hm
  set Z : Run s true → s.LevelSite true w → Amb s.n :=
    fun z x => Zfield D r i w lam x z - m x with hZ
  set M := |C2p| + |C1| + 4 with hM
  set B := (s.n : ℝ) * (9 * ((|C4| + 1)^2 * (Cv * (D.b w.val)^P * 3^P))) with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have := pow_nonneg hbw P
    positivity
  have hM0 : 0 ≤ M := by positivity
  have h2p1 : (1 : ℝ≥0) ≤ 2 * p := one_le_two.trans (le_mul_of_one_le_right' (one_le_two.trans hp))
  have hmom (x : s.LevelSite true w) :
      eLpNorm (fun z => Z z x) (2*p : ℝ≥0∞) μ ≤ ENNReal.ofReal M := by
    have hco : ((2 * p : ℝ≥0) : ℝ≥0∞) = 2 * (p : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    have hZb (z : Run s true) : ‖Z z x‖ ≤ ‖fq D r i w x z.q‖ + (|C1| + 4) := by
      have e0 := norm_G0_le_moment hr hE hiw W hW hb h1 x
      have e1 := norm_G1_le hr hE hiw x W
      have ev := norm_fv_le hr hE hiw x (z.v i)
      have hlv : ‖lam • fv hs r i w x (z.v i)‖ ≤ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hlam ev (norm_nonneg _) zero_le_two).trans_eq (mul_one _)
      have hlg : ‖lam • G1 E r i w x W‖ ≤ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hlam e1 (norm_nonneg _) zero_le_two).trans_eq (mul_one _)
      have hz : ‖Zfield D r i w lam x z‖ ≤ ‖fq D r i w x z.q‖ + 2 :=
        (norm_sub_le _ _).trans (by linarith)
      have hmx : ‖m x‖ ≤ |C1| + 2 := (norm_sub_le _ _).trans (by linarith)
      exact (norm_sub_le _ _).trans (by linarith)
    have hq : eLpNorm (fun z => fq D r i w x z.q) (2*p : ℝ≥0∞) μ ≤ ENNReal.ofReal |C2p| := by
      rw [← hco]
      exact moment_le hr hE hiw W hW h2p1 hb h2p x
    have hfm : AEStronglyMeasurable (fun z : Run s true => fq D r i w x z.q) μ :=
      ((continuous_fq i w x).measurable.comp (measurable_field none)).aestronglyMeasurable
    have hZm : AEStronglyMeasurable (fun z => Z z x) μ :=
      ((measurable_Z i w lam x).sub_const (m x)).aestronglyMeasurable
    have hg : AEStronglyMeasurable (fun z : Run s true => ‖fq D r i w x z.q‖ + (|C1| + 4)) μ :=
      hfm.norm.add_const _
    have hmono : eLpNorm (fun z => Z z x) (2*p : ℝ≥0∞) μ ≤
        eLpNorm (fun z : Run s true => ‖fq D r i w x z.q‖ + (|C1| + 4)) (2*p : ℝ≥0∞) μ := by
      refine eLpNorm_mono hZm fun z => (hZb z).trans ?_
      exact le_abs_self _
    have hp1 : (1 : ℝ≥0∞) ≤ 2 * p := by
      rw [← hco]
      exact_mod_cast h2p1
    refine hmono.trans ((eLpNorm_add_le (f := fun z : Run s true => ‖fq D r i w x z.q‖)
      (g := fun _ => |C1| + 4) hp1).trans ?_)
    rw [eLpNorm_norm _ hfm]
    have hp0 : (2 * p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
      mul_one, Real.enorm_eq_ofReal (by positivity),
      show M = |C2p| + (|C1| + 4) by rw [hM]; ring,
      ENNReal.ofReal_add (abs_nonneg C2p) (by positivity)]
    exact add_le_add hq le_rfl
  have hmean (x y' : s.LevelSite true w) :
      |∫ z, inner ℝ (Z z x) (Z z y') ∂μ| ≤ B * Real.exp (-c*siteDist x y') := by
    refine (cov_Z hr hE hiw hlam h4 hCv hV hb hbw W hW x y').trans_eq ?_
    rw [hB]
    ring
  have key := hw (s.sideAt true w) hR s.n (Run s true) μ p hp B M hB0 hM0 Z
    (fun x => ⟨(hmom x).trans_lt ENNReal.ofReal_lt_top,
      ENNReal.toReal_le_of_le_ofReal hM0 (by
        rw [show (((2 * p : ℝ≥0)) : ℝ≥0∞) = 2 * (p : ℝ≥0∞) by
          rw [ENNReal.coe_mul, ENNReal.coe_ofNat]]
        exact hmom x)⟩) hmean
    (fun x => bumpWeight s hs true r.φ w j y x)
    (fun x => weight_nonneg hs r.φ hφ w j y x)
    (weight_sum hs r.φ hφ (legal hE) hL hwj y)
  have hsq := weight_sq_sum hs r.φ hφ (legal hE) hL hθ hQ hwj y
  have hfun : (fun z => bumpAverage s hs true r.φ w j (fun x => Zfield D r i w lam x z -
      (G0 E r i w x W - lam • G1 E r i w x W)) y) =
      fun z => ∑ x, bumpWeight s hs true r.φ w j y x • Z z x := rfl
  rw [hfun]
  obtain ⟨hmem, hle⟩ := key
  rw [← ENNReal.ofReal_toReal (hmem : eLpNorm _ _ _ < ∞).ne]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  have ha : (0 : ℝ) ≤ (1 : ℝ)/((p : ℝ)-1) := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    exact div_nonneg zero_le_one (by linarith)
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt ?_) ha) (Real.rpow_nonneg hM0 _)
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hCw hB0)

end SigmaModel.CalScalarBump
