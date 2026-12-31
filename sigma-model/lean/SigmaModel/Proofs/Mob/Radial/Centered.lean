module

public import SigmaModel.Proofs.Mob.Radial.Seminorm
public import SigmaModel.Proofs.Spin.Contraction.SourceCutoff

/-!
# Centered remainder after a change of reference
L5243–L5252. The small seminorm of the difference between normalized
linear and reference tests preserves the contraction factor.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinContraction SpinPredictionBounds
open scoped ENNReal

private theorem near_add_smul {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ}
    {F G : (S → Amb n) → E} (hF : SpinTestNear b F) (hG : SpinTestNear b G)
    (a : ℝ) : SpinTestNear b (F + a • G) := by
  obtain ⟨U, hU, hFU, hqU⟩ := hF
  obtain ⟨V, hV, hGV, hqV⟩ := hG
  exact ⟨U ∩ V, hU.inter hV,
    (hFU.mono Set.inter_subset_left).add ((hGV.mono Set.inter_subset_right).const_smul _),
    fun q hq => ⟨hqU q hq, hqV q hq⟩⟩

/-- A continuation with zero aligned value and the two fixed-centre seminorm bounds. -/
structure CenteredTest {S : Finset Lattice} {n l : ℕ}
    (o : S) (b J d : ℝ) where
  val : (S → Amb n) → Tensor n l
  near : SpinTestNear b val
  equiv : SpinEquivariant val
  aligned : ∀ e : Sph n, val (fun _ => e) = 0
  full : spinSemi o b J 6 val ≤ ENNReal.ofReal d
  parallel : spinSemi o b J 10 (spinParallel o val) ≤ ENNReal.ofReal d

/-- The longitudinal projection is linear in the test. -/
private theorem parallel_add_smul {S : Finset Lattice} {n l : ℕ} (o : S)
    (F G : (S → Amb n) → Tensor n l) (c : ℝ) :
    spinParallel o (F + c • G) = spinParallel o F + c • spinParallel o G := by
  funext q
  simp [spinParallel, inner_add_left, real_inner_smul_left]

/-- Replace the normalized linear prediction by a normalized reference while
retaining a factor of one half in the two centered seminorms. -/
theorem replace_reference {S : Finset Lattice} {n l : ℕ}
    {b J d g C H a : ℝ} (hn : 2 ≤ n) (o : S)
    (U E : (S → Amb n) → Tensor n l)
    (hU : SpinTestNear b U) (hE : SpinTestNear b E)
    (heU : SpinEquivariant U) (heE : SpinEquivariant E)
    (haU : ∀ e : Sph n, U (fun _ => e) = 0)
    (haE : ∀ e : Sph n, E (fun _ => e) = 0)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hsmall : C * g + 2 * C * H * g ≤ 1 / 6)
    (ha : |a| ≤ C * (1 + g) * d)
    (hU₆ : spinSemi o b J 6 U ≤ ENNReal.ofReal (d / 3))
    (hU₁₀ : spinSemi o b J 10 (spinParallel o U) ≤ ENNReal.ofReal (d / 3 + C * g * d))
    (hE₆ : spinSemi o b J 6 E ≤ ENNReal.ofReal (H * g))
    (hE₁₀ : spinSemi o b J 10 (spinParallel o E) ≤ ENNReal.ofReal (H * g)) :
    ∃ F : CenteredTest (n := n) (l := l) o b J (d / 2),
      F.val = U + a • E := by
  have hlam : |a| ≤ 2 * C * d := by
    refine ha.trans ?_
    have h := mul_le_mul_of_nonneg_right hg₁ (mul_nonneg hC hd)
    nlinarith only [h]
  have hterm : d / 3 + C * g * d + |a| * (H * g) ≤ d / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hlam (mul_nonneg hH hg)
    have h₂ := mul_le_mul_of_nonneg_right hsmall hd
    nlinarith only [h₁, h₂]
  have hterm' : d / 3 + |a| * (H * g) ≤ d / 2 := by
    linarith only [hterm, mul_nonneg (mul_nonneg hC hg) hd]
  refine ⟨⟨U + a • E, near_add_smul hU hE a, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact equiv_add_smul heU heE (fun _ => a) (fun _ _ => rfl)
  · intro e
    simp [haU e, haE e]
  · exact (spinSemi_add_smul_le o U E hU hE (by positivity) (by positivity) hU₆ hE₆).trans
      (ENNReal.ofReal_le_ofReal hterm')
  · rw [parallel_add_smul]
    exact (spinSemi_add_smul_le o (spinParallel o U) (spinParallel o E)
      (spinParallel_near hn o U hU) (spinParallel_near hn o E hE)
      (by positivity) (by positivity) hU₁₀ hE₁₀).trans (ENNReal.ofReal_le_ofReal hterm)

/-- A scalar family of coefficients bounded in absolute value preserves the full seminorm
under a convex combination. -/
theorem spinSemi_finset_sum_le {S : Finset Lattice} {n m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*} {b J : ℝ}
    (o : S) (s : Finset I) (F : I → (S → Amb n) → E) (c D : I → ℝ)
    (hF : ∀ i ∈ s, SpinTestNear b (F i))
    (hD : ∀ i ∈ s, 0 ≤ D i)
    (hsemi : ∀ i ∈ s, spinSemi o b J m (F i) ≤ ENNReal.ofReal (D i)) :
    spinSemi o b J m (∑ i ∈ s, c i • F i) ≤
      ENNReal.ofReal (∑ i ∈ s, |c i| * D i) := by
  apply seminorm_le_of_real_bound
  intro q hq v hv
  have hder := (HasFDerivAt.sum (u := s) fun i hi =>
    ((diff_at_good (hF i hi) hq).hasFDerivAt.const_smul (c i))).fderiv
  rw [hder, sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (semi_read_real (hD i hi) (hsemi i hi) q hq v hv)
    (abs_nonneg _)

/-- The new remainder is obtained by averaging the centered predictions over the children. -/
@[expose] noncomputable def CenteredTest.average {S : Finset Lattice} {n l : ℕ} {I : Type*}
    (hn : 2 ≤ n) (o : S) {b J d : ℝ} (hd : 0 ≤ d) (s : Finset I) (F : I → CenteredTest (n := n)
      (l := l) o b J d) : CenteredTest (n := n) (l := l) o b J d := by
  classical
  let c : ℝ := (s.card : ℝ)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : (s.card : ℝ) * c ≤ 1 := by dsimp [c]; exact mul_inv_le_one
  have hbudget : (∑ _i ∈ s, |c| * d) ≤ d := by
    rw [Finset.sum_const, nsmul_eq_mul, abs_of_nonneg hc, ← mul_assoc]
    exact mul_le_of_le_one_left hd hc'
  let f := ∑ i ∈ s, c • (F i).val
  have hnear : SpinTestNear b f := by
    choose U hU hdiff hq using fun i => (F i).near
    refine ⟨⋂ i : s, U i, isOpen_iInter_of_finite (fun i => hU i), ?_, ?_⟩
    · change ContDiffOn ℝ 1 (∑ i ∈ s, c • (F i).val) _
      rw [show (∑ i ∈ s, c • (F i).val) = (fun q => ∑ i ∈ s, c • (F i).val q) from
        funext fun q => by simp]
      apply ContDiffOn.sum
      intro i hi
      exact ((hdiff i).mono (Set.iInter_subset (fun i : s => U i) ⟨i,hi⟩)).const_smul c
    · intro q hq'
      exact Set.mem_iInter.mpr fun i => hq i q hq'
  refine ⟨f, hnear, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro q
      simp only [f, Finset.sum_apply, Pi.smul_apply]
      exact (symTraceless n l).sum_mem fun i hi =>
        (symTraceless n l).smul_mem _ ((F i).equiv.1 q)
    · intro g q
      simp only [f, Finset.sum_apply, Pi.smul_apply, fun i => (F i).equiv.2 g q]
      change _ = tensorRotationIsometry g _
      rw [map_sum]
      simp only [map_smul]
      rfl
  · intro e
    simp [f, fun i => (F i).aligned e]
  · exact (spinSemi_finset_sum_le o s (fun i => (F i).val) (fun _ => c) (fun _ => d)
      (fun i _ => (F i).near) (fun _ _ => hd) (fun i _ => (F i).full)).trans
        (ENNReal.ofReal_le_ofReal hbudget)
  · have heq : spinParallel o f = ∑ i ∈ s, c • spinParallel o (F i).val := by
      funext q
      simp [f, spinParallel, sum_inner, real_inner_smul_left]
    rw [heq]
    exact (spinSemi_finset_sum_le o s (fun i => spinParallel o (F i).val) (fun _ => c)
      (fun _ => d) (fun i _ => spinParallel_near hn o _ (F i).near)
      (fun _ _ => hd) (fun i _ => (F i).parallel)).trans (ENNReal.ofReal_le_ofReal hbudget)

end SigmaModel.MobRadialBounds

