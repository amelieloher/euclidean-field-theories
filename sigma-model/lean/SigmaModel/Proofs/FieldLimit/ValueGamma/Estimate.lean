module

public import SigmaModel.Proofs.FieldLimit.ValueGamma.WeightedGram
public import SigmaModel.Proofs.Bg.Paths.Completion.Matrix

/-! FieldValueGamma (L7933, L7959–L7964). Combine the cell comparisons with
the deterministic weighted covariance. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.FieldValueGamma

noncomputable section

private theorem sqrt_weight_le {w : Lattice → ℝ} {D : Finset Lattice}
    {m C : ℝ} (hm : 0 ≤ m) (hw : ∀ z ∉ D, w z = 0)
    (h : ∑ i : Fin 2,
      ((∑' z, |w z|) + m * Real.sqrt (∑' z, w z ^ 2) +
        m * (∑' z, |w (z + Bg.latticeStep i) - w z|) +
        m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z) ^ 2)) ≤ C) :
    m * Real.sqrt (∑ z ∈ D, w z ^ 2) ≤ C := by
  have he : (∑' z, w z ^ 2) = ∑ z ∈ D, w z ^ 2 := by
    apply tsum_eq_sum
    intro z hz
    simp [hw z hz]
  rw [← he]
  refine le_trans ?_ h
  have h1 := Finset.single_le_sum (f := fun i : Fin 2 =>
    ((∑' z, |w z|) + m * Real.sqrt (∑' z, w z ^ 2) +
      m * (∑' z, |w (z + Bg.latticeStep i) - w z|) +
      m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z) ^ 2)))
    (fun _ _ => by positivity) (Finset.mem_univ 0)
  refine le_trans ?_ h1
  have h0 : 0 ≤ ∑' z, |w z| := by positivity
  have h2 : 0 ≤ m * (∑' z, |w (z + Bg.latticeStep 0) - w z|) := by positivity
  have h3 : 0 ≤ m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep 0) - w z) ^ 2) := by
    positivity
  linarith

/-- A Frobenius norm budget follows from the operator norm, with a dimension
factor sufficient here. -/
theorem hs_le_operator {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Bg.completionHS M ≤ n * ‖M‖ := by
  unfold Bg.completionHS
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have h := pow_le_pow_left₀ (abs_nonneg (M i j))
          (MobTrialGradientProof.entry_le_norm M i j) 2
        simpa only [sq_abs] using h
    _ = _ := by simp; ring

/-- The weighted covariance estimate, with both local errors already on the
target period and with the small scale written as m⁻². -/
theorem fixed_estimate {n L : ℕ} [NeZero L] (hn : 3 ≤ n)
    (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (G A : ℝ) (hG : 0 ≤ G) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (β r : ℝ) (_hβ : 0 < β)
      (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) (_hb : 0 < S k)
      (m : ℝ), 1 ≤ m → m = r / (L : ℝ) ^ k → 8 * m ^ 2 * (L : ℝ) ^ k < R →
      ∀ (p : ℝ≥0∞), 1 ≤ p →
      let y := mobDirection (n := n) (L := L) ρ c S k
      ContDiff ℝ (⊤ : ℕ∞) y →
      (∀ q : Config (MobOffset (L ^ k)) n, ‖y (ambient q)‖ ≤ 1) →
      (∀ a : Site R R, eLpNorm (fun q => mobGram (S k / β) y (mobCellSpins a q) -
          mobProjection (y (ambient (mobCellSpins a q)))) p (torusLaw β R R n) ≤
          ENNReal.ofReal (G / m ^ 2)) →
      (∀ z : Lattice, (∀ i, |(z i : ℝ)| ≤ 3 * m ^ 2) →
        eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
          fieldDirection (L := L) ρ c S k 0 q) p (torusLaw β R R n) ≤
          ENNReal.ofReal (A / m ^ 2)) →
      ∀ f g : E2 → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
        fieldJet 1 f < ⊤ → fieldJet 1 g < ⊤ →
        let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
        let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
        Measurable (fun q => fieldGamma (pointTime β r) (Y f) (Y g) q -
          (∫ x, f x * g x) • mobProjection (e q)) ∧
        eLpNorm (fun q => Bg.completionHS (fieldGamma (pointTime β r) (Y f) (Y g) q -
          (∫ x, f x * g x) • mobProjection (e q))) p (torusLaw β R R n) ≤
          ENNReal.ofReal (C / m ^ 2) * fieldJet 1 f * fieldJet 1 g := by
  classical
  obtain ⟨Cw, hCw, weights⟩ := FieldWeights.proof ζ h hζ hh
  obtain ⟨Cv, hCv, cov⟩ := FieldWeightCovariance.proof ζ h hζ hh
  obtain ⟨_, _, loc⟩ := FieldLocalization.proof ζ h hζ hh 1
  let C := (n : ℝ) * ((G + 4 * A) * Cw ^ 2 + Cv)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R _ β r hβ ρ c S k hb m hm hmr hR p hp y hy hyn hgram hch f g hf hg hjf hjg
  let w (f : E2 → ℝ) := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let u (z : Lattice) := fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k z
  let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  let I := ∫ x, f x * g x
  have hh₁ : ContDiff ℝ 1 h := hh.smooth.of_le (by simp)
  have hhJ := FieldCouplingDirection.anchor_jet_finite hh
  obtain ⟨hsf, _, hbf⟩ := weights m hm f hf hjf
  obtain ⟨hsg, _, hbg⟩ := weights m hm g hg hjg
  obtain ⟨hsh, hmass, _⟩ := weights m hm h hh₁ hhJ
  let D := hsf.toFinset ∪ hsg.toFinset ∪ hsh.toFinset
  have hzero (z : Lattice) (hz : z ∉ D) : w f z = 0 ∧ w g z = 0 ∧ w h z = 0 := by
    simpa [D, w, Set.Finite.mem_toFinset, Function.mem_support] using hz
  have hD (z : Lattice) (hz : z ∈ D) (i : Fin 2) : |(z i : ℝ)| ≤ 3 * m ^ 2 := by
    have hf' := (loc m hm f hf hjf).2.2.2.1
    have hg' := (loc m hm g hg hjg).2.2.2.1
    have hh' := (loc m hm h hh₁ hhJ).2.2.2.1
    simp only [D, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support] at hz
    rcases hz with (hz | hz) | hz
    · exact weight_coord hm hf' hz i
    · exact weight_coord hm hg' hz i
    · exact weight_coord hm hh' hz i
  have hhmass : ∑ z ∈ D, w h z = 1 := by
    have he : (∑' z, w h z) = ∑ z ∈ D, w h z :=
      tsum_eq_sum (fun z hz => (hzero z hz).2.2)
    rw [← he, show (∑' z, w h z) = ∫ x, h x from hmass, hh.integral]
  have hhn (z : Lattice) : 0 ≤ w h z := by
    unfold w
    rw [FieldCouplingDirection.localized_anchor hζ hh hm]
    exact integral_nonneg fun x => hh.nonneg x
  have heq (q : Config (Site R R) n) : e q = ∑ z ∈ D, w h z • u z q :=
    tsum_eq_sum (fun z hz => by
      change w h z • u z q = 0
      rw [(hzero z hz).2.2, zero_smul])
  have hun (z : Lattice) (q : Config (Site R R) n) : ‖u z q‖ ≤ 1 := hyn _
  have hu (z : Lattice) : Continuous (u z) :=
    hy.continuous.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply _))
  have he : Continuous e := by
    have hfun : e = fun q => ∑ z ∈ D, w h z • u z q := funext heq
    rw [hfun]
    exact continuous_finsetSum D (fun z _ => (hu z).const_smul (w h z))
  have hen (q : Config (Site R R) n) : ‖e q‖ ≤ 1 := by
    rw [heq]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun z _ => ?_)).trans_eq hhmass)
    rw [norm_smul, Real.norm_of_nonneg (hhn z)]
    exact mul_le_of_le_one_right (hhn z) (hun z q)
  have hAnchor (z : Lattice) (hz : z ∈ D) :
      eLpNorm (fun q => mobProjection (u z q) - mobProjection (e q)) p μ ≤
        ENNReal.ofReal (4 * (A / m ^ 2)) := by
    simpa only [heq] using anchor_moment μ hp D (w h) u (u 0) (fun z _ => hhn z)
      hhmass (fun z => (hu z).measurable) hun (show 0 ≤ A / m ^ 2 by positivity)
      (fun z hz => hch z (hD z hz)) z hz
  let K (z : Lattice) (q : Config (Site R R) n) := mobGram (S k / β) y
    (mobCellSpins (fieldCorner R R (L ^ k) z) q)
  let P (q : Config (Site R R) n) := mobProjection (e q)
  have hP : Continuous P := by
    have H : Continuous (mobProjection : Amb n → Matrix (Fin n) (Fin n) ℝ) := by
      unfold mobProjection
      fun_prop
    exact H.comp he
  have hK (z : Lattice) (hz : z ∈ D) :
      eLpNorm (K z - P) p μ ≤ ENNReal.ofReal ((G + 4 * A) / m ^ 2) := by
    let Q := fun q => mobProjection (u z q)
    rw [show K z - P = K z - Q + (Q - P) by abel]
    refine (eLpNorm_add_le hp).trans (add_le_add (hgram _) (hAnchor z hz) |>.trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  have hWf := sqrt_weight_le (by linarith : 0 ≤ m) (fun z hz => (hzero z hz).1) hbf
  have hWg := sqrt_weight_le (by linarith : 0 ≤ m) (fun z hz => (hzero z hz).2.1) hbg
  let Jf := (fieldJet 1 f).toReal
  let Jg := (fieldJet 1 g).toReal
  have hJf : 0 ≤ Jf := ENNReal.toReal_nonneg
  have hJg : 0 ≤ Jg := ENNReal.toReal_nonneg
  let v (z : Lattice) := m ^ 2 * (w f z * w g z)
  have hv : ∑ z ∈ D, |v z| ≤ Cw ^ 2 * Jf * Jg := by
    dsimp [v]
    simp_rw [abs_mul, abs_of_nonneg (sq_nonneg m), ← Finset.mul_sum,
      ← abs_mul]
    have h := weight_product_bound (by linarith : 0 < m) (by positivity : 0 ≤ Cw * Jf)
      (by positivity : 0 ≤ Cw * Jg) hWf hWg
    exact h.trans_eq (by ring)
  have hcov := (cov m hm f g hf hg hjf hjg).2
  have hsprod : (∑' z, w f z * w g z) = ∑ z ∈ D, w f z * w g z :=
    tsum_eq_sum (fun z hz => by rw [(hzero z hz).1, zero_mul])
  have hcv : |(∑ z ∈ D, v z) - I| ≤ Cv * Jf * Jg / m ^ 2 := by
    dsimp [v, I]
    rw [← Finset.mul_sum, ← hsprod]
    exact hcov
  have hid (q : Config (Site R R) n) :
      fieldGamma (pointTime β r) (Y f) (Y g) q = ∑ z ∈ D, v z • K z q := by
    rw [gamma_identity hβ ρ c S k hb hm hmr ζ h f g D (fun z hz => (hzero z hz).1)
      (fun z hz => (hzero z hz).2.1) hD hR (hy.differentiable (by simp)), Finset.smul_sum]
    simp only [smul_smul]
    rfl
  let F (q : Config (Site R R) n) := fieldGamma (pointTime β r) (Y f) (Y g) q - I • P q
  have hOp := weighted_covariance μ hp D v K P hP.measurable
    (fun q => MobProjectionGramAux.projection_norm _ (hen q))
    (show 0 ≤ (G + 4 * A) / m ^ 2 by positivity)
    (show 0 ≤ Cw ^ 2 * Jf * Jg by positivity)
    (show 0 ≤ Cv * Jf * Jg / m ^ 2 by positivity) hK hv hcv
  have hOp' : eLpNorm F p μ ≤ ENNReal.ofReal (((G + 4 * A) * Cw ^ 2 + Cv) /
      m ^ 2 * Jf * Jg) := by
    refine (by simpa only [F, hid] using hOp : eLpNorm F p μ ≤ _).trans_eq ?_
    congr 1
    ring
  have hF : Continuous F := by
    simp_rw [F, hid]
    have hKc (z : Lattice) : Continuous (K z) :=
      (MobTrialGradientProof.continuous_mobGram _ y hy).comp
        (MassLocalDirection.continuous_cell _)
    exact (continuous_finsetSum D fun z _ => (hKc z).const_smul (v z)).sub
      (hP.const_smul I)
  have hHS : Measurable (Bg.completionHS : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    unfold Bg.completionHS
    fun_prop
  refine ⟨hF.measurable, ?_⟩
  change eLpNorm (fun q => Bg.completionHS (F q)) p μ ≤ _
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := μ) (c := n) (g := F)
    (hHS.comp hF.measurable).aestronglyMeasurable (ae_of_all _ fun q => by
      change ‖Bg.completionHS (F q)‖ ≤ _
      rw [Real.norm_of_nonneg (show 0 ≤ Bg.completionHS (F q) from Real.sqrt_nonneg _)]
      exact hs_le_operator (F q)) p).trans ?_
  refine (mul_le_mul' le_rfl hOp').trans ?_
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_toReal hjf.ne,
    ← ENNReal.ofReal_toReal hjg.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [C, Jf, Jg]
  ring_nf
  exact le_rfl

end

end SigmaModel.FieldValueGamma
