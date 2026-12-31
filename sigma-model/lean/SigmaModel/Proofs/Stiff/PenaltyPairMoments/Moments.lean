module

public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.Mixed
public import SigmaModel.Proofs.Stiff.WallDerivatives.Estimates
public import SigmaModel.Proofs.Euclid.Recursion.MomentTools
public import SigmaModel.Proofs.Stiff.PenaltyPairMoments.PowerEnvelope

/-! # PenaltyPairMoments: integration and the uniform spatial sum, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments

open MeasureTheory Compact Stiff ConditionalTaylor ConditionalWallDerivatives Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace Endpoints

variable {g : Grid} {d : ℕ} (A : Endpoints g d)

theorem mixed_continuous {N n : ℕ} {H : ℝ} (S : A.SiteEstimates N n H)
    (ls : List (Label g d)) (x : g.X) :
    Continuous (euclidMixed (fun θ z => A.siteTerm N x (θ,z)) ls (pairPoint g d A.t)) := by
  have hs := EuclidRecursion.mixed_smooth (W := fun θ z => A.siteTerm N x (θ,z))
    (S.openU x) (S.smooth x) ls
  exact hs.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨S.baseU x, trivial⟩)

theorem mixed_spatial {N n : ℕ} {H : ℝ} (S : A.SiteEstimates N n H)
    (marked : Bool) (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d))
    (x : g.X) (z : EuclidCoords g.X d) {y₁ y₂ y₃ : g.Y}
    (h₁ : y₁ ∈ blocks J C) (h₂ : y₂ ∈ blocks J C) (h₃ : y₃ ∈ blocks J C) :
    let ls := word marked J C
    let Q := A.jets x z (S.U x ×ˢ univ) ((S.openU x).prod isOpen_univ) ⟨S.baseU x, trivial⟩ ls
    Real.exp (-A.r * (Q.reach (g.index x) id + if marked then A.dist x else 0)) ≤
      Real.exp (-(A.r/4) *
        (siteDist y₁ y₂ + if marked then changedDist A.V₀ A.V₁ y₃ else 0)) *
      Real.exp (-(A.r/4) * siteDist (g.index x) y₁) := by
  dsimp only
  let Q := A.jets x z (S.U x ×ˢ univ) ((S.openU x).prod isOpen_univ) ⟨S.baseU x, trivial⟩
    (word marked J C)
  let R := Q.reach (g.index x) id
  have hr (y : g.Y) (hy : y ∈ blocks J C) : (siteDist (g.index x) y : ℝ) ≤ R := by
    obtain ⟨i, hi⟩ := mem_labelBlock marked J C hy x
    have hh := JetData.le_reach (Q := Q) (z := g.index x) id i
    change (siteDist (g.index x) (labelBlock x ((word marked J C).get i)) : ℝ) ≤ R at hh
    rwa [hi] at hh
  have hR : 0 ≤ R := JetData.reach_nonneg _
  have hD : 0 ≤ A.dist x := changedDist_nonneg _ _ _
  have hT : (siteDist y₁ y₂ : ℝ) ≤ 2*R := by
    have hh : (siteDist y₁ y₂ : ℝ) ≤ (siteDist y₁ (g.index x) : ℝ) + siteDist (g.index x) y₂ := by
      exact_mod_cast Bg.PathGeometry.dist_triangle y₁ (g.index x) y₂
    rw [Bg.PathGeometry.dist_comm y₁ (g.index x)] at hh
    linarith [hr _ h₁, hr _ h₂]
  have hd : changedDist A.V₀ A.V₁ y₃ ≤ R + A.dist x :=
    (changedDist_le_add A.V₀ A.V₁ (g.index x) y₃).trans (add_le_add_left (hr _ h₃) _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -A.r * (R + if marked then A.dist x else 0) ≤ _
  cases marked
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    nlinarith only [A.rate_pos, mul_nonneg A.rate_pos.le hR,
      mul_nonneg A.rate_pos.le (sub_nonneg.mpr hT),
      mul_nonneg A.rate_pos.le (sub_nonneg.mpr (hr _ h₁))]
  · simp only [ite_true]
    nlinarith only [A.rate_pos, mul_nonneg A.rate_pos.le hD,
      mul_nonneg A.rate_pos.le (sub_nonneg.mpr hT),
      mul_nonneg A.rate_pos.le (sub_nonneg.mpr hd),
      mul_nonneg A.rate_pos.le (sub_nonneg.mpr (hr _ h₁))]

theorem site_moment {N n : ℕ} {H : ℝ} (S : A.SiteEstimates N n H) (hH : 0 ≤ H)
    (marked : Bool) (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d))
    (hm : 1 ≤ (word marked J C).length) (hm8 : (word marked J C).length ≤ 8)
    (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) {K : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ A.D.b)
    (hDt : A.D.tests.Valid) (x : g.X)
    (hMom : let q := p*((n+9 : ℕ) : ℝ≥0)
      MemLp (fun z => euclidSite z x) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (fun z => euclidSite z x) ≤ K ∧
      MemLp (A.wallValue N x) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (A.wallValue N x) ≤ K*(1+A.D.b))
    {y₁ y₂ y₃ : g.Y} (h₁ : y₁ ∈ blocks J C) (h₂ : y₂ ∈ blocks J C) (h₃ : y₃ ∈ blocks J C) :
    let f := euclidMixed (fun θ z => A.siteTerm N x (θ,z)) (word marked J C)
      (pairPoint g d A.t)
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤
        H * (1+3*K)^(n+9) * A.D.b^(n+9) *
          Real.exp (-(A.r/4) *
            (siteDist y₁ y₂ + if marked then changedDist A.V₀ A.V₁ y₃ else 0)) *
          Real.exp (-(A.r/4) * siteDist (g.index x) y₁) := by
  let q := p*((n+9 : ℕ) : ℝ≥0)
  let P : EuclidCoords g.X d → ℝ := fun z => 1 + ‖euclidSite z x‖ + A.wallValue N x z
  let B := (1+3*K)*A.D.b
  have hb0 : 0 ≤ A.D.b := by linarith
  have hB : 0 ≤ B := by positivity
  have hq : 1 ≤ (q : ℝ≥0∞) := by
    exact_mod_cast one_le_mul_of_one_le_of_one_le hp (by norm_cast; omega)
  obtain ⟨hZ, hZn, hW, hWn⟩ := hMom
  have hZn' : eLpNorm (fun z => ‖euclidSite z x‖) (q : ℝ≥0∞) μ ≤ ENNReal.ofReal K := by
    rw [eLpNorm_norm _ hZ.aestronglyMeasurable, ← ENNReal.ofReal_toReal hZ.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hZn
  have hWn' : eLpNorm (A.wallValue N x) (q : ℝ≥0∞) μ ≤ ENNReal.ofReal (K*(1+A.D.b)) := by
    rw [← ENNReal.ofReal_toReal hW.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hWn
  have hPn : eLpNorm P (q : ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
    refine (norm_le_add hq (show 0 ≤ 1+K by positivity) (by positivity)
      (norm_le_add hq zero_le_one hK
        (norm_le_const (zero_lt_one.trans_le hq).ne' zero_le_one) hZn') hWn').trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [B]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hb)]
  have hW0 (z : EuclidCoords g.X d) : 0 ≤ A.wallValue N x z :=
    add_nonneg zero_le_one (wall_nonneg hDt _ _ _)
  have hP0 (z : EuclidCoords g.X d) : 0 ≤ P z :=
    add_nonneg (by positivity) (hW0 z)
  obtain ⟨hP, hPB⟩ := power_envelope (p := p) (n := n+9) (by omega) hB hP0
    ((aestronglyMeasurable_const.add hZ.aestronglyMeasurable.norm).add hW.aestronglyMeasurable)
    hPn
  let s := Real.exp (-(A.r/4) *
    (siteDist y₁ y₂ + if marked then changedDist A.V₀ A.V₁ y₃ else 0)) *
    Real.exp (-(A.r/4) * siteDist (g.index x) y₁)
  have hhs : 0 ≤ H*s := by positivity
  let f := euclidMixed (fun θ z => A.siteTerm N x (θ,z)) (word marked J C) (pairPoint g d A.t)
  have hf (z : EuclidCoords g.X d) : |f z| ≤ (H*s) * P z^(n+9) := by
    refine (A.site_mixed_bound S marked J C hm hm8 x z).trans ?_
    refine (mul_le_mul_of_nonneg_left (A.mixed_spatial S marked J C x z h₁ h₂ h₃)
      (mul_nonneg (by positivity) (pow_nonneg (hW0 z) _))).trans ?_
    have hPz : (1+‖euclidSite z x‖)^n * A.wallValue N x z^9 ≤ P z^(n+9) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (hW0 z)) _)
        (pow_le_pow_left₀ (hW0 z) (le_add_of_nonneg_left (by positivity)) _)
        (pow_nonneg (hW0 z) _) (pow_nonneg (hP0 z) _)
    calc
      _ = (H*s) * ((1+‖euclidSite z x‖)^n * A.wallValue N x z^9) := by dsimp [s]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPz hhs
  have hdom : MemLp (fun z => (H*s) * P z^(n+9)) (p : ℝ≥0∞) μ :=
    hP.const_smul (H*s)
  have hdomn := norm_le_smul hhs hPB
  have hnorm := EuclidRecursion.moment_dominate (A.mixed_continuous S _ x).aestronglyMeasurable
    (Eventually.of_forall fun z => (hf z).trans (le_abs_self _))
    ⟨hdom, show euclidLp μ p _ ≤ H*s*B^(n+9) from ENNReal.toReal_le_of_le_ofReal
      (by positivity) hdomn⟩
  refine ⟨hnorm.1, hnorm.2.trans_eq ?_⟩
  dsimp [s, B]
  rw [mul_pow]
  ring


theorem sum_moment {N n : ℕ} {H : ℝ} (S : A.SiteEstimates N n H) (hH : 0 ≤ H)
    (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) {K T : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ A.D.b)
    (hDt : A.D.tests.Valid)
    (hMom : ∀ x, let q := p*((n+9 : ℕ) : ℝ≥0)
      MemLp (fun z => euclidSite z x) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (fun z => euclidSite z x) ≤ K ∧
      MemLp (A.wallValue N x) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (A.wallValue N x) ≤ K*(1+A.D.b))
    (hT : ∀ y : g.Y, ∑ x : g.X, Real.exp (-(A.r/4) * siteDist (g.index x) y) ≤ T)
    (marked : Bool) (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d))
    (hm : 1 ≤ (word marked J C).length) (hm8 : (word marked J C).length ≤ 8)
    {y₁ y₂ y₃ : g.Y} (h₁ : y₁ ∈ blocks J C) (h₂ : y₂ ∈ blocks J C) (h₃ : y₃ ∈ blocks J C) :
    let f := euclidMixed (A.D.pairPenalty A.V₀ A.V₁ A.E₀ A.E₁ N)
      (word marked J C) (pairPoint g d A.t)
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤ H * (1+3*K)^(n+9) * T * A.D.b^(n+9) *
        Real.exp (-(A.r/4) *
          (siteDist y₁ y₂ + if marked then changedDist A.V₀ A.V₁ y₃ else 0)) := by
  let s := Real.exp (-(A.r/4) *
    (siteDist y₁ y₂ + if marked then changedDist A.V₀ A.V₁ y₃ else 0))
  let B := H * (1+3*K)^(n+9) * A.D.b^(n+9) * s
  let ls := word marked J C
  have hb0 : 0 ≤ A.D.b := by linarith
  have h := EuclidRecursion.moment_sum Finset.univ p
    (fun x => euclidMixed (fun θ z => A.siteTerm N x (θ,z)) ls (pairPoint g d A.t))
    (fun x => B * Real.exp (-(A.r/4) * siteDist (g.index x) y₁)) hp
    (fun x _ => A.site_moment S hH marked J C hm hm8 μ hp hK hb hDt x (hMom x) h₁ h₂ h₃)
  dsimp only
  rw [A.mixed_sum S hDt]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hT y₁) (show 0 ≤ B by positivity)).trans_eq ?_
  dsimp [B,s]
  ring

theorem pairJetBounds {N n : ℕ} {H : ℝ} (S : A.SiteEstimates N n H) (hH : 0 ≤ H)
    (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) {K T : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ A.D.b)
    (hDt : A.D.tests.Valid)
    (hMom : ∀ x, let q := p*((n+9 : ℕ) : ℝ≥0)
      MemLp (fun z => euclidSite z x) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (fun z => euclidSite z x) ≤ K ∧
      MemLp (A.wallValue N x) (q : ℝ≥0∞) μ ∧
      euclidLp μ q (A.wallValue N x) ≤ K*(1+A.D.b))
    (hT : ∀ y : g.Y, ∑ x : g.X, Real.exp (-(A.r/4) * siteDist (g.index x) y) ≤ T) :
    let B := H * (1+3*K)^(n+9) * T * A.D.b^(n+9)
    PairJetBounds A.V₀ A.V₁ (A.D.pairPenalty A.V₀ A.V₁ A.E₀ A.E₁ N) A.t μ p B B (A.r/4) := by
  dsimp only
  intro J C hm
  have hlen : 0 < (blocks J C).length := by
    simp only [blocks, List.length_append, List.length_map]
    omega
  let y := (blocks J C).get ⟨0, hlen⟩
  have hy : y ∈ blocks J C := List.get_mem _ _
  refine ⟨fun h8 => ?_, fun h7 => ?_⟩
  · have h {y₁ y₂ y₃ : g.Y} (h₁ : y₁ ∈ blocks J C) (h₂ : y₂ ∈ blocks J C)
        (h₃ : y₃ ∈ blocks J C) :=
      A.sum_moment S hH μ hp hK hb hDt hMom hT false J C
        (by simpa [word_len] using hm) (by simpa [word_len] using h8) h₁ h₂ h₃
    simp only [word_jet, Bool.false_eq_true, ite_false, add_zero] at h
    exact ⟨(h hy hy hy).1, fun _ h₁ _ h₂ => (h h₁ h₂ hy).2⟩
  · have h {y₁ y₂ y₃ : g.Y} (h₁ : y₁ ∈ blocks J C) (h₂ : y₂ ∈ blocks J C)
        (h₃ : y₃ ∈ blocks J C) :=
      A.sum_moment S hH μ hp hK hb hDt hMom hT true J C
        (by rw [word_len]; simp; omega) (by rw [word_len]; simp; omega) h₁ h₂ h₃
    simp only [word_jet, ite_true] at h
    exact ⟨(h hy hy hy).1, fun _ h₁ _ h₂ _ h₃ => (h h₁ h₂ h₃).2⟩

end Endpoints

end

end SigmaModel.PenaltyPairMoments
