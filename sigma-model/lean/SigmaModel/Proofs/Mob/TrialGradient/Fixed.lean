module

public import SigmaModel.Proofs.Mob.TrialGradient.Local
public import SigmaModel.Proofs.Mob.TrialGradient.Scales

/-! The fixed-scale application of the conditional Gram estimate, L5533–L5539. -/

public section

open MeasureTheory
open scoped NNReal ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobTrialGradientProof

private theorem gram_measurable {n L R k : ℕ} [NeZero L]
    (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ) (β : ℝ)
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (a : Site R R) :
    StronglyMeasurable (fun q : Config (Site R R) n =>
      mobGram (B k/β) (mobDirection (L := L) ρ c₀ B k) (mobCellSpins a q) -
      mobProjection (mobRightDir a (L^k) q)) := by
  have hread : Continuous (mobCellSpins (n := n) (s := L^k) a) :=
    continuous_pi fun x => continuous_apply (mobSite a x)
  have hGcont := (continuous_mobGram (B k/β) _ hy).comp hread
  have hc : Continuous (mobProjection (n := n)) := by
    apply continuous_matrix
    intro i j
    simp only [mobProjection, Matrix.sub_apply, Matrix.vecMulVec_apply]
    exact continuous_const.sub ((PiLp.continuous_apply 2 _ i).mul
      (PiLp.continuous_apply 2 _ j))
  exact hGcont.stronglyMeasurable.sub
    (hc.comp_stronglyMeasurable (measurable_meanDir _).stronglyMeasurable)

theorem fixed_estimate {n L R J k : ℕ} [NeZero L] [NeZero R]
    (hn : 3 ≤ n) (hk : k ≤ J) (hR : 2*L^J ≤ R)
    (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) (p : ℝ≥0) (hp : 1 ≤ p)
    (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ) (scalar : ℝ)
    (Cg Cm Cw Clam C₁ : ℝ) (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw)
    (hClam : 0 ≤ Clam) (hC₁ : 0 ≤ C₁)
    (hBJ : 1 ≤ B J) (hBk : B J ≤ B k)
    (hgap : B k-B J ≤ Cw*(1+Real.log (B J)))
    (hLam : |scalar^2 / ((B k/β)*mobilityScale n β (B J))-1| ≤ Clam*mobEpsilon (B J))
    (hside : k = 0 ∨ (L : ℝ)^k ≤ r/(B J)^2)
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (hmean : ∀ l : ℕ, l = J ∨ l = k → ∀ a : Site R R,
      eLpNorm (fun q : Config (Site R R) n =>
        mobMean (mobAmplitude n β (B l)) (square a (L^l)) q-meanDir q (square a (L^l)))
        (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (Cm*mobEpsilon (B J)^2) ∧
      eLpNorm (fun q : Config (Site R R) n =>
        meanDir q (square a (L^l))-mobRightDir a (L^l) q)
        (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (Cm*mobEpsilon (B J)))
    (hgram : ∀ a : Site R R,
      eLpNorm (fun q : Config (Site R R) n =>
        mobGram (B k/β) (mobDirection (L := L) ρ c₀ B k) (mobCellSpins a q) -
        mobProjection (mobRightDir a (L^k) q)) (p : ℝ≥0∞) (torusLaw β R R n) ≤
        ENNReal.ofReal (Cg*mobEpsilon (B k)))
    (a : Site R R) (b c : Site R R → ℂ)
    (hc : MobProfileBound (square a (L^J)) r C₁ ((L^J : ℕ):ℝ) c) :
    let Cd := 2*Cm+Real.sqrt (6*(Cm+4*Cw))
    MobExteriorBound (n := n) β (square a (L^J)) (p : ℝ)
      (((1+Clam)*C₁^2*(Cg+2*Cd)+Clam*C₁^2+8*C₁^2)*mobEpsilon (B J))
      (MobTrialEstimate.gradient.At (L := L) ρ c₀ β r scalar B J k a b c) := by
  have hBJ₀ : 0 < B J := zero_lt_one.trans_le hBJ
  have hBk₀ : 0 < B k := hBJ₀.trans_le hBk
  have he := epsilon_bounds hBJ
  have hratio := amplitude_ratio hn hβ hBJ hBk hCw hgap
  have hcMom := cell_direction_moment (s := L^k) (d := L^(J-k)) hn β p hp a
    (Nat.pow_pos (NeZero.pos L)) (Nat.pow_pos (NeZero.pos L))
    (by rw [← pow_add, Nat.add_sub_of_le hk]; omega)
    (u := mobAmplitude n β (B k)) (v := mobAmplitude n β (B J))
    (C := Cm) (Cs := 4*Cw) (ε := mobEpsilon (B J))
    (by unfold mobAmplitude spinAmplitude; positivity)
    (by unfold mobAmplitude spinAmplitude; positivity)
    hCm (by positivity) he.1.le hratio.2.1 hratio.2.2
    (fun o => hmean k (Or.inr rfl) (cellCorner (s := L^k) a o))
    (by rw [← pow_add, Nat.add_sub_of_le hk]; exact hmean J (Or.inl rfl) a)
  rw [← pow_add, Nat.add_sub_of_le hk] at hcMom
  have hG (o : MobOffset (L^(J-k))) :
      let a' := cellCorner (s := L^k) a o
      SpinLpLe (torusLaw β R R n) p (fun q =>
        mobGram (B k/β) (mobDirection (L := L) ρ c₀ B k) (mobCellSpins a' q) -
        mobProjection (mobRightDir a' (L^k) q)) (Cg*mobEpsilon (B J)) := by
    dsimp only
    let a' := cellCorner (s := L^k) a o
    refine ⟨gram_measurable ρ c₀ B β hy a', (hgram a').trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (finer_error_scales hBJ hBk).2.2 hCg)
  have hθ : 0 < mobilityScale n β (B J) := by unfold mobilityScale; positivity
  have hCd : 0 ≤ 2*Cm+Real.sqrt (6*(Cm+4*Cw)) := by positivity
  have h := exterior_gradient (R := R) (n := n) (L := L) (J := J) (k := k)
    hn hk hR β r p hp ρ c₀ B scalar (div_pos hBk₀ hβ)
    hθ C₁ Cg (2*Cm+Real.sqrt (6*(Cm+4*Cw))) Clam
    (mobEpsilon (B J)) hC₁ hCg hCd hClam he.1.le he.2.1 hLam
    (fine_profile_side hr hBJ hside) hr a b c hc hy hG hcMom
  exact h

end SigmaModel.MobTrialGradientProof

