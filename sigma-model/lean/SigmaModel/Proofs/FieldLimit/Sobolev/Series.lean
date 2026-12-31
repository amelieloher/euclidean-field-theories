module

public import SigmaModel.Proofs.Field.Paths.StepPaths
public import SigmaModel.Proofs.Field.Paths.PathSeries
public import SigmaModel.Proofs.Field.Paths.CutoffPairing
public import SigmaModel.Proofs.Bg.Paths.Bessel.Operators

/-! Dyadic spatial path bound and localization (L8287–L8297).
The path series argument adapts this repository's
`SigmaModel/Proofs/Field/Paths/CutoffPaths.lean`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal SchwartzMap Topology

namespace SigmaModel.FieldSobolev

open Bg Bg.DyadicNegativeSobolev FieldPaths

private theorem summable_step_bounds {α γ K M : ℝ} (hα : γ < α) :
    Summable (fun l : ℕ => K * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) *
      (2 * (M * ((2 : ℝ) ^ γ) ^ (l + 4) * (((l + 4 : ℕ) : ℝ) + 1) ^ 2))) := by
  let G : ℝ := 2 ^ γ
  let r : ℝ := 2 ^ (-α + γ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr.le]
  have hs₀ := summable_geometric_of_lt_one hr.le hr₁
  have hs₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hs₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have hs : Summable fun l : ℕ => r ^ l * ((l : ℝ) + 5) ^ 2 := by
    refine ((hs₂.add (hs₁.mul_left 10)).add (hs₀.mul_left 25)).congr fun l => ?_
    simp only [pow_one]
    ring
  refine (hs.mul_left (K * (2 : ℝ) ^ (-α * 3) * (2 * M * G ^ 4))).congr fun l => ?_
  have hE : (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-α * 3) * ((2 : ℝ) ^ (-α)) ^ l := by
    rw [Nat.cast_add, show -α * ((l : ℝ) + ↑(3 : ℕ)) = -α * 3 + -α * (l : ℝ) by
      push_cast; ring, Real.rpow_add (by norm_num)]
    congr 1
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hG : (2 : ℝ) ^ (-α) * G = r := (Real.rpow_add (by norm_num) _ _).symm
  rw [hE, pow_add, ← hG, mul_pow]
  push_cast
  change _ = K * (_ * _) * (2 * (M * (G ^ l * G ^ 4) * ((l : ℝ) + 4 + 1) ^ 2))
  ring

/-- Summable dyadic cell path bounds give a planar path with controlled second moment. -/
theorem localized_cell_paths {n : ℕ} {a : E2} {L α T γ M : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ) (hγα : γ < α)
    (hM : 0 < M) {ψ : 𝓢(E2, ℂ)} (hψ : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ fourierSquareInterior a L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (U : ∀ l, CellIndex l → Ω → C(Icc 0 T, Amb n)),
        (∀ l i, AEMeasurable (U l i) P) →
        (∀ l i, eLpNorm (U l i) 2 P ≤
          ENNReal.ofReal (M * ((2 : ℝ) ^ γ) ^ l * ((l : ℝ) + 1) ^ 2)) →
        (∀ l i o t, U l i o t = ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
          (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • U (l + 1) j o t) →
        (∀ l (i : CellIndex (l + 3)) o t x, U (l + 3) i o t ≠ 0 →
          x ∈ dyadicCell a L (l + 3) i → ψ x = 1) →
        ∃ Y : Ω → PathSpace n α T, (∫⁻ o, ‖Y o‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal C ∧
          ∀ᵐ o ∂P, ∀ t (g : 𝓢(E2, ℂ)),
            Tendsto (fun l : ℕ => ∫ x, g x •
              spatialStep a L (l + 3) (fun i => toC (U (l + 3) i o t)) x)
              atTop (𝓝 ((Y o t).toDistr g)) := by
  classical
  obtain ⟨S, hS⟩ := BesselLocalize.proof n a L α hL hα.le ψ hψ hψs
  obtain ⟨F, hF, _, hFc⟩ := PeriodicFourier.proof n a L α hL hα.le
  obtain ⟨B, hB, hstep⟩ := fourier_step_difference_bound (n := n) (a := a) hL hα hα₁ le_rfl
  let V := (2 : ℝ) ^ γ
  let R (l : ℕ) : ℝ := M * V ^ l * ((l : ℝ) + 1) ^ 2
  let K := max 1 ‖S‖
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hKS : ‖S‖ ≤ K := le_max_right _ _
  have hR (l : ℕ) : 0 < R l := by dsimp [R, V]; positivity
  have hRmono : Monotone R := by
    intro i j hij
    have hV : 1 ≤ V := Real.one_le_rpow (by norm_num) hγ
    dsimp [R]
    gcongr
  let a₀ := K * R 3
  let b (l : ℕ) := K * B * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) * (2 * R (l + 4))
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; positivity
  have hb (l : ℕ) : 0 ≤ b l := by dsimp [b]; positivity
  have hbs : Summable b := summable_step_bounds (K := K * B) (M := M) hγα
  refine ⟨(a₀ + ∑' l, b l) ^ 2 + 1, by positivity, ?_⟩
  intro Ω _ P U hU hUb hcoh hgeo
  let Z := fun l o => squarePath a hL (fun i => complexPath (U (l + 3) i o))
  let H := S.comp F
  let φ : C(Lp (ComplexValues n) 2 (fourierSquareMeasure a L), HNeg n α) :=
    ⟨H, H.continuous⟩
  let X : ℕ → Ω → PathSpace n α T := fun l o => φ.comp (Z l o)
  have hZ (l : ℕ) : AEStronglyMeasurable (Z l) P :=
    aestronglyMeasurable_squarePath a hL _ (fun i =>
      complexPath_continuous.comp_aestronglyMeasurable (hU _ i).aestronglyMeasurable)
  have hX (l : ℕ) : AEStronglyMeasurable (X l) P :=
    φ.continuous_postcomp.comp_aestronglyMeasurable (hZ l)
  have hZb (l : ℕ) : eLpNorm (Z l) 2 P ≤ ENNReal.ofReal (R (l + 3)) :=
    squarePath_bound a hL _ (hU (l + 3)) (hR _).le (hUb (l + 3))
  have hX₀ : eLpNorm (X 0) 2 P ≤ ENNReal.ofReal a₀ := by
    have hn (o : Ω) : ‖X 0 o‖ ≤ K * ‖Z 0 o‖ := by
      refine path_norm_le_mul _ _ hK.le fun t => ?_
      change ‖S (F (Z 0 o t))‖ ≤ K * ‖Z 0 o t‖
      calc
        _ ≤ ‖S‖ * ‖F (Z 0 o t)‖ := S.le_opNorm _
        _ ≤ K * (1 * ‖Z 0 o t‖) := mul_le_mul hKS
          ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _)))
          (norm_nonneg _) hK.le
        _ = _ := by rw [one_mul]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hX 0)
      (Filter.Eventually.of_forall hn) 2).trans ((mul_le_mul' le_rfl (hZb 0)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hK.le]
  have hdiff (l : ℕ) :
      eLpNorm (fun o => X (l + 1) o - X l o) 2 P ≤ ENNReal.ofReal (b l) := by
    let k := K * B * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ))
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hn : ∀ᵐ o ∂P, ‖X (l + 1) o - X l o‖ ≤ k * ‖Z (l + 1) o - Z l o‖ := by
      refine ae_of_all _ fun o => ?_
      refine path_norm_le_mul _ _ hk fun t => ?_
      change ‖S (F (Z (l + 1) o t)) - S (F (Z l o t))‖ ≤
        k * ‖Z (l + 1) o t - Z l o t‖
      rw [← map_sub, ← map_sub]
      have hZdiff : ‖F (Z (l + 1) o t - Z l o t)‖ ≤
          B * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) * ‖Z (l + 1) o t - Z l o t‖ := by
        simp only [Z, squarePath_apply, complexPath_apply]
        apply hstep F hFc (l + 3)
        intro i
        rw [hcoh (l + 3) i o t]
        simp only [← complexify_apply, map_sum, map_smul]
      calc
        _ ≤ ‖S‖ * ‖F (Z (l + 1) o t - Z l o t)‖ := S.le_opNorm _
        _ ≤ K * (B * 2 ^ (-α * ((l + 3 : ℕ) : ℝ)) * ‖Z (l + 1) o t - Z l o t‖) :=
          mul_le_mul hKS hZdiff (norm_nonneg _) hK.le
        _ = _ := by dsimp [k]; ring
    have hz : eLpNorm (fun o => Z (l + 1) o - Z l o) 2 P ≤
        ENNReal.ofReal (2 * R (l + 4)) := by
      change eLpNorm (Z (l + 1) - Z l) 2 P ≤ ENNReal.ofReal (2 * R (l + 4))
      refine (eLpNorm_sub_le (by norm_num)).trans ?_
      have hh := (hZb l).trans (ENNReal.ofReal_le_ofReal (hRmono (show l + 3 ≤ l + 4 by omega)))
      refine (add_le_add (hZb (l + 1)) hh).trans_eq ?_
      rw [← ENNReal.ofReal_add (hR _).le (hR _).le, two_mul]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hX _).sub (hX _)) hn 2).trans
      ((mul_le_mul' le_rfl hz).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hk]
  obtain ⟨Y, _, hlim, hYm⟩ := path_limit_of_summable_differences P X ha₀ hX₀ b hb hbs hdiff
  have hpair (l : ℕ) (o : Ω) (t : Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)) :
      (X l o t).toDistr g =
        ∫ x, g x • spatialStep a L (l + 3) (fun i => toC (U (l + 3) i o t)) x := by
    let v (i : CellIndex (l + 3)) := toC (U (l + 3) i o t)
    let f := spatialStep a L (l + 3) v
    have hfQ x (hx : f x ≠ 0) : x ∈ fourierSquare a L :=
      not_not.mp fun hn => hx (spatialStep_off_square hL v hn)
    have hfψ x (hx : f x ≠ 0) : ψ x = 1 := by
      have hxQ := hfQ x hx
      rw [← cell_iUnion a L hL (l + 3)] at hxQ
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxQ
      have hv : v i ≠ 0 := (spatialStep_of_mem hL v hi) ▸ hx
      apply hgeo l i o t x _ hi
      intro hzero
      exact hv (by simp [v, hzero, ← complexify_apply])
    have hz (k : Fin 2 → ℤ) : F (Z l o t) k = weightedSquareCoeff a L α f k := by
      simp only [Z, squarePath_apply, complexPath_apply, squareStepCLM_apply]
      exact hFc f (spatialStep_memLp hL v) k
    exact localize_pairing hL hα.le hψ hψs S hS (spatialStep_memLp_volume hL v)
      hfψ hfQ _ hz g
  refine ⟨Y, hYm.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩
  filter_upwards [hlim] with o ho t g
  have hc : Continuous fun X : PathSpace n α T => (X t).toDistr g :=
    (continuous_bessel_pairing g).comp (continuous_eval_const t)
  have ht : Tendsto (fun l => (X l o t).toDistr g) atTop (𝓝 ((Y o t).toDistr g)) :=
    (hc.tendsto (Y o)).comp ho
  simpa only [hpair] using ht

end SigmaModel.FieldSobolev
