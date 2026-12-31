module

public import SigmaModel.Proofs.Mass.TestScore.Score
public import SigmaModel.Proofs.Bg.Forms.Fibres.SmoothFormFix
public import SigmaModel.Proofs.Bg.Forms.Links.SmoothGraph
public import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
public import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence

/-! Conditional score adjunction and the graph-norm bound at L6318. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.MassTestScore
open Bg FormCalc

private theorem graph_pairing_bound {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (S : E) (P : WithLp 2 (E × F)) (hP : P ∈ G) :
    |⟪S,P.fst⟫_ℝ| ≤ ‖minPair G S‖ * ‖P‖ := by
  have h := Submodule.starProjection_inner_eq_zero (K := G)
    (WithLp.toLp 2 (S, (0 : F))) P hP
  rw [inner_sub_left, sub_eq_zero] at h
  have he : ⟪WithLp.toLp 2 (S,(0 : F)), P⟫_ℝ = ⟪S,P.fst⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp
  rw [← he, h]
  exact abs_real_inner_le_norm _ _

/-- Cauchy–Schwarz for the square roots of nonnegative integrable functions. -/
theorem integral_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hF₀ : ∀ x, 0 ≤ F x) (hG₀ : ∀ x, 0 ≤ G x) :
    Integrable (fun x => √(F x) * √(G x)) μ ∧
    (∫ x, √(F x) * √(G x) ∂μ) ≤ √(∫ x, F x ∂μ) * √(∫ x, G x ∂μ) := by
  have hs {H : Ω → ℝ} (hH : Integrable H μ) (hH₀ : ∀ x, 0 ≤ H x) :
      MemLp (fun x => √(H x)) 2 μ := by
    have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable
    apply (integrable_norm_rpow_iff hm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hH₀ _)] using hH
  have hfm := hs hF hF₀
  have hgm := hs hG hG₀
  refine ⟨hfm.integrable_mul hgm, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => √(F x)) (g := fun x => √(G x))
    (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using hfm) (by simpa using hgm)
  simp_rw [Real.rpow_two, Real.sq_sqrt (hF₀ _), Real.sq_sqrt (hG₀ _)] at h
  simpa only [
    ← Real.sqrt_eq_rpow] using h

variable {n t w : ℕ}

/-- Score adjunction for the conditional probability law. -/
theorem conditional_score_adjoint (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : Site t w → ℝ) :
    let ν := condLaw β X η
    let S := funCls (𝕜 := ℝ) ν (fun q => screenBoxScore β X A f (glue X q η))
    GraphAdjoint (extGraph ℝ ν (fun _ => 1) 0)
      (cls ν (rotArr (fun x : X => f x) (fun _ => A))) S := by
  intro ν S
  obtain ⟨C,hC⟩ := (LawInstances.proof n t w hn β).1 X η
  let c := bondCount (Subtype.val : X → Site t w)
  let g := exteriorField X η
  let K : (X → Amb n) → ℝ := fun _ => C
  have hν : ν = scoreLaw β c g K := by
    simpa [ν, scoreLaw, c, g, K, add_comm] using hC (fun _ => 0) continuous_const
  have h := (RotationDivergence.proof ℝ X n β c g K ∅
    (fun x => f x) (fun _ => 1) A (Tools.bondCount_symm _) contDiff_const
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp) (by simp) hA).2.2

  change GraphAdjoint (extGraph ℝ ν (fun _ => 1) 0) _ (funCls ν _)
  simp_rw [ScreenPairScore.box_score_glue]
  rw [hν]
  simpa only [RCLike.ofReal_one, div_one] using h

private theorem class_norm_sq {ι : Type} [Fintype ι] {ν : Measure (Config ι n)}
    {p : ℕ} (hp : p = 0 ∨ p = 1) {V : FormSp ℝ ν p}
    {W : Config ι n → Idx ι n p → ℝ} (h : IsClass V W) :
    ‖V‖^2 = ∫ q, ∑ I, (W q I)^2 ∂ν := by
  have he := ((FieldClass.proof ℝ ι n p ν).2.1 _ _ _ _ h h).2
  rw [real_inner_self_eq_norm_sq] at he
  rcases hp with rfl | rfl <;> simpa [pow_two] using he

private theorem sum_square_restrict {ι κ : Type} [Fintype ι] [Fintype κ]
    {p : ℕ} (s : κ → ι) (hs : Function.Injective s) (W : Idx ι n p → ℝ) :
    (∑ I : Idx κ n p, W (fun k => (s (I k).1, (I k).2))^2) ≤
      ∑ I : Idx ι n p, W I^2 := by
  classical
  let e (I : Idx κ n p) : Idx ι n p := fun k => (s (I k).1, (I k).2)
  have hinj : Function.Injective e := by
    intro I J h
    funext k
    exact Prod.ext (hs (congrArg Prod.fst (congrFun h k)))
      (congrArg (fun z : ι × Fin n => z.2) (congrFun h k))
  exact Finset.sum_le_sum_of_injOn e hinj.injOn (fun _ _ => Finset.mem_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

private theorem continuous_smooth_energy {ι : Type} [Fintype ι]
    (a : Smooth ℝ ι n 0) (c : ℝ) :
    Continuous (fun q => (∑ I, a.val q I ^ 2) +
      c^2 * ∑ I, a.ext (fun _ => 1) q I ^ 2) := by
  have hval := (SmoothFormClass.proof ℝ ι n 0 a (fun _ => 1)).2.1
  have hder := (SmoothFormClass.proof ℝ ι n 1 (a.d (fun _ => 1)) (fun _ => 1)).2.1
  rw [Smooth.val_d] at hder
  exact (continuous_finsetSum _ fun I _ => ((continuous_apply I).comp hval).pow 2).add
    (continuous_const.mul (continuous_finsetSum _ fun I _ =>
      ((continuous_apply I).comp hder).pow 2))

/-- Conditional adjunction and Cauchy–Schwarz for a smooth graph trial. -/
theorem fibre_smooth_bound [NeZero t] [NeZero w] (hn : 0 < n) (β c : ℝ) (hc : 0 < c)
    (X : Finset (Site t w)) (η : Config (Site t w) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : Site t w → ℝ) (a : Smooth ℝ (Site t w) n 0) :
    let ν := condLaw β X η
    let S := funCls (𝕜 := ℝ) ν fun q => screenBoxScore β X A f (glue X q η)
    let E := ‖minPair (extGraph ℝ ν (fun _ => c) 0) S‖^2
    let N := ∫ q, ((∑ I, a.val (glue X q η) I ^ 2) +
      c^2 * ∑ I, a.ext (fun _ => 1) (glue X q η) I ^ 2) ∂ν
    |∫ q, ∑ x : X, f x * ∑ i : Fin n, (rotField A q x) i *
      a.ext (fun _ => 1) (glue X q η) (fun _ => (x.val,i)) ∂ν| ≤ √E * √N := by
  classical
  intro ν S E N
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  obtain ⟨b, hb, hdb⟩ := SmoothFormFix.proof ℝ (Site t w) X n 0 Subtype.val
    Subtype.val_injective η (fun q => glue X q η)
    (fun q x => by simp [glue, x.property])
    (fun q x hx => by
      have h : x ∉ X := fun h => hx ⟨⟨x,h⟩, rfl⟩
      simp [glue, h]) a
  have hdb' (q : Config X n) (I : Idx X n 1) :
      b.ext (fun _ => 1) q I = a.ext (fun _ => 1) (glue X q η)
        (fun k => ((I k).1.val,(I k).2)) :=
    hdb (fun _ => 1) q I
  let P := WithLp.toLp 2 (cls ν b.val, cls ν (b.ext (fun _ => 1)))
  have hp := (SmoothFormClass.proof ℝ X n 0 b (fun _ => 1)).2.2 ν
  have hP : P ∈ extGraph ℝ ν (fun _ => 1) 0 := hp.2.2
  let Q := WithLp.toLp 2 (P.fst, c • P.snd)
  have hQ : Q ∈ extGraph ℝ ν (fun _ => c) 0 :=
    (Penalty.constSpeed_mem_iff c hc.ne' P.fst P.snd).1 hP
  have hpair := conditional_score_adjoint hn β X η A hA f P hP
  have hrot := ScreenHoleLabelEnergy.rotation_class ν A hA (fun x : X => f x)
  have hinner := ((FieldClass.proof ℝ X n 1 ν).2.1 _ _ _ _ hrot hp.2.1).2
  have heq : ⟪S,P.fst⟫_ℝ = ∫ q, ∑ x : X, f x *
      ∑ i : Fin n, (rotField A q x) i *
        a.ext (fun _ => 1) (glue X q η) (fun _ => (x.val,i)) ∂ν := by
    rw [hpair]
    change ⟪cls ν (rotArr (fun x : X => f x) (fun _ => A)), cls ν (b.ext (fun _ => 1))⟫_ℝ = _
    rw [hinner]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, RCLike.ofReal_one, one_mul]
    congr 1
    funext q
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (X × Fin n)) _
      (fun z => f z.1 * (rotField A q z.1) z.2 *
        a.ext (fun _ => 1) (glue X q η) (fun _ => (z.1.val,z.2))) (by
          intro I
          rw [hdb']
          have hi : (fun k => ((I k).1.val,(I k).2)) =
              (fun _ => ((I 0).1.val,(I 0).2)) := by
            funext k
            rw [Subsingleton.elim k 0]
          simp [rotArr, oneArr, rotField, Equiv.funUnique, Equiv.piUnique, hi])]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hnorm : ‖Q‖^2 ≤ N := by
    have h0 := class_norm_sq (Or.inl rfl) hp.1
    have h1 := class_norm_sq (Or.inr rfl) hp.2.1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖cls ν b.val‖^2 + ‖c • cls ν (b.ext (fun _ => 1))‖^2 ≤ N
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, h0, h1, ← integral_const_mul,
      ← integral_add]
    · apply integral_mono
      · exact Tools.integrable_continuous_config (continuous_smooth_energy b c)
      · exact Tools.integrable_continuous_config
          ((continuous_smooth_energy a c).comp (continuous_glue X η))
      · intro q
        simp_rw [hb, hdb']
        exact add_le_add (sum_square_restrict _ Subtype.val_injective _)
          (mul_le_mul_of_nonneg_left (sum_square_restrict _ Subtype.val_injective _) (sq_nonneg _))
    · exact Tools.integrable_continuous_config
        (continuous_finsetSum _ fun I _ => ((continuous_apply I).comp
          (SmoothFormClass.proof ℝ X n 0 b (fun _ => 1)).2.1).pow 2)
    · apply Tools.integrable_continuous_config
      have h := (SmoothFormClass.proof ℝ X n 1 (b.d (fun _ => 1)) (fun _ => 1)).2.1
      rw [Smooth.val_d] at h
      exact continuous_const.mul (continuous_finsetSum _ fun I _ =>
        ((continuous_apply I).comp h).pow 2)
  rw [← heq]
  refine (graph_pairing_bound _ S Q hQ).trans ?_
  have hN := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_sq (norm_nonneg _)] at hN
  rw [show E = ‖minPair (extGraph ℝ ν (fun _ => c) 0) S‖^2 by rfl,
    Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)

/-- After disintegration the fibre graph norms cost at most the global graph norm. -/
theorem weighted_smooth_bound [NeZero t] [NeZero w] (hn : 0 < n) (β c : ℝ) (hc : 0 < c)
    (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : Site t w → ℝ) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (χ : Config (Site t w) n → ℝ) (hχ : Measurable χ) (hχ₀ : ∀ q, |χ q| ≤ 1)
    (hχX : DependsOn χ (↑X : Set (Site t w))ᶜ)
    (E : Config (Site t w) n → ℝ)
    (hE : ∀ η, E η = minCost (fun _ : X => c)
      (funCls (condLaw β X η) fun q => screenBoxScore β X A f (glue X q η)))
    (hEi : Integrable E μ)
    (a : Smooth ℝ (Site t w) n 0) :
    |∫ q, χ q * ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i *
      a.ext (fun _ => 1) q (fun _ => (x.val,i)) ∂μ| ≤
      √(∫ η, E η ∂μ) *
        (‖cls μ a.val‖ + c * ‖cls μ (a.ext (fun _ => 1))‖) := by
  classical
  let W (q : Config (Site t w) n) := ∑ x : X, f x * ∑ i : Fin n,
    (rotField A q x.val) i * a.ext (fun _ => 1) q (fun _ => (x.val,i))
  let F (q : Config (Site t w) n) := χ q * W q
  let G (q : Config (Site t w) n) := (∑ I, a.val q I ^ 2) +
    c^2 * ∑ I, a.ext (fun _ => 1) q I ^ 2
  let N (η : Config (Site t w) n) := ∫ q, G (glue X q η) ∂condLaw β X η
  have hG := continuous_smooth_energy a c
  have hGi : Integrable G μ := Tools.integrable_continuous_config hG
  have hW : Continuous W := by
    have hd := (SmoothFormClass.proof ℝ (Site t w) n 1 (a.d (fun _ => 1))
      (fun _ => 1)).2.1
    rw [Smooth.val_d] at hd
    apply continuous_finsetSum
    intro x _
    apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    have hrot := ScreenHoleLabelEnergy.continuous_rot A
      (fun _ : Site t w => (1 : ℝ))
    have h := (continuous_apply (fun _ : Fin 1 => (x.val,i))).comp hrot
    have hr : Continuous (fun q : Config (Site t w) n => (rotField A q x.val) i) := by
      change Continuous (fun q : Config (Site t w) n =>
        rotArr (fun _ : Site t w => (1 : ℝ)) (fun _ => A) q (fun _ => (x.val,i))) at h
      simpa [rotArr, oneArr, rotField] using h
    exact hr.mul ((continuous_apply (fun _ : Fin 1 => (x.val,i))).comp hd)
  have hFi : Integrable F μ := by
    apply Integrable.mono' (Tools.integrable_continuous_config hW).norm
      (hχ.mul hW.measurable).aestronglyMeasurable
    exact .of_forall fun q => by
      change ‖χ q * W q‖ ≤ ‖W q‖
      rw [norm_mul, Real.norm_eq_abs (χ q)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ₀ q)
  obtain ⟨_, hNi, hNe⟩ := CondLawFubini.proof n t w hn β μ X hμ ℝ G hGi
  obtain ⟨_, hIi, hIe⟩ := CondLawFubini.proof n t w hn β μ X hμ ℝ F hFi
  have hN₀ (η) : 0 ≤ N η := integral_nonneg fun _ => by dsimp [G]; positivity
  have hE₀ (η) : 0 ≤ E η := by rw [hE]; exact sq_nonneg _
  have hpoint (η : Config (Site t w) n) :
      |∫ q, F (glue X q η) ∂condLaw β X η| ≤ √(E η) * √(N η) := by
    have he (q : Config X n) : χ (glue X q η) = χ η := by
      apply hχX
      intro x hx
      simp [glue, show x ∉ X from hx]
    have hw (q : Config X n) (x : X) : rotField A (glue X q η) x.val = rotField A q x := by
      simp [rotField, glue, x.property]
    have h := fibre_smooth_bound hn β c hc X η A hA f a
    change _ ≤ √(minCost (fun _ : X => c)
      (funCls (condLaw β X η) fun q => screenBoxScore β X A f (glue X q η))) * √(N η) at h
    rw [← hE] at h
    unfold F W
    simp_rw [he, hw, integral_const_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₀ η)).trans h
  have hCS := integral_sqrt_mul_le hEi hNi hE₀ hN₀
  have hfinal : |∫ q, F q ∂μ| ≤ √(∫ η, E η ∂μ) * √(∫ η, N η ∂μ) := by
    rw [← hIe]
    exact (abs_integral_le_integral_abs (f := fun η => ∫ q, F (glue X q η) ∂condLaw β X η)).trans
      ((integral_mono hIi.abs hCS.1 hpoint).trans hCS.2)
  have hnorm : √(∫ η, N η ∂μ) ≤ ‖cls μ a.val‖ + c * ‖cls μ (a.ext (fun _ => 1))‖ := by
    have hp := (SmoothFormClass.proof ℝ (Site t w) n 0 a (fun _ => 1)).2.2 μ
    have h0 := class_norm_sq (Or.inl rfl) hp.1
    have h1 := class_norm_sq (Or.inr rfl) hp.2.1
    change (∫ η, N η ∂μ) = ∫ q, G q ∂μ at hNe
    rw [hNe]
    unfold G
    have hval := (SmoothFormClass.proof ℝ (Site t w) n 0 a (fun _ => 1)).2.1
    have hd := (SmoothFormClass.proof ℝ (Site t w) n 1 (a.d (fun _ => 1))
      (fun _ => 1)).2.1
    rw [Smooth.val_d] at hd
    have hi0 : Integrable (fun q => ∑ I, a.val q I ^ 2) μ :=
      Tools.integrable_continuous_config (continuous_finsetSum _
        fun I _ => ((continuous_apply I).comp hval).pow 2)
    have hi1 : Integrable (fun q => ∑ I, a.ext (fun _ => 1) q I ^ 2) μ :=
      Tools.integrable_continuous_config (continuous_finsetSum _
        fun I _ => ((continuous_apply I).comp hd).pow 2)
    rw [integral_add hi0 (hi1.const_mul (c^2)), integral_const_mul, ← h0, ← h1]
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith only [mul_nonneg (mul_nonneg hc.le (norm_nonneg (cls μ a.val)))
        (norm_nonneg (cls μ (a.ext (fun _ => 1))))]
  exact hfinal.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

end SigmaModel.MassTestScore
