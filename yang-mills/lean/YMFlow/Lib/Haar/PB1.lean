module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Haar.Haar06
public import YMFlow.Lib.Taylor.Taylor26

/-!
# YMFlow.Lib.Haar.PB1

Library subject `Haar`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HSForm.Closed`
- `YMFlow.M2.Proofs.HSForm.Hil`
- `YMFlow.M2.Proofs.HSForm.Hodge`
- `YMFlow.M2.Proofs.HSForm.Inv`
- `YMFlow.M2.Proofs.HSForm.PartC`
- `YMFlow.M2.Proofs.HSForm.Proj`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The integrand of the divergence identity is a continuous linear functional of the vector. -/
theorem tendsto_gradPair {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (μ : Measure (ι → SU N))
    [IsProbabilityMeasure μ] {Xs : ℕ → (ι → SU N) → (ι → Lie N)} {X : (ι → SU N) → (ι → Lie N)}
    (hXs : ∀ n, AEStronglyMeasurable (Xs n) μ) (hX : MemLp X 2 μ)
    (h : Tendsto (fun n => eLpNorm (Xs n - X) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, HS.gradPair F U (Xs n U) ∂μ) atTop
      (𝓝 (∫ U, HS.gradPair F U (X U) ∂μ)) := by
  obtain ⟨C, hC0, hC⟩ := YMFlow.Lib.Taylor.exists_norm_bound (continuous_grad hF)
  refine YMFlow.Lib.Misc.tendsto_integral_L2 μ (fun U x => HS.gradPair F U x) (Fintype.card ι * C)
    (by positivity) (fun U x y => ?_) (fun U x => ?_) ?_ hXs hX h
  · simp only [HS.gradPair, Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  · simp only [HS.gradPair]
    calc |∑ e, inner ℝ (HS.grad F U e) (x e)| ≤ ∑ e : ι, C * ‖x‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
          refine (abs_real_inner_le_norm _ _).trans ?_
          exact mul_le_mul ((norm_le_pi_norm _ e).trans (hC U)) (norm_le_pi_norm x e)
            (norm_nonneg _) hC0
      _ = Fintype.card ι * C * ‖x‖ := by simp [Finset.sum_const]; ring
  · simp only [HS.gradPair]
    exact continuous_finsetSum _ fun e _ =>
      (((continuous_apply e).comp ((continuous_grad hF).comp continuous_fst))).inner
        ((continuous_apply e).comp continuous_snd)

omit [DecidableEq ι] in
theorem tendsto_mul_left {k : (ι → SU N) → ℝ} (hk : Continuous k) (μ : Measure (ι → SU N))
    [IsProbabilityMeasure μ] {gs : ℕ → (ι → SU N) → ℝ} {g : (ι → SU N) → ℝ}
    (hgs : ∀ n, AEStronglyMeasurable (gs n) μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (gs n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, k U * gs n U ∂μ) atTop (𝓝 (∫ U, k U * g U ∂μ)) := by
  obtain ⟨C, hC0, hC⟩ := YMFlow.Lib.Taylor.exists_norm_bound hk
  refine YMFlow.Lib.Misc.tendsto_integral_L2 μ (fun U r => k U * r) C hC0 (fun U x y => by ring) (fun U x => ?_)
    ((hk.comp continuous_fst).mul continuous_snd) hgs hg h
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC U) (abs_nonneg _)

theorem tendsto_extT {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ) (a b : HS.VecIdx ι N)
    (μ : Measure (ι → SU N)) [IsProbabilityMeasure μ]
    {Xs : ℕ → (ι → SU N) → (ι → Lie N)} {X : (ι → SU N) → (ι → Lie N)}
    (hXs : ∀ n, AEStronglyMeasurable (Xs n) μ) (hX : MemLp X 2 μ)
    (h : Tendsto (fun n => eLpNorm (Xs n - X) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, YMFlow.Lib.Taylor.extT φ a b U (Xs n U) ∂μ) atTop (𝓝 (∫ U, YMFlow.Lib.Taylor.extT φ a b U (X U) ∂μ)) := by
  -- the bound and the continuity are the library's `extT_bound` and `continuous_extT` (the copy guard refuses their copied proofs)
  obtain ⟨C, hC0, hC⟩ := YMFlow.Lib.Taylor.extT_bound hφ a b
  refine YMFlow.Lib.Misc.tendsto_integral_L2 μ (YMFlow.Lib.Taylor.extT φ a b) C hC0
    (fun U x y => ?_) hC (YMFlow.Lib.Taylor.continuous_extT hφ a b) hXs hX h
  simp only [YMFlow.Lib.Taylor.extT, Pi.sub_apply, inner_sub_left, lieBracketPair_eq]
  split_ifs <;> ring

/-- **Part (a)**. -/
theorem closed_part (N : ℕ) : YMFlow.M2.HSForm.Closed N := by
  intro ι _ _ μ hμ
  haveI := hμ.1
  obtain ⟨d⟩ := IsLaw.data hμ
  refine ⟨fun Xs gs X g hdiv hX hg hXc hgc => ⟨hX, hg, fun F hF => ?_⟩,
    fun Xs Gs X G hext hGs hX hG hXc hGc => ?_⟩
  · have h1 := tendsto_gradPair hF μ (fun n => (hdiv n).1.1) hX hXc
    have h2 := tendsto_mul_left (IsSmooth.continuous hF) μ (fun n => (hdiv n).2.1.1) hg hgc
    have e : ∀ n, ∫ U, HS.gradPair F U (Xs n U) ∂μ = ∫ U, F U * gs n U ∂μ :=
      fun n => (hdiv n).2.2 F hF
    simp_rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  · -- convergence in `L²(haar)`
    have hconv : ∀ {E : Type} [NormedAddCommGroup E] {fs : ℕ → (ι → SU N) → E}
        {f : (ι → SU N) → E}, Tendsto (fun n => eLpNorm (fs n - f) 2 μ) atTop (𝓝 0) →
        Tendsto (fun n => eLpNorm (fs n - f) 2 (HS.haar ι N)) atTop (𝓝 0) := by
      intro E _ fs f h
      have h' := ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal d.a⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) h
        (Or.inr (by simp [ENNReal.rpow_eq_top_iff]))
      rw [mul_zero] at h'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
        (fun _ => zero_le) (fun n => d.eLpNorm_haar_le _ (by simp))
    have hXh : MemLp X 2 (HS.haar ι N) := d.memLp_haar hX
    have hGh : MemLp G 2 (HS.haar ι N) := d.memLp_haar hG
    have hcomp : ∀ a b : HS.VecIdx ι N, ∀ {G' : (ι → SU N) → HS.TwoForm ι N},
        MemLp G' 2 (HS.haar ι N) → MemLp (fun U => G' U a b) 2 (HS.haar ι N) := by
      intro a b G' hG'
      refine hG'.of_le ?_ (Eventually.of_forall fun U => ?_)
      · exact ((continuous_apply b).comp (continuous_apply a)).comp_aestronglyMeasurable hG'.1
      · exact (norm_le_pi_norm (G' U a) b).trans (norm_le_pi_norm (G' U) a)
    refine ⟨hXh.integrable one_le_two, fun a b => (hcomp a b hGh).integrable one_le_two,
      fun φ hφ a b => ?_⟩
    have h1 := tendsto_extT hφ a b (HS.haar ι N) (fun n => (hext n).1.aestronglyMeasurable)
      hXh (hconv hXc)
    have hGsh : ∀ n, MemLp (Gs n) 2 (HS.haar ι N) := fun n => d.memLp_haar (hGs n)
    have h2 := tendsto_mul_left (IsSmooth.continuous hφ) (HS.haar ι N)
      (gs := fun n U => Gs n U a b) (g := fun U => G U a b)
      (fun n => (hcomp a b (hGsh n)).1) (hcomp a b hGh) (by
        have := hconv hGc
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
          (fun _ => zero_le) (fun n => ?_)
        refine eLpNorm_mono fun U => ?_
        exact (norm_le_pi_norm ((Gs n - G) U a) b).trans (norm_le_pi_norm ((Gs n - G) U) a))
    have e : ∀ n, ∫ U, φ U * Gs n U a b ∂HS.haar ι N =
        ∫ U, YMFlow.Lib.Taylor.extT φ a b U (Xs n U) ∂HS.haar ι N := by
      intro n
      simp_rw [mul_comm (φ _)]
      exact (hext n).2.2 φ hφ a b
    simp_rw [e] at h2
    have := tendsto_nhds_unique h2 h1
    simp_rw [mul_comm (G _ a b)]
    rw [this]
    rfl

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates: vector components, the divergence, the two-form components. -/
abbrev Jx (ι : Type) [Fintype ι] (N : ℕ) : Type :=
  HS.VecIdx ι N ⊕ (Unit ⊕ (HS.VecIdx ι N × HS.VecIdx ι N))

/-- The fibre `ℝ^J`. -/
abbrev Fx (ι : Type) [Fintype ι] (N : ℕ) : Type := EuclideanSpace ℝ (Jx ι N)

/-- The pointwise embedding of a triple. -/
def emb (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → HS.TwoForm ι N)
    (U : ι → SU N) : Fx ι N :=
  WithLp.toLp 2 (Sum.elim (fun c => cmp (X U) c) (Sum.elim (fun _ => g U) (fun ab => G U ab.1 ab.2)))

omit [DecidableEq ι] in
theorem emb_inl (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) (c : HS.VecIdx ι N) :
    emb X g G U (Sum.inl c) = cmp (X U) c := rfl

omit [DecidableEq ι] in
theorem emb_g (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) (k : Unit) :
    emb X g G U (Sum.inr (Sum.inl k)) = g U := rfl

omit [DecidableEq ι] in
theorem emb_G (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) (a b : HS.VecIdx ι N) :
    emb X g G U (Sum.inr (Sum.inr (a, b))) = G U a b := rfl

omit [DecidableEq ι] in
theorem inner_emb (X X' : (ι → SU N) → (ι → Lie N)) (g g' : (ι → SU N) → ℝ)
    (G G' : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) :
    ⟪emb X g G U, emb X' g' G' U⟫ = ∑ c, cmp (X U) c * cmp (X' U) c + g U * g' U +
      ∑ a, ∑ b, G U a b * G' U a b := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, Finset.univ_unique, Finset.sum_singleton]
  have hG : ∑ p : HS.VecIdx ι N × HS.VecIdx ι N, emb X' g' G' U (Sum.inr (Sum.inr p)) *
      emb X g G U (Sum.inr (Sum.inr p)) = ∑ a, ∑ b, G U a b * G' U a b := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [hG]
  simp only [emb_inl, emb_g, mul_comm (cmp (X' U) _), mul_comm (g' U)]
  ring

omit [DecidableEq ι] in
theorem norm_sq_emb (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) :
    ‖emb X g G U‖ ^ 2 = HS.vNormSq (X U) + g U ^ 2 + 2 * HS.twoNormSq (G U) := by
  rw [← real_inner_self_eq_norm_sq, inner_emb, vNormSq_eq, HS.twoNormSq]
  simp only [sq]
  ring

omit [DecidableEq ι] in
theorem emb_sub (X X' : (ι → SU N) → (ι → Lie N)) (g g' : (ι → SU N) → ℝ)
    (G G' : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) :
    emb X g G U - emb X' g' G' U = emb (X - X') (g - g') (G - G') U := by
  refine PiLp.ext fun j => ?_
  rcases j with c | k | ⟨a, b⟩
  · simp only [PiLp.sub_apply, emb_inl, Pi.sub_apply, cmp_sub]
  · simp only [PiLp.sub_apply, emb_g, Pi.sub_apply]
  · simp only [PiLp.sub_apply, emb_G, Pi.sub_apply]

omit [DecidableEq ι] in
theorem emb_add (X X' : (ι → SU N) → (ι → Lie N)) (g g' : (ι → SU N) → ℝ)
    (G G' : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) :
    emb X g G U + emb X' g' G' U = emb (X + X') (g + g') (G + G') U := by
  refine PiLp.ext fun j => ?_
  rcases j with c | k | ⟨a, b⟩
  · simp only [PiLp.add_apply, emb_inl, Pi.add_apply, cmp_add]
  · simp only [PiLp.add_apply, emb_g, Pi.add_apply]
  · simp only [PiLp.add_apply, emb_G, Pi.add_apply]

omit [DecidableEq ι] in
theorem emb_smul (r : ℝ) (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) :
    r • emb X g G U = emb (r • X) (r • g) (r • G) U := by
  refine PiLp.ext fun j => ?_
  rcases j with c | k | ⟨a, b⟩
  · simp only [PiLp.smul_apply, emb_inl, Pi.smul_apply, cmp_smul, smul_eq_mul]
  · simp only [PiLp.smul_apply, emb_g, Pi.smul_apply, smul_eq_mul]
  · simp only [PiLp.smul_apply, emb_G, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
theorem emb_zero (U : ι → SU N) : emb (ι := ι) (N := N) 0 0 0 U = 0 := by
  refine PiLp.ext fun j => ?_
  rcases j with c | k | ⟨a, b⟩
  · simp only [emb_inl, Pi.zero_apply, cmp_zero, PiLp.zero_apply]
  · simp only [emb_g, Pi.zero_apply, PiLp.zero_apply]
  · simp only [emb_G, Pi.zero_apply, PiLp.zero_apply]

omit [DecidableEq ι] in
theorem norm_X_le (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) : ‖X U‖ ≤ ‖emb X g G U‖ := by
  have h1 := YMFlow.Lib.Misc.norm_sq_le_vNormSq (X U)
  have h2 := norm_sq_emb X g G U
  have h3 := YMFlow.Lib.Misc.twoNormSq_nonneg (G U)
  have : ‖X U‖ ^ 2 ≤ ‖emb X g G U‖ ^ 2 := by nlinarith [sq_nonneg (g U)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

omit [DecidableEq ι] in
theorem norm_g_le (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) : ‖g U‖ ≤ ‖emb X g G U‖ := by
  have := PiLp.norm_apply_le (emb X g G U) (Sum.inr (Sum.inl ()))
  rwa [emb_g] at this

omit [DecidableEq ι] in
theorem norm_G_le (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) : ‖G U‖ ≤ ‖emb X g G U‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_
  have := PiLp.norm_apply_le (emb X g G U) (Sum.inr (Sum.inr (a, b)))
  rwa [emb_G] at this

omit [DecidableEq ι] in
theorem integral_twoNormSq {ν : Measure (ι → SU N)} {G : (ι → SU N) → HS.TwoForm ι N}
    (hG : ∀ a b, Integrable (fun U => G U a b ^ 2) ν) :
    ∫ U, HS.twoNormSq (G U) ∂ν = 1 / 2 * ∑ a, ∑ b, ∫ U, G U a b ^ 2 ∂ν := by
  unfold HS.twoNormSq
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hG a b]
  congr 1
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hG a b

omit [DecidableEq ι] in
theorem vNormSq_sub_le (x y g : ι → Lie N) {δ : ℝ} (hδ : 0 < δ) :
    HS.vNormSq (x - g) ≤ (1 + δ) * HS.vNormSq (y - g) + (1 + 1 / δ) * HS.vNormSq (x - y) := by
  simp only [vNormSq_eq, cmp_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  set s := cmp x c - cmp y c
  set t := cmp y c - cmp g c
  have h1 : cmp x c - cmp g c = s + t := by simp only [s, t]; ring
  have h2 : (1 + δ) * t ^ 2 + (1 + 1 / δ) * s ^ 2 - (s + t) ^ 2 = (s - δ * t) ^ 2 / δ := by
    field_simp; ring
  have h3 : 0 ≤ (s - δ * t) ^ 2 / δ := by positivity
  rw [h1]
  linarith

theorem ext_rhs {Y : (ι → SU N) → (ι → Lie N)} (hY : ∀ c, MemLp (xc Y c) 2 (HS.haar ι N))
    {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ) (a b : HS.VecIdx ι N) :
    ∫ U, (-(inner ℝ (Y U b.1) (lieBasis N b.2)) * HS.vDeriv φ U (HS.basisAt a)
        + inner ℝ (Y U a.1) (lieBasis N a.2) * HS.vDeriv φ U (HS.basisAt b)
        + (if a.1 = b.1 then lieBracketPair (Y U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
          φ U) ∂HS.haar ι N =
      -∫ U, xc Y b U * vD φ a U ∂HS.haar ι N + ∫ U, xc Y a U * vD φ b U ∂HS.haar ι N +
        (if a.1 = b.1 then ∑ A, YMFlow.Lib.Misc.kk a b A * ∫ U, xc Y (a.1, A) U * φ U ∂HS.haar ι N else 0) := by
  have hI : ∀ c (ψ : (ι → SU N) → ℝ), Continuous ψ →
      Integrable (fun U => xc Y c U * ψ U) (HS.haar ι N) := fun c ψ hψ =>
    integrable_mul_L2 (hY c) (memLp_of_continuous hψ _ 2)
  have cφ := IsSmooth.continuous hφ
  have e : ∀ U, (-(inner ℝ (Y U b.1) (lieBasis N b.2)) * HS.vDeriv φ U (HS.basisAt a)
        + inner ℝ (Y U a.1) (lieBasis N a.2) * HS.vDeriv φ U (HS.basisAt b)
        + (if a.1 = b.1 then lieBracketPair (Y U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
          φ U) = -(xc Y b U * vD φ a U) + xc Y a U * vD φ b U +
        (if a.1 = b.1 then ∑ A, YMFlow.Lib.Misc.kk a b A * (xc Y (a.1, A) U * φ U) else 0) := by
    intro U
    have r1 : ∀ c, inner ℝ (Y U c.1) (lieBasis N c.2) = xc Y c U := fun c => rfl
    have r2 : ∀ c, cmp (Y U) c = xc Y c U := fun c => rfl
    have r3 : ∀ c, HS.vDeriv φ U (HS.basisAt c) = vD φ c U := fun c => rfl
    rw [YMFlow.Lib.Misc.ite_lbp_sum]
    simp only [r1, r2, r3]
    split_ifs
    · have hs : (∑ A, YMFlow.Lib.Misc.kk a b A * xc Y (a.1, A) U) * φ U =
          ∑ A, YMFlow.Lib.Misc.kk a b A * (xc Y (a.1, A) U * φ U) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ => by ring
      rw [hs]; ring
    · ring
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  have I1 : Integrable (fun U => -(xc Y b U * vD φ a U)) (HS.haar ι N) :=
    (hI b _ (continuous_vD hφ a)).neg
  have I2 : Integrable (fun U => xc Y a U * vD φ b U) (HS.haar ι N) := hI a _ (continuous_vD hφ b)
  have I12 : Integrable (fun U => -(xc Y b U * vD φ a U) + xc Y a U * vD φ b U)
    (HS.haar ι N) := I1.add I2
  split_ifs
  · have I3 : Integrable (fun U => ∑ A, YMFlow.Lib.Misc.kk a b A * (xc Y (a.1, A) U * φ U)) (HS.haar ι N) :=
      integrable_finsetSum _ fun A _ => (hI _ _ cφ).const_mul _
    rw [integral_add I12 I3, integral_add I1 I2, integral_neg,
      integral_finsetSum _ fun A _ => (hI _ _ cφ).const_mul _]
    simp only [integral_const_mul]
  · simp only [add_zero]
    rw [integral_add I1 I2, integral_neg]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}

/-- The components of `X` projected onto `V_m`. -/
def pc (hX : MemLp X 2 (HS.haar ι N)) (m : ℕ) (c : HS.VecIdx ι N) : C(ι → SU N, ℝ) :=
  YMFlow.Lib.Misc.proj (memLp_xc hX c) m

omit [DecidableEq ι] in
theorem pc_mem (hX : MemLp X 2 (HS.haar ι N)) (m : ℕ) (c : HS.VecIdx ι N) :
    pc hX m c ∈ Vm ι N m := YMFlow.Lib.Misc.proj_mem _ _

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The vector with the coordinates `inl c`. -/
def recv (v : Fx ι N) : ι → Lie N := ∑ c : HS.VecIdx ι N, v (Sum.inl c) • HS.basisAt c

theorem continuous_recv : Continuous (recv (ι := ι) (N := N)) := by
  unfold recv
  exact continuous_finsetSum _ fun c _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl c : Jx ι N)).continuous.smul continuous_const

/-- The vector part of a function with values in `ℝ^J`. -/
def recF (f : (ι → SU N) → Fx ι N) : (ι → SU N) → (ι → Lie N) := fun U => recv (f U)

/-- The scalar part. -/
def recg (f : (ι → SU N) → Fx ι N) : (ι → SU N) → ℝ := fun U => f U (Sum.inr (Sum.inl ()))

/-- The two-form part. -/
def recG (f : (ι → SU N) → Fx ι N) : (ι → SU N) → HS.TwoForm ι N :=
  fun U a b => f U (Sum.inr (Sum.inr (a, b)))

theorem emb_rec (f : (ι → SU N) → Fx ι N) (U : ι → SU N) :
    emb (recF f) (recg f) (recG f) U = f U := by
  refine PiLp.ext fun j => ?_
  rcases j with c | k | ⟨a, b⟩
  · rw [emb_inl]; exact cmp_sum_smul _ c
  · rw [emb_g]; rfl
  · rw [emb_G]; rfl

theorem memLp_recF {μ : Measure (ι → SU N)} {f : (ι → SU N) → Fx ι N} (hf : MemLp f 2 μ) :
    MemLp (recF f) 2 μ :=
  hf.of_le (continuous_recv.comp_aestronglyMeasurable hf.1) (Eventually.of_forall fun U => by
    have := norm_X_le (recF f) (recg f) (recG f) U
    rwa [emb_rec] at this)

theorem memLp_recg {μ : Measure (ι → SU N)} {f : (ι → SU N) → Fx ι N} (hf : MemLp f 2 μ) :
    MemLp (recg f) 2 μ :=
  hf.of_le ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl ()) : Jx ι N)).continuous.comp_aestronglyMeasurable hf.1)
    (Eventually.of_forall fun U => by
      have := norm_g_le (recF f) (recg f) (recG f) U
      rwa [emb_rec] at this)

theorem memLp_recG {μ : Measure (ι → SU N)} {f : (ι → SU N) → Fx ι N} (hf : MemLp f 2 μ) :
    MemLp (recG f) 2 μ := by
  have hc : Continuous (fun v : Fx ι N => (fun a b => v (Sum.inr (Sum.inr (a, b))) :
      HS.TwoForm ι N)) :=
    continuous_pi fun a => continuous_pi fun b =>
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr (a, b)) : Jx ι N)).continuous
  exact hf.of_le (hc.comp_aestronglyMeasurable hf.1) (Eventually.of_forall fun U => by
    have := norm_G_le (recF f) (recg f) (recG f) U
    rwa [emb_rec] at this)

/-- The classes of the triples `(𝖷, ∂*𝖷, d𝖷)` with `𝖷` measurable and `d𝖷 ∈ L²(μ)`. -/
def Sset (μ : Measure (ι → SU N)) : Set (Lp (Fx ι N) 2 μ) :=
  {u | ∃ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → HS.TwoForm ι N),
    Measurable X ∧ HS.IsDivergence μ X g ∧ HS.IsExtDeriv X G ∧ MemLp G 2 μ ∧
      (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G}

/-- The subspace of the triples. -/
def Ssub (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : Submodule ℝ (Lp (Fx ι N) 2 μ) where
  carrier := Sset μ
  add_mem' := by
    rintro u v ⟨X, g, G, hm, hd, he, hG, hu⟩ ⟨X', g', G', hm', hd', he', hG', hv⟩
    refine ⟨X + X', g + g', G + G', hm.add hm', YMFlow.Lib.Taylor.isDiv_add hd hd', YMFlow.Lib.Taylor.isExt_add he he', hG.add hG',
      ?_⟩
    filter_upwards [Lp.coeFn_add u v, hu, hv] with U h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, emb_add]
  zero_mem' := by
    refine ⟨0, 0, 0, measurable_const, YMFlow.Lib.Taylor.isDiv_zero μ, YMFlow.Lib.Taylor.isExt_zero, MemLp.zero, ?_⟩
    filter_upwards [Lp.coeFn_zero (Fx ι N) 2 μ] with U h
    rw [h, emb_zero]
    rfl
  smul_mem' := by
    rintro r u ⟨X, g, G, hm, hd, he, hG, hu⟩
    refine ⟨r • X, r • g, r • G, hm.const_smul r, YMFlow.Lib.Taylor.isDiv_smul r hd, YMFlow.Lib.Taylor.isExt_smul r he,
      hG.const_smul r, ?_⟩
    filter_upwards [Lp.coeFn_smul r u, hu] with U h1 h2
    rw [h1, Pi.smul_apply, h2, emb_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem tendsto_of_le_eLpNorm {μ : Measure (ι → SU N)} {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {fs : ℕ → (ι → SU N) → E} {f : (ι → SU N) → E}
    {hs : ℕ → (ι → SU N) → F} (h : ∀ n, ∀ᵐ U ∂μ, ‖(fs n - f) U‖ ≤ ‖hs n U‖)
    (hc : Tendsto (fun n => eLpNorm (hs n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fs n - f) 2 μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
    (fun n => eLpNorm_mono_ae (h n))

theorem isClosed_Sset {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) : IsClosed (Sset μ) := by
  haveI := hμ.1
  refine isSeqClosed_iff_isClosed.1 fun us u hus hlim => ?_
  choose Xs gs Gs hm hd he hG hu using hus
  have hu2 : MemLp (u : (ι → SU N) → Fx ι N) 2 μ := Lp.memLp u
  have hconv : Tendsto (fun n => eLpNorm (⇑(us n) - ⇑u) 2 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim
  have key : ∀ n, ∀ᵐ U ∂μ, emb (Xs n - recF u) (gs n - recg u) (Gs n - recG u) U =
      (⇑(us n) - ⇑u) U := fun n => by
    filter_upwards [hu n] with U h
    rw [← emb_sub, Pi.sub_apply, h, emb_rec]
  have cX : Tendsto (fun n => eLpNorm (Xs n - recF u) 2 μ) atTop (𝓝 0) :=
    tendsto_of_le_eLpNorm (fun n => by
      filter_upwards [key n] with U h
      rw [← h]; exact norm_X_le _ _ _ U) hconv
  have cg : Tendsto (fun n => eLpNorm (gs n - recg u) 2 μ) atTop (𝓝 0) :=
    tendsto_of_le_eLpNorm (fun n => by
      filter_upwards [key n] with U h
      rw [← h]; exact norm_g_le _ _ _ U) hconv
  have cG : Tendsto (fun n => eLpNorm (Gs n - recG u) 2 μ) atTop (𝓝 0) :=
    tendsto_of_le_eLpNorm (fun n => by
      filter_upwards [key n] with U h
      rw [← h]; exact norm_G_le _ _ _ U) hconv
  have hmeas : Measurable (recF (u : (ι → SU N) → Fx ι N)) :=
    (continuous_recv.comp_stronglyMeasurable (Lp.stronglyMeasurable u)).measurable
  refine ⟨recF u, recg u, recG u, hmeas,
    (closed_part N ι μ hμ).1 Xs gs _ _ hd (memLp_recF hu2) (memLp_recg hu2) cX cg,
    (closed_part N ι μ hμ).2 Xs Gs _ _ he hG (memLp_recF hu2) (memLp_recG hu2) cX cG,
    memLp_recG hu2, Eventually.of_forall fun U => (emb_rec _ U).symm⟩

omit [DecidableEq ι] in
theorem inner_Lp_emb {μ : Measure (ι → SU N)} {u v : Lp (Fx ι N) 2 μ}
    {X X' : (ι → SU N) → (ι → Lie N)} {g g' : (ι → SU N) → ℝ} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G)
    (hv : (v : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X' g' G') :
    ⟪u, v⟫ = ∫ U, ⟪emb X g G U, emb X' g' G' U⟫ ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (by filter_upwards [hu, hv] with U h1 h2; rw [h1, h2])

/-- The weights of the form: `0` on the vector, `1` on the divergence, `½` on the two-form. -/
def wt : Jx ι N → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 1 / 2

/-- The pointwise weight map. -/
def Lw : Fx ι N →L[ℝ] Fx ι N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun j => wt j * x j)
      map_add' := fun x y => PiLp.ext fun j => by simp [mul_add]
      map_smul' := fun r x => PiLp.ext fun j => by simp; ring }

omit [DecidableEq ι] in
theorem Lw_apply (x : Fx ι N) (j : Jx ι N) : Lw x j = wt j * x j := rfl

omit [DecidableEq ι] in
theorem inner_Lw_emb (X X' : (ι → SU N) → (ι → Lie N)) (g g' : (ι → SU N) → ℝ)
    (G G' : (ι → SU N) → HS.TwoForm ι N) (U : ι → SU N) :
    ⟪Lw (emb X g G U), emb X' g' G' U⟫ = g U * g' U + HS.twoInner (G U) (G' U) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, Finset.univ_unique, Finset.sum_singleton, Lw_apply,
    wt, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, one_mul, emb_g]
  have hG : ∑ p : HS.VecIdx ι N × HS.VecIdx ι N, emb X' g' G' U (Sum.inr (Sum.inr p)) *
      (1 / 2 * emb X g G U (Sum.inr (Sum.inr p))) = HS.twoInner (G U) (G' U) := by
    rw [Fintype.sum_prod_type, HS.twoInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [emb_G, emb_G]
    ring
  rw [hG, mul_comm]

/-- The form `B(u, v) = ⟪L u, v⟫` on `L²(μ; ℝ^J)`. -/
def Bfull (μ : Measure (ι → SU N)) : Lp (Fx ι N) 2 μ →L[ℝ] Lp (Fx ι N) 2 μ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (Lw.compLpL 2 μ)

omit [DecidableEq ι] in
theorem Bfull_emb {μ : Measure (ι → SU N)} {u v : Lp (Fx ι N) 2 μ}
    {X X' : (ι → SU N) → (ι → Lie N)} {g g' : (ι → SU N) → ℝ} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (hu : (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G)
    (hv : (v : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X' g' G') :
    Bfull μ u v = ∫ U, (g U * g' U + HS.twoInner (G U) (G' U)) ∂μ := by
  change ⟪Lw.compLpL 2 μ u, v⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lw.coeFn_compLpL u, hu, hv] with U h0 h1 h2
  rw [h0, h1, h2, inner_Lw_emb]

/-- The form on the subspace of the triples. -/
def BS (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : Ssub μ →L[ℝ] Ssub μ →L[ℝ] ℝ :=
  (Bfull μ).bilinearComp (Ssub μ).subtypeL (Ssub μ).subtypeL

theorem BS_apply {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] (u v : Ssub μ) :
    BS μ u v = Bfull μ u v := rfl

omit [DecidableEq ι] in
theorem twoInner_self (G : HS.TwoForm ι N) : HS.twoInner G G = HS.twoNormSq G := by
  simp only [HS.twoInner, HS.twoNormSq, sq]

omit [DecidableEq ι] in
theorem integral_mu_le {μ : Measure (ι → SU N)} (d : LawData μ) {f : (ι → SU N) → ℝ}
    (hf0 : ∀ U, 0 ≤ f U) (hf : Integrable f (HS.haar ι N)) :
    ∫ U, f U ∂μ ≤ d.A * ∫ U, f U ∂HS.haar ι N := by
  rw [d.integral_eq, ← integral_const_mul]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun U => mul_nonneg (d.ha.le.trans (d.hb U).1) (hf0 U)) (hf.const_mul _)
    (Eventually.of_forall fun U => mul_le_mul_of_nonneg_right (d.hb U).2 (hf0 U))

omit [DecidableEq ι] in
theorem integral_haar_le_mu {μ : Measure (ι → SU N)} (d : LawData μ) {f : (ι → SU N) → ℝ}
    (hf0 : ∀ U, 0 ≤ f U) (hf : Integrable f (HS.haar ι N)) :
    d.a * ∫ U, f U ∂HS.haar ι N ≤ ∫ U, f U ∂μ := by
  rw [d.integral_eq, ← integral_const_mul]
  have I : Integrable (fun U => d.w U * f U) (HS.haar ι N) :=
    (hf.const_mul d.A).mono (d.hw.aestronglyMeasurable.mul hf.1) (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (d.ha.le.trans (d.hb U).1) (hf0 U)),
        abs_of_nonneg (mul_nonneg d.hA.le (hf0 U))]
      exact mul_le_mul_of_nonneg_right (d.hb U).2 (hf0 U))
  exact integral_mono (hf.const_mul _) I fun U => mul_le_mul_of_nonneg_right (d.hb U).1 (hf0 U)

omit [DecidableEq ι] in
theorem vNormSq_P1 (x y : ι → Lie N) :
    HS.vNormSq x ≤ 1 / 4 * HS.vNormSq x + HS.vNormSq (x - y) + ∑ c, cmp y c * cmp x c := by
  simp only [vNormSq_eq, cmp_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => by nlinarith [sq_nonneg (cmp x c / 2 - (cmp x c - cmp y c))]

omit [DecidableEq ι] in
theorem vNormSq_P2 (x y : ι → Lie N) :
    HS.vNormSq y ≤ 2 * HS.vNormSq x + 2 * HS.vNormSq (x - y) := by
  simp only [vNormSq_eq, cmp_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => by nlinarith [sq_nonneg (2 * cmp x c - cmp y c)]

/-- The core estimate: `E‖X‖² ≤ 5/2 E‖X - ∇u‖² + 4κ E g²`, `κ = 2A/(aN²)`. -/
theorem coercive_core (hN : 0 < N) {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] (d : LawData μ)
    {X : (ι → SU N) → (ι → Lie N)} {g : (ι → SU N) → ℝ} (hX : MemLp X 2 μ)
    (hg : HS.IsDivergence μ X g) {u : (ι → SU N) → ℝ} (hu : HS.IsSmooth u) :
    ∫ U, HS.vNormSq (X U) ∂μ ≤ 5 / 2 * ∫ U, HS.vNormSq (X U - HS.grad u U) ∂μ +
      4 * (2 * d.A / (d.a * (N : ℝ) ^ 2)) * ∫ U, g U ^ 2 ∂μ := by
  set κ := 2 * d.A / (d.a * (N : ℝ) ^ 2)
  have hA := d.hA
  have ha := d.ha
  have hκ : 0 < κ := by positivity
  have cu := IsSmooth.continuous hu
  have cgr := continuous_grad hu
  set m := ∫ U, u U ∂HS.haar ι N
  set Sx := ∫ U, HS.vNormSq (X U) ∂μ
  set Sd := ∫ U, HS.vNormSq (X U - HS.grad u U) ∂μ
  set Sg := ∫ U, g U ^ 2 ∂μ
  set Su := ∫ U, HS.vNormSq (HS.grad u U) ∂μ
  set Q := ∫ U, (u U - m) ^ 2 ∂μ
  have IX : Integrable (fun U => HS.vNormSq (X U)) μ := integrable_vNormSq hX
  have ID : Integrable (fun U => HS.vNormSq (X U - HS.grad u U)) μ :=
    integrable_vNormSq (hX.sub (memLp_of_continuous cgr μ 2))
  have IU : Integrable (fun U => HS.vNormSq (HS.grad u U)) μ :=
    integrable_of_continuous (continuous_vNormSq cgr) μ
  have IG : Integrable (fun U => g U ^ 2) μ := (memLp_two_iff_integrable_sq hg.2.1.1).1 hg.2.1
  have hgp : (fun U => HS.gradPair u U (X U)) = fun U => ∑ c, vD u c U * xc X c U :=
    funext fun U => gradPair_eq hu U _
  have IP : Integrable (fun U => HS.gradPair u U (X U)) μ := by
    rw [hgp]
    exact integrable_finsetSum _ fun c _ =>
      integrable_mul_L2 (memLp_of_continuous (continuous_vD hu c) μ 2) (memLp_xc hX c)
  -- (1)
  have h1 : Sx ≤ 1 / 4 * Sx + Sd + ∫ U, HS.gradPair u U (X U) ∂μ := by
    have IA : Integrable (fun U => 1 / 4 * HS.vNormSq (X U)) μ := IX.const_mul _
    have IB : Integrable (fun U => 1 / 4 * HS.vNormSq (X U) + HS.vNormSq (X U - HS.grad u U))
      μ := IA.add ID
    rw [← integral_const_mul, ← integral_add IA ID, ← integral_add IB IP]
    refine integral_mono IX (IB.add IP) fun U => ?_
    have h := vNormSq_P1 (X U) (HS.grad u U)
    have e : ∑ c, cmp (HS.grad u U) c * cmp (X U) c = HS.gradPair u U (X U) := by
      rw [gradPair_eq hu]; exact Finset.sum_congr rfl fun c _ => by rw [cmp_grad hu]
    simp only
    linarith
  -- the mean of `g` vanishes
  have hg0 : ∫ U, g U ∂μ = 0 := by
    have h := hg.2.2 (fun _ => 1) (isSmooth_const 1)
    have e : ∀ U, HS.gradPair (fun _ => (1 : ℝ)) U (X U) = 0 := fun U => by
      rw [gradPair_eq (isSmooth_const 1)]; simp [vDeriv_const]
    simp only [e, integral_zero, one_mul] at h
    exact h.symm
  have Iug : Integrable (fun U => u U * g U) μ :=
    integrable_mul_L2 (memLp_of_continuous cu μ 2) hg.2.1
  have Ig : Integrable g μ := hg.2.1.integrable one_le_two
  have Img : Integrable (fun U => m * g U) μ := Ig.const_mul m
  have hshift : ∫ U, HS.gradPair u U (X U) ∂μ = ∫ U, (u U - m) * g U ∂μ := by
    rw [hg.2.2 u hu]
    have e : ∀ U, (u U - m) * g U = u U * g U - m * g U := fun U => by ring
    simp only [e]
    rw [integral_sub Iug Img, integral_const_mul, hg0, mul_zero, sub_zero]
  -- (2)
  have IQ : Integrable (fun U => (u U - m) ^ 2) μ :=
    integrable_of_continuous ((cu.sub continuous_const).pow 2) μ
  have h2 : ∫ U, (u U - m) * g U ∂μ ≤ 1 / (8 * κ) * Q + 2 * κ * Sg := by
    have I3 : Integrable (fun U => (u U - m) * g U) μ :=
      integrable_mul_L2 (memLp_of_continuous (cu.sub continuous_const) μ 2) hg.2.1
    have I4 : Integrable (fun U => 1 / (8 * κ) * (u U - m) ^ 2) μ := IQ.const_mul _
    have I5 : Integrable (fun U => 2 * κ * g U ^ 2) μ := IG.const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add I4 I5]
    refine integral_mono I3 (I4.add I5) fun U => ?_
    simp only
    have e : 1 / (8 * κ) * (u U - m) ^ 2 + 2 * κ * g U ^ 2 - (u U - m) * g U =
        (u U - m - 4 * κ * g U) ^ 2 / (8 * κ) := by
      field_simp; ring
    have : 0 ≤ (u U - m - 4 * κ * g U) ^ 2 / (8 * κ) := by positivity
    linarith
  -- (3) Poincaré
  have h3 : Q ≤ κ * Su := by
    have q1 : Q ≤ d.A * ∫ U, (u U - m) ^ 2 ∂HS.haar ι N :=
      integral_mu_le d (fun U => sq_nonneg _) (ic ((cu.sub continuous_const).pow 2))
    have q2 := poincare hN hu
    have q3 : ∑ a, ∫ U, vD u a U ^ 2 ∂HS.haar ι N =
        ∫ U, HS.vNormSq (HS.grad u U) ∂HS.haar ι N := by
      have Ia : ∀ a, Integrable (fun U => vD u a U ^ 2) (HS.haar ι N) := fun a =>
        ic ((continuous_vD hu a).pow 2)
      rw [← integral_finsetSum _ fun a _ => Ia a]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      simp only
      rw [vNormSq_eq]
      exact Finset.sum_congr rfl fun a _ => by rw [cmp_grad hu]; rfl
    have q4 : d.a * ∫ U, HS.vNormSq (HS.grad u U) ∂HS.haar ι N ≤ Su :=
      integral_haar_le_mu d (fun U => YMFlow.Lib.Misc.vNormSq_nonneg _) (ic (continuous_vNormSq cgr))
    rw [q3] at q2
    calc Q ≤ d.A * (2 / (N : ℝ) ^ 2 * ∫ U, HS.vNormSq (HS.grad u U) ∂HS.haar ι N) :=
          q1.trans (by gcongr)
      _ = κ * (d.a * ∫ U, HS.vNormSq (HS.grad u U) ∂HS.haar ι N) := by
          simp only [κ]; field_simp
      _ ≤ κ * Su := by gcongr
  -- (4)
  have h4 : Su ≤ 2 * Sx + 2 * Sd := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (IX.const_mul _)
      (ID.const_mul _)]
    exact integral_mono IU ((IX.const_mul _).add (ID.const_mul _)) fun U =>
      vNormSq_P2 (X U) (HS.grad u U)
  have h5 : 1 / (8 * κ) * Q ≤ Su / 8 := by
    calc 1 / (8 * κ) * Q ≤ 1 / (8 * κ) * (κ * Su) := by gcongr
      _ = Su / 8 := by field_simp
  linarith

/-- The vector field with components `p`. -/
def fld (p : HS.VecIdx ι N → C(ι → SU N, ℝ)) (U : ι → SU N) : ι → Lie N :=
  ∑ a, p a U • HS.basisAt a

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}

theorem continuous_fld (p : HS.VecIdx ι N → C(ι → SU N, ℝ)) : Continuous (fld p) :=
  continuous_finsetSum _ fun a _ => (p a).continuous.smul continuous_const

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem xc_fld (p : HS.VecIdx ι N → C(ι → SU N, ℝ)) (c : HS.VecIdx ι N) :
    xc (fld p) c = p c := funext fun _ => cmp_sum_smul _ c

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}

theorem divH_fld (p : HS.VecIdx ι N → C(ι → SU N, ℝ)) (U : ι → SU N) :
    divH (fun _ => 0) (fld p) U = -∑ a, vD (p a) a U := by
  simp only [divH, xc_fld, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show vD (fun _ : ι → SU N => (0 : ℝ)) a U = 0 from vDeriv_const 0 U _, mul_zero, add_zero]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isSmooth_fld {m : ℕ} {p : HS.VecIdx ι N → C(ι → SU N, ℝ)} (hp : ∀ c, p c ∈ Vm ι N m)
    (c : HS.VecIdx ι N) : HS.IsSmooth (xc (fld p) c) := by
  rw [xc_fld]; exact isSmooth_of_mem_Vm (hp c)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}

theorem integral_dX_proj (hX : MemLp X 2 (HS.haar ι N)) (hext : HS.IsExtDeriv X G) (m : ℕ)
    {φ : C(ι → SU N, ℝ)} (hφ : φ ∈ Vm ι N m) (a b : HS.VecIdx ι N) :
    ∫ U, dX (fld (pc hX m)) U a b * φ U ∂HS.haar ι N = ∫ U, G U a b * φ U ∂HS.haar ι N := by
  have hp := pc_mem hX m
  have hY : ∀ c, MemLp (xc (fld (pc hX m)) c) 2 (HS.haar ι N) := fun c => by
    rw [xc_fld]; exact memLp_of_continuous (pc hX m c).continuous _ 2
  have hφs := isSmooth_of_mem_Vm hφ
  have hc : ∀ c (ψ : C(ι → SU N, ℝ)), ψ ∈ Vm ι N m →
      ∫ U, xc (fld (pc hX m)) c U * ψ U ∂HS.haar ι N = ∫ U, xc X c U * ψ U ∂HS.haar ι N := by
    intro c ψ hψ
    rw [xc_fld]; exact (YMFlow.Lib.Misc.integral_proj (memLp_xc hX c) hψ).symm
  rw [(isExtDeriv_dX (isSmooth_fld hp)).2.2 φ hφs a b, hext.2.2 φ hφs a b, ext_rhs hY hφs,
    ext_rhs (memLp_xc hX) hφs]
  obtain ⟨ga, hga, ea⟩ := vD_mem_Vm a hφ
  obtain ⟨gb, hgb, eb⟩ := vD_mem_Vm b hφ
  rw [← ea, ← eb, hc b ga hga, hc a gb hgb]
  simp only [hc _ φ hφ]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `d𝖸 ∈ V_m` for a field with components in `V_m`. -/
theorem dX_mem {m : ℕ} {p : HS.VecIdx ι N → C(ι → SU N, ℝ)} (hp : ∀ c, p c ∈ Vm ι N m)
    (a b : HS.VecIdx ι N) : ∃ q ∈ Vm ι N m, ∀ U, q U = dX (fld p) U a b := by
  obtain ⟨g1, hg1, e1⟩ := vD_mem_Vm a (hp b)
  obtain ⟨g2, hg2, e2⟩ := vD_mem_Vm b (hp a)
  have hc : ∀ U c, cmp (fld p U) c = p c U := fun U c => cmp_sum_smul _ c
  by_cases h : a.1 = b.1
  · refine ⟨g1 - g2 + ∑ A, YMFlow.Lib.Misc.kk a b A • p (a.1, A), Submodule.add_mem _ (Submodule.sub_mem _ hg1 hg2)
      (Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (hp _)), fun U => ?_⟩
    have hb := YMFlow.Lib.Misc.ite_lbp_sum (fld p U) a b
    rw [if_pos h, if_pos h] at hb
    simp only [dX, if_pos h, hb, xc_fld, hc, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ← e1, ← e2]
  · refine ⟨g1 - g2, Submodule.sub_mem _ hg1 hg2, fun U => ?_⟩
    simp only [dX, xc_fld, if_neg h, ContinuousMap.sub_apply, ← e1, ← e2, add_zero]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}

theorem tw_proj_le (hX : MemLp X 2 (HS.haar ι N)) (hext : HS.IsExtDeriv X G)
    (hG : MemLp G 2 (HS.haar ι N)) (m : ℕ) :
    ∫ U, HS.twoNormSq (dX (fld (pc hX m)) U) ∂HS.haar ι N ≤
      ∫ U, HS.twoNormSq (G U) ∂HS.haar ι N := by
  have hp := pc_mem hX m
  have hG2 : ∀ a b, Integrable (fun U => G U a b ^ 2) (HS.haar ι N) := fun a b =>
    (memLp_two_iff_integrable_sq (memLp_twoForm hG a b).1).1 (memLp_twoForm hG a b)
  have hD2 : ∀ a b, Integrable (fun U => dX (fld (pc hX m)) U a b ^ 2) (HS.haar ι N) := fun a b =>
    ic ((IsSmooth.continuous (isSmooth_dX (isSmooth_fld hp) a b)).pow 2)
  rw [integral_twoNormSq hD2, integral_twoNormSq hG2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
    (by norm_num)
  obtain ⟨q, hq, eq⟩ := dX_mem hp a b
  have cq := q.continuous
  have h1 : ∫ U, dX (fld (pc hX m)) U a b ^ 2 ∂HS.haar ι N = ∫ U, q U ^ 2 ∂HS.haar ι N := by
    simp only [eq]
  have h2 := integral_dX_proj hX hext m hq a b
  simp only [← eq] at h2
  rw [h1]
  have Iq : Integrable (fun U => q U ^ 2) (HS.haar ι N) := ic (cq.pow 2)
  have IGq : Integrable (fun U => G U a b * q U) (HS.haar ι N) :=
    integrable_mul_L2 (memLp_twoForm hG a b) (memLp_of_continuous cq _ 2)
  have Iqq : Integrable (fun U => q U * q U) (HS.haar ι N) := ic (cq.mul cq)
  have h3 : ∫ U, G U a b * q U ∂HS.haar ι N ≤
      1 / 2 * ∫ U, G U a b ^ 2 ∂HS.haar ι N + 1 / 2 * ∫ U, q U ^ 2 ∂HS.haar ι N := by
    rw [← integral_const_mul, ← integral_const_mul]
    have Ia : Integrable (fun U => 1 / 2 * G U a b ^ 2) (HS.haar ι N) := (hG2 a b).const_mul _
    have Ib : Integrable (fun U => 1 / 2 * q U ^ 2) (HS.haar ι N) := Iq.const_mul _
    rw [← integral_add Ia Ib]
    refine integral_mono IGq (Ia.add Ib) fun U => ?_
    simp only
    nlinarith [sq_nonneg (G U a b - q U)]
  have h4 : ∫ U, q U ^ 2 ∂HS.haar ι N = ∫ U, q U * q U ∂HS.haar ι N := by
    simp only [sq]
  rw [h4] at h3 ⊢
  rw [h2] at h3
  linarith

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `δ𝖸 ∈ V_m` for a field with components in `V_m`. -/
theorem divH_mem {m : ℕ} {p : HS.VecIdx ι N → C(ι → SU N, ℝ)} (hp : ∀ c, p c ∈ Vm ι N m) :
    ∃ q ∈ Vm ι N m, ∀ U, q U = divH (fun _ => 0) (fld p) U := by
  choose g hg e using fun a => vD_mem_Vm a (hp a)
  refine ⟨-∑ a, g a, Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => hg a), fun U => ?_⟩
  simp only [divH, xc_fld, ContinuousMap.neg_apply, ContinuousMap.coe_sum, Finset.sum_apply, ← e,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show vD (fun _ : ι → SU N => (0 : ℝ)) a U = 0 from vDeriv_const 0 U _, mul_zero, add_zero]

/-- `d` is linear. -/
theorem dX_sub {Y Y' : (ι → SU N) → (ι → Lie N)} (hY : ∀ c, HS.IsSmooth (xc Y c))
    (hY' : ∀ c, HS.IsSmooth (xc Y' c)) (U : ι → SU N) (a b : HS.VecIdx ι N) :
    dX (fun V => Y V - Y' V) U a b = dX Y U a b - dX Y' U a b := by
  have hx : ∀ c, xc (fun V => Y V - Y' V) c = fun V => xc Y c V - xc Y' c V :=
    fun c => funext fun V => cmp_sub _ _ c
  have hd : ∀ c d, vD (fun V => xc Y c V - xc Y' c V) d U = vD (xc Y c) d U - vD (xc Y' c) d U :=
    fun c d => vDeriv_sub (hY c) (hY' c) U _
  simp only [dX, YMFlow.Lib.Misc.ite_lbp_sum, hx, hd, cmp_sub]
  split_ifs
  · simp only [mul_sub, Finset.sum_sub_distrib]; ring
  · ring

end YMFlow.Lib.Haar
