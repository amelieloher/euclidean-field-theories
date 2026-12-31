module

public import SigmaModel.Statements.Bg.Paths.Isonormal
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# NoiseOfCharFun (L496–L497, L8236, L8243–L8266, L8297)


-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {E : Ω → Amb n} {W : (ℝ × Amb 2 → ℝ) → Ω → Amb n}

/-- the quadratic form -/
private noncomputable def Q {ι : Type*} [Fintype ι] (a : ι → ℝ × Amb 2 → ℝ) (ξ : ι → Amb n) : ℝ :=
  ∑ j, ∑ k, inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z

private def CF (P : Measure Ω) (E : Ω → Amb n) (W : (ℝ × Amb 2 → ℝ) → Ω → Amb n) : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℝ × Amb 2 → ℝ) (ξ : Fin m → Amb n) (φ : Amb n → ℂ),
      (∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2))) →
      Measurable φ → (∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) →
      (∫ o, φ (E o) *
          Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P) =
        (∫ o, φ (E o) ∂P) *
          Complex.exp ((-(1 / 2) * ∑ j, ∑ k,
            inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z : ℝ) : ℂ)

omit [IsProbabilityMeasure P] in
private theorem cf_fintype (h : CF P E W) {ι : Type*} [Fintype ι]
    (a : ι → ℝ × Amb 2 → ℝ) (ξ : ι → Amb n)
    (φ : Amb n → ℂ) (ha : ∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2)))
    (hφ : Measurable φ) (hb : ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) :
    (∫ o, φ (E o) * Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P) =
        (∫ o, φ (E o) ∂P) * Complex.exp ((-(1 / 2) * Q a ξ : ℝ) : ℂ) := by
  let e := (Fintype.equivFin ι).symm
  have := h _ (a ∘ e) (ξ ∘ e) φ (fun j => ha _) hφ hb
  have h1 : ∀ o, ∑ j, inner ℝ ((ξ ∘ e) j) (W ((a ∘ e) j) o) = ∑ j, inner ℝ (ξ j) (W (a j) o) :=
    fun o => e.sum_comp fun j => inner ℝ (ξ j) (W (a j) o)
  have h2 : (∑ j, ∑ k, inner ℝ ((ξ ∘ e) j) ((ξ ∘ e) k) *
      ∫ z, (a ∘ e) j z * (a ∘ e) k z) = Q a ξ := by
    unfold Q
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact e.sum_comp fun k => inner ℝ (ξ (e j)) (ξ k) * ∫ z, a (e j) z * a k z
  simp only [h1, h2] at this
  exact this

private theorem Q_nonneg (h : CF P E W) {ι : Type*} [Fintype ι]
    (a : ι → ℝ × Amb 2 → ℝ) (ξ : ι → Amb n)
    (ha : ∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2))) : 0 ≤ Q a ξ := by
  have h1 := cf_fintype h a ξ (fun _ => 1) ha measurable_const ⟨1, fun _ => by simp⟩
  have h2 : ‖∫ o, (1 : ℂ) * Complex.exp
      (Complex.I * ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun o => ?_)).trans (by simp)
    rw [one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [h1] at h2
  simp only [integral_const, probReal_univ, one_smul, one_mul, Complex.norm_exp,
    Complex.ofReal_re] at h2
  have := Real.exp_le_one_iff.mp h2
  linarith

private theorem law (h : CF P E W)
    (hW : ∀ a, MemLp a 2 (volume : Measure (ℝ × Amb 2)) → Measurable (W a))
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ × Amb 2 → ℝ) (ξ : ι → Amb n)
    (ha : ∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2))) :
    P.map (fun o => ∑ j, inner ℝ (ξ j) (W (a j) o)) = gaussianReal 0 (Q a ξ).toNNReal := by
  have hm : Measurable fun o => ∑ j, inner ℝ (ξ j) (W (a j) o) :=
    Finset.measurable_sum _ fun j _ => measurable_const.inner (hW _ (ha j))
  have : IsProbabilityMeasure (P.map (fun o => ∑ j, inner ℝ (ξ j) (W (a j) o))) := inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have h1 := cf_fintype h a (fun j => t • ξ j) (fun _ => 1) ha measurable_const
    ⟨1, fun _ => by simp⟩
  have h2 : Q a (fun j => t • ξ j) = t ^ 2 * Q a ξ := by
    unfold Q
    simp only [Finset.mul_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : ∀ o, ∑ j, inner ℝ (t • ξ j) (W (a j) o) =
      t * ∑ j, inner ℝ (ξ j) (W (a j) o) := fun o => by
    simp only [Finset.mul_sum, real_inner_smul_left]
  simp only [h2, h3, one_mul, integral_const, probReal_univ, one_smul] at h1
  have h4 : (((Q a ξ).toNNReal : ℝ) : ℂ) = (Q a ξ : ℂ) := by
    rw [Real.coe_toNNReal _ (Q_nonneg h a ξ ha)]
  calc _ = ∫ o, Complex.exp (Complex.I * ((t * ∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun o => ?_)
        simp only []
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [h1]
        congr 1
        rw [h4]
        push_cast
        ring

private theorem second (h : CF P E W)
    (hW : ∀ a, MemLp a 2 (volume : Measure (ℝ × Amb 2)) → Measurable (W a))
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ × Amb 2 → ℝ) (ξ : ι → Amb n)
    (ha : ∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2))) :
    MemLp (fun o => ∑ j, inner ℝ (ξ j) (W (a j) o)) 2 P ∧
    (∫ o, ∑ j, inner ℝ (ξ j) (W (a j) o) ∂P) = 0 ∧
    (∫ o, (∑ j, inner ℝ (ξ j) (W (a j) o)) ^ 2 ∂P) = Q a ξ := by
  have hm : Measurable fun o => ∑ j, inner ℝ (ξ j) (W (a j) o) :=
    Finset.measurable_sum _ fun j _ => measurable_const.inner (hW _ (ha j))
  have hl := law h hW a ξ ha
  have h2 : MemLp (id : ℝ → ℝ) 2 (P.map (fun o => ∑ j, inner ℝ (ξ j) (W (a j) o))) := by
    rw [hl]; exact memLp_id_gaussianReal 2
  have h0 : (∫ o, ∑ j, inner ℝ (ξ j) (W (a j) o) ∂P) = 0 := by
    have : (∫ x, x ∂(P.map (fun o => ∑ j, inner ℝ (ξ j) (W (a j) o)))) = 0 := by
      rw [hl, integral_id_gaussianReal]
    rwa [integral_map hm.aemeasurable (by fun_prop)] at this
  have hM : MemLp (fun o => ∑ j, inner ℝ (ξ j) (W (a j) o)) 2 P :=
    (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).mp h2
  refine ⟨hM, h0, ?_⟩
  have hv : Var[fun o => ∑ j, inner ℝ (ξ j) (W (a j) o); P] = Q a ξ := by
    have : Var[id; P.map (fun o => ∑ j, inner ℝ (ξ j) (W (a j) o))] = Q a ξ := by
      rw [hl, variance_id_gaussianReal, Real.coe_toNNReal _ (Q_nonneg h a ξ ha)]
    rwa [variance_map (by fun_prop) hm.aemeasurable] at this
  rw [variance_of_integral_eq_zero hm.aemeasurable h0] at hv
  exact hv

theorem NoiseOfCharFun.proof : NoiseOfCharFun.Stmt := by
  intro Ω _ P _ n E W hE hW h
  change CF P E W at h
  intro Test
  -- one test against one vector
  have one : ∀ (a : Test) (v : Amb n), MemLp (fun o => inner ℝ v (W a.val o)) 2 P ∧
      (∫ o, inner ℝ v (W a.val o) ∂P) = 0 := fun a v => by
    have := second h hW (fun _ : Fin 1 => a.val) (fun _ => v) fun _ => a.2
    exact ⟨by simpa using this.1, by simpa using this.2.1⟩
  have zero_ae : ∀ {ι : Type} [Fintype ι] (a : ι → ℝ × Amb 2 → ℝ) (c : ι → ℝ)
      (_ : ∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2))),
      (∑ j, ∑ k, c j * c k * ∫ z, a j z * a k z) = 0 →
      (fun o => ∑ j, c j • W (a j) o) =ᵐ[P] 0 := by
    intro ι _ a c ha hc
    have hv : ∀ v : Amb n, (fun o => inner ℝ v (∑ j, c j • W (a j) o)) =ᵐ[P] 0 := by
      intro v
      obtain ⟨h1, -, h3⟩ := second h hW a (fun j => c j • v) ha
      have hq : Q a (fun j => c j • v) = 0 := by
        unfold Q
        simp only [real_inner_smul_left, real_inner_smul_right]
        have : ∀ j k, c k * (c j * inner ℝ v v) * ∫ z, a j z * a k z =
            inner ℝ v v * (c j * c k * ∫ z, a j z * a k z) := fun j k => by ring
        simp only [this, ← Finset.mul_sum, hc, mul_zero]
      rw [hq, integral_eq_zero_iff_of_nonneg (fun o => sq_nonneg _) h1.integrable_sq] at h3
      filter_upwards [h3] with o ho
      have : (∑ j, inner ℝ (c j • v) (W (a j) o)) = 0 := by simpa using ho
      rw [inner_sum]
      simpa only [real_inner_smul_left, real_inner_smul_right, Pi.zero_apply] using this
    have := ae_all_iff.mpr fun i : Fin n => hv (EuclideanSpace.single i 1)
    filter_upwards [this] with o ho
    ext i
    have := ho i
    simpa [EuclideanSpace.inner_single_left] using this
  have memW : ∀ a : Test, MemLp (W a.val) 2 P := fun a => by
    rw [memLp_piLp_iff]
    intro i
    simpa [EuclideanSpace.inner_single_left] using (one a (EuclideanSpace.single i 1)).1
  have dual : ∀ (I : Finset Test) (L : StrongDual ℝ (I → Amb n)), ∃ ξ : I → Amb n,
      ∀ x, L x = ∑ i, inner ℝ (ξ i) (x i) := by
    intro I L
    classical
    refine ⟨fun i => (InnerProductSpace.toDual ℝ (Amb n)).symm
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : I => Amb n) i)), fun x => ?_⟩
    simp only [InnerProductSpace.toDual_symm_apply]
    rw [← L.sum_comp_single]
  refine ⟨⟨fun I => ⟨(Measurable.of_eval fun i : I => hW _ i.1.2).aemeasurable, ?_⟩⟩,
    ?_, fun a => ⟨memW a, ?_⟩, ?_, ?_, ?_⟩
  · refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    obtain ⟨ξ, hξ⟩ := dual I L
    refine ⟨0, (Q (fun i : I => i.1.1) ξ).toNNReal, ?_⟩
    have hX : Measurable fun o (i : I) => W i.1.1 o := Measurable.of_eval fun i : I => hW _ i.1.2
    change (P.map fun o (i : I) => W i.1.1 o).map L = _
    rw [Measure.map_map L.continuous.measurable hX]
    rw [← law h hW (fun i : I => i.1.1) ξ fun i => i.1.2]
    congr 1
    funext o
    simp [Function.comp, hξ]
  · refine IndepFun.indepFun_process hE (fun a => hW _ a.2) fun I => ?_
    have hX : Measurable fun o (i : I) => W i.1.1 o := Measurable.of_eval fun i : I => hW _ i.1.2
    rw [indepFun_iff_charFunDual_prod hE.aemeasurable hX.aemeasurable]
    intro L
    obtain ⟨ξ, hξ⟩ := dual I (L.comp (.inr ℝ _ _))
    let ℓ := L.comp (.inl ℝ (Amb n) (I → Amb n))
    have hL : ∀ e x, L (e, x) = ℓ e + ∑ i, inner ℝ (ξ i) (x i) := fun e x => by
      rw [← hξ]
      simp only [ℓ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [charFunDual_apply, charFunDual_apply, charFunDual_apply,
      integral_map (hE.prodMk hX).aemeasurable (by fun_prop),
      integral_map hE.aemeasurable (by fun_prop), integral_map hX.aemeasurable (by fun_prop)]
    have b1 : ∃ C : ℝ, ∀ z : Amb n, ‖Complex.exp ((ℓ z : ℂ) * Complex.I)‖ ≤ C :=
      ⟨1, fun z => by rw [Complex.norm_exp_ofReal_mul_I]⟩
    have h1 := cf_fintype h (fun i : I => i.1.1) ξ (fun e => Complex.exp ((ℓ e : ℂ) * Complex.I))
      (fun i => i.1.2) (by fun_prop) b1
    have h2 := cf_fintype h (fun i : I => i.1.1) ξ (fun _ => 1)
      (fun i => i.1.2) measurable_const ⟨1, fun _ => by simp⟩
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h2
    calc _ = ∫ o, Complex.exp ((ℓ (E o) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * ((∑ i : I, inner ℝ (ξ i) (W i.1.1 o) : ℝ) : ℂ)) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun o => ?_)
          simp only [hL, ← Complex.exp_add]
          congr 1
          push_cast
          ring
      _ = _ := by
          rw [h1, ← h2]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun o => ?_)
          simp only [hξ, mul_comm Complex.I]
  · refine ext_inner_left ℝ fun v => ?_
    rw [← integral_inner ((memW a).integrable (by norm_num)), (one a v).2, inner_zero_right]
  · intro a b v w
    have hp := (second h hW ![a.val, b.val] ![v, w] (by
      intro j; fin_cases j; exacts [a.2, b.2])).2.2
    have hq1 := (second h hW (fun _ : Fin 1 => a.val) (fun _ => v) fun _ => a.2).2.2
    have hq2 := (second h hW (fun _ : Fin 1 => b.val) (fun _ => w) fun _ => b.2).2.2
    simp only [Q, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hp hq1 hq2
    have e1 : ∀ o, (inner ℝ v (W a.val o) + inner ℝ w (W b.val o)) ^ 2 =
        inner ℝ v (W a.val o) ^ 2 + inner ℝ w (W b.val o) ^ 2 +
          2 * (inner ℝ v (W a.val o) * inner ℝ w (W b.val o)) := fun o => by ring
    have i1 := (one a v).1.integrable_sq
    have i2 := (one b w).1.integrable_sq
    have i3 : Integrable (fun o => inner ℝ v (W a.val o) * inner ℝ w (W b.val o)) P :=
      (one a v).1.integrable_mul (one b w).1
    simp only [e1] at hp
    have i12 : Integrable
        (fun o => inner ℝ v (W a.val o) ^ 2 + inner ℝ w (W b.val o) ^ 2) P := i1.add i2
    rw [integral_add i12 (i3.const_mul 2), integral_add i1 i2,
      integral_const_mul, hq1, hq2] at hp
    have e2 : (∫ z, b.val z * a.val z) = ∫ z, a.val z * b.val z := by simp only [mul_comm]
    rw [e2, real_inner_comm v w] at hp
    linarith
  · intro a b c
    have hs : MemLp (fun z => a.val z + c * b.val z) 2 (volume : Measure (ℝ × Amb 2)) :=
      a.2.add (b.2.const_mul c)
    have := zero_ae ![fun z => a.val z + c * b.val z, a.val, b.val] ![1, -1, -c] (by
      intro j; fin_cases j; exacts [hs, a.2, b.2]) (by
      have i1 : Integrable (fun z => a.val z * a.val z) := a.2.integrable_mul a.2
      have i2 : Integrable (fun z => a.val z * b.val z) := a.2.integrable_mul b.2
      have i3 : Integrable (fun z => b.val z * b.val z) := b.2.integrable_mul b.2
      have r1 : (∫ z, (a.val z + c * b.val z) * a.val z) =
          (∫ z, a.val z * a.val z) + c * ∫ z, a.val z * b.val z := by
        rw [← integral_const_mul, ← integral_add i1 (i2.const_mul c)]
        congr 1; funext z; ring
      have r2 : (∫ z, (a.val z + c * b.val z) * b.val z) =
          (∫ z, a.val z * b.val z) + c * ∫ z, b.val z * b.val z := by
        rw [← integral_const_mul, ← integral_add i2 (i3.const_mul c)]
        congr 1; funext z; ring
      have r3 : (∫ z, (a.val z + c * b.val z) * (a.val z + c * b.val z)) =
          (∫ z, a.val z * a.val z) + 2 * c * (∫ z, a.val z * b.val z) +
            c ^ 2 * ∫ z, b.val z * b.val z := by
        have i12 : Integrable
            (fun z => a.val z * a.val z + 2 * c * (a.val z * b.val z)) volume :=
          i1.add (i2.const_mul _)
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 (i2.const_mul _),
          ← integral_add i12 (i3.const_mul _)]
        congr 1; funext z; ring
      have s1 : (∫ z, a.val z * (a.val z + c * b.val z)) =
          ∫ z, (a.val z + c * b.val z) * a.val z := by
        simp only [mul_comm]
      have s2 : (∫ z, b.val z * (a.val z + c * b.val z)) =
          ∫ z, (a.val z + c * b.val z) * b.val z := by
        simp only [mul_comm]
      have s3 : (∫ z, b.val z * a.val z) = ∫ z, a.val z * b.val z := by simp only [mul_comm]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, s1, s2, s3, r1, r2, r3]
      ring)
    filter_upwards [this] with o ho
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, neg_smul, Pi.zero_apply] at ho
    rw [← sub_eq_zero, ← ho]
    abel
  · intro a b hab
    have := zero_ae ![a.val, b.val] ![1, -1] (by
      intro j; fin_cases j; exacts [a.2, b.2]) (by
      have r1 : (∫ z, a.val z * a.val z) = ∫ z, b.val z * b.val z :=
        integral_congr_ae (by filter_upwards [hab] with z hz; simp only [hz])
      have r2 : (∫ z, a.val z * b.val z) = ∫ z, b.val z * b.val z :=
        integral_congr_ae (by filter_upwards [hab] with z hz; simp only [hz])
      have r3 : (∫ z, b.val z * a.val z) = ∫ z, b.val z * b.val z :=
        integral_congr_ae (by filter_upwards [hab] with z hz; simp only [hz])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, r1, r2, r3]
      ring)
    filter_upwards [this] with o ho
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_smul, neg_smul, Pi.zero_apply] at ho
    rw [← sub_eq_zero, ← ho]
    abel

end SigmaModel.Bg
