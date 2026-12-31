module

public import YMFlow.M1.Proofs.Covariance.Series
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.CharFun
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08

/-!
# Covariance: the law of `Z_{m,j}`

The partial sums over the first `n` links (in an enumeration) are finite linear combinations of
independent centred Gaussian fields; their characteristic function is explicit and converges.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Matrix ENNReal Topology

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {j : ℕ}

/-- `Z_{m,j} = Σ_i A_i Z_i`. -/
def zfield (A : Fin j → Kern) (Z : Fin j → Ω → Field ℤ (Lie N)) (ω : Ω) : Field ℤ (Lie N) :=
  fun e => ∑ i, (A i).act (Z i ω) e

/-- The partial sum over the first `n` links of an enumeration. -/
def zpart (A : Fin j → Kern) (Z : Fin j → Ω → Field ℤ (Lie N)) (enum : ℕ → Link ℤ) (n : ℕ)
    (ω : Ω) : Field ℤ (Lie N) :=
  fun e => ∑ i, ∑ k ∈ Finset.range n, A i e (enum k) • Z i ω (enum k)

/-- The covariance kernel `Σ_i A_i Γ_i A_i^*`. -/
def covK (A Γ : Fin j → Kern) : Kern := fun e e' =>
  ∑ i, ∑' g, ∑' g', A i e g * Γ i g g' * A i e' g'

omit [MeasurableSpace Ω] in
theorem zpart_tendsto {A : Fin j → Kern} {Z : Fin j → Ω → Field ℤ (Lie N)} (enum : ℕ ≃ Link ℤ)
    {ω : Ω} (hω : ∀ (i : Fin j) (e : Link ℤ), Summable fun f => |A i e f| * ‖Z i ω f‖)
    (e : Link ℤ) :
    Tendsto (fun n => zpart A Z enum n ω e) atTop (𝓝 (zfield A Z ω e)) := by
  unfold zpart zfield
  refine tendsto_finsetSum _ fun i _ => ?_
  have hs : Summable fun f => A i e f • Z i ω f := by
    refine Summable.of_norm ?_
    simpa [norm_smul] using hω i e
  have h1 : HasSum (fun f => A i e f • Z i ω f) ((A i).act (Z i ω) e) := hs.hasSum
  have h2 : HasSum (fun k => A i e (enum k) • Z i ω (enum k)) ((A i).act (Z i ω) e) :=
    (enum.hasSum_iff (f := fun f => A i e f • Z i ω f)).2 h1
  exact h2.tendsto_sum_nat

/-- Absolute summability of `a_g Γ(g,g') b_{g'}` over pairs. -/
theorem summable_tri {a b : Link ℤ → ℝ} {Γ : Kern} {RG H : ℝ} (ha : Summable fun g => |a g|)
    (hΓ : Lib.Torus.RowB Γ RG) (hb : ∀ g, |b g| ≤ H) :
    Summable fun p : Link ℤ × Link ℤ => a p.1 * Γ p.1 p.2 * b p.2 := by
  have hH : 0 ≤ H := le_trans (abs_nonneg _) (hb (0, 0))
  have hnn : ∀ p : Link ℤ × Link ℤ, 0 ≤ |a p.1| * |Γ p.1 p.2| := fun p =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h0 : 0 ≤ fun p : Link ℤ × Link ℤ => |a p.1| * |Γ p.1 p.2| := hnn
  have h1 := summable_prod_of_nonneg h0
  have h3 : ∀ g : Link ℤ, Summable fun g' : Link ℤ => |a g| * |Γ g g'| :=
    fun g => (hΓ g).1.mul_left (|a g|)
  have h2 : Summable fun g : Link ℤ => ∑' g' : Link ℤ, |a g| * |Γ g g'| := by
    refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun g' => mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) (fun g => ?_) (ha.mul_left RG)
    rw [tsum_mul_left]
    calc |a g| * ∑' g', |Γ g g'| ≤ |a g| * RG := mul_le_mul_of_nonneg_left (hΓ g).2 (abs_nonneg _)
      _ = RG * |a g| := mul_comm _ _
  have hT : Summable fun p : Link ℤ × Link ℤ => |a p.1| * |Γ p.1 p.2| := h1.2 ⟨h3, h2⟩
  refine Summable.of_norm_bounded (hT.mul_right H) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb p.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The square partial sums of an absolutely summable double series. -/
theorem tendsto_double (enum : ℕ ≃ Link ℤ) {B : Link ℤ → Link ℤ → ℝ}
    (hB : Summable fun p : Link ℤ × Link ℤ => B p.1 p.2) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, B (enum k) (enum k')) atTop
      (𝓝 (∑' g, ∑' g', B g g')) := by
  have hB' : Summable fun q : ℕ × ℕ => B (enum q.1) (enum q.2) :=
    ((enum.prodCongr enum).summable_iff (f := fun p : Link ℤ × Link ℤ => B p.1 p.2)).2 hB
  have hu : HasSum (fun q : ℕ × ℕ => B (enum q.1) (enum q.2))
      (∑' q : ℕ × ℕ, B (enum q.1) (enum q.2)) := hB'.hasSum
  have h1 : Tendsto (fun T : Finset (ℕ × ℕ) => ∑ q ∈ T, B (enum q.1) (enum q.2)) atTop
      (𝓝 (∑' q : ℕ × ℕ, B (enum q.1) (enum q.2))) := hu
  have h2 : Tendsto (fun n : ℕ => Finset.range n ×ˢ Finset.range n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    obtain ⟨n1, hn1⟩ := Finset.exists_nat_subset_range (T.image Prod.fst)
    obtain ⟨n2, hn2⟩ := Finset.exists_nat_subset_range (T.image Prod.snd)
    refine ⟨max n1 n2, fun n hn p hp => ?_⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have a1 := Finset.mem_range.1 (hn1 (Finset.mem_image_of_mem Prod.fst hp))
    have a2 := Finset.mem_range.1 (hn2 (Finset.mem_image_of_mem Prod.snd hp))
    omega
  have h3 := h1.comp h2
  have e1 : ∑' q : ℕ × ℕ, B (enum q.1) (enum q.2) = ∑' g, ∑' g', B g g' := by
    have := (enum.prodCongr enum).tsum_eq (fun p : Link ℤ × Link ℤ => B p.1 p.2)
    rw [show (∑' q : ℕ × ℕ, B (enum q.1) (enum q.2)) =
      ∑' q : ℕ × ℕ, (fun p : Link ℤ × Link ℤ => B p.1 p.2) ((enum.prodCongr enum) q) from rfl, this]
    exact hB.tsum_prod
  rw [← e1]
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_product]

section Part

variable (A Γ : Fin j → Kern) (enum : ℕ → Link ℤ) {l : ℕ} (es : Fin l → Link ℤ)
  (t : EuclideanSpace ℝ (Fin l × LieIdx N)) (n : ℕ)

/-- The coefficient of the coordinate `(enum k, a)` of `Z_i` in `⟨t, coordVec (zpart n) es⟩`. -/
def ccoef (i : Fin j) (x : Fin n × (Fin l × LieIdx N)) : ℝ :=
  t x.2 * A i (es x.2.1) (enum x.1)

/-- The part of `⟨t, coordVec (zpart n) es⟩` coming from `Z_i`. -/
def Xc (Z : Fin j → Ω → Field ℤ (Lie N)) (i : Fin j) (ω : Ω) : ℝ :=
  ∑ x : Fin n × (Fin l × LieIdx N), ccoef A enum es t n i x * Lib.Misc.yc (Z i) (enum x.1) x.2.2 ω

/-- Its variance. -/
def vc (i : Fin j) : ℝ :=
  ∑ x : Fin n × (Fin l × LieIdx N), ∑ x' : Fin n × (Fin l × LieIdx N),
    ccoef A enum es t n i x * ccoef A enum es t n i x' *
      scalarCov (N := N) (Γ i) (enum x.1, x.2.2) (enum x'.1, x'.2.2)

omit [MeasurableSpace Ω] in
theorem inner_zpart (Z : Fin j → Ω → Field ℤ (Lie N)) (ω : Ω) :
    inner ℝ (coordVec (zpart A Z enum n ω) es) t = ∑ i, Xc A enum es t n Z i ω := by
  classical
  simp only [Xc, ccoef, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coordVec, zpart,
    inner_sum, inner_smul_right, Lib.Misc.yc, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_range]
  calc _ = ∑ x, ∑ i, ∑ a, ∑ k : Fin n, t.ofLp (x, a) * (A i (es x) (enum k) *
          inner ℝ ((lieBasis N) a) (Z i ω (enum k))) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ a, ∑ k : Fin n, t.ofLp (x, a) * (A i (es x) (enum k) *
          inner ℝ ((lieBasis N) a) (Z i ω (enum k))) := Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ k : Fin n, ∑ a, t.ofLp (x, a) * (A i (es x) (enum k) *
          inner ℝ ((lieBasis N) a) (Z i ω (enum k))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ k : Fin n, ∑ x, ∑ a, t.ofLp (x, a) * (A i (es x) (enum k) *
          inner ℝ ((lieBasis N) a) (Z i ω (enum k))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
        ring

theorem charFun_part [IsProbabilityMeasure P] {Z : Fin j → Ω → Field ℤ (Lie N)}
    (hZ : IsIndepGaussianFamily P Z Γ) :
    ∫ ω, Complex.exp ((inner ℝ (coordVec (zpart A Z enum n ω) es) t : ℝ) * Complex.I) ∂P =
      Complex.exp (-(((∑ i, vc A Γ enum es t n i : ℝ) : ℂ) / 2)) := by
  classical
  have hlaw : ∀ i, 0 ≤ vc A Γ enum es t n i ∧
      P.map (Xc A enum es t n Z i) = gaussianReal 0 (vc A Γ enum es t n i).toNNReal := fun i =>
    lin_law (hZ.2 i) (J := Fin n × (Fin l × LieIdx N)) (fun x => enum x.1) (fun x => x.2.2)
      (ccoef A enum es t n i)
  have hmeasX : ∀ i, Measurable (Xc A enum es t n Z i) := fun i =>
    Finset.measurable_sum _ fun x _ => (Lib.Misc.measurable_yc (hZ.2 i).1 _ _).const_mul _
  have hind : iIndepFun (fun i => Xc A enum es t n Z i) P := by
    have := hZ.1.comp (fun i (F : Field ℤ (Lie N)) => ∑ x : Fin n × (Fin l × LieIdx N),
      ccoef A enum es t n i x * inner ℝ (lieBasis N x.2.2) (F (enum x.1))) (fun i =>
        Finset.measurable_sum _ fun x _ => ((continuous_const.inner continuous_id).measurable.comp
          (measurable_pi_apply _)).const_mul _)
    exact this
  have key := congrFun (iIndepFun.charFunDual_map_fun_sum_eq_prod
    (fun i => (hmeasX i).aemeasurable) hind) (ContinuousLinearMap.id ℝ ℝ)
  have hsum : Measurable (fun ω => ∑ i, Xc A enum es t n Z i ω) :=
    Finset.measurable_sum _ fun i _ => hmeasX i
  simp only [inner_zpart]
  have hL : charFunDual (P.map (fun ω => ∑ i, Xc A enum es t n Z i ω)) (ContinuousLinearMap.id ℝ ℝ) =
      ∫ ω, Complex.exp ((∑ i, Xc A enum es t n Z i ω : ℝ) * Complex.I) ∂P := by
    rw [charFunDual_apply, integral_map hsum.aemeasurable (by fun_prop)]
    simp
  rw [← hL, key, Finset.prod_apply]
  have hR : ∀ i, charFunDual (P.map (Xc A enum es t n Z i)) (ContinuousLinearMap.id ℝ ℝ) =
      Complex.exp (-(((vc A Γ enum es t n i : ℝ) : ℂ) / 2)) := by
    intro i
    rw [charFunDual_apply, (hlaw i).2]
    have := charFun_gaussianReal (μ := 0) (v := (vc A Γ enum es t n i).toNNReal) (t := 1)
    rw [charFun_apply_real] at this
    simp only [ContinuousLinearMap.id_apply]
    simp only [Complex.ofReal_one, one_mul] at this
    rw [this]
    simp [Real.coe_toNNReal _ (hlaw i).1]
  simp only [hR]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  push_cast
  rfl

/-- The `n`-th square partial sum of the series for the covariance. -/
def Tn (A Γ : Fin j → Kern) (enum : ℕ → Link ℤ) (e e' : Link ℤ) (i : Fin j) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, A i e (enum k) * Γ i (enum k) (enum k') * A i e' (enum k')

theorem sum4_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → α → β → ℝ) :
    ∑ x : α × β, ∑ x' : α × β, f x.1 x.2 x'.1 x'.2 =
      ∑ y : β × β, ∑ z : α × α, f z.1 y.1 z.2 y.2 := by
  simp only [Fintype.sum_prod_type]
  calc ∑ a, ∑ b, ∑ a', ∑ b', f a b a' b' = ∑ b, ∑ a, ∑ a', ∑ b', f a b a' b' := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ b', ∑ a', f a b a' b' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b, ∑ b', ∑ a, ∑ a', f a b a' b' := Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem vc_eq (i : Fin j) :
    vc A Γ enum es t n i = ∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N,
      t p * t p' * (if p.2 = p'.2 then Tn A Γ enum (es p.1) (es p'.1) i n else 0) := by
  classical
  have e1 : ∀ (p p' : Fin l × LieIdx N), t p * t p' *
      (if p.2 = p'.2 then Tn A Γ enum (es p.1) (es p'.1) i n else 0) =
      ∑ k : Fin n, ∑ k' : Fin n, (t p * A i (es p.1) (enum k)) * (t p' * A i (es p'.1) (enum k')) *
        (if p.2 = p'.2 then Γ i (enum k) (enum k') else 0) := by
    intro p p'
    by_cases h : p.2 = p'.2
    · simp only [h, if_true, Tn, Finset.mul_sum]
      simp only [Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      ring
    · simp [h]
  have h4 := sum4_swap (α := Fin n) (β := Fin l × LieIdx N) (fun k p k' p' =>
    (t p * A i (es p.1) (enum k)) * (t p' * A i (es p'.1) (enum k')) *
      (if p.2 = p'.2 then Γ i (enum k) (enum k') else 0))
  unfold vc ccoef scalarCov
  refine h4.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  rw [e1 p p']
  exact Fintype.sum_prod_type _

theorem tendsto_vc {RA RG : ℝ} (hA : ∀ i, Lib.Torus.RowB (A i) RA) (hΓ : ∀ i, Lib.Torus.RowB (Γ i) RG)
    (enum : ℕ ≃ Link ℤ) :
    Tendsto (fun n => ∑ i, vc A Γ enum es t n i) atTop
      (𝓝 (∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N,
        t p * t p' * (if p.2 = p'.2 then covK A Γ (es p.1) (es p'.1) else 0))) := by
  classical
  have hT : ∀ (i : Fin j) (p p' : Fin l × LieIdx N),
      Tendsto (fun n => Tn A Γ enum (es p.1) (es p'.1) i n) atTop
        (𝓝 (∑' g, ∑' g', A i (es p.1) g * Γ i g g' * A i (es p'.1) g')) := fun i p p' =>
    tendsto_double enum (summable_tri (a := fun g => A i (es p.1) g) (b := fun g => A i (es p'.1) g)
      (hA i (es p.1)).1 (hΓ i) (fun g => Lib.Torus.row_bound (hA i) _ g))
  have hterm : ∀ (i : Fin j) (p p' : Fin l × LieIdx N),
      Tendsto (fun n => t p * t p' * (if p.2 = p'.2 then Tn A Γ enum (es p.1) (es p'.1) i n else 0))
        atTop (𝓝 (t p * t p' * (if p.2 = p'.2 then
          ∑' g, ∑' g', A i (es p.1) g * Γ i g g' * A i (es p'.1) g' else 0))) := by
    intro i p p'
    by_cases h : p.2 = p'.2
    · simp only [h, if_true]
      exact (hT i p p').const_mul _
    · simp only [h, if_false, mul_zero]
      exact tendsto_const_nhds
  have hall := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun p _ =>
    tendsto_finsetSum Finset.univ fun p' _ => hterm i p p'
  have hlim : (∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N,
        t p * t p' * (if p.2 = p'.2 then covK A Γ (es p.1) (es p'.1) else 0)) =
      ∑ i : Fin j, ∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N, t p * t p' *
        (if p.2 = p'.2 then ∑' g, ∑' g', A i (es p.1) g * Γ i g g' * A i (es p'.1) g' else 0) := by
    symm
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p' _ => ?_)
    by_cases h : p.2 = p'.2
    · simp only [h, if_true, covK, Finset.mul_sum]
    · simp [h]
  simp only [vc_eq]
  rw [hlim]
  exact hall

end Part

theorem inner_coordVec (X : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ)
    (t : EuclideanSpace ℝ (Fin l × LieIdx N)) :
    inner ℝ (coordVec X es) t = ∑ p : Fin l × LieIdx N, t p * inner ℝ (lieBasis N p.2) (X (es p.1)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coordVec]

theorem measurable_Xc {A : Fin j → Kern} {Z : Fin j → Ω → Field ℤ (Lie N)}
    (hZ : ∀ i, Measurable (Z i)) (enum : ℕ → Link ℤ) {l : ℕ} (es : Fin l → Link ℤ)
    (t : EuclideanSpace ℝ (Fin l × LieIdx N)) (n : ℕ) (i : Fin j) :
    Measurable (Xc A enum es t n Z i) :=
  Finset.measurable_sum _ fun _ _ => (Lib.Misc.measurable_yc (hZ i) _ _).const_mul _

/-- The characteristic function of the coordinates of `Z_{m,j}`. -/
theorem charFun_full [IsProbabilityMeasure P] {A Γ : Fin j → Kern}
    {Z : Fin j → Ω → Field ℤ (Lie N)} (hZ : IsIndepGaussianFamily P Z Γ) {RA RG D : ℝ}
    (hA : ∀ i, Lib.Torus.RowB (A i) RA) (hΓ : ∀ i, Lib.Torus.RowB (Γ i) RG) (hD : ∀ i e, Γ i e e ≤ D)
    (enum : ℕ ≃ Link ℤ) {l : ℕ} (es : Fin l → Link ℤ) (t : EuclideanSpace ℝ (Fin l × LieIdx N)) :
    ∫ ω, Complex.exp ((inner ℝ (coordVec (zfield A Z ω) es) t : ℝ) * Complex.I) ∂P =
      Complex.exp (-(((∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N,
        t p * t p' * (if p.2 = p'.2 then covK A Γ (es p.1) (es p'.1) else 0) : ℝ) : ℂ) / 2)) := by
  have hae := clause_one hZ hA hD
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun ω => Complex.exp ((inner ℝ (coordVec (zpart A Z enum n ω) es) t : ℝ) * Complex.I)) P := by
    intro n
    simp only [inner_zpart]
    have hsum : Measurable (fun ω => ∑ i, Xc A enum es t n Z i ω) :=
      Finset.measurable_sum _ fun i _ => measurable_Xc (fun i => (hZ.2 i).1) _ _ _ _ _
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hsum).mul_const _)).aestronglyMeasurable
  have h1 := tendsto_integral_filter_of_norm_le_const (l := atTop) (μ := P)
    (F := fun n ω => Complex.exp ((inner ℝ (coordVec (zpart A Z enum n ω) es) t : ℝ) * Complex.I))
    (f := fun ω => Complex.exp ((inner ℝ (coordVec (zfield A Z ω) es) t : ℝ) * Complex.I))
    (Eventually.of_forall hmeas)
    ⟨1, Eventually.of_forall fun n => Eventually.of_forall fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I]⟩
    (by
      filter_upwards [hae] with ω hω
      have hS : Tendsto (fun n => inner ℝ (coordVec (zpart A Z enum n ω) es) t) atTop
          (𝓝 (inner ℝ (coordVec (zfield A Z ω) es) t)) := by
        simp only [inner_coordVec]
        refine tendsto_finsetSum _ fun p _ => ?_
        exact Filter.Tendsto.const_mul _ (Filter.Tendsto.inner tendsto_const_nhds (zpart_tendsto enum hω (es p.1)))
      exact (Complex.continuous_exp.tendsto _).comp
        ((Complex.continuous_ofReal.tendsto _).comp hS |>.mul_const _))
  have h2 : Tendsto (fun n => ∫ ω, Complex.exp ((inner ℝ (coordVec (zpart A Z enum n ω) es) t : ℝ) *
      Complex.I) ∂P) atTop (𝓝 (Complex.exp (-(((∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N,
        t p * t p' * (if p.2 = p'.2 then covK A Γ (es p.1) (es p'.1) else 0) : ℝ) : ℂ) / 2)))) := by
    simp only [charFun_part (A := A) (Γ := Γ) (enum := enum) (es := es) (t := t) (n := _) hZ]
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (((Complex.continuous_ofReal.tendsto _).comp (tendsto_vc A Γ es t hA hΓ enum)).div_const _).neg
  exact tendsto_nhds_unique h1 h2

theorem measurable_zfield {A : Fin j → Kern} {Z : Fin j → Ω → Field ℤ (Lie N)}
    (hZ : ∀ i, Measurable (Z i)) : Measurable (zfield A Z) := by
  refine measurable_pi_lambda _ fun e => ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  unfold Kern.act
  refine Measurable.tsum fun f => ?_
  exact (continuous_const_smul (A i e f)).measurable.comp ((measurable_pi_apply f).comp (hZ i))

theorem covK_symm {A Γ : Fin j → Kern} {RA RG : ℝ} (hA : ∀ i, Lib.Torus.RowB (A i) RA)
    (hΓ : ∀ i, Lib.Torus.RowB (Γ i) RG) (hsym : ∀ i e e', Γ i e e' = Γ i e' e) (e e' : Link ℤ) :
    covK A Γ e e' = covK A Γ e' e := by
  unfold covK
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Summable fun q : Link ℤ × Link ℤ => A i e q.1 * Γ i q.1 q.2 * A i e' q.2 :=
    summable_tri (hA i e).1 (hΓ i) (fun g => Lib.Torus.row_bound (hA i) _ g)
  have hrow : ∀ g, Summable fun g' => A i e g * Γ i g g' * A i e' g' := fun g =>
    hs.prod_factor g
  have hcol : ∀ g', Summable fun g => A i e g * Γ i g g' * A i e' g' := fun g' =>
    hs.prod_symm.prod_factor g'
  rw [← Summable.tsum_comm' (f := fun g g' => A i e g * Γ i g g' * A i e' g') hs hrow hcol]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [hsym i y x]
  ring

/-- `Z_{m,j}` is a centred Gaussian field with the covariance `Σ_i A_i Γ_i A_i^*`. -/
theorem isCentredGaussianField_zfield [IsProbabilityMeasure P] {A Γ : Fin j → Kern}
    {Z : Fin j → Ω → Field ℤ (Lie N)} (hZ : IsIndepGaussianFamily P Z Γ) {RA RG D : ℝ}
    (hA : ∀ i, Lib.Torus.RowB (A i) RA) (hΓ : ∀ i, Lib.Torus.RowB (Γ i) RG) (hD : ∀ i e, Γ i e e ≤ D)
    (hsym : ∀ i e e', Γ i e e' = Γ i e' e) :
    IsCentredGaussianField P (zfield A Z) (scalarCov (covK A Γ)) := by
  classical
  obtain ⟨enum⟩ : Nonempty (ℕ ≃ Link ℤ) := (nonempty_equiv_of_countable (α := ℕ) (β := Link ℤ))
  have hmeas := measurable_zfield (A := A) (fun i => (hZ.2 i).1)
  refine ⟨hmeas, fun l es => ?_⟩
  set S := covMatGen (scalarCov (N := N) (covK A Γ)) es with hS
  have hq : ∀ t : EuclideanSpace ℝ (Fin l × LieIdx N), t.ofLp ⬝ᵥ S *ᵥ t.ofLp =
      ∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N,
        t p * t p' * (if p.2 = p'.2 then covK A Γ (es p.1) (es p'.1) else 0) := by
    intro t
    simp only [dotProduct, Matrix.mulVec, hS, covMatGen, scalarCov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    ring
  have hch := fun t => charFun_full hZ hA hΓ hD enum es t
  have hnn : ∀ t : EuclideanSpace ℝ (Fin l × LieIdx N), 0 ≤ t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
    intro t
    rw [hq]
    have h1 := hch t
    set q : ℝ := ∑ p : Fin l × LieIdx N, ∑ p' : Fin l × LieIdx N,
        t p * t p' * (if p.2 = p'.2 then covK A Γ (es p.1) (es p'.1) else 0) with hqdef
    have h2 : ‖∫ ω, Complex.exp ((inner ℝ (coordVec (zfield A Z ω) es) t : ℝ) * Complex.I) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp [Complex.norm_exp_ofReal_mul_I]
    rw [h1] at h2
    have h3 : Complex.exp (-(((q : ℝ) : ℂ) / 2)) = Complex.exp (((-(q / 2) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [h3, Complex.norm_exp_ofReal] at h2
    have := Real.exp_le_one_iff.1 h2
    linarith
  have hherm : S.IsHermitian := by
    ext p p'
    simp only [Matrix.conjTranspose_apply, star_trivial, hS, covMatGen, scalarCov]
    by_cases h : p.2 = p'.2
    · rw [if_pos h.symm, if_pos h]
      exact covK_symm hA hΓ hsym _ _
    · rw [if_neg (Ne.symm h), if_neg h]
  have hpsd : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => by
    simpa using hnn (WithLp.toLp 2 x)
  refine ⟨hpsd, ?_⟩
  have hmeasV := Lib.Misc.measurable_coordVecC hmeas es
  haveI : IsProbabilityMeasure (P.map fun ω => coordVec (zfield A Z ω) es) :=
    Measure.isProbabilityMeasure_map hmeasV.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hpsd, charFun_apply, integral_map hmeasV.aemeasurable
    (by fun_prop), hch t]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hq t]

end YMFlow.M1.Covariance
