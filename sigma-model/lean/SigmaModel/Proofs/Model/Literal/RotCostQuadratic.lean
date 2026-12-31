module

public import SigmaModel.Statements.Model.Literal
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
RotCostQuadratic (L370–L379, L393–L399). The infimum over the linear graph of the codifferential
satisfies the parallelogram identity and hence defines a symmetric bilinear form. The argument
uses the variational expression directly, including at zero penalty (L4730–L4737).
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

private theorem bilin_of_parallelogram {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : E → ℝ)
    (h0 : ∀ a, 0 ≤ Q a) (hp : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hs : ∀ (t : ℝ) a, Q (t • a) ≤ t ^ 2 * Q a) :
    ∃ K : LinearMap.BilinForm ℝ E, K.IsSymm ∧ ∀ a, Q a = K a a := by
  have hz : Q 0 = 0 := by
    have h := hp 0 0
    simp at h
    linarith
  let B : E → E → ℝ := fun a b => (Q (a + b) - Q a - Q b) / 2
  have hsymm : ∀ a b, B a b = B b a := by
    intro a b
    simp only [B, add_comm a b]
    ring
  have hadd : ∀ a b c, B (a + b) c = B a c + B b c := by
    intro a b c
    have h1 := hp (a + c) b
    have h2 := hp a (b - c)
    have h3 := hp b c
    have h4 := hp (a + b) c
    have h5 := hp (b + c) a
    have h6 := hp a (b + c)
    have h8 := hp (a - b) c
    have h9 := hp a b
    have e1 : a + c + b = a + b + c := by abel
    have e2 : a + c - b = a - b + c := by abel
    have e3 : a + (b - c) = a + b - c := by abel
    have e4 : a - (b - c) = a - b + c := by abel
    have e6 : a + (b + c) = a + b + c := by abel
    have e7 : a - (b + c) = a - b - c := by abel
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    rw [e6, e7] at h6
    simp only [B]
    linarith
  have hsmul : ∀ (t : ℝ) a c, B (t • a) c = t * B a c := by
    intro t a c
    let g : ℝ →+ ℝ :=
      { toFun := fun t => B (t • a) c - t * B a c
        map_zero' := by simp [B, hz]
        map_add' := fun s t => by rw [add_smul, hadd]; ring }
    have g1 : g 1 = 0 := by simp [g]
    have hgint : ∀ k : ℤ, g k = 0 := by
      intro k
      have : (k : ℝ) = k • (1 : ℝ) := by simp
      rw [this, map_zsmul, g1, smul_zero]
    -- bound on the unit interval
    have hQ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q (t • a) ≤ 2 * Q a := by
      intro t ht
      have h1 := h0 a
      have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
      nlinarith [hs t a]
    obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M := by
      refine ⟨(4 * Q a + 2 * Q c + (2 * Q a + Q c)) / 2 + |B a c|, fun t ht => ?_⟩
      have q1 := hQ2 t ht
      have q2 := hp (t • a) c
      have q3 := h0 (t • a + c)
      have q4 := h0 (t • a - c)
      have q5 := h0 (t • a)
      have q6 := h0 c
      have q7 : |t * B a c| ≤ |B a c| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have q8 : |B (t • a) c| ≤ (4 * Q a + 2 * Q c + (2 * Q a + Q c)) / 2 := by
        simp only [B]; rw [abs_le]; constructor <;> linarith
      exact (abs_sub _ _).trans (add_le_add q8 q7)
    have hall : ∀ s, |g s| ≤ M := by
      intro s
      have : g s = g (Int.fract s) := by
        conv_lhs => rw [← Int.floor_add_fract s]
        rw [map_add, hgint, zero_add]
      rw [this]
      exact hM _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have : g t = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_gt (M / |g t|)
      have h1 := hall (k • t)
      rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h1
      have h2 := (div_lt_iff₀ (abs_pos.2 hne)).1 hk
      linarith
    exact sub_eq_zero.1 this
  refine ⟨LinearMap.mk₂ ℝ B hadd (fun t a c => by simpa using hsmul t a c)
    (fun a b c => by rw [hsymm a, hadd, hsymm b, hsymm c])
    (fun t a c => by rw [hsymm a, hsmul, hsymm c]; rfl), ⟨fun a b => ?_⟩, fun a => ?_⟩
  · simpa using hsymm a b
  · have := hp a a
    simp [hz] at this
    simp [B]
    linarith

section Cost

variable {ι : Type*} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

omit [Fintype ι] in
private theorem continuous_ambient : Continuous (ambient : Config ι n → ι → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

private theorem continuous_tang {X : Type*} [TopologicalSpace X] {f g : X → Amb n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => tang (f x) (g x) := by
  unfold tang; fun_prop

private theorem continuous_ext (a : SmoothForm ι n) (x y : ι) (i j : Fin n) :
    Continuous fun q : Config ι n => a.ext q x y i j := by
  classical
  have hq : ∀ z : ι, Continuous fun q : Config ι n => (q z : Amb n) := fun z =>
    continuous_subtype_val.comp (continuous_apply z)
  have ht : ∀ (z : ι) (k : Fin n), Continuous fun q : Config ι n =>
      tang (q z : Amb n) (basisVec k) :=
    fun z k => continuous_tang (hq z) continuous_const
  have hd : ∀ (z : ι) (k : Fin n), Continuous fun q : Config ι n =>
      fderiv ℝ a.toFun (ambient q) (Pi.single z (tang (q z : Amb n) (basisVec k))) := by
    intro z k
    have h1 : Continuous fun q : Config ι n => fderiv ℝ a.toFun (ambient q) :=
      (a.smooth.continuous_fderiv (by simp)).comp continuous_ambient
    exact h1.clm_apply ((continuous_single z).comp (ht z k))
  unfold SmoothForm.ext
  convert ((((continuous_apply y).comp (hd x i)).inner (𝕜 := ℝ) (ht y j)).sub
    (((continuous_apply x).comp (hd y j)).inner (𝕜 := ℝ) (ht x i))) using 1
  funext q
  rfl

private theorem integrable_oneForm {ν : Measure (Config ι n)} {W : Config ι n → ι → Amb n}
    (hW : ∀ x, MemLp (fun q => W q x) 2 ν) : Integrable (fun q => ∑ x, ‖W q x‖ ^ 2) ν :=
  integrable_finsetSum _ fun x _ => (hW x).integrable_norm_pow (by norm_num)

private theorem integrable_twoForm {ν : Measure (Config ι n)}
    {V : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    (hV : ∀ x y i j, MemLp (fun q => V q x y i j) 2 ν) :
    Integrable (fun q => (∑ x, ∑ y, ∑ i, ∑ j, V q x y i j ^ 2) / 2) ν :=
  (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hV x y i j).integrable_sq).div_const _

private theorem continuous_val (a : SmoothForm ι n) (x : ι) :
    Continuous fun q : Config ι n => a.val q x := by
  have h1 : Continuous fun q : Config ι n => a.toFun (ambient q) x :=
    (continuous_apply x).comp (a.smooth.continuous.comp continuous_ambient)
  exact continuous_tang (continuous_subtype_val.comp (continuous_apply x)) h1

private theorem integrable_val_pairing [IsFiniteMeasure ν] (a : SmoothForm ι n)
    {W : Config ι n → ι → Amb n} (hW : ∀ x, MemLp (fun q => W q x) 2 ν) :
    Integrable (fun q => ∑ x, inner ℝ (a.val q x) (W q x)) ν :=
  integrable_finsetSum _ fun x _ => by
    have h : MemLp (fun q => a.val q x) 2 ν :=
      (continuous_val a x).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hprod : Integrable (fun q => ‖a.val q x‖ * ‖W q x‖) ν :=
      h.norm.integrable_mul (hW x).norm
    exact hprod.mono' (h.aestronglyMeasurable.inner (hW x).aestronglyMeasurable)
      (Eventually.of_forall fun q => norm_inner_le_norm _ _)

private theorem integrable_ext_pairing [IsFiniteMeasure ν] (a : SmoothForm ι n)
    {V : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    (hV : ∀ x y i j, MemLp (fun q => V q x y i j) 2 ν) :
    Integrable (fun q => (∑ x, ∑ y, ∑ i, ∑ j, a.ext q x y i j * V q x y i j) / 2) ν :=
  (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((continuous_ext a x y i j).memLp_of_hasCompactSupport (μ := ν) (p := 2)
        (HasCompactSupport.of_compactSpace _)).integrable_mul (hV x y i j)).div_const _

private theorem codiff_comb [IsFiniteMeasure ν] {V₁ V₂ : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    {W₁ W₂ : Config ι n → ι → Amb n} (h₁ : IsCodiff ν V₁ W₁) (h₂ : IsCodiff ν V₂ W₂) (s t : ℝ) :
    IsCodiff ν (fun q x y i j => s * V₁ q x y i j + t * V₂ q x y i j)
      (fun q x => s • W₁ q x + t • W₂ q x) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1⟩ := h₁
  obtain ⟨⟨a1', a2', a3'⟩, ⟨b1', b2'⟩, c1'⟩ := h₂
  refine ⟨⟨fun x y i j => ((a1 x y i j).const_mul s).add ((a1' x y i j).const_mul t), ?_, ?_⟩,
    ⟨fun x => ((b1 x).const_smul s).add ((b1' x).const_smul t), ?_⟩, fun a => ?_⟩
  · intro q x y i j; beta_reduce; rw [a2, a2']; ring
  · intro q x y j
    have e1 := a3 q x y j
    have e2 := a3' q x y j
    calc
      _ = s * (∑ i, (q x : Amb n) i * V₁ q x y i j) +
          t * ∑ i, (q x : Amb n) i * V₂ q x y i j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
        rw [e1, e2]
        ring
  · intro q x; rw [inner_add_right, inner_smul_right, inner_smul_right, b2, b2']; simp
  · have l1 : (∫ q, ∑ x, inner ℝ (a.val q x) (s • W₁ q x + t • W₂ q x) ∂ν) =
        s * (∫ q, ∑ x, inner ℝ (a.val q x) (W₁ q x) ∂ν) +
          t * ∫ q, ∑ x, inner ℝ (a.val q x) (W₂ q x) ∂ν := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_val_pairing a b1).const_mul _)
          ((integrable_val_pairing a b1').const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, inner_add_right, inner_smul_right]
    have l2 : (∫ q, (∑ x, ∑ y, ∑ i, ∑ j,
        a.ext q x y i j * (s * V₁ q x y i j + t * V₂ q x y i j)) / 2 ∂ν) =
        s * (∫ q, (∑ x, ∑ y, ∑ i, ∑ j, a.ext q x y i j * V₁ q x y i j) / 2 ∂ν) +
          t * ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, a.ext q x y i j * V₂ q x y i j) / 2 ∂ν := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_ext_pairing a a1).const_mul _)
          ((integrable_ext_pairing a a1').const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [l1, l2, c1, c1']

private theorem oneForm_parallelogram {U₁ U₂ : Config ι n → ι → Amb n}
    (h₁ : ∀ x, MemLp (fun q => U₁ q x) 2 ν) (h₂ : ∀ x, MemLp (fun q => U₂ q x) 2 ν) :
    oneFormSq ν (fun q x => U₁ q x + U₂ q x) + oneFormSq ν (fun q x => U₁ q x - U₂ q x) =
      2 * oneFormSq ν U₁ + 2 * oneFormSq ν U₂ := by
  have i1 : Integrable (fun q => ∑ x, ‖U₁ q x + U₂ q x‖ ^ 2) ν :=
    integrable_oneForm (W := fun q x => U₁ q x + U₂ q x) fun x => (h₁ x).add (h₂ x)
  have i2 : Integrable (fun q => ∑ x, ‖U₁ q x - U₂ q x‖ ^ 2) ν :=
    integrable_oneForm (W := fun q x => U₁ q x - U₂ q x) fun x => (h₁ x).sub (h₂ x)
  unfold oneFormSq
  rw [← integral_add i1 i2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_oneForm h₁).const_mul _) ((integrable_oneForm h₂).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := parallelogram_law_with_norm ℝ (U₁ q x) (U₂ q x)
  nlinarith

private theorem twoForm_parallelogram {V₁ V₂ : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    (hV₁ : ∀ x y i j, MemLp (fun q => V₁ q x y i j) 2 ν)
    (hV₂ : ∀ x y i j, MemLp (fun q => V₂ q x y i j) 2 ν) :
    twoFormSq ν (fun q x y i j => V₁ q x y i j + V₂ q x y i j) +
      twoFormSq ν (fun q x y i j => V₁ q x y i j - V₂ q x y i j) =
      2 * twoFormSq ν V₁ + 2 * twoFormSq ν V₂ := by
  have i1 : Integrable (fun q => (∑ x, ∑ y, ∑ i, ∑ j, (V₁ q x y i j + V₂ q x y i j) ^ 2) / 2) ν :=
    integrable_twoForm (V := fun q x y i j => V₁ q x y i j + V₂ q x y i j) fun x y i j =>
      (hV₁ x y i j).add (hV₂ x y i j)
  have i2 : Integrable (fun q => (∑ x, ∑ y, ∑ i, ∑ j, (V₁ q x y i j - V₂ q x y i j) ^ 2) / 2) ν :=
    integrable_twoForm (V := fun q x y i j => V₁ q x y i j - V₂ q x y i j) fun x y i j =>
      (hV₁ x y i j).sub (hV₂ x y i j)
  unfold twoFormSq
  rw [← integral_add i1 i2, ← integral_const_mul,
    ← integral_const_mul,
    ← integral_add ((integrable_twoForm hV₁).const_mul _) ((integrable_twoForm hV₂).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem memLp_rotField [IsFiniteMeasure ν] (A : Matrix (Fin n) (Fin n) ℝ) (x : ι) :
    MemLp (fun q : Config ι n => rotField A q x) 2 ν := by
  have : Continuous fun q : Config ι n => rotField A q x :=
    (LinearMap.continuous_of_finiteDimensional _).comp
      (continuous_subtype_val.comp (continuous_apply x))
  exact this.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem oneFormSq_smul (t : ℝ) (U : Config ι n → ι → Amb n) :
    oneFormSq ν (fun q x => t • U q x) = t ^ 2 * oneFormSq ν U := by
  unfold oneFormSq
  rw [← integral_const_mul]
  congr 1; funext q
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem twoFormSq_smul (t : ℝ) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) :
    twoFormSq ν (fun q x y i j => t * V q x y i j) = t ^ 2 * twoFormSq ν V := by
  unfold twoFormSq
  rw [← integral_const_mul]
  congr 1; funext q
  simp only [← mul_div_assoc, Finset.mul_sum, mul_pow]

private theorem codiff_zero : IsCodiff ν (fun _ _ _ _ _ => 0) (fun _ _ => 0) :=
  ⟨⟨fun _ _ _ _ => MemLp.zero, by simp, by simp⟩, ⟨fun _ => MemLp.zero, by simp⟩, by simp⟩

private noncomputable def costEnergy (ν : Measure (Config ι n)) (w : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ)
    (W : Config ι n → ι → Amb n) : ℝ :=
  (oneFormSq ν (fun q x => rotField A q x - W q x) + w * twoFormSq ν V) / Fintype.card ι

private theorem costEnergy_nonneg {w : ℝ} (hw : 0 ≤ w) (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) (W : Config ι n → ι → Amb n) :
    0 ≤ costEnergy ν w A V W := by
  have h1 : 0 ≤ oneFormSq ν (fun q x => rotField A q x - W q x) :=
    integral_nonneg fun q => Finset.sum_nonneg fun x _ => by positivity
  have h2 : 0 ≤ twoFormSq ν V := integral_nonneg fun q => by positivity
  unfold costEnergy
  positivity

private theorem rotCost_le_energy {w : ℝ} (hw : 0 ≤ w) (A : Matrix (Fin n) (Fin n) ℝ)
    {V : Config ι n → ι → ι → Fin n → Fin n → ℝ} {W : Config ι n → ι → Amb n}
    (h : IsCodiff ν V W) : rotCost ν w A ≤ costEnergy ν w A V W :=
  csInf_le ⟨0, by rintro _ ⟨V, W, -, rfl⟩; exact costEnergy_nonneg hw A V W⟩ ⟨V, W, h, rfl⟩

private theorem le_rotCost {w c : ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ V W, IsCodiff ν V W → c ≤ costEnergy ν w A V W) : c ≤ rotCost ν w A :=
  le_csInf ⟨_, _, _, codiff_zero, rfl⟩ (by rintro _ ⟨V, W, hVW, rfl⟩; exact h V W hVW)

private theorem rotCost_smul_le [IsFiniteMeasure ν] {w : ℝ} (hw : 0 ≤ w)
    (t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    rotCost ν w (t • A) ≤ t ^ 2 * rotCost ν w A := by
  have key : ∀ V W, IsCodiff ν V W → rotCost ν w (t • A) ≤ t ^ 2 * costEnergy ν w A V W := by
    intro V W h
    have h1 := rotCost_le_energy hw (t • A) (codiff_comb h h t 0)
    refine h1.trans (le_of_eq ?_)
    have e1 : (fun (q : Config ι n) x => rotField (t • A) q x - (t • W q x + (0 : ℝ) • W q x)) =
        fun q x => t • (rotField A q x - W q x) := by
      funext q x; simp [rotField, smul_sub]
    have e2 : (fun (q : Config ι n) x y i j => t * V q x y i j + 0 * V q x y i j) =
        fun q x y i j => t * V q x y i j := by funext q x y i j; ring
    simp only [costEnergy, e1, e2]
    rw [oneFormSq_smul t (fun q x => rotField A q x - W q x), twoFormSq_smul]
    ring
  rcases eq_or_ne t 0 with rfl | ht
  · have := key _ _ codiff_zero
    simpa using this
  · have ht2 : 0 < t ^ 2 := by positivity
    rw [← div_le_iff₀' ht2]
    exact le_rotCost A fun V W h => (div_le_iff₀' ht2).2 (key V W h)

private theorem rotCost_add_sub_le [IsFiniteMeasure ν] {w : ℝ} (hw : 0 ≤ w)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    rotCost ν w (A + B) + rotCost ν w (A - B) ≤ 2 * rotCost ν w A + 2 * rotCost ν w B := by
  have key : ∀ V W V' W', IsCodiff ν V W → IsCodiff ν V' W' →
      rotCost ν w (A + B) + rotCost ν w (A - B) ≤
        2 * costEnergy ν w A V W + 2 * costEnergy ν w B V' W' := by
    intro V W V' W' h h'
    refine (add_le_add (rotCost_le_energy hw _ (codiff_comb h h' 1 1))
      (rotCost_le_energy hw _ (codiff_comb h h' 1 (-1)))).trans (le_of_eq ?_)
    have e1 : (fun (q : Config ι n) x => rotField (A + B) q x -
        ((1 : ℝ) • W q x + (1 : ℝ) • W' q x)) =
        fun q x => (rotField A q x - W q x) + (rotField B q x - W' q x) := by
      funext q x; simp only [rotField, map_add, LinearMap.add_apply, one_smul]; abel
    have e2 : (fun (q : Config ι n) x => rotField (A - B) q x -
        ((1 : ℝ) • W q x + (-1 : ℝ) • W' q x)) =
        fun q x => (rotField A q x - W q x) - (rotField B q x - W' q x) := by
      funext q x; simp only [rotField, map_sub, LinearMap.sub_apply, one_smul, neg_smul]; abel
    have e3 : (fun (q : Config ι n) x y i j => 1 * V q x y i j + 1 * V' q x y i j) =
        fun q x y i j => V q x y i j + V' q x y i j := by funext q x y i j; ring
    have e4 : (fun (q : Config ι n) x y i j => 1 * V q x y i j + -1 * V' q x y i j) =
        fun q x y i j => V q x y i j - V' q x y i j := by funext q x y i j; ring
    have p1 := oneForm_parallelogram (ν := ν) (U₁ := fun q x => rotField A q x - W q x)
      (U₂ := fun q x => rotField B q x - W' q x) (fun x => (memLp_rotField A x).sub (h.2.1.1 x))
      (fun x => (memLp_rotField B x).sub (h'.2.1.1 x))
    have p2 := twoForm_parallelogram (ν := ν) h.1.1 h'.1.1
    simp only [costEnergy, e1, e2, e3, e4]
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    linear_combination p1 + w * p2
  have k1 : ∀ V W, IsCodiff ν V W →
      (rotCost ν w (A + B) + rotCost ν w (A - B) - 2 * costEnergy ν w A V W) / 2 ≤ rotCost ν w B :=
    fun V W h => le_rotCost B fun V' W' h' => by have := key V W V' W' h h'; linarith
  have k2 : (rotCost ν w (A + B) + rotCost ν w (A - B) - 2 * rotCost ν w B) / 2 ≤ rotCost ν w A :=
    le_rotCost A fun V W h => by have := k1 V W h; linarith
  linarith

private theorem rotCost_quadratic [IsFiniteMeasure ν] (w : ℝ) (hw : 0 ≤ w) :
    ∃ K : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ), K.IsSymm ∧
      ∀ A, rotCost ν w A = K A A := by
  have hs : ∀ (t : ℝ) A, rotCost ν w (t • A) ≤ t ^ 2 * rotCost ν w A := rotCost_smul_le hw
  have hpl : ∀ A B,
      rotCost ν w (A + B) + rotCost ν w (A - B) ≤ 2 * rotCost ν w A + 2 * rotCost ν w B :=
    rotCost_add_sub_le hw
  refine bilin_of_parallelogram (rotCost ν w)
    (fun A => le_rotCost A fun V W _ => costEnergy_nonneg hw A V W) (fun A B => ?_) hs
  refine le_antisymm (hpl A B) ?_
  have h1 := hpl (A + B) (A - B)
  have h2 : A + B + (A - B) = (2 : ℝ) • A := by rw [two_smul]; abel
  have h3 : A + B - (A - B) = (2 : ℝ) • B := by rw [two_smul]; abel
  rw [h2, h3] at h1
  have h4 : ∀ C, 4 * rotCost ν w C ≤ rotCost ν w ((2 : ℝ) • C) := by
    intro C
    have := hs (1 / 2) ((2 : ℝ) • C)
    rw [smul_smul] at this
    norm_num at this
    linarith
  have := h4 A
  have := h4 B
  linarith

end Cost

theorem RotCostQuadratic.proof : RotCostQuadratic.Stmt := by
  intro n hn β hβ
  exact ⟨fun t w _ _ _ _ s hs => rotCost_quadratic s hs, fun t w Q η s hs => rotCost_quadratic s hs⟩

end SigmaModel
