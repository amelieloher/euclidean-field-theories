module

public import YMFlow.M1.Proofs.Covariance.Decay
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: square summable fields, test fields and the pairing `⟨A, K A⟩`

Boundedness and absolute summability of test fields, the double series of `K.pair A A` for `ℓ²` fields
and its truncations (the density of the finitely supported fields).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

theorem memℓ2_bdd {A : Field ℤ ℝ} (hA : Memℓ2 A) : ∃ H : ℝ, 0 ≤ H ∧ ∀ e, |A e| ≤ H := by
  refine ⟨Real.sqrt (∑' e, A e ^ 2), Real.sqrt_nonneg _, fun e => ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hA.le_tsum e (fun j _ => sq_nonneg _))

theorem summable_mul_bdd {f B : Field ℤ ℝ} (hf : Summable fun e => |f e|) {H : ℝ}
    (hB : ∀ e, |B e| ≤ H) : Summable fun e => f e * B e := by
  refine Summable.of_norm_bounded (hf.mul_right H) fun e => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB e) (abs_nonneg _)

/-! ## The double series of `⟨A, K A⟩` -/

theorem summable_row_weight {K : Kern} {S : ℝ} (hK : Lib.Torus.RowB K S) {A : Field ℤ ℝ} (hA : Memℓ2 A) :
    Summable fun p : Link ℤ × Link ℤ => |K p.1 p.2| * A p.1 ^ 2 := by
  have hnn : ∀ p : Link ℤ × Link ℤ, 0 ≤ |K p.1 p.2| * A p.1 ^ 2 :=
    fun p => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have h0 : 0 ≤ fun p : Link ℤ × Link ℤ => |K p.1 p.2| * A p.1 ^ 2 := hnn
  have h1 := summable_prod_of_nonneg h0
  have h2 : Summable fun e : Link ℤ => ∑' e' : Link ℤ, |K e e'| * A e ^ 2 := by
    refine Summable.of_nonneg_of_le (fun e => tsum_nonneg fun e' => mul_nonneg (abs_nonneg _)
      (sq_nonneg _)) (fun e => ?_) (hA.mul_left S)
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hK e).2 (sq_nonneg _)
  have h3 : ∀ e : Link ℤ, Summable fun e' : Link ℤ => |K e e'| * A e ^ 2 :=
    fun e => (hK e).1.mul_right (A e ^ 2)
  exact h1.2 ⟨h3, h2⟩

theorem pair_summable {K : Kern} {S : ℝ} (hR : Lib.Torus.RowB K S) (hC : Lib.Torus.ColB K S) {A : Field ℤ ℝ}
    (hA : Memℓ2 A) : Summable fun p : Link ℤ × Link ℤ => A p.1 * K p.1 p.2 * A p.2 := by
  have h1 := summable_row_weight hR hA
  have h2 : Summable fun p : Link ℤ × Link ℤ => |K p.1 p.2| * A p.2 ^ 2 := by
    have := summable_row_weight (K := K.transpose) hC hA
    exact (Equiv.prodComm (Link ℤ) (Link ℤ)).summable_iff.2 this
  refine Summable.of_norm_bounded ((h1.add h2).mul_left (1 / 2 : ℝ)) fun p => ?_
  rw [Real.norm_eq_abs]
  have e1 : |A p.1 * K p.1 p.2 * A p.2| = |K p.1 p.2| * (|A p.1| * |A p.2|) := by
    rw [abs_mul, abs_mul]; ring
  rw [e1]
  have e2 : |A p.1| * |A p.2| ≤ (A p.1 ^ 2 + A p.2 ^ 2) / 2 := by
    nlinarith [sq_nonneg (|A p.1| - |A p.2|), sq_abs (A p.1), sq_abs (A p.2)]
  have := mul_le_mul_of_nonneg_left e2 (abs_nonneg (K p.1 p.2))
  nlinarith [this]

theorem pair_eq_tsum {K : Kern} {S : ℝ} (hR : Lib.Torus.RowB K S) (hC : Lib.Torus.ColB K S) {A : Field ℤ ℝ}
    (hA : Memℓ2 A) : K.pair A A = ∑' p : Link ℤ × Link ℤ, A p.1 * K p.1 p.2 * A p.2 := by
  have hu := pair_summable hR hC hA
  rw [Summable.tsum_prod' hu (fun e => hu.prod_factor e)]
  unfold Kern.pair l2inner
  refine tsum_congr fun e => ?_
  rw [Lib.SUChart.act_def, ← tsum_mul_left]
  exact tsum_congr fun e' => by ring

/-- The truncation of a field to a finite set of links. -/
def trunc (s : Finset (Link ℤ)) (A : Field ℤ ℝ) : Field ℤ ℝ := fun e => if e ∈ s then A e else 0

theorem memℓ2_trunc (s : Finset (Link ℤ)) {A : Field ℤ ℝ} (hA : Memℓ2 A) : Memℓ2 (trunc s A) := by
  refine Summable.of_nonneg_of_le (fun e => sq_nonneg _) (fun e => ?_) hA
  unfold trunc
  split_ifs <;> simp [sq_nonneg]

theorem pair_trunc {K : Kern} {S : ℝ} (hR : Lib.Torus.RowB K S) (hC : Lib.Torus.ColB K S) {A : Field ℤ ℝ}
    (hA : Memℓ2 A) (s : Finset (Link ℤ)) :
    K.pair (trunc s A) (trunc s A) = ∑ p ∈ s ×ˢ s, A p.1 * K p.1 p.2 * A p.2 := by
  rw [pair_eq_tsum hR hC (memℓ2_trunc s hA)]
  rw [tsum_eq_sum (s := s ×ˢ s)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_product] at hp
    simp [trunc, hp.1, hp.2]
  · intro p hp
    rw [Finset.mem_product] at hp
    by_cases h1 : p.1 ∈ s
    · have h2 : p.2 ∉ s := fun h => hp ⟨h1, h⟩
      simp [trunc, h2]
    · simp [trunc, h1]

theorem tendsto_pair_trunc {K : Kern} {S : ℝ} (hR : Lib.Torus.RowB K S) (hC : Lib.Torus.ColB K S) {A : Field ℤ ℝ}
    (hA : Memℓ2 A) :
    Filter.Tendsto (fun s : Finset (Link ℤ) => K.pair (trunc s A) (trunc s A)) Filter.atTop
      (nhds (K.pair A A)) := by
  rw [pair_eq_tsum hR hC hA]
  have hu := (pair_summable hR hC hA).hasSum
  have h1 : Filter.Tendsto (fun T : Finset (Link ℤ × Link ℤ) =>
      ∑ p ∈ T, A p.1 * K p.1 p.2 * A p.2) Filter.atTop
      (nhds (∑' p : Link ℤ × Link ℤ, A p.1 * K p.1 p.2 * A p.2)) := hu
  have h2 : Filter.Tendsto (fun s : Finset (Link ℤ) => s ×ˢ s) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    refine ⟨T.image Prod.fst ∪ T.image Prod.snd, fun s hs p hp => ?_⟩
    rw [Finset.mem_product]
    exact ⟨hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
      hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩
  have h3 := h1.comp h2
  refine h3.congr fun s => ?_
  simp only [Function.comp_apply]
  rw [pair_trunc hR hC hA]

/-! ## Row sums of a kernel of the class -/

theorem rowB_of_ennreal {K : Kern} {R : ℝ} (hR : 0 ≤ R) (e : Link ℤ)
    (h : ∑' e' : Link ℤ, (‖K e e'‖₊ : ENNReal) ≤ ENNReal.ofReal R) :
    Summable (fun e' => |K e e'|) ∧ ∑' e', |K e e'| ≤ R := by
  have hne : ∑' e' : Link ℤ, (‖K e e'‖₊ : ENNReal) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable fun e' => ‖K e e'‖₊ := ENNReal.tsum_coe_ne_top_iff_summable.1 hne
  have hs' : Summable fun e' => |K e e'| := by
    have := NNReal.summable_coe.2 hs
    simpa using this
  refine ⟨hs', ?_⟩
  have h1 : ((∑' e', ‖K e e'‖₊ : NNReal) : ENNReal) ≤ ENNReal.ofReal R := by
    rw [ENNReal.coe_tsum hs]; exact h
  have h2 : (∑' e', ‖K e e'‖₊ : NNReal) ≤ R.toNNReal := by
    exact ENNReal.coe_le_coe.1 h1
  have h3 : ((∑' e', ‖K e e'‖₊ : NNReal) : ℝ) ≤ R := by
    have := (NNReal.coe_le_coe.2 h2)
    rwa [Real.coe_toNNReal _ hR] at this
  rw [NNReal.coe_tsum] at h3
  simpa using h3

theorem rowcol_of_class {η ν : ℝ} {K : Kern} (hη : 0 < η) (hν : 0 ≤ ν) (h : InClass η ν K) :
    Lib.Torus.RowB K η⁻¹ ∧ Lib.Torus.ColB K η⁻¹ := by
  have hw : K.wnorm 0 ≤ ENNReal.ofReal η⁻¹ := (Lib.OneStep.wnorm_mono hν).trans h.2.2.1
  have hR : 0 ≤ η⁻¹ := (inv_pos.2 hη).le
  constructor
  · intro e
    refine rowB_of_ennreal hR e ?_
    refine le_trans ?_ hw
    refine le_trans ?_ (le_iSup _ e)
    refine le_trans ?_ (le_max_left _ _)
    simp
  · intro e
    refine rowB_of_ennreal hR e ?_
    refine le_trans ?_ hw
    refine le_trans ?_ (le_iSup _ e)
    refine le_trans ?_ (le_max_right _ _)
    simp [Kern.transpose]

/-! ## Pairing a test field with `J B` -/

theorem l2inner_act {J : Kern} {R : ℝ} (hJ : Lib.Torus.RowB J R) {f B : Field ℤ ℝ}
    (hf : Summable fun e => |f e|) {H : ℝ} (hB : ∀ e, |B e| ≤ H) :
    l2inner f (J.act B) = l2inner (J.transpose.act f) B := by
  have hH : 0 ≤ H := le_trans (abs_nonneg _) (hB (0, 0))
  have hnn : ∀ p : Link ℤ × Link ℤ, 0 ≤ |f p.1| * |J p.1 p.2| :=
    fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h0 : 0 ≤ fun p : Link ℤ × Link ℤ => |f p.1| * |J p.1 p.2| := hnn
  have h1 := summable_prod_of_nonneg h0
  have h2 : Summable fun e : Link ℤ => ∑' g : Link ℤ, |f e| * |J e g| := by
    refine Summable.of_nonneg_of_le (fun e => tsum_nonneg fun g => mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) (fun e => ?_) (hf.mul_right R)
    rw [tsum_mul_left]
    calc |f e| * ∑' g, |J e g| ≤ |f e| * R := mul_le_mul_of_nonneg_left (hJ e).2 (abs_nonneg _)
      _ = |f e| * R := rfl
  have h3 : ∀ e : Link ℤ, Summable fun g : Link ℤ => |f e| * |J e g| :=
    fun e => (hJ e).1.mul_left (|f e|)
  have hv : Summable fun p : Link ℤ × Link ℤ => |f p.1| * |J p.1 p.2| := h1.2 ⟨h3, h2⟩
  have hu : Summable fun p : Link ℤ × Link ℤ => f p.1 * J p.1 p.2 * B p.2 := by
    refine Summable.of_norm_bounded (hv.mul_left H) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (hB p.2) (mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (J p.1 p.2)))
    nlinarith [this]
  have hu1 : ∀ e : Link ℤ, Summable fun g : Link ℤ => f e * J e g * B g := fun e => hu.prod_factor e
  have hu2 : ∀ g : Link ℤ, Summable fun e : Link ℤ => f e * J e g * B g := fun g =>
    ((Equiv.prodComm (Link ℤ) (Link ℤ)).summable_iff.2 hu).prod_factor g
  have key := Summable.tsum_comm' (f := fun e g : Link ℤ => f e * J e g * B g) hu hu1 hu2
  unfold l2inner
  simp only [Lib.SUChart.act_def, Kern.transpose]
  calc ∑' e : Link ℤ, f e * ∑' g, J e g * B g = ∑' e : Link ℤ, ∑' g, f e * J e g * B g :=
        tsum_congr fun e => by rw [← tsum_mul_left]; exact tsum_congr fun g => by ring
    _ = ∑' g : Link ℤ, ∑' e, f e * J e g * B g := key.symm
    _ = ∑' g : Link ℤ, (∑' e, J e g * f e) * B g := by
        refine tsum_congr fun g => ?_
        rw [← tsum_mul_right]
        exact tsum_congr fun e => by ring

end YMFlow.M1.Covariance
