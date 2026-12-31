module

public import YMFlow.M2.Proofs.LaplaceAsymp.CV.Region
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Gauge
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical07
public import YMFlow.Lib.SUChart.SUChart06

/-!
# `I_ε(exp(sB)) = s^D J(0)^{|F|} ∫ 1_{S_s}(z) e^{-Y^s(emb z, B)} dz`, `s = β^{-1/2}`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory Set Metric Module

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem beta_s {β : ℝ} (hβ : 0 < β) :
    0 < β ^ (-(1 : ℝ) / 2) ∧ (β ^ (-(1 : ℝ) / 2))⁻¹ ^ 2 = β ∧
      ∀ h : ℕ, 1 ≤ h → β ^ ((1 : ℝ) - h) = (β ^ (-(1 : ℝ) / 2)) ^ (2 * h - 2) := by
  refine ⟨Real.rpow_pos_of_pos hβ _, ?_, fun h hh => ?_⟩
  · rw [← Real.rpow_neg_one, ← Real.rpow_mul hβ.le, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

theorem beta_pow_succ {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    β ^ (-((n : ℝ) + 1) / 2) = (β ^ (-(1 : ℝ) / 2)) ^ (n + 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
  congr 1; push_cast; ring

theorem coordE_smul {ι : Type} [Fintype ι] (s : ℝ) (y : EuclideanSpace ℝ (ι × LieIdx N)) (i : ι) :
    Lib.SUChart.coordE ι N (s • y) i = s • Lib.SUChart.coordE ι N y i := by
  simp only [Lib.SUChart.coordE_apply, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]

theorem emb_smul {b : ℕ} {L : ℕ+} (s : ℝ) (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    emb (s • y) = s • emb y := by
  funext e
  by_cases he : inTreeT b e
  · simp [emb, he]
  · simp only [emb, he, dif_neg, not_false_eq_true, Pi.smul_apply, Finset.smul_sum, smul_smul,
      PiLp.smul_apply, smul_eq_mul]

theorem emb_free {b : ℕ} {L : ℕ+} (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (f : FreeT b L) :
    emb y f.1 = Lib.SUChart.coordE (FreeT b L) N y f := by
  simp [emb, f.2, Lib.SUChart.coordE_apply]

/-- The region `S_s` of the scaled coordinates. -/
def regionSs (b : ℕ) (L : ℕ+) (N : ℕ) (ε' s : ℝ) : Set (EuclideanSpace ℝ (FreeT b L × LieIdx N)) :=
  {z | ∀ f, ‖s • Lib.SUChart.coordE (FreeT b L) N z f‖ ≤ 2 * ε' ∧
    absSU (expSU (s • Lib.SUChart.coordE (FreeT b L) N z f)) ≤ ε'}

theorem Ieps_scaled (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) (Lc : ℕ+) {ε₁ : ℝ} (hε : 0 < ε₁) (hr : 2 * ε₁ < H.r) (hδ : 4 * ε₁ ≤ K.δ₀)
    (hlog : ∀ V : SU N, absSU V ≤ ε₁ → ∃ X : Lie N, ‖X‖ ≤ 2 * ε₁ ∧ expSU X = V)
    {β : ℝ} (hβ : 0 < β) (B : Field (Torus Lc) (Lie N))
    (hcont : ContinuousOn (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
      Lib.Critical.integrandI K W β (expField (β ^ (-(1 : ℝ) / 2) • B)) (expField A)) {A | ∀ e, ‖A e‖ ≤ 2 * ε₁}) :
    Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) =
      (β ^ (-(1 : ℝ) / 2)) ^ finrank ℝ (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) *
        H.J 0 ^ Fintype.card (FreeT K.b (K.fineSide Lc)) *
        ∫ z, (regionSs K.b (K.fineSide Lc) N ε₁ (β ^ (-(1 : ℝ) / 2))).indicator
          (fun z => Real.exp (-torusYs K W H (β ^ (-(1 : ℝ) / 2)) (emb z) B)) z := by
  obtain ⟨hs, hs2, hsh⟩ := beta_s hβ
  set s := β ^ (-(1 : ℝ) / 2) with hsdef
  set d := finrank ℝ (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
  rw [Lib.Critical.Ieps_eq_integrandI, integral_regionV_chart K Lc H hε hr hlog _
    (fun U hU => Lib.Critical.integrandI_treeFix K W β Lc hδ _ U hU) hcont]
  have hsc := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))))
    (fun y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) => (regionS K.b (K.fineSide Lc) N ε₁).indicator (fun y =>
      (∏ f, H.J (Lib.SUChart.coordE _ N y f)) * Lib.Critical.integrandI K W β (expField (s • B)) (expField (emb y))) y) s
  have hsd : 0 < s ^ d := pow_pos hs d
  rw [abs_of_pos (inv_pos.2 hsd), smul_eq_mul] at hsc
  rw [show (∫ y, (regionS K.b (K.fineSide Lc) N ε₁).indicator (fun y =>
      (∏ f, H.J (Lib.SUChart.coordE _ N y f)) * Lib.Critical.integrandI K W β (expField (s • B)) (expField (emb y))) y) =
      s ^ d * ∫ z, (regionS K.b (K.fineSide Lc) N ε₁).indicator (fun y =>
      (∏ f, H.J (Lib.SUChart.coordE _ N y f)) * Lib.Critical.integrandI K W β (expField (s • B)) (expField (emb y))) (s • z) by
    rw [hsc, ← mul_assoc, mul_inv_cancel₀ hsd.ne', one_mul]]
  rw [mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  by_cases hz : z ∈ regionSs K.b (K.fineSide Lc) N ε₁ s
  · have hz' : s • z ∈ regionS K.b (K.fineSide Lc) N ε₁ := fun f => by
      rw [coordE_smul]; exact hz f
    rw [indicator_of_mem hz', indicator_of_mem hz]
    have hJ : ∀ f : FreeT K.b (K.fineSide Lc), 0 < H.J (s • Lib.SUChart.coordE (FreeT K.b (K.fineSide Lc)) N z f) := fun f =>
      H.J_pos _ (by rw [mem_ball_zero_iff]; linarith [(hz f).1])
    have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
    have hprod : ∏ f, H.J (s • Lib.SUChart.coordE (FreeT K.b (K.fineSide Lc)) N z f) = H.J 0 ^ Fintype.card (FreeT K.b (K.fineSide Lc)) *
        Real.exp (∑ f, Real.log (H.J (s • Lib.SUChart.coordE (FreeT K.b (K.fineSide Lc)) N z f) / H.J 0)) := by
      rw [Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun f _ => ?_
      rw [Real.exp_log (div_pos (hJ f) hJ0)]
      field_simp
    simp only [coordE_smul, emb_smul, Lib.Critical.integrandI, torusYs, hs2]
    rw [hprod, mul_assoc, ← Real.exp_add]
    congr 2
    have hW : ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        β ^ ((1 : ℝ) - h) * (W h).onTorus (expField (s • emb z)) =
        ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • emb z)) :=
      Finset.sum_congr rfl fun h hh => by rw [hsh h (Finset.mem_filter.1 hh).2]
    have hE : ∑ e : FreeT K.b (K.fineSide Lc), Real.log (H.J (s • emb z e.1) / H.J 0) =
        ∑ f : FreeT K.b (K.fineSide Lc), Real.log (H.J (s • Lib.SUChart.coordE (FreeT K.b (K.fineSide Lc)) N z f) / H.J 0) :=
      Finset.sum_congr rfl fun f _ => by rw [emb_free]
    rw [hW, hE]
    ring
  · have hz' : s • z ∉ regionS K.b (K.fineSide Lc) N ε₁ := fun h => hz fun f => by
      have := h f; rwa [coordE_smul] at this
    rw [indicator_of_notMem hz', indicator_of_notMem hz, mul_zero]

end YMFlow.M2.Proofs.LaplaceAsymp
