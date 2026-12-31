module

public import SigmaModel.Proofs.Loc.Near.GoodSet
public import SigmaModel.Proofs.Loc.Near.LocalTail
import Mathlib.Tactic.Linarith

/-! Union bounds on the three local events in `LocDerivativeNear` (L2990–L3000). -/

public section

open MeasureTheory Filter

namespace SigmaModel.LocNear

private theorem inter_event {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set α) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : μ Aᶜ ≤ ENNReal.ofReal x) (hB : μ Bᶜ ≤ ENNReal.ofReal y) :
    μ (A ∩ B)ᶜ ≤ ENNReal.ofReal (x + y) := by
  rw [Set.compl_inter, ENNReal.ofReal_add hx hy]
  exact (measure_union_le _ _).trans (add_le_add hA hB)

private theorem decay_weaken {x a c : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hac : c ≤ a) :
    Real.exp (-a * x ^ 16) ≤ Real.exp (-c * x ^ 12) := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul hac (pow_le_pow_right₀ hx (by decide)) (by positivity) (hc.trans hac)

theorem near_good_probability {a a' a'' C : ℝ} (ha : 0 < a) (ha' : 0 < a') (ha'' : 0 < a'')
    (hC : 0 < C) (Pcut P : ℝ) (hPcut : 1000 ≤ Pcut) (hP : 1 ≤ P) :
    ∃ c : ℝ, 0 < c ∧ ∀ Ksites : ℝ, ∀ᶠ b : ℝ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)
      (μ : Measure (Config G n)) (S : Finset G) (ε u : ℝ), (S.card : ℝ) ≤ b ^ Ksites →
      (∀ e : EdgeOf G, μ {q | (Real.sqrt b)⁻¹ * Real.log b ^ 8 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-a * Real.log b ^ 16))) →
      (∀ e : EdgeOf G, μ {q | ε * u / 2 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-a' * Real.log b ^ (2 * Pcut)))) →
      let l := ⌈b ^ (P + 3)⌉₊
      (∀ x ∈ S, μ {q | ¬ locSparseAt T (locMarks T q ε u) b P l x} ≤
        ENNReal.ofReal (C * Real.exp (-a'' * l / b ^ (P + 1)))) →
      ∃ good : Set (Config G n), MeasurableSet good ∧
        μ goodᶜ ≤ ENNReal.ofReal (3 * Real.exp (-c * Real.log b ^ 12)) ∧
        ∀ q ∈ good,
          (∀ e : EdgeOf G,
            (∃ x ∈ S, (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤
              Real.log b ^ 20) → ‖T.diff q e‖ ≤ (Real.sqrt b)⁻¹ * Real.log b ^ 8) ∧
          (∀ x ∈ S, ∀ e ∈ locMarks T q ε u,
            l ≤ min (T.graphDist x e.1) (T.graphDist x (T.tip e))) ∧
          (∀ x ∈ S, locSparseAt T (locMarks T q ε u) b P l x) := by
  let c := min (a / 2) (min (a' / 2) (a'' / 2))
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hc₁ : c ≤ a / 2 := min_le_left _ _
  have hc₂ : c ≤ a' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : c ≤ a'' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, fun Ksites => ?_⟩
  filter_upwards [local_tails ha Ksites, absorb_polynomial ha' (by norm_num : 0 < (100 : ℝ))
      (Ksites + 2 * (P + 3)) (by decide : 2 ≤ 16),
    absorb_polynomial ha'' hC Ksites (by decide : 2 ≤ 16),
    log_bounded_by_strength 16 (by norm_num : 0 < (1 : ℝ)),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 : ℝ)] with
    b hshort hpol hpol' h16 hlog hb
  intro G _ _ n T μ S ε u hS htail htail' l hsparse
  obtain ⟨A, hA, hμA, hgoodA⟩ := hshort T μ S hS htail
  let m := Real.exp (-a' * Real.log b ^ 16)
  have htail'' (e : EdgeOf G) : μ {q | ε * u / 2 < ‖T.diff q e‖} ≤ ENNReal.ofReal m := by
    refine (htail' e).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ ha'.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog (by push_cast; linarith)
  let I := nearbyEdges T S l
  obtain ⟨B, hB, hμB, hgoodB⟩ := short_event T μ I (ε * u / 2) m (fun e _ => htail'' e)
  let m' := C * Real.exp (-a'' * l / b ^ (P + 1))
  obtain ⟨D, hD, hμD, hgoodD⟩ := sparse_event T μ ε u b P l S m' hsparse
  let out := Real.exp (-c * Real.log b ^ 12)
  have hout : 0 ≤ out := (Real.exp_pos _).le
  have hμA' : μ Aᶜ ≤ ENNReal.ofReal out :=
    hμA.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      exact mul_le_mul_of_nonneg_right (neg_le_neg hc₁) (by positivity))))
  have hμB' : μ Bᶜ ≤ ENNReal.ofReal out := by
    have hl : (l : ℝ) ≤ 2 * b ^ (P + 3) := by
      refine (Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)).le.trans ?_
      linarith [Real.one_le_rpow hb (by linarith : 0 ≤ P + 3)]
    have hball : (I.card : ℝ) ≤ 100 * b ^ (Ksites + 2 * (P + 3)) := by
      have hcount := nearbyEdges_card T S l
      calc
        _ ≤ (S.card : ℝ) * (4 * (2 * (l : ℝ) + 1) ^ 2) := by exact_mod_cast hcount
        _ ≤ b ^ Ksites * (4 * (5 * b ^ (P + 3)) ^ 2) := by
          gcongr
          linarith [Real.one_le_rpow hb (by linarith : 0 ≤ P + 3)]
        _ = _ := by
          rw [Real.rpow_add (zero_lt_one.trans_le hb) Ksites (2 * (P + 3)),
          mul_comm (2 : ℝ) (P + 3), Real.rpow_mul (zero_le_one.trans hb) (P + 3) 2,
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          ring
    refine hμB.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [max_eq_left (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right hball (Real.exp_pos _).le).trans
      (hpol.trans (decay_weaken hlog hc.le hc₂))
  have hμD' : μ Dᶜ ≤ ENNReal.ofReal out := by
    have hb' : 0 < b := zero_lt_one.trans_le hb
    have hl : b ^ (P + 3) ≤ (l : ℝ) := Nat.le_ceil _
    have hl' : b ^ 2 ≤ (l : ℝ) / b ^ (P + 1) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hb' _)).mpr
      rw [← Real.rpow_natCast, ← Real.rpow_add hb']
      rwa [show (↑(2 : ℕ) : ℝ) + (P + 1) = P + 3 by push_cast; ring]
    have hlog' : Real.log b ^ 16 ≤ (l : ℝ) / b ^ (P + 1) := by
      refine (by simpa using h16 : Real.log b ^ 16 ≤ b).trans ?_
      exact (show b ≤ b ^ 2 by nlinarith).trans hl'
    refine hμD.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [max_eq_left (by positivity : 0 ≤ m')]
    calc
      _ ≤ (C * b ^ Ksites) * Real.exp (-a'' * Real.log b ^ 16) := by
        dsimp only [m']
        rw [mul_left_comm (S.card : ℝ) C, ← mul_assoc C]
        apply mul_le_mul (mul_le_mul_of_nonneg_left hS hC.le) _ (Real.exp_pos _).le (by positivity)
        rw [Real.exp_le_exp, mul_div_assoc]
        exact mul_le_mul_of_nonpos_left hlog' (by linarith)
      _ ≤ _ := hpol'.trans (decay_weaken hlog hc.le hc₃)
  refine ⟨(A ∩ B) ∩ D, (hA.inter hB).inter hD, ?_, ?_⟩
  · exact (inter_event μ (A ∩ B) D (out + out) out (by positivity) hout
      (inter_event μ A B out out hout hout hμA' hμB') hμD').trans
      (ENNReal.ofReal_le_ofReal (by linarith : out + out + out ≤ 3 * out))
  · intro q hq
    refine ⟨hgoodA q hq.1.1, ?_, hgoodD q hq.2⟩
    intro x hx e he
    by_contra h
    have hmem := (mem_nearbyEdges T).mpr ⟨x, hx, (lt_of_not_ge h).le⟩
    have he' : ε * u / 2 < ‖T.diff q e‖ := (Finset.mem_filter.mp he).2
    exact (not_lt_of_ge (hgoodB q hq.1.2 e hmem)) he'

end SigmaModel.LocNear
