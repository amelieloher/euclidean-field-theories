module

public import KPZ.Statements.Sec06.Contraction
import KPZ.Proofs.Sec06.Contraction.Early
import KPZ.Proofs.Sec06.Contraction.Late
import KPZ.Proofs.Sec06.Contraction.SignedTransfer
import KPZ.Proofs.Sec06.Contraction.Schedule
import KPZ.Proofs.Sec06.Contraction.Tests
import KPZ.Proofs.Sec06.OneStep.Weights
import KPZ.Proofs.Sec06.OneStep.RowMoment
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Lemma 6.5. The Gaussian estimate applies to
the doubling part of the schedule and the torus estimate applies to the
constant-increment part. The signed transfer composes across their junction. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

open Contraction

private theorem scheduleWeight_one_le {n : ℕ} (l : ℝ≥0∞) (T : ℝ) (i : ℕ) (X : Fin n → Plane) :
    1 ≤ scheduleWeight l T i X := by
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg))

private theorem scheduleWeight_saturated {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} {i n : ℕ} (hi : l.toReal^2 ≤ smoothingSchedule l T i) (X : Fin n → Plane) :
    scheduleWeight l T i X ≤ 1+n := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  rw [scheduleWeight, min_eq_right hi, Real.sqrt_sq hL.le]
  have hs : ∑ i, torusNorm l (X i) ≤ (n : ℝ) * l.toReal := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        OneStep.torusNorm_le_side (zero_lt_one.trans_le hl) hlt (X i))
  have hh := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hL.le)
  rw [mul_comm (n : ℝ), ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at hh
  exact add_le_add_right hh _

private theorem scheduleWeight_heat_le {l : ℝ≥0∞} {T : ℝ} {j n : ℕ}
    (hs : 0 < min (smoothingSchedule l T j) (l.toReal^2)) (Z : Fin n → Plane) :
    1 + (Real.sqrt (smoothingSchedule l T j))⁻¹ * ∑ a, torusNorm l (Z a) ≤
      scheduleWeight l T j Z := by
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt (min_le_left _ _)))
    (Finset.sum_nonneg (f := fun a : Fin n => torusNorm l (Z a))
      fun _ _ => Metric.infDist_nonneg)) _

private theorem signedTransfer_mass {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) {n : ℕ} {ν σ : SignedMeasure (Fin n → Plane)}
    (h : IsFreeTransfer l r t ν σ) : σ Set.univ = ν Set.univ := by
  have he := h.2 (fun _ => 1) measurable_const (fun _ _ _ => rfl) (fun _ => by simp)
  rw [transfer_one hl hlt hr n] at he
  let : IsFiniteMeasure σ.variation := SignedMeasure.totalVariation_eq_variation σ ▸ inferInstance
  let : IsFiniteMeasure ν.variation := SignedMeasure.totalVariation_eq_variation ν ▸ inferInstance
  rw [VectorMeasure.integral_const, VectorMeasure.integral_const] at he
  change 1 * σ Set.univ = 1 * ν Set.univ at he
  simpa only [one_mul] using he

private theorem signedTransfer_comp {l : ℝ≥0∞} (hl : 1 ≤ l)
    {r s t : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    {n : ℕ} {ν ρ σ : SignedMeasure (Fin n → Plane)}
    (h₁ : IsFreeTransfer l s t ν ρ) (h₂ : IsFreeTransfer l r s ρ σ) :
    IsFreeTransfer l r t ν σ := by
  refine ⟨h₂.1,fun f hf hp hb => ?_⟩
  have h := Foundations.freePositionTransfer l hl n r r s hr le_rfl hrs f hf hp hb
  have hc := (Foundations.freePositionTransfer l hl n r s t hr hrs hst f hf hp hb).2.2.2.1
  rw [h₂.2 f hf hp hb, h₁.2 _ h.2.1 h.2.2.1 h.1, funext hc]

private theorem transfer_estimate {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} {n i j : ℕ} (hr : 0 < smoothingSchedule l T i)
    {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (htest : ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∃ M, ∀ X, |f X| ≤ M) → (∀ X, |f X| ≤ scheduleWeight l T i X) →
      ∃ b : ℝ, |b| ≤ B ∧ ∀ X, |freeTransfer l (smoothingSchedule l T i)
        (smoothingSchedule l T j) f X - b| ≤ B*γ*scheduleWeight l T j X)
    (ν : SignedMeasure (Fin n → Plane)) :
    ∃ σ : SignedMeasure (Fin n → Plane),
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T j) ν σ ∧
      weightedVariation (scheduleWeight l T i) σ ≤
        ENNReal.ofReal (2*B) * weightedVariation (scheduleWeight l T j) ν ∧
      (ν Set.univ = 0 →
        weightedVariation (scheduleWeight l T i) σ ≤
          ENNReal.ofReal ((2*B)*γ) * weightedVariation (scheduleWeight l T j) ν) := by
  obtain ⟨σ,hσ,he⟩ := exists_signedTransfer hl hlt hr ν
  obtain ⟨hU,hUp,hU₀,hUb⟩ := OneStep.scheduleWeight_data hl hlt T i n
  have hW := (OneStep.scheduleWeight_data hl hlt T j n).1
  refine ⟨σ,⟨hσ, fun f hf hp hb => he f hf hp ⟨1,hb⟩⟩, ?_, ?_⟩
  · apply variation_le_of_transfer_tests hl hlt hr hσ he hU hUp hU₀ hUb hW (by positivity)
    intro f hf hp hb
    obtain ⟨M,hM⟩ := hUb
    have hfb (X : Fin n → Plane) := (hb X).trans (hM X)
    obtain ⟨b,hb₀,hbZ⟩ := htest f hf hp ⟨M,hfb⟩ hb
    refine ⟨0, zero_mul _, (transfer_bounded hl hlt hr hf hfb).1, fun X => ?_⟩
    rw [sub_zero]
    have hW₁ := scheduleWeight_one_le l T j X
    have h₁ := mul_le_mul_of_nonneg_left hγ₁ hB
    have h₂ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hW₁)
    have h₃ := mul_le_mul_of_nonneg_left hW₁ hB
    have he : |freeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T j) f X| ≤
        |freeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T j) f X-b|+|b| := by
      nth_rw 1 [← sub_add_cancel (freeTransfer l (smoothingSchedule l T i)
        (smoothingSchedule l T j) f X) b]
      exact abs_add_le ..
    linarith only [he,hbZ X,hb₀,h₂,h₃]
  · intro hm
    apply variation_le_of_transfer_tests hl hlt hr hσ he hU hUp hU₀ hUb hW (by positivity)
    intro f hf hp hb
    obtain ⟨M,hM⟩ := hUb
    have hfb (X : Fin n → Plane) := (hb X).trans (hM X)
    obtain ⟨b,_,hbZ⟩ := htest f hf hp ⟨M,hfb⟩ hb
    refine ⟨b,by rw [hm,mul_zero], (transfer_bounded hl hlt hr hf hfb).1, fun X => ?_⟩
    have hBW := mul_nonneg (mul_nonneg hB hγ)
      (zero_le_one.trans (scheduleWeight_one_le l T j X))
    have hh := hbZ X
    nlinarith only [hBW,hh]

private theorem sqrt_dyadic_ratio {r t : ℝ} (hr : 0 < r) {k : ℕ} (h : t = 2^k*r) :
    Real.sqrt (r/t) = (Real.sqrt (1/2))^k := by
  have hdiv : r/t = (1/2 : ℝ)^k := by
    rw [h, div_mul_cancel_right₀ hr.ne', one_div, inv_pow]
  rw [hdiv]
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
  rw [← mul_pow, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]

private theorem pow_eq_decay {q : ℝ} (hq : 0 < q) {i j : ℕ} (hij : i ≤ j) :
    q^(j-i) = Real.exp (-(-Real.log q) * (j-i : ℝ)) := by
  rw [neg_neg, ← Nat.cast_sub hij, mul_comm, Real.exp_nat_mul, Real.exp_log hq]

public theorem weightedFreeTransferContraction : WeightedFreeTransferContraction.Stmt := by
  obtain ⟨q,hq,hq₁,hLate⟩ := late_tests
  let d := Real.sqrt (1/2)
  let Q := max d q
  have hQ : 0 < Q := hq.trans_le (le_max_right _ _)
  have hd : d < 1 := by
    change Real.sqrt (1/2) < 1
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hQ₁ : Q < 1 := max_lt hd hq₁
  refine ⟨-Real.log Q, neg_pos.mpr (Real.log_neg hQ hQ₁), ?_⟩
  intro n _
  obtain ⟨Be,hBe,hEarly⟩ := early_tests n
  obtain ⟨Bl,hBl,hL⟩ := hLate n
  let B := max 1 (max Be Bl)
  let A := 2*B
  have hB : 1 ≤ B := le_max_left _ _
  have hAe : Be ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hAl : Bl ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hB]
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hAA : A ≤ A^2 := by rw [sq]; exact le_mul_of_one_le_left hA₀ hA
  refine ⟨A^2, pow_pos (zero_lt_one.trans_le hA) _, ?_⟩
  intro l hl hlt T hT i j hij ν hν
  let s := smoothingSchedule l T
  let L := l.toReal^2
  have hL₁ : 1 ≤ l.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  have hL₀ : 0 < L := pow_pos (zero_lt_one.trans_le hL₁) _
  obtain ⟨hs,hmono,I,hI,hI₂,hbefore,hearly,hlate⟩ := schedule_split hL₁ hT
  have hs₀ (i : ℕ) : 0 < s i := zero_lt_one.trans_le (hs i)
  have hpow (k : ℕ) : 0 ≤ Q^k := pow_nonneg hQ.le _
  have hpow₁ (k : ℕ) : Q^k ≤ 1 := pow_le_one₀ hQ.le hQ₁.le
  let W := fun i => scheduleWeight l T i (n := n)
  have hstage (i j : ℕ) (hij : i < j) (hpart : j ≤ I ∨ I ≤ i)
      (α : SignedMeasure (Fin n → Plane)) :
      ∃ σ : SignedMeasure (Fin n → Plane), IsFreeTransfer l (s i) (s j) α σ ∧
        weightedVariation (W i) σ ≤ ENNReal.ofReal A * weightedVariation (W j) α ∧
        (α Set.univ = 0 → weightedVariation (W i) σ ≤
          ENNReal.ofReal (A*Q^(j-i)) * weightedVariation (W j) α) := by
    refine transfer_estimate hl hlt (hs₀ i) (zero_le_one.trans hB) (hpow _) (hpow₁ _) ?_ α
    intro f hf hp hbnd hb
    rcases hpart with hj | hi
    · have hie : min (s i) L = s i := min_eq_left (hbefore i (hij.trans_le hj)).le
      have hse : s j = 2^(j-i)*s i := hearly i j hij.le hj
      have hdouble : 2*s i ≤ s j := by
        rw [hse]
        have h : (2 : ℝ)^1 ≤ 2^(j-i) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (hs₀ i).le
      have htop : s j ≤ 2*l.toReal^2 := (hmono.monotone hj).trans hI₂
      obtain ⟨b,hb₀,hbZ⟩ := hEarly l hl hlt (s i) (s j) (hs₀ i) hdouble htop f hf hp hbnd
        (fun X => by
          have hX := hb X
          change |f X| ≤ 1 + (Real.sqrt (min (s i) L))⁻¹ * ∑ a, torusNorm l (X a) at hX
          rwa [hie] at hX)
      refine ⟨b,hb₀.trans hAe,fun Z => (hbZ Z).trans ?_⟩
      rw [sqrt_dyadic_ratio (hs₀ i) hse]
      have hqle : d^(j-i) ≤ Q^(j-i) := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) _
      have hW := scheduleWeight_heat_le (lt_min (hs₀ j) hL₀) Z
      have hW₀ : 0 ≤ 1+(Real.sqrt (s j))⁻¹ * ∑ a, torusNorm l (Z a) :=
        add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg))
      exact mul_le_mul (mul_le_mul hAe hqle (pow_nonneg (Real.sqrt_nonneg _) _) (zero_le_one.trans hB))
        hW hW₀ (mul_nonneg (zero_le_one.trans hB) (hpow _))
    · have hJ : I ≤ j := hi.trans hij.le
      let u := s I/L
      have hu : u ∈ Set.Icc (1 : ℝ) 2 := ⟨(le_div_iff₀ hL₀).mpr (by simpa only [one_mul] using hI),
        (div_le_iff₀ hL₀).mpr hI₂⟩
      have he (k : ℕ) (hk : I ≤ k) : s k = (u+((k-I : ℕ) : ℝ))*L := by
        have h := hlate I k le_rfl hk
        change s k = s I + ((k : ℝ)-I)*L at h
        rw [h, Nat.cast_sub hk]
        dsimp only [u]
        rw [add_mul, div_mul_cancel₀ _ hL₀.ne']
      have hji : j-I-(i-I) = j-i := by omega
      obtain ⟨b,hb₀,hbZ⟩ := hL l hl hlt u hu (i-I) (j-I) (by omega) f hf
        (fun X => (hb X).trans (scheduleWeight_saturated hl hlt (hI.trans (hmono.monotone hi)) X))
      refine ⟨b,hb₀.trans hAl,fun Z => ?_⟩
      change |freeTransfer l (s i) (s j) f Z-b| ≤ _
      rw [he i hi, he j hJ]
      refine (hbZ Z).trans ?_
      rw [hji]
      exact (mul_le_mul hAl (pow_le_pow_left₀ hq.le (le_max_right _ _) _) (pow_nonneg hq.le _)
        (zero_le_one.trans hB)).trans
        (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hB) (hpow _)) (scheduleWeight_one_le _ _ _ _))
  have hweak (i j : ℕ) (hij : i ≤ j) {α σ : SignedMeasure (Fin n → Plane)}
      (h : IsFreeTransfer l (s i) (s j) α σ ∧
        weightedVariation (W i) σ ≤ ENNReal.ofReal A * weightedVariation (W j) α ∧
        (α Set.univ = 0 → weightedVariation (W i) σ ≤
          ENNReal.ofReal (A*Q^(j-i)) * weightedVariation (W j) α)) :
      IsFreeTransfer l (s i) (s j) α σ ∧
        weightedVariation (W i) σ ≤ ENNReal.ofReal (A^2) * weightedVariation (W j) α ∧
        (α Set.univ = 0 → weightedVariation (W i) σ ≤
          ENNReal.ofReal (A^2*Real.exp (-(-Real.log Q)*(j-i : ℝ))) * weightedVariation (W j) α) := by
    refine ⟨h.1,h.2.1.trans (by gcongr), fun h0 => ?_⟩
    rw [← pow_eq_decay hQ hij]
    exact (h.2.2 h0).trans (by gcongr)
  rcases hij.eq_or_lt with rfl | hij
  · have hident : IsFreeTransfer l (s i) (s i) ν ν := by
      refine ⟨hν, fun _ _ _ _ => ?_⟩
      rw [show ∀ f : (Fin n → Plane) → ℝ, freeTransfer l (s i) (s i) f = f from
        fun f => funext fun X => by rw [freeTransfer, ite_eq_right (lt_irrefl _) ]]
    have hnorm : weightedVariation (W i) ν ≤ ENNReal.ofReal A * weightedVariation (W i) ν := by
      nth_rw 1 [← one_mul (weightedVariation (W i) ν)]
      gcongr
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hA
    exact ⟨ν,hweak i i le_rfl ⟨hident,hnorm, fun _ => by simpa only [Nat.sub_self,pow_zero,mul_one] using hnorm⟩⟩
  · by_cases hj : j ≤ I
    · obtain ⟨σ,hσ⟩ := hstage i j hij (.inl hj) ν
      exact ⟨σ,hweak i j hij.le hσ⟩
    by_cases hi : I ≤ i
    · obtain ⟨σ,hσ⟩ := hstage i j hij (.inr hi) ν
      exact ⟨σ,hweak i j hij.le hσ⟩
    have hiI : i < I := lt_of_not_ge hi
    have hIj : I < j := lt_of_not_ge hj
    obtain ⟨ρ,hρ,hρ₁,hρ₀⟩ := hstage I j hIj (.inr le_rfl) ν
    obtain ⟨σ,hσ,hσ₁,hσ₀⟩ := hstage i I hiI (.inl le_rfl) ρ
    refine ⟨σ, signedTransfer_comp hl (hs₀ i) (hmono.monotone hiI.le)
      (hmono.monotone hIj.le) hρ hσ, ?_, ?_⟩
    · calc
        _ ≤ ENNReal.ofReal A * weightedVariation (W I) ρ := hσ₁
        _ ≤ ENNReal.ofReal A * (ENNReal.ofReal A * weightedVariation (W j) ν) := by
          gcongr
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hA₀, sq]
    · intro h0
      have hρmass : ρ Set.univ = 0 := (signedTransfer_mass hl hlt (hs₀ I) hρ).trans h0
      have hρ' := hρ₀ h0
      calc
        _ ≤ ENNReal.ofReal (A*Q^(I-i)) * weightedVariation (W I) ρ := hσ₀ hρmass
        _ ≤ ENNReal.ofReal (A*Q^(I-i)) *
            (ENNReal.ofReal (A*Q^(j-I)) * weightedVariation (W j) ν) := by gcongr
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hA₀ (hpow _)), ← pow_eq_decay hQ hij.le]
          have h : (j-I)+(I-i) = j-i := by omega
          congr 2
          rw [← h, pow_add]
          ring

end KPZ
