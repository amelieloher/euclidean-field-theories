module

public import SigmaModel.Proofs.Tilt.LargeComponents.Steps
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The probability that a site lies in a failure patch

Support for `TiltProjectedCoupling` (P2:L5634–5636): the failed labels are prescribed one at a
time, so the probability that a site lies in a failure patch is the failure factor of one label,
up to the number of labels which touch the site and the entropy error.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open SigmaModel.TiltLargeComponents
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The sites of one step which lie in a patch of a failed label. -/
@[expose] def inPatch (D : Chain s hs) (l : Fin s.J) (z : StepDraw D l)
    (y : (s.grid hs true l).Y) : Prop :=
  letI := (D.steps true l).order
  ∃ j ∈ drawFailures (D.steps true l).data z, y ∈ ((D.steps true l).data.rules j).patch

theorem inPatch_subset (l : Fin s.J) (y : (s.grid hs true l).Y) :
    {ω : DescentSample D | inPatch D l (ω.2 l) y} ⊆
      ⋃ B ∈ exSets D l y 0, failsAt D l B := by
  classical
  rintro ω ⟨j, hj, hy⟩
  let := (D.steps true l).order
  simp only [Set.mem_iUnion]
  refine ⟨{j}, ?_, ?_⟩
  · unfold exSets connectedTouching
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, j,
      Finset.mem_singleton_self j, hy⟩, Finset.card_singleton j⟩
    refine ⟨Finset.singleton_nonempty j, fun a ha b hb => ?_⟩
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
  · change {j} ⊆ drawFailures (D.steps true l).data (ω.2 l)
    exact Finset.singleton_subset_iff.mpr hj

/-- The sum over the anchors of the probabilities that the site at a given offset lies in a
failure patch. -/
theorem sum_inPatch_le {r : Cal.Rules} (hD : r.ChainInput D) {C' : ℝ} {P' : ℕ}
    (hExc : CountBounds r C' P') (hsL : 0 < s.L) (l : Fin s.J) (Mmax : ℕ)
    (hM : Nat.ceil (C'*(1+Real.log (D.b l.val))^P') ≤ Mmax) (a : Site 0 0)
    (G : Finset (s.LevelSite true (Fin.last s.J))) (Q : G → Measure (DescentSample D))
    [∀ x, IsFiniteMeasure (Q x)] (c ε KL : ℝ) (k : Fin (s.J+1)) (hl : k ≤ l.castSucc)
    (π : G → Measure (RecordsFrom D k × RecordsFrom D k))
    (hfail : ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
      ∀ (prescr : A → ∀ t : {t : Fin s.J // k ≤ t.castSucc},
          Finset (s.grid hs true t.val).TestLabel)
        (N : {t : Fin s.J // k ≤ t.castSucc} → ℕ) (d : ℕ) (p : A → G),
        (∀ x t, (prescr x t).card = N t) →
        (∀ x, (Finset.univ.filter fun y : A =>
          x ≠ y ∧ ∃ t, (prescr x t ∩ prescr y t).Nonempty).card ≤ d) →
        Function.Injective p →
        (∑ x, (π (p x)).real {z | ∀ t, prescr x t ⊆
            recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)}) /
            Fintype.card A ≤
          Real.exp (-c * ∑ t, D.b t.val.val*N t) +
            2^(∑ t, N t)*Real.sqrt ((1+(d : ℝ))*KL / Fintype.card A))
    (hev : ∀ (x : G) (B : Finset (s.grid hs true l).TestLabel),
      π x {z | ∀ t : {t : Fin s.J // k ≤ t.castSucc},
          Function.update (β := fun t => Finset (s.grid hs true t).TestLabel)
            (fun _ => ∅) l B t.val ⊆
          recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)} =
        Q x (failsAt D l B))
    (hKL0 : 0 ≤ KL) (hε : 0 ≤ ε) (hKL : KL ≤ ε * G.card) :
    ∑ x : G, Q x {ω | inPatch D l (ω.2 l) (placed s.L (s.J - l.succ.val) x.val a)} ≤
      ENNReal.ofReal
        (((2*(Nat.ceil (C'*(1+Real.log (D.b l.val))^P'))^2 : ℕ) : ℝ) *
          ((G.card : ℝ) * (Real.exp (-c * D.b l.val) +
            2 * Real.sqrt ((1+(((4*Mmax+1)^2 : ℕ) : ℝ))*ε)))) := by
  have hGtype : Fintype.card G = G.card := Fintype.card_coe G
  have h1 : ∀ x : G,
      Q x {ω | inPatch D l (ω.2 l) (placed s.L (s.J - l.succ.val) x.val a)} ≤
        ∑ B ∈ exSets D l (placed s.L (s.J - l.succ.val) x.val a) 0, Q x (failsAt D l B) :=
    fun x => (measure_mono (inPatch_subset l _)).trans (measure_biUnion_finset_le _ _)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  have h := anchor_sum hD hExc hsL l 0 Mmax hM a G Q
    ((G.card : ℝ) * (Real.exp (-c * D.b l.val) +
      2 * Real.sqrt ((1+(((4*Mmax+1)^2 : ℕ) : ℝ))*ε))) fun G' B hB hdeg => by
    have e : (2*(Mmax*(0+1) + Mmax*(0+1))+1)^2 = (4*Mmax+1)^2 := by ring
    rw [e] at hdeg
    have h := family_bound (fun t => D.b t.val) c ε KL k l hl 0 _ π Q hfail hev hKL0 hε
      (by rwa [hGtype]) G' B hB hdeg
    rwa [hGtype, Nat.cast_zero, zero_add, mul_one, zero_add, pow_one] at h
  rwa [zero_add, pow_one] at h

/-- The number of labels and the failure factor of one label are small against every power of
the noise scale. -/
theorem count_mul_exp_le (C' : ℝ) (hC' : 1 ≤ C') (P' : ℕ) (c : ℝ) (hc : 0 < c) (p : ℝ)
    (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, 1 ≤ b →
      ((2*(Nat.ceil (C'*(1+Real.log b)^P'))^2 : ℕ) : ℝ) * Real.exp (-c * b) ≤
        K * ((Real.sqrt b)⁻¹) ^ (3*p) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈2*p⌉₊ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2*P' + m := ⟨_, rfl⟩
  have hC0 : 0 ≤ C' := by linarith
  refine ⟨2*(C'+1)^2 * (Real.exp c * ((n:ℝ)/c)^n), by positivity, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 + b := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  have hlogb : 1 + Real.log b ≤ y := by
    have := Real.log_le_sub_one_of_pos hb0
    linarith
  have hceil : (Nat.ceil (C'*(1+Real.log b)^P') : ℝ) ≤ (C'+1) * y^P' := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ C'*(1+Real.log b)^P' by
      exact mul_nonneg hC0 (pow_nonneg (by linarith) _))).le
    have h2 : C'*(1+Real.log b)^P' ≤ C' * y^P' :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogb _) hC0
    have h3 : (1:ℝ) ≤ y^P' := one_le_pow₀ hy1
    nlinarith
  have hexp : y^n * Real.exp (-c * b) ≤ Real.exp c * ((n:ℝ)/c)^n := by
    have hn0 : 0 < n := by
      have : 0 < m := by rw [hm]; exact Nat.ceil_pos.mpr (by linarith)
      omega
    have hnR : (0:ℝ) < n := by exact_mod_cast hn0
    have h1 : c*y/n ≤ Real.exp (c*y/n) := by
      have := Real.add_one_le_exp (c*y/n)
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 n
    rw [← Real.exp_nat_mul, show (n:ℝ) * (c*y/n) = c*y by field_simp] at h2
    have h3 : y^n ≤ ((n:ℝ)/c)^n * Real.exp (c*y) := by
      have e : y^n = ((n:ℝ)/c)^n * (c*y/n)^n := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, show c*y + -c*b = c by rw [hy]; ring, mul_comm]
  have hpow : ((y:ℝ)^m)⁻¹ ≤ ((Real.sqrt b)⁻¹) ^ (3*p) := by
    have e : ((Real.sqrt b)⁻¹) ^ (3*p) = (b ^ (3*p/2))⁻¹ := by
      rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hb0.le]
      ring_nf
    rw [e]
    refine inv_anti₀ (Real.rpow_pos_of_pos hb0 _) ?_
    have hmp : 3*p/2 ≤ (m:ℝ) := by
      have := Nat.le_ceil (2*p)
      rw [← hm] at this
      linarith
    calc b ^ (3*p/2) ≤ b ^ (m:ℝ) := Real.rpow_le_rpow_of_exponent_le hb hmp
      _ = b^m := Real.rpow_natCast b m
      _ ≤ y^m := pow_le_pow_left₀ hb0.le (by linarith) m
  have hM2 : ((2*(Nat.ceil (C'*(1+Real.log b)^P'))^2 : ℕ) : ℝ) ≤ 2*(C'+1)^2 * y^(2*P') := by
    push_cast
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 2
    rw [mul_pow, ← pow_mul, mul_comm P' 2] at h
    linarith
  refine (mul_le_mul_of_nonneg_right hM2 (Real.exp_nonneg _)).trans ?_
  have hym : (0:ℝ) < y^m := pow_pos hy0 _
  have e : 2*(C'+1)^2 * y^(2*P') * Real.exp (-c*b) =
      2*(C'+1)^2 * (y^n * Real.exp (-c*b)) * (y^m)⁻¹ := by
    rw [hn, pow_add]
    field_simp
  rw [e]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hpow
    (inv_nonneg.mpr hym.le) (by positivity)

end SigmaModel.TiltProjectedCoupling
