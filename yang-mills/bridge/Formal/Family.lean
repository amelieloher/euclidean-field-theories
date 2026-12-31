import Plateau
import Prescribed
import Descent

/-!
Numerical and quantifier aspects of the fixed-stage Wilson construction.
The law, kernel, stage index, penalty and physical side lengths use the native
types. We separate this small import from the full existence proof in Ready.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Lattice RG RG.Supply RG.Shoot
open scoped Topology

variable {G : Gauge}

/-- Once the stage data are chosen the first ratio can be any sufficiently
large odd integer. Future ratios may have to be much larger still. -/
theorem arbitrary_first (p : Sheet G) (hG : G.Simple) :
    ∃ B : ℕ, ∀ L : Side, B ≤ L.val → Odd L.val →
      ∃ w : Rolls p, w.L p.first = L := by
  choose need good using fun i => Rolls.eventually_large p hG i
  let bound (j : ℕ) := (Finset.range (j+1)).sup need
  have large (j : ℕ) : need j ≤ bound j := Finset.le_sup (Finset.mem_range.mpr (by omega))
  have mono : Monotone bound := fun _ _ h =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  refine ⟨bound p.first, fun L hL hodd => ?_⟩
  let f (i : ℕ) : Side := if i ≤ p.first then L else ⟨2*(bound i + L.val)+1, by omega⟩
  have hf (i : ℕ) : Large p i (f i) := by
    apply good
    · by_cases hi : i ≤ p.first
      · rw [show f i = L by simp [f, hi]]
        exact (large i).trans ((mono hi).trans hL)
      · simp only [f, if_neg hi]
        have := large i
        change need i ≤ 2*(bound i + L.val)+1
        omega
    · by_cases hi : i ≤ p.first
      · simpa only [f, if_pos hi] using hodd
      · simp only [f, if_neg hi]
        exact ⟨_,rfl⟩
  have grow : Monotone fun i => (f i).val := by
    intro i j h
    have := mono h
    simp only [f]
    split <;> split
    · exact le_rfl
    · change L.val ≤ 2*(bound j + L.val)+1
      omega
    · omega
    · change 2*(bound i + L.val)+1 ≤ 2*(bound j + L.val)+1
      omega
  exact ⟨⟨f, hf, grow⟩, by change f p.first = L; simp [f]⟩

/-- All schedules here have the same kernel and stage profile. They need
only agree on the block ratios and stage indices through their stated depths.
The recipe is supplied at every top and every period of each schedule. -/
structure PrefixFamily (p : Sheet G) (L : Side) where
  bar : ℝ
  bar_gt : 1 < bar
  M : ℕ
  levels : ℕ → Levels G
  R : ∀ n, Recipe (levels n)
  ready n : ∀ N v, (R n).Issues N v
  paid n : Drifting (levels n)
  periods n v : ((levels n).S.period v).val = 4*(M+v+1)
  kernel n : (levels n).clock.kernel = p.kernel
  stage n : (levels n).clock.stage = p.profile
  index n i : i ≤ n → (levels n).clock.J i = p.first
  block n i : i < n → (levels n).S.block i = L
  scale n i : i ≤ n → (levels n).S.scale i = (i:ℝ)*Real.log L.val
  hat n i : i ≤ n → H (levels n) i = bar + i*(G.slopeConstant*Real.log L.val)
  large : Large p p.first L

variable {p : Sheet G} {w : Rolls p} {T : Protection w} {W : Delays T} {b : Bar W}

/-- Apply the producer only after lengthening the wait. -/
theorem prefix_family_with (B : Wait b) (M : ℕ) (hM : Prefixes B M)
    (get : ∀ B' : Wait b, B.readyHere ≤ B'.readyHere → B.window ≤ B'.window →
        B.minLength ≤ B'.minLength → ∀ a : Levels G, Paid B' a → AsDivisors a.S →
          ∃ R : Recipe a, ∀ N v, R.Issues N v) :
    ∃ F : PrefixFamily p (w.L p.first), F.bar = b.value ∧ F.M = M ∧
      ∀ n, ∃ U : Wait b, Paid U (F.levels n) := by
  unfold Prefixes at hM
  choose U a h using hM
  have can (n : ℕ) : ∃ R : Recipe (a n), ∀ N v, R.Issues N v := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := h n
    exact get (U n) h₁ h₂.le h₃.le _ h₄ h₅
  choose R ready using can
  have hx (n : ℕ) : Paid (U n) (a n) := (h n).2.2.2.1
  refine ⟨⟨b.value, b.good, M, a, R, ready,
      fun n => Drifting.pay (hx n), fun n => (h n).2.2.2.2.2.1,
      fun n => (hx n).kernel, fun n => (hx n).stage,
      fun n i hi => ((h n).2.2.2.2.2.2.1 i hi).1,
      fun n => (h n).2.2.2.2.2.2.2,
      fun n i hi => ((h n).2.2.2.2.2.2.1 i hi).2.1,
      ?_, w.large _⟩,rfl,rfl,fun n => ⟨_,hx n⟩⟩
  intro n i hi
  unfold H
  rw [((h n).2.2.2.2.2.2.1 i hi).2.2]
  ring

theorem prefix_family_paid (hG : G.Simple) (B : Wait b)
    (get : ∀ B' : Wait b, B.readyHere ≤ B'.readyHere → B.window ≤ B'.window →
        B.minLength ≤ B'.minLength → ∀ a : Levels G, Paid B' a → AsDivisors a.S →
          ∃ R : Recipe a, ∀ N v, R.Issues N v) :
    ∃ F : PrefixFamily p (w.L p.first), ∀ n i,
      W.betaEntry ((F.levels n).clock.J (i+1)) ≤ H (F.levels n) i := by
  obtain ⟨M, hM⟩ := fixed_prefix hG B
  obtain ⟨F,_,_,hp⟩ := prefix_family_with B M hM get
  exact ⟨F,fun n i => (hp n).choose_spec.pays i⟩

theorem prefix_family (hG : G.Simple) (B : Wait b)
    (get : ∀ B' : Wait b, B.readyHere ≤ B'.readyHere → B.window ≤ B'.window →
        B.minLength ≤ B'.minLength → ∀ a : Levels G, Paid B' a → AsDivisors a.S →
          ∃ R : Recipe a, ∀ N v, R.Issues N v) :
    Nonempty (PrefixFamily p (w.L p.first)) := by
  obtain ⟨F,_⟩ := prefix_family_paid hG B get
  exact ⟨F⟩

namespace PrefixFamily

variable {L : Side} (F : PrefixFamily p L)

theorem side (n i v : ℕ) (hi : i ≤ n) :
    ((F.levels n).S.side i v).val = 4*(F.M+v+1)*L.val^i := by
  have hd : ((F.levels n).S.denominator i).val = L.val^i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Schedule.denominator, PNat.mul_coe, F.block n i hi, ih (by omega), pow_succ]
  rw [Schedule.side, PNat.mul_coe, hd, F.periods]

theorem params (n i : ℕ) (hi : i ≤ n) :
    (F.levels n).params i = p.profile p.first := by
  unfold Levels.params Calendar.params
  rw [F.index n i hi, F.stage]

theorem exact_charge (n i : ℕ) (hi : i ≤ n) :
    charge (F.levels n) i = i * (p.profile p.first).drift := by
  induction i with
  | zero => simp [charge]
  | succ i ih =>
    rw [charge, ih (by omega), F.params n (i+1) hi, Nat.cast_succ, add_mul, one_mul]

theorem drift (n i : ℕ) (hi : i < n) :
    ((F.levels n).params (i+1)).drift ≤ G.slopeConstant*Real.log L.val/4 := by
  have h := step_pos (F.levels n) i
  rw [F.block n i hi] at h
  have hd := (div_le_iff₀ h).mp (F.large.kick le_rfl)
  rw [F.params n (i+1) hi]
  linarith

end PrefixFamily

#print axioms arbitrary_first
#print axioms prefix_family
#print axioms prefix_family_with
#print axioms prefix_family_paid

end YM.HS
