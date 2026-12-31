module

public import SigmaModel.Statements.Count.Contract

/-! # Jet tests for CountContract (L6953–L6957, L7034–L7040)
Read the infimum over real majorants as a sum of independent scalar tests.
Empty test sets are allowed by the fixed statement. -/

@[expose] public section

open scoped ENNReal

namespace SigmaModel.CountContractReadout

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The configurations and directions allowed in a jet test. -/
def JetTest (T : Periods G) (u : ℝ) (o : G) (E : Finset (EdgeOf G)) (m : ℕ) :=
  {p : Config G n × (Fin m → G → Skew n) //
    (∀ e ∈ E, ‖T.diff p.1 e‖ < 4 * u) ∧
    ∀ j x v, ‖Matrix.toEuclideanLin (p.2 j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖}

/-- The scalar tested derivative. -/
noncomputable def jetValue {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)} {m : ℕ}
    (f : Config G n → ℂ) (y : JetTest (n := n) T u o E m) : ℂ :=
  iteratedFDeriv ℝ m (fun z => f (rotateSpins y.val.2 z y.val.1)) 0
    (fun j => Pi.single j 1)

/-- A test with a zero alternative. If any derivative order has an empty test set,
the infimum of finite majorants is zero, so we mask the whole key. -/
noncomputable def jetRead (T : Periods G) (r : ℕ) (u : ℝ) (o : G) (E : Finset (EdgeOf G))
    (f : Config G n → ℂ) (m : Fin (r + 1)) (y : Option (JetTest (n := n) T u o E m.val)) : ℂ :=
  open Classical in
  if ∀ j : Fin (r + 1), Nonempty (JetTest (n := n) T u o E j.val) then
    y.elim 0 (jetValue f)
  else 0

private theorem jetValue_le {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {r : ℕ} {f : Config G n → ℂ} (a : ℕ → ℝ)
    (h : ∀ m ≤ r, ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ A : Fin m → G → Skew n,
        (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z q)) 0
          (fun j => Pi.single j 1)‖ ≤ a m)
    (m : Fin (r + 1)) (y : JetTest (n := n) T u o E m.val) : ‖jetValue f y‖ ≤ a m.val :=
  h m.val (Nat.le_of_lt_succ m.isLt) y.val.1 y.property.1 y.val.2 y.property.2

theorem jetRead_sum_le_jet (T : Periods G) (r : ℕ) (u : ℝ) (o : G)
    (E : Finset (EdgeOf G)) (f : Config G n → ℂ) :
    (∑ m : Fin (r + 1), ⨆ y, ‖jetRead T r u o E f m y‖ₑ) ≤
      CountRemainder.jet T r u o E f := by
  classical
  apply le_iInf
  intro N
  obtain ⟨a, ha, hb⟩ := N.property
  by_cases h : ∀ j : Fin (r + 1), Nonempty (JetTest (n := n) T u o E j.val)
  · have hn (m : Fin (r + 1)) : 0 ≤ a m.val :=
      (norm_nonneg _).trans (jetValue_le a hb m (Classical.choice (h m)))
    calc
      _ ≤ ∑ m : Fin (r + 1), ENNReal.ofReal (a m.val) := by
        apply Finset.sum_le_sum
        intro m _
        apply iSup_le
        intro y
        cases y with
        | none => simp [jetRead, h]
        | some y =>
          rw [jetRead, ite_eq_left h, Option.elim_some, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (jetValue_le a hb m y)
      _ = ENNReal.ofReal (∑ m : Fin (r + 1), a m.val) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ => hn m]
      _ ≤ ENNReal.ofReal N.val := by
        rw [Fin.sum_univ_eq_sum_range]
        exact ENNReal.ofReal_le_ofReal ha
  · simp [jetRead, h]

private theorem jet_eq_zero_of_missing {T : Periods G} {r : ℕ} {u : ℝ} {o : G}
    {E : Finset (EdgeOf G)} {f : Config G n → ℂ}
    (hfin : CountRemainder.jet T r u o E f < ∞)
    (h : ¬ ∀ m : Fin (r + 1), Nonempty (JetTest (n := n) T u o E m.val)) :
    CountRemainder.jet T r u o E f = 0 := by
  classical
  obtain ⟨N, _⟩ := iInf_lt_iff.mp hfin
  obtain ⟨a, _, ha⟩ := N.property
  push Not at h
  obtain ⟨j, hj⟩ := h
  let b : ℕ → ℝ := Function.update a j.val (a j.val - ∑ m ∈ Finset.range (r + 1), a m)
  have hs : ∑ m ∈ Finset.range (r + 1), b m = 0 := by
    have hmem : j.val ∈ Finset.range (r + 1) := Finset.mem_range.mpr j.isLt
    rw [← Finset.sum_erase_add _ _ hmem]
    have he : ∑ m ∈ (Finset.range (r + 1)).erase j.val, b m =
        ∑ m ∈ (Finset.range (r + 1)).erase j.val, a m := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [b, (Finset.mem_erase.mp hm).1]
    rw [he, show b j.val = a j.val - ∑ m ∈ Finset.range (r + 1), a m by simp [b]]
    rw [← Finset.sum_erase_add _ a hmem]
    ring
  have hb : T.JetLe r u o E f 0 := by
    refine ⟨b, hs.le, ?_⟩
    intro m hm q hq A hA
    by_cases hmj : m = j.val
    · subst m
      exact (hj.false ⟨(q, A), hq, hA⟩).elim
    · simpa [b, hmj] using ha m hm q hq A hA
  exact le_antisymm ((iInf_le _ (⟨0, hb⟩ : {N : ℝ // T.JetLe r u o E f N})).trans
    (by simp)) bot_le

theorem jet_le_jetRead_sum (T : Periods G) (r : ℕ) (u : ℝ) (o : G)
    (E : Finset (EdgeOf G)) (f : Config G n → ℂ)
    (hfin : CountRemainder.jet T r u o E f < ∞) :
    CountRemainder.jet T r u o E f ≤
      ∑ m : Fin (r + 1), ⨆ y, ‖jetRead T r u o E f m y‖ₑ := by
  classical
  by_cases h : ∀ j : Fin (r + 1), Nonempty (JetTest (n := n) T u o E j.val)
  · let S (m : Fin (r + 1)) := ⨆ y, ‖jetRead T r u o E f m y‖ₑ
    have hS (m : Fin (r + 1)) : S m < ∞ :=
      ((Finset.single_le_sum (f := S) (fun _ _ => bot_le) (Finset.mem_univ m)).trans
        (jetRead_sum_le_jet T r u o E f)).trans_lt hfin
    let a (m : ℕ) := if hm : m < r + 1 then (S ⟨m, hm⟩).toReal else 0
    have ha : T.JetLe r u o E f (∑ m : Fin (r + 1), (S m).toReal) := by
      refine ⟨a, ?_, ?_⟩
      · rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_le_sum fun m _ => by simp [a, Nat.le_of_lt_succ m.isLt]
      · intro m hm q hq A hA
        have hm' : m < r + 1 := Nat.lt_succ_of_le hm
        let y : JetTest (n := n) T u o E m := ⟨(q, A), hq, hA⟩
        have hv : ‖jetValue f y‖ₑ ≤ S ⟨m, hm'⟩ := by
          have hv := le_iSup (fun y => ‖jetRead T r u o E f ⟨m, hm'⟩ y‖ₑ) (some y)
          simpa [jetRead, h, S] using hv
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal (hS ⟨m, hm'⟩).ne] at hv
        simpa [a, hm, jetValue, y] using
          (ENNReal.ofReal_le_ofReal_iff (by exact ENNReal.toReal_nonneg)).mp hv
    refine (iInf_le _ (⟨_, ha⟩ : {N : ℝ // T.JetLe r u o E f N})).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_toReal (hS m).ne
  · rw [jet_eq_zero_of_missing hfin h]
    exact bot_le

private theorem jetValue_sub {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {m : ℕ} (f g : Config G n → ℂ) (y : JetTest (n := n) T u o E m)
    (hf : ContDiffAt ℝ m (fun z => f (rotateSpins y.val.2 z y.val.1)) 0)
    (hg : ContDiffAt ℝ m (fun z => g (rotateSpins y.val.2 z y.val.1)) 0) :
    jetValue (f - g) y = jetValue f y - jetValue g y := by
  unfold jetValue
  have he := iteratedFDeriv_sub_apply hf hg
  change iteratedFDeriv ℝ m ((fun z => f (rotateSpins y.val.2 z y.val.1)) -
    (fun z => g (rotateSpins y.val.2 z y.val.1))) 0 _ = _
  rw [he]
  rfl

theorem jetRead_sub {T : Periods G} {r : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    (f g : Config G n → ℂ)
    (hf : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0)
    (hg : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => g (rotateSpins A z q)) 0)
    (m : Fin (r + 1)) (y : Option (JetTest (n := n) T u o E m.val)) :
    jetRead T r u o E (f - g) m y = jetRead T r u o E f m y - jetRead T r u o E g m y := by
  classical
  by_cases h : ∀ j : Fin (r + 1), Nonempty (JetTest (n := n) T u o E j.val)
  · cases y with
    | none => simp [jetRead, h]
    | some y =>
      simp only [jetRead, ite_eq_left h, Option.elim_some]
      have hm : (m.val : WithTop ℕ∞) ≤ r := by exact_mod_cast Nat.le_of_lt_succ m.isLt
      exact jetValue_sub f g y ((hf _ y.property.1 _ _).of_le hm)
        ((hg _ y.property.1 _ _).of_le hm)
  · simp [jetRead, h]

theorem jet_sub_finite {T : Periods G} {r : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    (f g : Config G n → ℂ)
    (hf : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0)
    (hg : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => g (rotateSpins A z q)) 0)
    (hff : CountRemainder.jet T r u o E f < ∞)
    (hgf : CountRemainder.jet T r u o E g < ∞) :
    CountRemainder.jet T r u o E (f - g) < ∞ := by
  obtain ⟨N, _⟩ := iInf_lt_iff.mp hff
  obtain ⟨M, _⟩ := iInf_lt_iff.mp hgf
  obtain ⟨a, ha, hfa⟩ := N.property
  obtain ⟨b, hb, hgb⟩ := M.property
  have hsub : T.JetLe r u o E (f - g) (N.val + M.val) := by
    refine ⟨fun m => a m + b m, ?_, ?_⟩
    · rw [Finset.sum_add_distrib]
      exact add_le_add ha hb
    · intro m hm q hq A hA
      let y : JetTest (n := n) T u o E m := ⟨(q, A), hq, hA⟩
      have hm' : (m : WithTop ℕ∞) ≤ r := by exact_mod_cast hm
      change ‖jetValue (f - g) y‖ ≤ a m + b m
      rw [jetValue_sub f g y ((hf q hq m A).of_le hm') ((hg q hq m A).of_le hm')]
      exact (norm_sub_le _ _).trans (add_le_add (hfa m hm q hq A hA) (hgb m hm q hq A hA))
  exact (iInf_le _ (⟨_, hsub⟩ : {N : ℝ // T.JetLe r u o E (f - g) N})).trans_lt
    ENNReal.ofReal_lt_top

end SigmaModel.CountContractReadout

