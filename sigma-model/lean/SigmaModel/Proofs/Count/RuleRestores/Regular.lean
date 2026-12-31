module

public import SigmaModel.Statements.Step.Assembly
public import SigmaModel.Statements.Step.RestoredDisk
public import SigmaModel.Statements.Step.DiskMajorants

/-! Regularity and recombination of the restored lists (L7005–L7033).
-/

public section

open scoped ENNReal

namespace SigmaModel.CountRuleRestore

/-- Sums of admitted smooth families; the amplitudes add. -/
theorem termFamily_isRegular_add {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r M : ℕ} {u s δ δ' : ℝ} {F F' : TermFamily ℂ n G} (h : F.IsRegular T r M u s δ)
    (h' : F'.IsRegular T r M u s δ') : (F + F').IsRegular T r M u s (δ + δ') where
  scale_pos := h.scale_pos
  supp o P X hF := by
    by_cases h0 : F o P X = 0
    · exact h'.supp o P X fun h1 => hF (by rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h0, h1,
        add_zero])
    · exact h.supp o P X h0
  isLocal o P X q q' hq := congrArg₂ (· + ·) (h.isLocal o P X hq) (h'.isLocal o P X hq)
  invariant o P X g q := congrArg₂ (· + ·) (h.invariant o P X g q) (h'.invariant o P X g q)
  smooth o P X q hq m A := (h.smooth o P X q hq m A).add (h'.smooth o P X q hq m A)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    obtain ⟨N', hN', hb'⟩ := h'.bound
    refine ⟨fun o P X => N o P X + N' o P X, fun o P X => ?_, fun o S => ?_⟩
    · obtain ⟨a, ha, hj⟩ := hN o P X
      obtain ⟨a', ha', hj'⟩ := hN' o P X
      refine ⟨fun m => a m + a' m, by rw [Finset.sum_add_distrib]; exact add_le_add ha ha',
        fun m hm q hq A hA => ?_⟩
      have hm' : (m : WithTop ℕ∞) ≤ r := by exact_mod_cast hm
      have e := iteratedFDeriv_add_apply ((h.smooth o P X q hq m A).of_le hm')
        ((h'.smooth o P X q hq m A).of_le hm')
      change ‖iteratedFDeriv ℝ m ((fun z => F o P X (rotateSpins A z q)) +
        fun z => F' o P X (rotateSpins A z q)) 0 _‖ ≤ _
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (hj m hm q hq A hA) (hj' m hm q hq A hA))
    · simp only [mul_add, Finset.sum_add_distrib]
      exact add_le_add (hb o S) (hb' o S)

theorem weightFamily_isRegular_add {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {M : ℕ} {u s κ κ' : ℝ} {F F' : WeightFamily ℂ n G} (h : F.IsRegular T M u s κ)
    (h' : F'.IsRegular T M u s κ') : (F + F').IsRegular T M u s (κ + κ') where
  scale_pos := h.scale_pos
  measurable P J := (h.measurable P J).add (h'.measurable P J)
  isLocal P J q q' hq := congrArg₂ (· + ·) (h.isLocal P J hq) (h'.isLocal P J hq)
  active P J q hF := by
    by_cases h0 : F P J q = 0
    · exact h'.active P J q fun h1 => hF (by
        change F P J q + F' P J q = 0
        rw [h0, h1, add_zero])
    · exact h.active P J q h0
  invariant P J g q := congrArg₂ (· + ·) (h.invariant P J g q) (h'.invariant P J g q)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    obtain ⟨N', hN', hb'⟩ := h'.bound
    refine ⟨fun P J => N P J + N' P J, fun P J q =>
      (norm_add_le _ _).trans (add_le_add (hN P J q) (hN' P J q)), fun x S hS => ?_⟩
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hb x S hS) (hb' x S hS)

theorem bulkPart_isRegular_of_vol {n : ℕ} {D : BulkPart ℂ n} {sym : Finset (Bool × Bool × Bool)}
    {r M : ℕ} {u s δ κ : ℝ} (h : D.IsRegular sym r M u s δ κ) (v : ℂ) :
    (⟨v, D.smooth, D.cover⟩ : BulkPart ℂ n).IsRegular sym r M u s δ κ :=
  ⟨h.smooth, h.cover, h.translate, h.square, h.affine⟩

theorem termFamily_zero_isRegular {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    {r M : ℕ} (hM : 0 < M) (u s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : TermFamily ℂ n G).IsRegular T r M u s δ where
  scale_pos := hM
  supp _ _ _ h := absurd rfl h
  isLocal _ _ _ _ _ _ := rfl
  invariant _ _ _ _ _ := rfl
  smooth _ _ _ _ _ m _ := by
    change ContDiffAt ℝ _ (fun _ => (0 : ℂ)) _
    exact contDiffAt_const
  bound := ⟨fun _ _ _ => 0, fun _ _ _ => ⟨fun _ => 0, by simp, fun m _ q _ A _ => by
    change ‖iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => (0 : ℂ)) 0 _‖ ≤ 0
    rw [show (fun _ : Fin m → ℝ => (0 : ℂ)) = 0 from rfl, iteratedFDeriv_zero]
    simp⟩, fun _ _ => by simpa using hδ⟩

theorem weightFamily_isRegular_zero {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    {M : ℕ} (hM : 0 < M) (u s : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (0 : WeightFamily ℂ n G).IsRegular T M u s κ where
  scale_pos := hM
  measurable _ _ := measurable_const
  isLocal _ _ _ _ _ := rfl
  active _ _ _ h := absurd rfl h
  invariant _ _ _ _ := rfl
  bound := ⟨fun _ _ => 0, fun _ _ _ => by simp, fun _ _ _ => by simpa using hκ⟩

theorem splitRestoredTerms_jet {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G) (w : ℝ)
    {F : TermFamily ℂ n G} {M m r : ℕ} {u s δ : ℝ} (hm : m ≤ r)
    (hF : ∀ small : Bool, (splitRestoredTerms T w small F).IsRegular T r M u s δ)
    {o : G} {P : Finset G} {E : Finset (EdgeOf G)} {q : Config G n}
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) (A : Fin m → G → Skew n) :
    iteratedFDeriv ℝ m (fun t => F o P E (rotateSpins A t q)) 0 (fun j => Pi.single j 1) =
      iteratedFDeriv ℝ m (fun t => splitRestoredTerms T w true F o P E (rotateSpins A t q)) 0
        (fun j => Pi.single j 1) +
      iteratedFDeriv ℝ m (fun t => splitRestoredTerms T w false F o P E (rotateSpins A t q)) 0
        (fun j => Pi.single j 1) := by
  have hm' : (m : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hm
  have h := iteratedFDeriv_add_apply (((hF true).smooth o P E q hq m A).of_le hm')
    (((hF false).smooth o P E q hq m A).of_le hm')
  rw [← add_apply, ← h]
  congr 2
  funext t
  exact (congrFun (congrFun (congrFun (congrFun (splitRestoredTerms_add T w F) o) P) E) _).symm

end SigmaModel.CountRuleRestore
