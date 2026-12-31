module

public import YMFlow.M2.Proofs.Curls.Norm
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc01

/-!
# l.curls, several slots: the majorants of the slot operators are bounded; good chains

`liftM TM s t` (an operator in the slot `s` centred at `t ≠ s`) is bounded when `TM` satisfies the
weighted one-slot estimate; so are the boundary in a slot (`bdSM`), the sum over the slot `0` (`S1M`)
and the insertion `insM`. A chain is `Good` if it is translation invariant with a finite weighted norm;
good chains have summable slices, and the operators keep them good.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-! ## The weight of one slot is admissible -/

theorem pdist_box {x z : Pt ℤ} (h : InBox x z) (w : Pt ℤ) :
    pdist x w ≤ max (pdist z w) (pdist 0 w) := by
  refine (Lib.LatticeSym.pdist_le_iff _ _ _).2 fun i => ?_
  have h1 := Lib.LatticeSym.natAbs_le_pdist z w i
  have h2 := Lib.LatticeSym.natAbs_le_pdist 0 w i
  have h3 := h i
  simp only [Pi.zero_apply] at h2
  omega

theorem pdist_step (x w : Pt ℤ) (β : Dir) : pdist x w ≤ pdist (x - unit β) w + 1 := by
  refine (Lib.LatticeSym.pdist_le_iff _ _ _).2 fun i => ?_
  have h1 := Lib.LatticeSym.natAbs_le_pdist (x - unit β) w i
  simp only [Pi.sub_apply, Lib.Misc.unit_apply] at h1
  split_ifs at h1 <;> omega

theorem dm_congr {n : ℕ} {cs cs' : Fin n → Cell} (h : ∀ a, (cs a).1 = (cs' a).1) : dm cs = dm cs' := by
  simp only [dm, h]

theorem adm_slot {n : ℕ} {cs : Fin n → Cell} {s t : Fin n} (hst : s ≠ t) (ht : (cs t).1 = 0) :
    Adm (fun x => dm (Function.update cs s ((x, ∅) : Cell))) := by
  have hts : t ≠ s := Ne.symm hst
  have hB : ∀ (x : Pt ℤ) a, (Function.update cs s ((x, ∅) : Cell) a).1 = if a = s then x else (cs a).1 := by
    intro x a; by_cases h : a = s
    · subst h; simp
    · simp [h]
  have hD : ∀ y : Pt ℤ, (∀ b, b ≠ s → pdist y (cs b).1 ≤ dm (Function.update cs s ((y, ∅) : Cell))) ∧
      (∀ a b, a ≠ s → b ≠ s → pdist (cs a).1 (cs b).1 ≤ dm (Function.update cs s ((y, ∅) : Cell))) := by
    intro y
    refine ⟨fun b hb => ?_, fun a b ha hb => ?_⟩
    · have := le_dm (Function.update cs s ((y, ∅) : Cell)) s b
      simpa [hB, hb] using this
    · have := le_dm (Function.update cs s ((y, ∅) : Cell)) a b
      simpa [hB, ha, hb] using this
  have hgen : ∀ y y' : Pt ℤ, ∀ k : ℕ, (∀ b, b ≠ s → pdist y (cs b).1 ≤
      dm (Function.update cs s ((y', ∅) : Cell)) + k) →
      dm (Function.update cs s ((y, ∅) : Cell)) ≤ dm (Function.update cs s ((y', ∅) : Cell)) + k := by
    intro y y' k hk
    refine dm_le_iff.2 fun a b => ?_
    rw [hB, hB]
    by_cases ha : a = s <;> by_cases hb : b = s
    · simp [ha, hb, Lib.LatticeSym.pdist_self']
    · simp only [if_pos ha, if_neg hb]; exact hk b hb
    · simp only [if_neg ha, if_pos hb]; rw [Lib.LatticeSym.pdist_comm']; exact hk a ha
    · simp only [if_neg ha, if_neg hb]; have := (hD y').2 a b ha hb; omega
  refine ⟨fun x z hxz => ?_, fun z a => ?_, fun x β => ?_⟩
  · have := hgen x z 0 fun b hb => by
      have h1 := pdist_box hxz (cs b).1
      have h2 := (hD z).1 b hb
      have h3 := (hD z).1 t hts
      have h4 := (hD z).2 t b hts hb
      rw [ht] at h3 h4
      omega
    simpa using this
  · have h1 := Lib.LatticeSym.natAbs_le_pdist z 0 a
    have h2 := (hD z).1 t hts
    rw [ht] at h2
    simp only [Pi.zero_apply, sub_zero] at h1
    omega
  · exact hgen x (x - unit β) 1 fun b hb => by
      have h1 := pdist_step x (cs b).1 β
      have h2 := (hD (x - unit β)).1 b hb
      omega

/-! ## The majorants of the slot operators -/

/-- The majorant of `lift T s t`. -/
def liftM {n : ℕ} (TM : EC → EC) (s t : Fin n) (f : En n) : En n := fun cs =>
  TM (fun c => f (Function.update cs s (shiftC (cs t).1 c))) (shiftC (-(cs t).1) (cs s))

/-- The majorant of `bdS s`. -/
def bdSM {n : ℕ} (s : Fin n) (f : En n) : En n := fun cs => bdM (fun c => f (Function.update cs s c)) (cs s)

/-- The majorant of `S1`. -/
def S1M {n : ℕ} (f : En (n + 1)) : En n := fun cs => ∑' x : Pt ℤ, f (Fin.cons (x, ∅) cs)

/-- The majorant of `ins`. -/
def insM {n : ℕ} (f : En (n + 1)) : En (n + 2) := fun cs =>
  if cs 0 = ((cs (Fin.last (n + 1))).1, ∅) then f (Fin.tail cs) else 0

theorem shiftC_zero (c : Cell) : shiftC 0 c = c := by simp [shiftC]

theorem liftM_ok {n : ℕ} {TM : EC → EC} (hmono : Monotone TM) (hW : WB TM) {s t : Fin n} (hst : s ≠ t) :
    MOk (liftM TM s t) := by
  refine ⟨fun f g hfg cs => hmono (fun c => hfg _) _, fun f hf z cs => ?_, fun ν hν => ?_⟩
  · simp only [liftM]
    have h1 : (tau z cs t).1 = (cs t).1 + z := rfl
    have h2 : shiftC (-(tau z cs t).1) (tau z cs s) = shiftC (-(cs t).1) (cs s) := by
      simp [tau, shiftC]
    rw [h2]
    refine congrArg (fun g => TM g _) (funext fun c => ?_)
    rw [h1, ← shiftC_shiftC, update_tau, hf]
  obtain ⟨ν', hν', C, hC, hWB⟩ := hW ν hν
  have hTI : ∀ f, TIe f → TIe (liftM TM s t f) := by
    intro f hf z cs
    simp only [liftM]
    have h1 : (tau z cs t).1 = (cs t).1 + z := rfl
    have h2 : shiftC (-(tau z cs t).1) (tau z cs s) = shiftC (-(cs t).1) (cs s) := by
      simp [tau, shiftC]
    rw [h2]
    refine congrArg (fun g => TM g _) (funext fun c => ?_)
    rw [h1, ← shiftC_shiftC, update_tau, hf]
  refine ⟨ν', hν', C, hC, fun f hf i j => ?_⟩
  rw [Nm_indep ν' (hTI f hf) j t, Nm_indep ν hf i t]
  unfold Nm
  have hts : t ≠ s := Ne.symm hst
  rw [← tsum_upd_enn s ((0 : Pt ℤ), (∅ : Finset Dir))
      (fun cs => if (cs t).1 = 0 then wt ν' cs * liftM TM s t f cs else 0),
    ← tsum_upd_enn s ((0 : Pt ℤ), (∅ : Finset Dir))
      (fun cs => if (cs t).1 = 0 then wt ν cs * f cs else 0), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun cs => ?_
  split_ifs with h0
  · simp only [Function.update_of_ne hts]
    by_cases ht : (cs t).1 = 0
    · simp only [ht, if_true, liftM, Function.update_of_ne hts, Function.update_idem,
        Function.update_self, shiftC_zero, neg_zero]
      have hd := adm_slot hst ht
      have hw : ∀ (ν : ℝ) (c : Cell), wt ν (Function.update cs s c) =
          ew ν (fun x => dm (Function.update cs s ((x, ∅) : Cell))) c := by
        intro ν c
        simp only [wt, ew]
        congr 3
        exact_mod_cast dm_congr fun a => by
          by_cases ha : a = s
          · subst ha; simp
          · simp [Function.update_of_ne ha]
      simp only [hw]
      exact hWB _ hd _
    · simp [ht]
  · simp

theorem bdM_shift (z : Pt ℤ) (g : EC) (c : Cell) : bdM (fun c' => g (shiftC z c')) c = bdM g (shiftC z c) := by
  simp only [bdM, shiftC]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [show c.1 - unit β + z = c.1 + z - unit β by abel]

theorem bdSM_eq_liftM {n : ℕ} (s t : Fin n) : bdSM s = liftM bdM s t := by
  funext f cs
  simp only [bdSM, liftM]
  have := bdM_shift (cs t).1 (fun c => f (Function.update cs s c)) (shiftC (-(cs t).1) (cs s))
  rw [this, shiftC_shiftC_neg]

theorem bdSM_ok {n : ℕ} {s t : Fin n} (hst : s ≠ t) : MOk (bdSM s) := by
  rw [bdSM_eq_liftM s t]
  exact liftM_ok maj_bd.1 WB_bdM hst

theorem dm_cons_le {n : ℕ} (c : Cell) (cs : Fin n → Cell) : dm cs ≤ dm (Fin.cons c cs : Fin (n + 1) → Cell) := by
  refine dm_le_iff.2 fun a b => ?_
  have := le_dm (Fin.cons c cs : Fin (n + 1) → Cell) a.succ b.succ
  simpa using this

theorem S1M_ok {n : ℕ} : MOk (S1M (n := n)) := by
  refine ⟨fun f g hfg cs => ENNReal.tsum_le_tsum fun x => hfg _, fun f hf z cs => ?_, fun ν hν => ?_⟩
  · simp only [S1M]
    rw [← (Equiv.subRight z).tsum_eq (fun x => f (Fin.cons (x, ∅) cs))]
    refine tsum_congr fun x => ?_
    rw [← hf z (Fin.cons (Equiv.subRight z x, ∅) cs)]
    congr 1
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [tau, shiftC]
    · simp [tau]
  refine ⟨ν, hν, 1, ENNReal.one_ne_top, fun f hf i j => ?_⟩
  rw [one_mul, Nm_indep ν hf i j.succ]
  unfold Nm S1M
  calc ∑' cs : Fin n → Cell, (if (cs j).1 = 0 then wt ν cs * ∑' x : Pt ℤ, f (Fin.cons (x, ∅) cs) else 0)
      ≤ ∑' cs : Fin n → Cell, ∑' x : Pt ℤ, (fun cs' : Fin (n + 1) → Cell =>
          if (cs' j.succ).1 = 0 then wt ν cs' * f cs' else 0) (Fin.cons (x, ∅) cs) := by
        refine ENNReal.tsum_le_tsum fun cs => ?_
        split_ifs with h
        · rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun x => ?_
          simp only [Fin.cons_succ, h, if_true]
          exact mul_le_mul_left (wt_le_of_dm_le hν.le (dm_cons_le _ _)) _
        · simp
    _ = ∑' p : (Fin n → Cell) × Pt ℤ, (fun cs' : Fin (n + 1) → Cell =>
          if (cs' j.succ).1 = 0 then wt ν cs' * f cs' else 0) (Fin.cons (p.2, ∅) p.1) :=
        (ENNReal.tsum_prod' (f := fun p : (Fin n → Cell) × Pt ℤ => (fun cs' : Fin (n + 1) → Cell =>
          if (cs' j.succ).1 = 0 then wt ν cs' * f cs' else 0) (Fin.cons (p.2, ∅) p.1))).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (f := fun p : (Fin n → Cell) × Pt ℤ =>
          (Fin.cons (p.2, ∅) p.1 : Fin (n + 1) → Cell)) (fun p q h => by
          have h1 := congrArg Fin.tail h
          have h2 := congrArg (fun cs : Fin (n + 1) → Cell => (cs 0).1) h
          simp only [Fin.tail_cons, Fin.cons_zero] at h1 h2
          exact Prod.ext h1 h2) _

theorem dm_cons_dup {n : ℕ} (cs : Fin (n + 1) → Cell) (k : Fin (n + 1)) (S : Finset Dir) :
    dm (Fin.cons ((cs k).1, S) cs : Fin (n + 2) → Cell) = dm cs := by
  refine le_antisymm (dm_le_iff.2 fun a b => ?_) (dm_cons_le _ _)
  have hb : ∀ a : Fin (n + 2), ∃ a' : Fin (n + 1),
      ((Fin.cons ((cs k).1, S) cs : Fin (n + 2) → Cell) a).1 = (cs a').1 := by
    intro a
    refine Fin.cases ⟨k, by simp⟩ (fun a => ⟨a, by simp⟩) a
  obtain ⟨a', ha⟩ := hb a
  obtain ⟨b', hb'⟩ := hb b
  rw [ha, hb']
  exact le_dm cs a' b'

theorem insM_ok {n : ℕ} : MOk (insM (n := n)) := by
  refine ⟨fun f g hfg cs => ?_, fun f hf z cs => ?_, fun ν hν => ?_⟩
  · simp only [insM]; split_ifs
    · exact hfg _
    · exact le_rfl
  · simp only [insM]
    have h1 : Fin.tail (tau z cs) = tau z (Fin.tail cs) := rfl
    have h2 : (tau z cs 0 = ((tau z cs (Fin.last (n + 1))).1, ∅)) ↔
        (cs 0 = ((cs (Fin.last (n + 1))).1, ∅)) := by
      simp only [tau, shiftC, Prod.ext_iff, add_left_inj]
    by_cases h : cs 0 = ((cs (Fin.last (n + 1))).1, ∅)
    · rw [if_pos (h2.2 h), if_pos h, h1, hf]
    · rw [if_neg (fun h' => h (h2.1 h')), if_neg h]
  refine ⟨ν, hν, 1, ENNReal.one_ne_top, fun f hf i j => ?_⟩
  have hTI : TIe (insM f) := by
    intro z cs
    simp only [insM]
    have h1 : Fin.tail (tau z cs) = tau z (Fin.tail cs) := rfl
    have h2 : (tau z cs 0 = ((tau z cs (Fin.last (n + 1))).1, ∅)) ↔
        (cs 0 = ((cs (Fin.last (n + 1))).1, ∅)) := by
      simp only [tau, shiftC, Prod.ext_iff, add_left_inj]
    by_cases h : cs 0 = ((cs (Fin.last (n + 1))).1, ∅)
    · rw [if_pos (h2.2 h), if_pos h, h1, hf]
    · rw [if_neg (fun h' => h (h2.1 h')), if_neg h]
  rw [one_mul, Nm_indep ν hTI j (Fin.last (n + 1)), Nm_indep ν hf i (Fin.last n)]
  unfold Nm insM
  have key := tsum_ite_comp_le
    (fun cs : Fin (n + 2) → Cell => cs 0 = ((cs (Fin.last (n + 1))).1, ∅))
    (fun cs => Fin.tail cs) (fun a b ha hb h => by
      funext r
      refine Fin.cases ?_ (fun r => congrFun h r) r
      rw [ha, hb]
      exact congrArg (fun c : Cell => (c.1, (∅ : Finset Dir))) (congrFun h (Fin.last n)))
    (fun cs' : Fin (n + 1) → Cell => if (cs' (Fin.last n)).1 = 0 then wt ν cs' * f cs' else 0)
  refine le_trans (le_of_eq (tsum_congr fun cs => ?_)) key
  by_cases h : cs 0 = ((cs (Fin.last (n + 1))).1, ∅)
  · have hcs : cs = Fin.cons ((Fin.tail cs (Fin.last n)).1, ∅) (Fin.tail cs) := by
      funext r
      refine Fin.cases ?_ (fun r => ?_) r
      · rw [Fin.cons_zero]; exact h
      · rw [Fin.cons_succ]; rfl
    have hw : wt ν cs = wt ν (Fin.tail cs) := by
      conv_lhs => rw [hcs]
      simp only [wt, dm_cons_dup]
    rw [if_pos h, if_pos h, hw]
    rfl
  · simp [h]

/-! ## Pointwise bounds and good chains -/

theorem enorm_lift_le {n : ℕ} {T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)} {TM : EC → EC} (hT : Maj T TM)
    (s t : Fin n) (u : Ch n) (cs : Fin n → Cell) :
    ‖lift T s t u cs‖ₑ ≤ liftM TM s t (fun cs => ‖u cs‖ₑ) cs := hT.2 _ _

theorem enorm_bdS_le {n : ℕ} (s : Fin n) (u : Ch n) (cs : Fin n → Cell) :
    ‖bdS s u cs‖ₑ ≤ bdSM s (fun cs => ‖u cs‖ₑ) cs := maj_bd.2 _ _

theorem enorm_S1_le {n : ℕ} (u : Ch (n + 1)) (cs : Fin n → Cell) :
    ‖S1 u cs‖ₑ ≤ S1M (fun cs => ‖u cs‖ₑ) cs := enorm_lsum_le _

theorem enorm_ins_le {n : ℕ} (v : Ch (n + 1)) (cs : Fin (n + 2) → Cell) :
    ‖ins v cs‖ₑ ≤ insM (fun cs => ‖v cs‖ₑ) cs := by
  rw [ins_apply]; simp only [insM]; split_ifs
  · exact le_rfl
  · simp

/-- A good chain: translation invariant, with a finite weighted norm. -/
def Good {n : ℕ} (u : Ch n) : Prop := TI u ∧ ∃ ν : ℝ, 0 < ν ∧ ∀ i, Nm ν i (fun cs => ‖u cs‖ₑ) ≠ ⊤

theorem TIe_enorm {n : ℕ} {u : Ch n} (hu : TI u) : TIe (fun cs => ‖u cs‖ₑ) := fun z cs => by
  simp only [hu z cs]

theorem good_map {n m : ℕ} {T : Ch n → Ch m} {TM : En n → En m} (hM : MOk TM)
    (hpt : ∀ u cs, ‖T u cs‖ₑ ≤ TM (fun cs => ‖u cs‖ₑ) cs) {u : Ch n} (hu : Good u) (hTI : TI (T u))
    (i₀ : Fin n) : Good (T u) := by
  obtain ⟨hTIu, ν, hν, hN⟩ := hu
  obtain ⟨ν', hν', C, hC, hB⟩ := hM.2.2 ν hν
  refine ⟨hTI, ν', hν', fun j => ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (hN i₀)) ?_⟩
  exact (Nm_mono ν' j fun cs => hpt u cs).trans (hB _ (TIe_enorm hTIu) i₀ j)

theorem good_sub {n : ℕ} {u v : Ch n} (hu : Good u) (hv : Good v) : Good (u - v) := by
  obtain ⟨hTIu, ν₁, hν₁, hN₁⟩ := hu
  obtain ⟨hTIv, ν₂, hν₂, hN₂⟩ := hv
  refine ⟨fun z cs => by simp [hTIu z cs, hTIv z cs], min ν₁ ν₂, lt_min hν₁ hν₂, fun i => ?_⟩
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hN₁ i, hN₂ i⟩) ?_
  refine (Nm_mono _ i (g := fun cs => ‖u cs‖ₑ + ‖v cs‖ₑ) fun cs => enorm_sub_le).trans ?_
  rw [Nm_add]
  exact add_le_add (Nm_mono_nu (min_le_left _ _) _ _) (Nm_mono_nu (min_le_right _ _) _ _)

theorem good_zero {n : ℕ} : Good (0 : Ch n) :=
  ⟨fun _ _ => rfl, 1, one_pos, fun i => by simp [Nm]⟩

theorem good_slSum {n : ℕ} {u : Ch n} (hu : Good u) {s j : Fin n} (hjs : j ≠ s) : SlSum u s := by
  obtain ⟨hTI, ν, hν, hN⟩ := hu
  intro cs
  refine Summable.of_enorm (ne_top_of_le_ne_top (hN j) ?_)
  set y := (cs j).1
  have h1 : ∀ c, ‖u (Function.update cs s c)‖ₑ = ‖u (Function.update (tau (-y) cs) s (shiftC (-y) c))‖ₑ := by
    intro c; rw [update_tau, hTI]
  simp only [h1]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun c => Function.update (tau (-y) cs) s (shiftC (-y) c)) (fun c c' h => by
      have := congrFun h s
      simp only [Function.update_self] at this
      exact shiftC_injective _ this) _)
  refine ENNReal.tsum_le_tsum fun c => ?_
  have hj : (Function.update (tau (-y) cs) s (shiftC (-y) c) j).1 = 0 := by
    rw [Function.update_of_ne hjs]; simp [tau, shiftC, y]
  simp only [hj, if_true]
  calc ‖u (Function.update (tau (-y) cs) s (shiftC (-y) c))‖ₑ
      = 1 * ‖u (Function.update (tau (-y) cs) s (shiftC (-y) c))‖ₑ := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left (one_le_wt hν.le _) _

end YMFlow.M2.Proofs.Curls
