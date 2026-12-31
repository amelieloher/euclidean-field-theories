module

public import SigmaModel.Proofs.Lift.Growth.WordBounds
public import SigmaModel.Defs.Lift.Moments

/-! Growth under the differentiation of finitely supported lift columns, L4064 and L4100. -/

public section

namespace SigmaModel.LiftGrowth

open Bg Classical
open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev Joint (X Y : Type) (n : ℕ) := (X ⊕ Y → Amb n)

@[expose] def leftLetter (x : LiftLabel X n) : (X ⊕ Y) × (Amb n →L[ℝ] Amb n) :=
  (Sum.inl x.1, planeGenerator x.2)

@[expose] def rightLetter (y : LiftLabel Y n) : (X ⊕ Y) × (Amb n →L[ℝ] Amb n) :=
  (Sum.inr y.1, planeGenerator y.2)

omit [Fintype X] [Fintype Y] in
theorem left_unit (x : LiftLabel X n) :
    LocWord.IsUnit [leftLetter (Y := Y) x] := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact plane_unit x.2

omit [Fintype X] [Fintype Y] in
theorem right_unit (y : LiftLabel Y n) :
    LocWord.IsUnit [rightLetter (X := X) y] := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact plane_unit y.2

/-- Supported columns serve both the joint divergence and successive directional derivatives. -/
structure ColumnData (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) where
  coeff : LiftLabel X n → LiftLabel Y n → Joint X Y n → ℝ
  support : LiftLabel Y n → Finset (LiftLabel X n)
  smooth : ∀ x a, ContDiff ℝ (⊤ : ENat) (coeff x a)
  trace : ∀ x a, x ∉ support a → ∀ q : Config (X ⊕ Y) n,
    coeff x a (ambientConfig q) = 0

namespace ColumnData

variable (M : ColumnData X Y n)

@[expose] def along (a : LiftLabel Y n) (F : Joint X Y n → ℝ) : Joint X Y n → ℝ :=
  fun v => (∑ x ∈ M.support a, M.coeff x a v * rotWord [leftLetter x] F v) +
    rotWord [rightLetter a] F v

@[expose] def divergence (a : LiftLabel Y n) : Joint X Y n → ℝ :=
  fun v => ∑ x ∈ M.support a, rotWord [leftLetter x] (M.coeff x a) v

@[expose] def error (a : LiftLabel Y n) (F : Joint X Y n → ℝ) : Joint X Y n → ℝ :=
  fun v => M.along a F v - M.divergence a v

@[expose] def alongWord (M : ColumnData X Y n) (w : List (LiftLabel Y n)) (F : Joint X Y n → ℝ) :
    Joint X Y n → ℝ :=
  match w with
  | [] => F
  | a :: w => M.along a (alongWord M w F)

theorem along_smooth (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (M.along a F) :=
  (ContDiff.sum (s := M.support a) fun x _ =>
    (M.smooth x a).mul (word_smooth [leftLetter x] hF)).add
    (word_smooth [rightLetter a] hF)

theorem divergence_smooth (a : LiftLabel Y n) :
    ContDiff ℝ (⊤ : ENat) (M.divergence a) :=
  ContDiff.sum (s := M.support a) fun x _ => word_smooth [leftLetter x] (M.smooth x a)

theorem error_smooth (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (M.error a F) :=
  (M.along_smooth a hF).sub (M.divergence_smooth a)

theorem alongWord_smooth (w : List (LiftLabel Y n)) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (M.alongWord w F) := by
  induction w with
  | nil => exact hF
  | cons a w ih => exact M.along_smooth a ih

/-- A positive-order jet bound loses one order under a lift action. -/
theorem along_bound (a : LiftLabel Y n) (m : ℕ) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {A B N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hN : (M.support a).card ≤ N)
    (hM : ∀ x, ∀ w : LocWord (X ⊕ Y) n, w.length ≤ m → w.IsUnit →
      ∀ q : Config (X ⊕ Y) n, |rotWord w (M.coeff x a) (ambientConfig q)| ≤ A)
    (h : ∀ w : LocWord (X ⊕ Y) n, 1 ≤ w.length → w.length ≤ m + 1 → w.IsUnit →
      ∀ q : Config (X ⊕ Y) n, |rotWord w F (ambientConfig q)| ≤ B)
    (w : LocWord (X ⊕ Y) n) (hw : w.IsUnit) (hl : w.length ≤ m)
    (q : Config (X ⊕ Y) n) :
    |rotWord w (M.along a F) (ambientConfig q)| ≤ (N * 2 ^ m * A + 1) * B := by
  unfold along
  rw [word_add w (ContDiff.sum (s := M.support a) fun x _ =>
    (M.smooth x a).mul (word_smooth [leftLetter x] hF)) (word_smooth [rightLetter a] hF),
    word_sum (M.support a) w (fun x v => M.coeff x a v * rotWord [leftLetter x] F v)
      (fun x _ => (M.smooth x a).mul (word_smooth [leftLetter x] hF))]
  have htail (u : LocWord (X ⊕ Y) n) (hu : u.length ≤ m)
      (hunit : u.IsUnit) (l : (X ⊕ Y) × (Amb n →L[ℝ] Amb n))
      (hlunit : LocWord.IsUnit [l]) (z : Config (X ⊕ Y) n) :
      |rotWord u (rotWord [l] F) (ambientConfig z)| ≤ B := by
    rw [← RotationWords.rotWord_append]
    exact h _ (by simp) (by simpa using hu)
      (fun a ha => (List.mem_append.mp ha).elim (hunit a) (hlunit a)) z
  have hprod (x : LiftLabel X n) :
      |rotWord w (fun v => M.coeff x a v * rotWord [leftLetter x] F v)
        (ambientConfig q)| ≤ 2 ^ m * A * B := by
    refine (word_mul_bound m (M.smooth x a) (word_smooth [_] hF) hA hB (hM x)
      (fun u hu hunit z => htail u hu hunit _ (left_unit x) z) w hw hl q).trans ?_
    gcongr; norm_num
  have hs : |∑ x ∈ M.support a, rotWord w
      (fun v => M.coeff x a v * rotWord [leftLetter x] F v) (ambientConfig q)| ≤
      N * (2 ^ m * A * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ M.support a, 2 ^ m * A * B :=
        Finset.sum_le_sum (fun x _ => hprod x)
      _ = (M.support a).card * (2 ^ m * A * B) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)
  exact (abs_add_le _ _).trans ((add_le_add hs (htail w hl hw _ (right_unit a) q)).trans_eq
    (by ring))

theorem divergence_bound (a : LiftLabel Y n) (m : ℕ) {A N : ℝ}
    (hA : 0 ≤ A) (hN : (M.support a).card ≤ N)
    (hM : ∀ x, ∀ w : LocWord (X ⊕ Y) n, w.length ≤ m + 1 → w.IsUnit →
      ∀ q : Config (X ⊕ Y) n, |rotWord w (M.coeff x a) (ambientConfig q)| ≤ A)
    (w : LocWord (X ⊕ Y) n) (hw : w.IsUnit) (hl : w.length ≤ m)
    (q : Config (X ⊕ Y) n) :
    |rotWord w (M.divergence a) (ambientConfig q)| ≤ N * A := by
  unfold divergence
  rw [word_sum (M.support a) w (fun x => rotWord [leftLetter x] (M.coeff x a))
    (fun x _ => word_smooth [_] (M.smooth x a))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ M.support a, A := by
      apply Finset.sum_le_sum
      intro x _
      rw [← RotationWords.rotWord_append]
      exact hM x _ (by simpa using hl)
        (fun c hc => (List.mem_append.mp hc).elim (hw c) (left_unit x c)) q
    _ = (M.support a).card * A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hA

theorem errorWord_bound (r : ℕ) (a : LiftLabel Y n) {F : Joint X Y n → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) {A B N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hN : 0 ≤ N) (hcard : ∀ a, (M.support a).card ≤ N)
    (hM : ∀ x a, ∀ w : LocWord (X ⊕ Y) n, w.length ≤ r + 1 → w.IsUnit →
      ∀ q : Config (X ⊕ Y) n, |rotWord w (M.coeff x a) (ambientConfig q)| ≤ A)
    (h : ∀ w : LocWord (X ⊕ Y) n, 1 ≤ w.length → w.length ≤ r + 1 → w.IsUnit →
      ∀ q : Config (X ⊕ Y) n, |rotWord w F (ambientConfig q)| ≤ B)
    (w : List (LiftLabel Y n)) (hw : w.length ≤ r)
    (v : LocWord (X ⊕ Y) n) (hv : v.IsUnit) (hl : v.length + w.length ≤ r)
    (q : Config (X ⊕ Y) n) :
    let H := N * 2 ^ r * A + 1
    |rotWord v (M.alongWord w (M.error a F)) (ambientConfig q)| ≤
      H ^ w.length * (H * B + N * A) := by
  dsimp only
  let H := N * 2 ^ r * A + 1
  let Z := H * B + N * A
  have hH : 0 ≤ H := by positivity
  have hZ : 0 ≤ Z := by positivity
  change _ ≤ H ^ w.length * Z
  induction w generalizing v q with
  | nil =>
    change |rotWord v (M.error a F) (ambientConfig q)| ≤ H ^ 0 * Z
    unfold error
    rw [pow_zero, one_mul,
      word_sub v (M.along_smooth a hF) (M.divergence_smooth a)]
    exact (abs_sub _ _).trans (add_le_add
      (M.along_bound a r hF hA hB (hcard a)
        (fun x u hu => hM x a u (by omega)) h v hv (by simpa using hl) q)
      (M.divergence_bound a r hA (hcard a) (fun x => hM x a) v hv
        (by simpa using hl) q))
  | cons y w ih =>
    let k := r - (w.length + 1)
    have hlen : v.length ≤ k := by simp at hl; omega
    have hws : w.length + 1 ≤ r := by simpa using hw
    have hwr : w.length ≤ r := by omega
    have hb : 0 ≤ H ^ w.length * Z := by positivity
    change |rotWord v (M.along y (M.alongWord w (M.error a F))) (ambientConfig q)| ≤ _
    have hi := M.along_bound y k (M.alongWord_smooth w (M.error_smooth a hF)) hA hb
      (hcard y) (fun x u hu => hM x y u (by dsimp [k] at hu; omega))
      (fun u _ hu hunit z => ih hwr u hunit (by dsimp [k] at hu; omega) z)
      v hv hlen q
    refine hi.trans ?_
    have hk : k ≤ r := Nat.sub_le _ _
    have hh : N * 2 ^ k * A + 1 ≤ H := by
      dsimp [H]
      gcongr; norm_num
    calc
      _ ≤ H * (H ^ w.length * Z) := mul_le_mul_of_nonneg_right hh hb
      _ = _ := by simp [pow_succ]; ring

end ColumnData
end
end SigmaModel.LiftGrowth
