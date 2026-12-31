module

public import Phi44Eps.Defs.S7.Shapes
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Weighted norms of functions of configurations in a finite set

Paper `paper/phi44eps.tex`, lines 1706–1722 (the norm e.flow.norm and the bound of the joins) and 1955–1985 (the proof of Lemma 7.5), for a finite set `X` with a distance `d`.

The size of a configuration `x : ι → X` is its diameter. `PinBound d c F C` says that `∑_x |F(x)| e^{c diam x} ≤ C` if one of the points, any of them, is fixed; `KerBound d c M C` is the corresponding bound for a
matrix. The operations of the flow are bounded in these norms:

* `PinBound.edgeOp`: a point is moved by a matrix (the operator `𝒰_J` of line 1716).
* `PinBound.joinSum`: two functions are joined by a bond.
* `PinBound.contactSum`: two points are summed against a bounded matrix.
* `pinBound_starSum`: the sum over the vertex of a star.
-/

@[expose] public section

open Finset

namespace Phi44Eps.Proofs.FixedLength

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- A distance, not necessarily positive for different points. -/
structure IsDist (d : X → X → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- The diameter of a configuration. -/
noncomputable def diam (d : X → X → ℝ) (x : ι → X) : ℝ := ⨆ p : ι × ι, d (x p.1) (x p.2)

/-- `∑_x |F(x)| e^{c diam x} ≤ C` for the sum over all points but one. -/
def PinBound (d : X → X → ℝ) (c : ℝ) (F : (ι → X) → ℝ) (C : ℝ) : Prop :=
  ∀ (i : ι) (o : X), ∑ x : ι → X, (if x i = o then |F x| * Real.exp (c * diam d x) else 0) ≤ C

/-- The rows and columns of `|M(x,y)| e^{c d(x,y)}` have sums at most `C`. -/
def KerBound (d : X → X → ℝ) (c : ℝ) (M : X → X → ℝ) (C : ℝ) : Prop :=
  (∀ x, ∑ y, |M x y| * Real.exp (c * d x y) ≤ C) ∧ ∀ y, ∑ x, |M x y| * Real.exp (c * d x y) ≤ C

/-- Every point is moved by the matrix `M` (e.flow.moved, line 1716). -/
def edgeOp (M : X → X → ℝ) (F : (ι → X) → ℝ) (x : ι → X) : ℝ := ∑ i, ∑ b, M (x i) b * F (Function.update x i b)

/-- `∑_{a,b} J(a,b) F(x_B,a) F'(x_C,b)`. -/
def joinSum (J : X → X → ℝ) (B C : Finset ι) (F : (Option B → X) → ℝ) (F' : (Option C → X) → ℝ) (x : ι → X) : ℝ :=
  ∑ a, ∑ b, J a b * (F (attachSite (fun i : B => x i) a) * F' (attachSite (fun i : C => x i) b))

/-- `∑_{a,b} J(a,b) F(x,a,b)`. -/
def contactSum (J : X → X → ℝ) (F : (Option (Option ι) → X) → ℝ) (x : ι → X) : ℝ := ∑ a, ∑ b, J a b * F (attachSite (attachSite x a) b)

/-- `∑_w ∏_i q_i(w,x_i)`. -/
def starSum (q : ι → X → X → ℝ) (x : ι → X) : ℝ := ∑ w, ∏ i, q i w (x i)

section Diam

variable {d : X → X → ℝ}

omit [Fintype X] [DecidableEq X] in
theorem IsDist.nonneg (hd : IsDist d) (x y : X) : 0 ≤ d x y := by
  have h := hd.triangle x y x
  rw [hd.self, hd.symm y x] at h
  linarith

omit [Fintype X] [DecidableEq X] [DecidableEq ι] in
theorem le_diam (d : X → X → ℝ) (x : ι → X) (i j : ι) : d (x i) (x j) ≤ diam d x :=
  le_ciSup (f := fun p : ι × ι => d (x p.1) (x p.2)) (Set.finite_range _).bddAbove (i, j)

omit [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] in
theorem diam_le [Nonempty ι] {x : ι → X} {r : ℝ} (h : ∀ i j, d (x i) (x j) ≤ r) : diam d x ≤ r := ciSup_le fun p => h p.1 p.2

omit [Fintype X] [DecidableEq X] [DecidableEq ι] in
theorem diam_nonneg (hd : IsDist d) (x : ι → X) : 0 ≤ diam d x := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · simp [diam]
  · exact (hd.self (x i)).ge.trans (le_diam d x i i)

omit [Fintype X] [DecidableEq X] in
theorem diam_update_le (hd : IsDist d) (x : ι → X) (i : ι) (b : X) : diam d x ≤ d (x i) b + diam d (Function.update x i b) := by
  have : Nonempty ι := ⟨i⟩
  have h0 := hd.nonneg (x i) b
  have h1 := diam_nonneg hd (Function.update x i b)
  refine diam_le fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst hj; subst hk
    rw [hd.self]
    linarith
  · subst hj
    have h2 := le_diam d (Function.update x j b) j k
    rw [Function.update_self, Function.update_of_ne hk] at h2
    linarith [hd.triangle (x j) b (x k)]
  · subst hk
    have h2 := le_diam d (Function.update x k b) j k
    rw [Function.update_self, Function.update_of_ne hj] at h2
    linarith [hd.triangle (x j) b (x k), hd.symm b (x k)]
  · have h2 := le_diam d (Function.update x i b) j k
    rw [Function.update_of_ne hj, Function.update_of_ne hk] at h2
    linarith

omit [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] in
theorem diam_attach_le (hd : IsDist d) {B C : Finset ι} (hBC : ∀ i, i ∈ B ∨ i ∈ C) (x : ι → X) (a b : X) :
    diam d x ≤ diam d (attachSite (fun i : B => x i) a) + (d a b + diam d (attachSite (fun i : C => x i) b)) := by
  have h0 := hd.nonneg a b
  have h1 := diam_nonneg hd (attachSite (fun i : B => x i) a)
  have h2 := diam_nonneg hd (attachSite (fun i : C => x i) b)
  rcases isEmpty_or_nonempty ι with h | h
  · have h3 : diam d x = 0 := by simp [diam]
    linarith
  have hB (i : ι) (hi : i ∈ B) : d (x i) a ≤ diam d (attachSite (fun i : B => x i) a) := le_diam d (attachSite (fun i : B => x i) a) (some ⟨i, hi⟩) none
  have hC (i : ι) (hi : i ∈ C) : d (x i) b ≤ diam d (attachSite (fun i : C => x i) b) := le_diam d (attachSite (fun i : C => x i) b) (some ⟨i, hi⟩) none
  refine diam_le fun j k => ?_
  rcases hBC j with hj | hj <;> rcases hBC k with hk | hk
  · have h3 : d (x j) (x k) ≤ _ := le_diam d (attachSite (fun i : B => x i) a) (some ⟨j, hj⟩) (some ⟨k, hk⟩)
    linarith
  · linarith [hB j hj, hC k hk, hd.triangle (x j) a (x k), hd.triangle a b (x k), hd.symm (x k) b]
  · linarith [hC j hj, hB k hk, hd.triangle (x j) b (x k), hd.triangle b a (x k), hd.symm (x k) a, hd.symm a b]
  · have h3 : d (x j) (x k) ≤ _ := le_diam d (attachSite (fun i : C => x i) b) (some ⟨j, hj⟩) (some ⟨k, hk⟩)
    linarith

omit [Fintype X] [DecidableEq X] [DecidableEq ι] in
theorem diam_attach₂_le (hd : IsDist d) (x : ι → X) (a b : X) : diam d x ≤ diam d (attachSite (attachSite x a) b) := by
  rcases isEmpty_or_nonempty ι with h | h
  · have h3 : diam d x = 0 := by simp [diam]
    exact h3.le.trans (diam_nonneg hd _)
  · exact diam_le fun j k => le_diam d (attachSite (attachSite x a) b) (some (some j)) (some (some k))

omit [Fintype X] [DecidableEq X] in
theorem diam_star_le (hd : IsDist d) [Nonempty ι] (x : ι → X) (w : X) : diam d x ≤ ∑ i, d w (x i) := by
  refine diam_le fun j k => ?_
  by_cases h : j = k
  · rw [h, hd.self]
    exact sum_nonneg fun i _ => hd.nonneg _ _
  · have h1 : d w (x j) + d w (x k) ≤ ∑ i, d w (x i) := by
      rw [← sum_pair h (f := fun i => d w (x i))]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hd.nonneg _ _
    linarith [hd.triangle (x j) w (x k), hd.symm (x j) w]

end Diam

/-! ### Elementary properties -/

section Basic

variable {d : X → X → ℝ} {c : ℝ} {F G : (ι → X) → ℝ} {C D : ℝ}

theorem PinBound.mono (h : PinBound d c G D) (hF : ∀ x, |F x| ≤ |G x|) (hC : D ≤ C) : PinBound d c F C := fun i o =>
  (sum_le_sum fun x _ => by
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hF x) (Real.exp_pos _).le
    · exact le_rfl).trans ((h i o).trans hC)

theorem PinBound.add (h : PinBound d c F C) (h' : PinBound d c G D) : PinBound d c (fun x => F x + G x) (C + D) := fun i o => by
  refine le_trans ?_ (add_le_add (h i o) (h' i o))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split_ifs
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  · simp

theorem PinBound.const_mul (h : PinBound d c F C) (a : ℝ) : PinBound d c (fun x => a * F x) (|a| * C) := fun i o => by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h i o) (abs_nonneg a))
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [abs_mul, mul_assoc]
  · rw [mul_zero]

theorem pinBound_zero : PinBound d c (fun _ : ι → X => 0) 0 := fun i o => by simp

theorem PinBound.sum {κ : Type*} (s : Finset κ) {F : κ → (ι → X) → ℝ} {C : κ → ℝ} (h : ∀ k ∈ s, PinBound d c (F k) (C k)) :
    PinBound d c (fun x => ∑ k ∈ s, F k x) (∑ k ∈ s, C k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pinBound_zero
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [DecidableEq X] in
theorem KerBound.symm (hd : IsDist d) {M : X → X → ℝ} (h : KerBound d c M C) : KerBound d c (fun x y => M y x) C :=
  ⟨fun x => by simpa only [hd.symm] using h.2 x, fun y => by simpa only [hd.symm] using h.1 y⟩

omit [DecidableEq X] in
theorem KerBound.abs_le (hd : IsDist d) (hc : 0 ≤ c) {M : X → X → ℝ} (h : KerBound d c M C) (x y : X) : |M x y| ≤ C := by
  refine le_trans ?_ ((single_le_sum (f := fun y => |M x y| * Real.exp (c * d x y)) (fun _ _ => by positivity) (mem_univ y)).trans (h.1 x))
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hc (hd.nonneg _ _)))

omit [DecidableEq X] in
/-- A product of two matrices. -/
theorem KerBound.mul (hd : IsDist d) (hc : 0 ≤ c) {M N : X → X → ℝ} (hM : KerBound d c M C) (hN : KerBound d c N D) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    KerBound d c (fun x y => ∑ z, M x z * N z y) (C * D) := by
  have key (x y : X) : |∑ z, M x z * N z y| * Real.exp (c * d x y) ≤ ∑ z, (|M x z| * Real.exp (c * d x z)) * (|N z y| * Real.exp (c * d z y)) := by
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun z _ => ?_
    have h1 : Real.exp (c * d x y) ≤ Real.exp (c * d x z) * Real.exp (c * d z y) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hd.triangle x z y) hc)
    rw [abs_mul]
    calc |M x z| * |N z y| * Real.exp (c * d x y) ≤ |M x z| * |N z y| * (Real.exp (c * d x z) * Real.exp (c * d z y)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  constructor
  · intro x
    calc _ ≤ ∑ y, ∑ z, (|M x z| * Real.exp (c * d x z)) * (|N z y| * Real.exp (c * d z y)) := sum_le_sum fun y _ => key x y
      _ = ∑ z, (|M x z| * Real.exp (c * d x z)) * ∑ y, |N z y| * Real.exp (c * d z y) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ z, (|M x z| * Real.exp (c * d x z)) * D := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hN.1 z) (by positivity)
      _ ≤ C * D := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hM.1 x) hD
  · intro y
    calc _ ≤ ∑ x, ∑ z, (|M x z| * Real.exp (c * d x z)) * (|N z y| * Real.exp (c * d z y)) := sum_le_sum fun x _ => key x y
      _ = ∑ z, (∑ x, |M x z| * Real.exp (c * d x z)) * (|N z y| * Real.exp (c * d z y)) := by
          rw [sum_comm]
          simp only [sum_mul]
      _ ≤ ∑ z, C * (|N z y| * Real.exp (c * d z y)) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hM.2 z) (by positivity)
      _ ≤ C * D := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hN.2 y) hC

/-- The identity matrix. -/
theorem kerBound_one (hd : IsDist d) : KerBound d c (fun x y => if x = y then 1 else 0) 1 := by
  constructor <;> intro x
  · rw [sum_eq_single x] <;> simp +contextual [hd.self, eq_comm]
  · rw [sum_eq_single x] <;> simp +contextual [hd.self]

end Basic

/-! ### The operations -/

section Operations

variable {d : X → X → ℝ} {c : ℝ} {C D K : ℝ}

/-- The point `x_i` is moved by a matrix. -/
theorem PinBound.move (hd : IsDist d) (hc : 0 ≤ c) {M : X → X → ℝ} (hM : KerBound d c M K) {F : (ι → X) → ℝ} (hF : PinBound d c F C) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (i : ι) : PinBound d c (fun x => ∑ b, M (x i) b * F (Function.update x i b)) (K * C) := by
  intro j o
  let w (x : ι → X) := Real.exp (c * diam d x)
  let m (x y : X) := |M x y| * Real.exp (c * d x y)
  have hm (x y : X) : 0 ≤ m x y := by positivity
  let f : (ι → X) × X → ℝ := fun p => (if (Function.update p.1 i p.2) j = o then 1 else 0) * m p.2 (p.1 i) * (|F p.1| * w p.1)
  let e : (ι → X) × X → (ι → X) × X := fun p => (Function.update p.1 i p.2, p.1 i)
  have he : Function.Involutive e := fun p => by simp [e]
  have h1 : ∑ x : ι → X, (if x j = o then |∑ b, M (x i) b * F (Function.update x i b)| * w x else 0) ≤ ∑ p, f p := by
    rw [← he.bijective.sum_comp f, Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    split_ifs with hx
    · refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun b _ => ?_
      simp only [f, e, Function.update_idem, Function.update_eq_self, hx, ite_true, one_mul, Function.update_self, m]
      have h2 : w x ≤ Real.exp (c * d (x i) b) * w (Function.update x i b) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (diam_update_le hd x i b) hc)
      rw [abs_mul]
      calc |M (x i) b| * |F (Function.update x i b)| * w x ≤ |M (x i) b| * |F (Function.update x i b)| * (Real.exp (c * d (x i) b) * w (Function.update x i b)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    · exact sum_nonneg fun b _ => by
        refine mul_nonneg (mul_nonneg ?_ (hm _ _)) (by positivity)
        split_ifs <;> norm_num
  refine h1.trans ?_
  by_cases hj : j = i
  · subst hj
    calc ∑ p, f p = ∑ y : ι → X, m o (y j) * (|F y| * w y) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun y _ => ?_
          simp only [f, Function.update_self]
          rw [sum_eq_single o] <;> simp +contextual
      _ = ∑ y : ι → X, ∑ b, m o b * (if y j = b then |F y| * w y else 0) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_eq_single (y j)] <;> simp +contextual [eq_comm]
      _ = ∑ b, m o b * ∑ y : ι → X, (if y j = b then |F y| * w y else 0) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ b, m o b * C := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hF j b) (hm _ _)
      _ ≤ K * C := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hM.1 o) hC
  · calc ∑ p, f p = ∑ y : ι → X, (∑ z, m z (y i)) * (if y j = o then |F y| * w y else 0) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun z _ => ?_
          simp only [f, Function.update_of_ne hj]
          split_ifs <;> simp
      _ ≤ ∑ y : ι → X, K * (if y j = o then |F y| * w y else 0) := sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hM.2 _) (by split_ifs <;> positivity)
      _ ≤ K * C := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hF j o) hK

/-- Every point is moved by a matrix. -/
theorem PinBound.edgeOp (hd : IsDist d) (hc : 0 ≤ c) {M : X → X → ℝ} (hM : KerBound d c M K) {F : (ι → X) → ℝ} (hF : PinBound d c F C) (hK : 0 ≤ K)
    (hC : 0 ≤ C) : PinBound d c (edgeOp M F) (Fintype.card ι * (K * C)) := by
  have h := PinBound.sum univ fun i _ => hF.move hd hc hM hK hC i
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  exact h

private theorem joinSum_bound (hd : IsDist d) (hc : 0 ≤ c) {J : X → X → ℝ} (hJ : KerBound d c J K) {B B' : Finset ι} (hBB : ∀ i, i ∈ B ∨ i ∈ B')
    {F : (Option B → X) → ℝ} {F' : (Option B' → X) → ℝ} (hF : PinBound d c F C) (hF' : PinBound d c F' D) (hK : 0 ≤ K) (hD : 0 ≤ D) {i : ι} (hi : i ∈ B) (o : X) :
    ∑ x : ι → X, (if x i = o then |joinSum J B B' F F' x| * Real.exp (c * diam d x) else 0) ≤ K * C * D := by
  let j (x y : X) := |J x y| * Real.exp (c * d x y)
  have hj (x y : X) : 0 ≤ j x y := by positivity
  let u (y : Option B → X) := |F y| * Real.exp (c * diam d y)
  let v (y : Option B' → X) := |F' y| * Real.exp (c * diam d y)
  let f : (Option B → X) × (Option B' → X) → ℝ := fun p => (if p.1 (some ⟨i, hi⟩) = o then u p.1 else 0) * (j (p.1 none) (p.2 none) * v p.2)
  have hf (p) : 0 ≤ f p := mul_nonneg (by split_ifs <;> positivity) (mul_nonneg (hj _ _) (by positivity))
  let Φ : (ι → X) × X × X → (Option B → X) × (Option B' → X) := fun t => (attachSite (fun i : B => t.1 i) t.2.1, attachSite (fun i : B' => t.1 i) t.2.2)
  have hΦ : Function.Injective Φ := by
    rintro ⟨x, a, b⟩ ⟨x', a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext (funext fun k => ?_) (Prod.ext (congrFun h1 none) (congrFun h2 none))
    rcases hBB k with hk | hk
    · exact congrFun h1 (some ⟨k, hk⟩)
    · exact congrFun h2 (some ⟨k, hk⟩)
  calc _ ≤ ∑ t, f (Φ t) := by
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun x _ => ?_
        split_ifs with hx
        · rw [Fintype.sum_prod_type, joinSum]
          refine (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)) (Real.exp_pos _).le).trans ?_
          simp only [sum_mul]
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          have h2 : Real.exp (c * diam d x) ≤ Real.exp (c * diam d (attachSite (fun i : B => x i) a)) *
              (Real.exp (c * d a b) * Real.exp (c * diam d (attachSite (fun i : B' => x i) b))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (diam_attach_le hd hBB x a b) hc)
          have h3 : attachSite (fun i : B => x i) a (some ⟨i, hi⟩) = o := hx
          simp only [f, Φ, h3, ite_true]
          rw [abs_mul, abs_mul]
          calc _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by simp only [u, v, j, attachSite, Option.elim]; ring
        · exact sum_nonneg fun p _ => hf _
    _ ≤ ∑ p, f p := by
        rw [← sum_image (f := f) hΦ.injOn]
        exact sum_le_univ_sum_of_nonneg hf
    _ = ∑ y : Option B → X, (if y (some ⟨i, hi⟩) = o then u y else 0) * ∑ b, j (y none) b * ∑ z : Option B' → X, if z none = b then v z else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun y _ => ?_
        simp only [f, ← mul_sum]
        congr 1
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_eq_single (z none)] <;> simp +contextual [eq_comm]
    _ ≤ ∑ y : Option B → X, (if y (some ⟨i, hi⟩) = o then u y else 0) * (K * D) := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> positivity)
        refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hF' none b) (hj _ _)).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hJ.1 _) hD
    _ ≤ C * (K * D) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hF _ o) (mul_nonneg hK hD)
    _ = K * C * D := by ring

/-- Two functions are joined by a bond. -/
theorem PinBound.joinSum (hd : IsDist d) (hc : 0 ≤ c) {J : X → X → ℝ} (hJ : KerBound d c J K) {B B' : Finset ι} (hBB : ∀ i, i ∈ B ∨ i ∈ B')
    {F : (Option B → X) → ℝ} {F' : (Option B' → X) → ℝ} (hF : PinBound d c F C) (hF' : PinBound d c F' D) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    PinBound d c (joinSum J B B' F F') (K * C * D) := by
  intro i o
  rcases hBB i with hi | hi
  · exact joinSum_bound hd hc hJ hBB hF hF' hK hD hi o
  · have h := joinSum_bound hd hc (hJ.symm hd) (fun i => (hBB i).symm) hF' hF hK hC hi o
    have e : FixedLength.joinSum (fun x y => J y x) B' B F' F = FixedLength.joinSum J B B' F F' := by
      funext x
      simp only [FixedLength.joinSum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [e] at h
    linarith

/-- Two points are summed against a matrix with bounded entries. -/
theorem PinBound.contactSum (hd : IsDist d) (hc : 0 ≤ c) {J : X → X → ℝ} (hJ : ∀ a b, |J a b| ≤ K) (hK : 0 ≤ K) {F : (Option (Option ι) → X) → ℝ}
    (hF : PinBound d c F C) : PinBound d c (contactSum J F) (K * C) := by
  intro i o
  let f : (Option (Option ι) → X) → ℝ := fun y => if y (some (some i)) = o then |F y| * Real.exp (c * diam d y) else 0
  have hf (y) : 0 ≤ f y := by simp only [f]; split_ifs <;> positivity
  let Φ : (ι → X) × X × X → Option (Option ι) → X := fun t => attachSite (attachSite t.1 t.2.1) t.2.2
  have hΦ : Function.Injective Φ := fun t t' h =>
    Prod.ext (funext fun k => congrFun h (some (some k))) (Prod.ext (congrFun h (some none)) (congrFun h none))
  calc _ ≤ ∑ t, K * f (Φ t) := by
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun x _ => ?_
        split_ifs with hx
        · rw [Fintype.sum_prod_type, FixedLength.contactSum]
          refine (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)) (Real.exp_pos _).le).trans ?_
          simp only [sum_mul]
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          have h3 : attachSite (attachSite x a) b (some (some i)) = o := hx
          simp only [f, Φ, h3, ite_true]
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hJ a b) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (diam_attach₂_le hd x a b) hc)) (abs_nonneg _))
            (by positivity) hK
        · exact sum_nonneg fun p _ => mul_nonneg hK (hf _)
    _ ≤ K * ∑ y, f y := by
        rw [← mul_sum, ← sum_image (f := f) hΦ.injOn]
        exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hf) hK
    _ ≤ K * C := mul_le_mul_of_nonneg_left (hF _ o) hK

/-- The sum over the vertex of a star. -/
theorem pinBound_starSum (hd : IsDist d) (hc : 0 ≤ c) {q : ι → X → X → ℝ} {K : ι → ℝ} (hq : ∀ i, KerBound d c (q i) (K i)) (hK : ∀ i, 0 ≤ K i) :
    PinBound d c (starSum q) (∏ i, K i) := by
  intro i o
  have : Nonempty ι := ⟨i⟩
  let m (k : ι) (x y : X) := |q k x y| * Real.exp (c * d x y)
  have hm (k : ι) (x y : X) : 0 ≤ m k x y := by positivity
  let f (w : X) (k : ι) (y : X) : ℝ := if k = i then (if y = o then m k w y else 0) else m k w y
  calc _ ≤ ∑ x : ι → X, ∑ w, ∏ k, f w k (x k) := by
        refine sum_le_sum fun x _ => ?_
        have hf (w : X) (k : ι) (y : X) : 0 ≤ f w k y := by simp only [f]; split_ifs <;> first | exact hm _ _ _ | exact le_rfl
        split_ifs with hx
        · refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
          rw [sum_mul]
          refine sum_le_sum fun w _ => ?_
          have h1 : ∏ k, f w k (x k) = (∏ k, |q k w (x k)|) * Real.exp (∑ k, c * d w (x k)) := by
            rw [Real.exp_sum, ← prod_mul_distrib]
            refine prod_congr rfl fun k _ => ?_
            by_cases hk : k = i
            · subst hk
              simp [f, hx, m]
            · simp [f, hk, m]
          rw [h1, abs_prod, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (diam_star_le hd x w) hc)) (prod_nonneg fun _ _ => abs_nonneg _)
        · exact sum_nonneg fun w _ => prod_nonneg fun k _ => hf w k _
    _ = ∑ w, ∏ k, ∑ y, f w k y := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∑ w, m i w o * ∏ k ∈ univ.erase i, K k := by
        refine sum_le_sum fun w _ => ?_
        rw [← mul_prod_erase univ _ (mem_univ i)]
        have h1 : ∑ y, f w i y = m i w o := by simp [f]
        rw [h1]
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => sum_nonneg fun y _ => ?_) fun k hk => ?_) (hm _ _ _)
        · simp only [f]; split_ifs <;> first | exact hm _ _ _ | exact le_rfl
        · simp only [f, (mem_erase.1 hk).1, ite_false]
          exact (hq k).1 w
    _ ≤ K i * ∏ k ∈ univ.erase i, K k := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((hq i).2 o) (prod_nonneg fun k _ => hK k)
    _ = _ := mul_prod_erase univ _ (mem_univ i)

end Operations

end Phi44Eps.Proofs.FixedLength
