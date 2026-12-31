module

public import YMFlow.Lib.Ward.RV7
public import YMFlow.M3.Proofs.Graphs.Decay

/-!
# x.graphs, stage 5a: absolute convergence of sums over the labels of a graph

`FB d w g`: the factor `g` is at most `C (1 + w)^k exp(-κ d)`, `d` a sum of distances and `w` the distance of a root label to the origin.
Along a connected graph the distances add (`FB.step`), and the labels at total distance `T` from the root are summable (`SU`), uniformly
in the root: `FB.sm`, `FB.sum`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward
open scoped Classical

section Cls

variable {Y Z I : Type}

/-- A bound with exponential decay in `d` and polynomial growth in `w`. -/
def FB (d w : Y → ℝ) (g : Y → T3) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ y, n3 (g y) ≤ C * (1 + w y) ^ k * Real.exp (-(κ * d y))

theorem FB.comp {d w : Y → ℝ} {g : Y → T3} (h : FB d w g) (a : Z → Y) : FB (fun z => d (a z)) (fun z => w (a z)) fun z => g (a z) := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h
  exact ⟨κ, hκ, C, hC, k, fun z => h (a z)⟩

theorem FB.weak {d d' w w' : Y → ℝ} {g : Y → T3} (h : FB d w g) (h0 : ∀ y, 0 ≤ w y) (hd : ∀ y, d' y ≤ d y) (hw : ∀ y, w y ≤ w' y) :
    FB d' w' g := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h
  refine ⟨κ, hκ, C, hC, k, fun y => (h y).trans ?_⟩
  have h1 : (1 + w y) ^ k ≤ (1 + w' y) ^ k := pow_le_pow_left₀ (by linarith [h0 y]) (by linarith [hw y]) k
  have h2 : Real.exp (-(κ * d y)) ≤ Real.exp (-(κ * d' y)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hd y) hκ.le))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (Real.exp_pos _).le
    (mul_nonneg hC (pow_nonneg (by linarith [h0 y, hw y]) _))

theorem FB.of_le {d w : Y → ℝ} {f g : Y → T3} (h : FB d w g) (hf : ∀ y, n3 (f y) ≤ n3 (g y)) : FB d w f := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h
  exact ⟨κ, hκ, C, hC, k, fun y => (hf y).trans (h y)⟩

theorem FB.smul {d w : Y → ℝ} {g : Y → T3} (h : FB d w g) (r : ℝ) : FB d w fun y => r • g y := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h
  refine ⟨κ, hκ, |r| * C, mul_nonneg (abs_nonneg _) hC, k, fun y => ?_⟩
  rw [n3_smul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← mul_assoc]; exact h y

theorem FB.neg {d w : Y → ℝ} {g : Y → T3} (h : FB d w g) : FB d w fun y => -g y := h.of_le fun _ => (n3_neg _).le

theorem FB.add {d w : Y → ℝ} {f g : Y → T3} (hd : ∀ y, 0 ≤ d y) (hw : ∀ y, 0 ≤ w y) (hf : FB d w f) (hg : FB d w g) :
    FB d w fun y => f y + g y := by
  obtain ⟨κ, hκ, C, hC, k, hf⟩ := hf
  obtain ⟨κ', hκ', C', hC', k', hg⟩ := hg
  refine ⟨min κ κ', lt_min hκ hκ', C + C', add_nonneg hC hC', k + k', fun y => (n3_add_le _ _).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + w y := by linarith [hw y]
  have e1 : Real.exp (-(κ * d y)) ≤ Real.exp (-(min κ κ' * d y)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (hd y)))
  have e2 : Real.exp (-(κ' * d y)) ≤ Real.exp (-(min κ κ' * d y)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (hd y)))
  have p1 : (1 + w y) ^ k ≤ (1 + w y) ^ (k + k') := pow_le_pow_right₀ h1 (Nat.le_add_right _ _)
  have p2 : (1 + w y) ^ k' ≤ (1 + w y) ^ (k + k') := pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
  have p0 : 0 ≤ (1 + w y) ^ (k + k') := by positivity
  rw [add_mul, add_mul]
  exact add_le_add ((hf y).trans (mul_le_mul (mul_le_mul_of_nonneg_left p1 hC) e1 (Real.exp_pos _).le (mul_nonneg hC p0)))
    ((hg y).trans (mul_le_mul (mul_le_mul_of_nonneg_left p2 hC') e2 (Real.exp_pos _).le (mul_nonneg hC' p0)))

/-- **A further factor**: its root label is at most the distance run so far away from the root. -/
theorem FB.step {S r d w : Y → ℝ} {f g : Y → T3} (hf : FB S r f) (hg : FB d w g) (hS : ∀ y, 0 ≤ S y) (hr : ∀ y, 0 ≤ r y)
    (hd : ∀ y, 0 ≤ d y) (hw0 : ∀ y, 0 ≤ w y) (hw : ∀ y, w y ≤ r y + S y) : FB (fun y => S y + d y) r fun y => f y * g y := by
  obtain ⟨κ, hκ, C, hC, k, hf⟩ := hf
  obtain ⟨κ', hκ', C', hC', k', hg⟩ := hg
  obtain ⟨B, hB, h1⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hκ) k'
  refine ⟨min (κ / 2) κ', lt_min (half_pos hκ) hκ', C * C' * B, by positivity, k + k', fun y => ?_⟩
  set c := min (κ / 2) κ' with hc
  have hc1 : c ≤ κ / 2 := min_le_left _ _
  have hc2 : c ≤ κ' := min_le_right _ _
  have hSy := hS y
  have hry := hr y
  have hdy := hd y
  have hwy := hw0 y
  have p1 : (1 + w y) ^ k' ≤ (1 + r y) ^ k' * (B * Real.exp (κ / 2 * S y)) := by
    have : (1 + w y) ^ k' ≤ ((1 + r y) * (1 + S y)) ^ k' :=
      pow_le_pow_left₀ (by linarith) (by nlinarith [hw y, mul_nonneg hry hSy]) _
    rw [mul_pow] at this
    exact this.trans (mul_le_mul_of_nonneg_left (h1 _ hSy) (by positivity))
  have e1 : Real.exp (κ / 2 * S y) * Real.exp (-(κ * S y)) ≤ Real.exp (-(c * S y)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hc1 hSy; linarith)
  have e2 : Real.exp (-(κ' * d y)) ≤ Real.exp (-(c * d y)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc2 hdy))
  have e3 : Real.exp (-(c * S y)) * Real.exp (-(c * d y)) = Real.exp (-(c * (S y + d y))) := by rw [← Real.exp_add]; congr 1; ring
  calc n3 (f y * g y) ≤ n3 (f y) * n3 (g y) := n3_mul_le _ _
    _ ≤ (C * (1 + r y) ^ k * Real.exp (-(κ * S y))) * (C' * (1 + w y) ^ k' * Real.exp (-(κ' * d y))) :=
        mul_le_mul (hf y) (hg y) (n3_nonneg _) (by positivity)
    _ ≤ (C * (1 + r y) ^ k * Real.exp (-(κ * S y))) * (C' * ((1 + r y) ^ k' * (B * Real.exp (κ / 2 * S y))) * Real.exp (-(c * d y))) := by
        gcongr
    _ = C * C' * B * (1 + r y) ^ (k + k') * ((Real.exp (κ / 2 * S y) * Real.exp (-(κ * S y))) * Real.exp (-(c * d y))) := by
        rw [pow_add]; ring
    _ ≤ C * C' * B * (1 + r y) ^ (k + k') * (Real.exp (-(c * S y)) * Real.exp (-(c * d y))) := by gcongr
    _ = _ := by rw [e3]

/-- A further factor, of which only the polynomial bound is used. -/
theorem FB.step0 {S r d w : Y → ℝ} {f g : Y → T3} (hf : FB S r f) (hg : FB d w g) (hS : ∀ y, 0 ≤ S y) (hr : ∀ y, 0 ≤ r y)
    (hd : ∀ y, 0 ≤ d y) (hw0 : ∀ y, 0 ≤ w y) (hw : ∀ y, w y ≤ r y + S y) : FB S r fun y => f y * g y :=
  (hf.step hg hS hr hd hw0 hw).weak hr (fun y => le_add_of_nonneg_right (hd y)) fun _ => le_rfl

/-! ## Uniform summability -/

/-- The exponentials of `-T i` are summable with a bound which does not depend on `i`. -/
def SU (T : I → Y → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ B : ℝ, 0 ≤ B ∧ ∀ i, (Summable fun y => Real.exp (-(c * T i y))) ∧ ∑' y, Real.exp (-(c * T i y)) ≤ B

theorem SU.prod {T : I → Y → ℝ} {T' : I → Z → ℝ} (h : SU T) (h' : SU T') : SU fun i (p : Y × Z) => T i p.1 + T' i p.2 := fun c hc => by
  obtain ⟨B, hB, h⟩ := h c hc
  obtain ⟨B', hB', h'⟩ := h' c hc
  refine ⟨B * B', mul_nonneg hB hB', fun i => ?_⟩
  have e : (fun p : Y × Z => Real.exp (-(c * (T i p.1 + T' i p.2)))) = fun p => Real.exp (-(c * T i p.1)) * Real.exp (-(c * T' i p.2)) := by
    funext p; rw [← Real.exp_add]; congr 1; ring
  have hs := (h i).1.mul_of_nonneg (h' i).1 (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  rw [e]
  refine ⟨hs, ?_⟩
  rw [((h i).1.hasSum.mul (h' i).1.hasSum hs).tsum_eq]
  exact mul_le_mul (h i).2 (h' i).2 (tsum_nonneg fun _ => (Real.exp_pos _).le) hB

theorem SU.equiv {T : I → Y → ℝ} (h : SU T) (e : Z ≃ Y) : SU fun i z => T i (e z) := fun c hc => by
  obtain ⟨B, hB, h⟩ := h c hc
  refine ⟨B, hB, fun i => ⟨(e.summable_iff (f := fun y => Real.exp (-(c * T i y)))).2 (h i).1, ?_⟩⟩
  rw [e.tsum_eq fun y => Real.exp (-(c * T i y))]
  exact (h i).2

theorem SU.reindex {T : I → Y → ℝ} (h : SU T) (a : Z → I) : SU fun z y => T (a z) y := fun c hc => by
  obtain ⟨B, hB, h⟩ := h c hc
  exact ⟨B, hB, fun z => h (a z)⟩

theorem SU.pow {T : I → Y → ℝ} (h : SU T) : ∀ m : ℕ, SU fun i (l : Fin m → Y) => ∑ r, T i (l r)
  | 0 => fun c _ => ⟨1, zero_le_one, fun i => ⟨Summable.of_finite, by rw [tsum_fintype]; simp⟩⟩
  | m + 1 => by
    have h1 := (h.prod (h.pow m)).equiv (Fin.consEquiv fun _ : Fin (m + 1) => Y).symm
    refine (funext fun i => funext fun l => ?_ : (fun i (l : Fin (m + 1) → Y) => ∑ r, T i (l r)) = _) ▸ h1
    rw [Fin.sum_univ_succ]
    rfl

theorem FB.sm {S r : I × Y → ℝ} {f : I × Y → T3} {T : I → Y → ℝ} (hf : FB S r f) (hT : SU T) {M : ℝ} (hM : 0 < M)
    (h : ∀ p, T p.1 p.2 ≤ M * S p) (r' : I → ℝ) (hr : ∀ p, r p = r' p.1) (hr0 : ∀ i, 0 ≤ r' i) :
    (∀ i, Sm fun y => f (i, y)) ∧ FB (fun _ => 0) r' fun i => ∑' y, f (i, y) := by
  obtain ⟨κ, hκ, C, hC, k, hf⟩ := hf
  obtain ⟨B, hB, hT⟩ := hT (κ / M) (div_pos hκ hM)
  have h1 : ∀ i y, n3 (f (i, y)) ≤ C * (1 + r' i) ^ k * Real.exp (-(κ / M * T i y)) := fun i y => by
    refine (hf (i, y)).trans ?_
    rw [hr]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (mul_nonneg hC (pow_nonneg (by linarith [hr0 i]) _))
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc κ * T i y ≤ κ * (M * S (i, y)) := mul_le_mul_of_nonneg_left (h (i, y)) hκ.le
      _ = _ := by ring
  have h2 : ∀ i, Sm fun y => f (i, y) := fun i => Sm.of_le ((hT i).1.mul_left _) (h1 i)
  refine ⟨h2, 1, one_pos, C * B, mul_nonneg hC hB, k, fun i => ?_⟩
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
  calc n3 (∑' y, f (i, y)) ≤ ∑' y, n3 (f (i, y)) := n3_tsum_le (h2 i)
    _ ≤ ∑' y, C * (1 + r' i) ^ k * Real.exp (-(κ / M * T i y)) := (h2 i).tsum_le_tsum (h1 i) ((hT i).1.mul_left _)
    _ = C * (1 + r' i) ^ k * ∑' y, Real.exp (-(κ / M * T i y)) := tsum_mul_left
    _ ≤ C * (1 + r' i) ^ k * B := mul_le_mul_of_nonneg_left (hT i).2 (mul_nonneg hC (pow_nonneg (by linarith [hr0 i]) _))
    _ = _ := by ring

end Cls

/-! ## The labels of the lattice -/

theorem su_site {S : Type} {dS : SiteData S} (hF : SOk dS) (hE : FinCell dS) :
    SU fun (p : Dir → ℝ) (s : S) => enorm4 (dS.pos s - p) := fun c hc => by
  have h0 := summable_sites hF hE hc 0
  refine ⟨Real.exp (2 * c) * ∑' s, Real.exp (-(c * enorm4 (dS.pos s - 0))), mul_nonneg (Real.exp_pos _).le
    (tsum_nonneg fun _ => (Real.exp_pos _).le), fun p => ⟨summable_sites hF hE hc p, ?_⟩⟩
  set u : Pt ℤ := fun k => ⌊p k⌋ with hu
  have hq : enorm4 (p - ptR u) ≤ 2 := by
    have := YMFlow.Lib.Misc.enorm4_le_of (v := p - ptR u) zero_le_one fun i => by
      show |p i - ((⌊p i⌋ : ℤ) : ℝ)| ≤ 1
      rw [abs_le]
      exact ⟨by linarith [Int.floor_le (p i)], by linarith [Int.lt_floor_add_one (p i)]⟩
    linarith
  have hb := hF.bij u
  have e : ∑' s, Real.exp (-(c * enorm4 (dS.pos s - p))) = ∑' s, Real.exp (-(c * enorm4 (dS.pos (dS.shift u s) - p))) :=
    ((Equiv.ofBijective _ hb).tsum_eq fun s => Real.exp (-(c * enorm4 (dS.pos s - p)))).symm
  rw [e, ← tsum_mul_left]
  have h1 : ∀ s, Real.exp (-(c * enorm4 (dS.pos (dS.shift u s) - p))) ≤ Real.exp (2 * c) * Real.exp (-(c * enorm4 (dS.pos s - 0))) := fun s => by
    rw [← Real.exp_add, hF.pos, sub_zero]
    refine Real.exp_le_exp.2 ?_
    have h2 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos s + ptR u - p) (p - ptR u)
    rw [show dS.pos s + ptR u - p + (p - ptR u) = dS.pos s by abel] at h2
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl hq)) hc.le
    linarith
  exact ((Equiv.ofBijective _ hb).summable_iff (f := fun s => Real.exp (-(c * enorm4 (dS.pos s - p)))).2
    (summable_sites hF hE hc p) |>.tsum_le_tsum h1 (h0.mul_left _))

theorem su_lab {N : ℕ} {S : Type} {dS : SiteData S} (hF : SOk dS) (hE : FinCell dS) :
    SU fun (p : Dir → ℝ) (s : S × LieIdx N) => enorm4 (dS.pos s.1 - p) := by
  have h : SU fun (_ : Dir → ℝ) (_ : LieIdx N) => (0 : ℝ) := fun c _ =>
    ⟨Fintype.card (LieIdx N), Nat.cast_nonneg _, fun _ => ⟨Summable.of_finite, by rw [tsum_fintype]; simp⟩⟩
  simpa only [add_zero] using (su_site hF hE).prod h

/-! ## Vertices -/

/-- The bound of a vertex from all of its slots. -/
def VD {ι : Type} (p : ι → Dir → ℝ) {m : ℕ} (V : (Fin m → ι) → T3) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (is : Fin m → ι) (r₀ r : Fin m),
    n3 (V is) ≤ C * (1 + enorm4 (p (is r₀))) ^ k * Real.exp (-(κ * enorm4 (p (is r) - p (is r₀))))

theorem VD.fb {ι : Type} {p : ι → Dir → ℝ} {m : ℕ} {V : (Fin m → ι) → T3} (h : VD p V) (r₀ : Fin m) :
    FB (fun is => ∑ r, enorm4 (p (is r) - p (is r₀))) (fun is => enorm4 (p (is r₀))) V := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h
  have hm : (0 : ℝ) < m := by exact_mod_cast r₀.pos
  refine ⟨κ / m, div_pos hκ hm, C, hC, k, fun is => ?_⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun r => enorm4 (p (is r) - p (is r₀))) ⟨r₀, Finset.mem_univ _⟩
  refine (h is r₀ r).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) ?_)
  · have h1 : ∑ r, enorm4 (p (is r) - p (is r₀)) ≤ m * enorm4 (p (is r) - p (is r₀)) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun r => enorm4 (p (is r) - p (is r₀))) _ hr
      simpa using this
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    calc _ ≤ κ * (m * enorm4 (p (is r) - p (is r₀))) := mul_le_mul_of_nonneg_left h1 hκ.le
      _ = _ := by ring
  · exact mul_nonneg hC (pow_nonneg (by linarith [Lib.Misc.enorm4_nonneg (p (is r₀))]) _)

theorem ExD.fb {α β : Type} {p : α → Dir → ℝ} {q : β → Dir → ℝ} {A : α → β → T3} (h : ExD p q A) :
    FB (fun x : α × β => enorm4 (p x.1 - q x.2)) (fun x => enorm4 (p x.1)) fun x => A x.1 x.2 := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h
  exact ⟨κ, hκ, C, hC, k, fun x => h x.1 x.2⟩

end YMFlow.M3.Proofs.Graphs
