module

public import SigmaModel.Statements.Loc.PressureMesh
public import SigmaModel.Statements.Loc.Rectangle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! t.loc.pressure (L3202–L3216) from the node estimate, shape bound and rectangle convexity. -/

@[expose] public section

namespace SigmaModel

/-- Slopes of a convex sequence increase. -/
private theorem slope_le (g : ℕ → ℝ) (a : ℕ) (hg : ∀ m ≥ a, 2 * g (m + 1) ≤ g m + g (m + 2)) :
    ∀ k h : ℕ, k ≤ h → (h : ℝ) * (g (a + k) - g a) ≤ k * (g (a + h) - g a) := by
  have h1 : ∀ k : ℕ, g (a + k) - g a ≤ k * (g (a + k + 1) - g (a + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hg (a + k) (by omega)
      have e1 : a + (k + 1) = a + k + 1 := by omega
      have e2 : a + (k + 1) + 1 = a + k + 2 := by omega
      rw [e2, e1]
      push_cast
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  intro k h hkh
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkh
  clear hkh
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 := h1 (k + m)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rcases Nat.eq_zero_or_pos (k + m) with h0 | hpos
    · have : k = 0 := by omega
      subst this; simp
    have hp : (0 : ℝ) < (k : ℝ) + m := by exact_mod_cast hpos
    have e : a + (k + (m + 1)) = a + (k + m) + 1 := by omega
    rw [e]
    push_cast at ih h2 ⊢
    have h3 : (k + m + 1 : ℝ) * (g (a + (k + m)) - g a) ≤
        (k + m) * (g (a + (k + m) + 1) - g a) := by nlinarith
    -- multiply by k, divide by k + m
    have h4 : ((k : ℝ) + m) * ((k + (m + 1)) * (g (a + k) - g a)) ≤
        (k + m) * (k * (g (a + (k + m) + 1) - g a)) := by
      have a1 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ k + m + 1)
      have a2 := mul_le_mul_of_nonneg_left h3 hk
      nlinarith
    exact le_of_mul_le_mul_left h4 hp

/-- Both one-dimensional comparisons of L3214 at a mesh point `a` with `3 + h ≤ a`. -/
private theorem bracket (g : ℕ → ℝ) (hg : ∀ m ≥ 3, 2 * g (m + 1) ≤ g m + g (m + 2))
    (a h t : ℕ) (hh : 1 ≤ h) (ha : 3 + h ≤ a) (h1 : a ≤ t) (h2 : t ≤ a + h) :
    let x := ((t : ℝ) - a) / h
    0 ≤ x ∧ x ≤ 1 ∧ g t ≤ (1 - x) * g a + x * g (a + h) ∧
      (1 + x) * g a - x * g (a - h) ≤ g t := by
  intro x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hk : k ≤ h := by omega
  have hx : x = k / h := by simp [x]
  have hkh : (k : ℝ) ≤ h := by exact_mod_cast hk
  have up := slope_le g a (fun m hm => hg m (by omega)) k h hk
  have lo := slope_le g (a - h) (fun m hm => hg m (by omega)) h (h + k) (by omega)
  rw [show a - h + h = a by omega, show a - h + (h + k) = a + k by omega] at lo
  push_cast at lo
  refine ⟨by rw [hx]; positivity, by rw [hx]; exact (div_le_one hh').mpr hkh, ?_, ?_⟩
  · have : (h : ℝ) * g (a + k) ≤ h * ((1 - x) * g a + x * g (a + h)) := by
      rw [hx]; field_simp; linarith
    exact le_of_mul_le_mul_left this hh'
  · have : (h : ℝ) * ((1 + x) * g a - x * g (a - h)) ≤ h * g (a + k) := by
      rw [hx]; field_simp; linarith
    exact le_of_mul_le_mul_left this hh'

/-- The two successive comparisons of L3212-L3216, as a pure statement. -/
theorem locConvexInterpolation (G R : ℕ → ℕ → ℝ) (t w h : ℕ) (η ω : ℝ) (hη : 0 ≤ η) (hω : 0 ≤ ω)
    (hh : 1 ≤ h) (ht : 3 + h ≤ h * (t / h)) (hw : 3 + h ≤ h * (w / h))
    (hG : ∀ a c, 3 ≤ a → 3 ≤ c → 2 * G (a + 1) c ≤ G a c + G (a + 2) c ∧
      2 * G a (c + 1) ≤ G a c + G a (c + 2))
    (hnode : ∀ a ∈ ({h * (t / h) - h, h * (t / h), h * (t / h) + h} : Finset ℕ),
      ∀ c ∈ ({h * (w / h) - h, h * (w / h), h * (w / h) + h} : Finset ℕ), |G a c - R a c| ≤ η)
    (hRt : let t₀ := h * (t / h)
      let x := ((t : ℝ) - t₀) / h
      |R t w - ((1 - x) * R t₀ w + x * R (t₀ + h) w)| ≤ ω ∧
      |R t w - ((1 + x) * R t₀ w - x * R (t₀ - h) w)| ≤ ω)
    (hRw : let w₀ := h * (w / h)
      let y := ((w : ℝ) - w₀) / h
      ∀ a ∈ ({h * (t / h) - h, h * (t / h), h * (t / h) + h} : Finset ℕ),
        |R a w - ((1 - y) * R a w₀ + y * R a (w₀ + h))| ≤ ω ∧
        |R a w - ((1 + y) * R a w₀ - y * R a (w₀ - h))| ≤ ω) :
    |G t w - R t w| ≤ 7 * η + 4 * ω := by
  have hh0 : 0 < h := hh
  have t1 : h * (t / h) ≤ t := Nat.mul_div_le t h
  have t2 : t ≤ h * (t / h) + h := (Nat.lt_mul_div_succ t hh0).le.trans (by rw [Nat.mul_succ])
  have w1 : h * (w / h) ≤ w := Nat.mul_div_le w h
  have w2 : w ≤ h * (w / h) + h := (Nat.lt_mul_div_succ w hh0).le.trans (by rw [Nat.mul_succ])
  generalize ht₀ : h * (t / h) = t₀ at *
  generalize hw₀ : h * (w / h) = w₀ at *
  dsimp only at hRt hRw
  have row : ∀ a ∈ ({t₀ - h, t₀, t₀ + h} : Finset ℕ),
      G a w ≤ R a w + η + ω ∧ R a w - 3 * η - ω ≤ G a w := by
    intro a ha
    have ha3 : 3 ≤ a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    obtain ⟨y0, y1, up, lo⟩ := bracket (fun c => G a c) (fun m hm => (hG a m ha3 hm).2)
      w₀ h w hh hw w1 w2
    have n0 := abs_le.mp (hnode a ha (w₀ - h) (by simp))
    have n1 := abs_le.mp (hnode a ha w₀ (by simp))
    have n2 := abs_le.mp (hnode a ha (w₀ + h) (by simp))
    have r1 := abs_le.mp (hRw a ha).1
    have r2 := abs_le.mp (hRw a ha).2
    set y := ((w : ℝ) - w₀) / h
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left n1.2 (by linarith : (0 : ℝ) ≤ 1 - y),
        mul_le_mul_of_nonneg_left n2.2 y0]
    · nlinarith [mul_le_mul_of_nonneg_left n1.1 (by linarith : (0 : ℝ) ≤ 1 + y),
        mul_le_mul_of_nonneg_left n0.2 y0, mul_le_mul_of_nonneg_right y1 hη]
  obtain ⟨x0, x1, up, lo⟩ := bracket (fun a => G a w) (fun m hm => (hG m w hm (by omega)).1)
    t₀ h t hh ht t1 t2
  have c0 := row (t₀ - h) (by simp)
  have c1 := row t₀ (by simp)
  have c2 := row (t₀ + h) (by simp)
  have r1 := abs_le.mp hRt.1
  have r2 := abs_le.mp hRt.2
  set x := ((t : ℝ) - t₀) / h
  have hs : 0 ≤ η + ω := add_nonneg hη hω
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left c1.2 (by linarith : (0 : ℝ) ≤ 1 + x),
      mul_le_mul_of_nonneg_left c0.1 x0, mul_le_mul_of_nonneg_right x1 hη,
      mul_le_mul_of_nonneg_right x1 hω]
  · nlinarith [mul_le_mul_of_nonneg_left c1.1 (by linarith : (0 : ℝ) ≤ 1 - x),
      mul_le_mul_of_nonneg_left c2.1 x0]

/-- t.loc.pressure from the nodes, the shape and the convexity of l.loc.rectangle. -/
theorem locPressureFromNodes (nodes : LocPressureNodes.Stmt) (shape : LocShapeInterpolation.Stmt)
    (rect : LocRectanglePressure.Stmt) : LocPressure.Stmt := by
  intro n hn
  obtain ⟨A, hA⟩ := nodes n hn
  refine ⟨A, fun r₀ r₁ hr₀ hr₁ => ?_⟩
  obtain ⟨C, B₀, hC, hB₀, hnodes⟩ := hA r₀ r₁ hr₀ hr₁
  obtain ⟨C', hC', hshape⟩ := shape n hn r₀ r₁ hr₀ hr₁
  refine ⟨7 * C + 4 * (C' * C), B₀, by positivity, hB₀, ?_⟩
  intro β p hp t w _ _ ht hw hasp B hB hBB
  have hB1 : 1 < B := hB₀.trans_le hBB
  have herr : 0 ≤ locPressureErr A w B := by
    have := Real.log_nonneg hB1.le
    have : 0 < B := by linarith
    unfold locPressureErr
    positivity
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hB.2.1
  suffices h : |excess n β p t w - locPressureRef n B t w| ≤
      (7 * C + 4 * (C' * C)) * locPressureErr A w B by
    have e : excess n β p t w - ((n : ℝ) - 1) / 2 * Real.log B -
        locPressureShape n ((t : ℝ) / w) = excess n β p t w - locPressureRef n B t w := by
      unfold locPressureRef; ring
    rw [e]; exact h
  rcases hnodes β p hp t w ht hw hasp B hB hBB with h | ⟨h, hh, hth, hwh, hsmall, hval⟩
  · refine h.trans (mul_le_mul_of_nonneg_right ?_ herr)
    nlinarith [mul_pos hC' hC]
  obtain ⟨hR1, hR2⟩ := hshape B t w h (zero_lt_one.trans hB1) hasp hh hth hwh
  have hω : C' * ((h : ℝ) / w) ^ 2 ≤ C' * C * locPressureErr A w B := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall hC'.le
  have hh0 : 0 < h := hh
  have t1 : h * (t / h) ≤ t := Nat.mul_div_le t h
  have t2 : t ≤ h * (t / h) + h := (Nat.lt_mul_div_succ t hh0).le.trans (by rw [Nat.mul_succ])
  have w1 : h * (w / h) ≤ w := Nat.mul_div_le w h
  have w2 : w ≤ h * (w / h) + h := (Nat.lt_mul_div_succ w hh0).le.trans (by rw [Nat.mul_succ])
  let G : ℕ → ℕ → ℝ := fun a c => if ha : a = 0 then 0 else if hc : c = 0 then 0 else
    @excess n β p a c ⟨ha⟩ ⟨hc⟩
  have hGe : ∀ (a c : ℕ) [ia : NeZero a] [ic : NeZero c], G a c = excess n β p a c := by
    intro a c ia ic
    simp [G, ia.out, ic.out]
  have near : ∀ s : ℕ, 3 + h ≤ h * (s / h) → h * (s / h) ≤ s → s ≤ h * (s / h) + h →
      ∀ a ∈ ({h * (s / h) - h, h * (s / h), h * (s / h) + h} : Finset ℕ),
        3 ≤ a ∧ h ∣ a ∧ |(a : ℝ) - s| ≤ 2 * h := by
    intro s h1 h2 h3 a ha
    have hd : h ∣ h * (s / h) := Dvd.intro _ rfl
    have h2' : ((h * (s / h) : ℕ) : ℝ) ≤ s := by exact_mod_cast h2
    have h3' : (s : ℝ) ≤ (h * (s / h) : ℕ) + h := by exact_mod_cast h3
    have hh' : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨by omega, Nat.dvd_sub hd (dvd_refl h), ?_⟩
      rw [Nat.cast_sub (by omega), abs_le]; constructor <;> linarith
    · refine ⟨by omega, hd, ?_⟩
      rw [abs_le]; constructor <;> linarith
    · refine ⟨by omega, (Nat.dvd_add hd (dvd_refl h)), ?_⟩
      rw [Nat.cast_add, abs_le]; constructor <;> linarith
  have key := locConvexInterpolation G (locPressureRef n B) t w h (C * locPressureErr A w B)
    (C' * C * locPressureErr A w B) (by positivity) (by positivity) hh hth hwh ?_ ?_ ?_ ?_
  · rw [hGe t w] at key
    refine key.trans (le_of_eq (by ring))
  · intro a c ha hc
    have : NeZero a := ⟨by omega⟩
    have : NeZero c := ⟨by omega⟩
    have hr := rect n hn β p hβ hp a c ha hc
    rw [hGe a c, hGe (a + 1) c, hGe (a + 2) c, hGe a (c + 1), hGe a (c + 2)]
    exact ⟨hr.2.1, hr.2.2.1⟩
  · intro a ha c hc
    obtain ⟨a0, a1, a2⟩ := near t hth t1 t2 a ha
    obtain ⟨c0, c1, c2⟩ := near w hwh w1 w2 c hc
    have : NeZero a := ⟨by omega⟩
    have : NeZero c := ⟨by omega⟩
    rw [hGe a c]
    exact hval a c a0 c0 a1 c1 a2 c2
  · have := hR1 w (by simp)
    exact ⟨this.1.trans hω, this.2.trans hω⟩
  · intro w₀ y a ha
    have := hR2 a (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      tauto)
    exact ⟨this.1.trans hω, this.2.trans hω⟩

/-- The signed bracket interface follows from the assembled estimate by taking the target
as a one-point mesh. The proof of the estimate uses the actual neighboring nodes. -/
theorem locPressureMeshAssembly (nodes : LocPressureNodes.Stmt)
    (shape : LocShapeInterpolation.Stmt) (rect : LocRectanglePressure.Stmt) :
    LocPressureMesh.Stmt := by
  intro n hn
  obtain ⟨A, hA⟩ := locPressureFromNodes nodes shape rect n hn
  refine ⟨A, fun r₀ r₁ hr₀ hr₁ => ?_⟩
  obtain ⟨C, B₀, hC, hB₀, est⟩ := hA r₀ r₁ hr₀ hr₁
  refine ⟨C, B₀, hC, hB₀, ?_⟩
  intro β p hp t w _ _ ht hw hasp B hB hlarge err ref
  have ht' : t - 3 + 3 = t := by omega
  have hw' : w - 3 + 3 = w := by omega
  have h := est β p hp t w ht hw hasp B hB hlarge
  have href : |excess n β p t w - ref t w| ≤ C * err := by
    simpa only [ref, err, sub_sub] using h
  refine ⟨1, fun _ => t - 3, fun _ => w - 3, fun _ => 1, fun _ => 1, ?_⟩
  have herr : 0 ≤ C * err := (abs_nonneg _).trans href
  norm_num [ht', hw', href, herr]

end SigmaModel

