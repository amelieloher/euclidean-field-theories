module

public import SigmaModel.Proofs.Gap.OverlapTails.Basic

/-!
# The trial in depth coordinates, for `GapOverlapTails` (P2:L6084–6094)

A chart writes the sites of the rectangle as `pt v y`. A depth `δ v` along the axis is negative
behind the matched strip and positive ahead of it; on a circle it is measured from the nearer of
the two overlaps. The sets of one trial are regions of depths, and the two interaction bounds
follow from two inequalities on the cyclic distance.
-/

public section

namespace SigmaModel.GapOverlapTails

open Gap

/-- Coordinates of an `N` by `h` rectangle of sites of the torus of side `w`. -/
structure Chart (w N h : ℕ) where
  /-- The site with axis coordinate `v` and transverse coordinate `y`. -/
  pt : ℕ → ℕ → Site w w
  dist : ∀ v < N, ∀ y < h, ∀ v' < N, ∀ y' < h,
    siteDist (pt v y) (pt v' y') = cyc w ((v : ℤ) - v') + cyc w ((y : ℤ) - y')
  width : N ≤ w
  height : h ≤ w

variable {w N h : ℕ} (G : Chart w N h)

open Classical in
/-- The sites whose coordinates satisfy `P`. -/
@[expose] noncomputable def Chart.region (P : ℕ → ℕ → Prop) : Finset (Site w w) :=
  ((Finset.range N ×ˢ Finset.range h).filter fun z => P z.1 z.2).image fun z => G.pt z.1 z.2

theorem Chart.mem_region (P : ℕ → ℕ → Prop) (x : Site w w) :
    x ∈ G.region P ↔ ∃ v < N, ∃ y < h, P v y ∧ G.pt v y = x := by
  simp only [Chart.region, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨v, y, ⟨⟨hv, hy⟩, hP⟩, e⟩
    exact ⟨v, hv, y, hy, hP, e⟩
  · rintro ⟨v, hv, y, hy, hP, e⟩
    exact ⟨v, y, ⟨⟨hv, hy⟩, hP⟩, e⟩

theorem Chart.inj {v y v' y' : ℕ} (hv : v < N) (hy : y < h) (hv' : v' < N) (hy' : y' < h)
    (e : G.pt v y = G.pt v' y') : v = v' ∧ y = y' := by
  have h0 : siteDist (G.pt v y) (G.pt v' y') = 0 := by simp [e, siteDist]
  rw [G.dist v hv y hy v' hv' y' hy'] at h0
  have := G.width
  have := G.height
  exact ⟨eq_of_cyc_eq_zero (w := w) (by omega) (by omega) (by omega),
    eq_of_cyc_eq_zero (w := w) (by omega) (by omega) (by omega)⟩

theorem Chart.region_disjoint {P Q : ℕ → ℕ → Prop} (hPQ : ∀ v < N, ∀ y < h, P v y → ¬ Q v y) :
    Disjoint (G.region P) (G.region Q) := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨v, hv, y, hy, hP, e⟩ := (G.mem_region _ _).1 hx
  obtain ⟨v', hv', y', hy', hQ, e'⟩ := (G.mem_region _ _).1 hx'
  obtain ⟨rfl, rfl⟩ := G.inj hv hy hv' hy' (e.trans e'.symm)
  exact hPQ v hv y hy hP hQ

theorem Chart.region_mono {P Q : ℕ → ℕ → Prop} (hPQ : ∀ v < N, ∀ y < h, P v y → Q v y) :
    G.region P ⊆ G.region Q := by
  intro x hx
  obtain ⟨v, hv, y, hy, hP, e⟩ := (G.mem_region _ _).1 hx
  exact (G.mem_region _ _).2 ⟨v, hv, y, hy, hPQ v hv y hy hP, e⟩

theorem Chart.card_region (P : ℕ → ℕ → Prop) : (G.region P).card ≤ N * h := by
  classical
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp

theorem Chart.sum_region {P : ℕ → ℕ → Prop} [∀ v y, Decidable (P v y)] (f : Site w w → ℝ) :
    ∑ x ∈ G.region P, f x =
      ∑ z ∈ (Finset.range N ×ˢ Finset.range h).filter (fun z => P z.1 z.2), f (G.pt z.1 z.2) := by
  have e : G.region P = ((Finset.range N ×ˢ Finset.range h).filter fun z => P z.1 z.2).image
      fun z => G.pt z.1 z.2 := by
    unfold Chart.region
    congr 2
  rw [e, Finset.sum_image]
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
  obtain ⟨h1, h2⟩ := G.inj ha.1.1 ha.1.2 hb.1.1 hb.1.2 hab
  exact Prod.ext h1 h2

/-- The transverse exponential is bounded by three one-sided sums. -/
private theorem transverse [NeZero w] {c : ℝ} {y y' : ℕ} (hy : y < w)
    (hy' : y' < w) :
    Real.exp (-(c * cyc w ((y : ℤ) - y'))) ≤
      peak c y' y + peak c ((y' : ℤ) - w) y + peak c ((y' : ℤ) + w) y := by
  have n1 := peak_nonneg c y' y
  have n2 := peak_nonneg c ((y' : ℤ) - w) y
  have n3 := peak_nonneg c ((y' : ℤ) + w) y
  have key : ∀ z : ℤ, |(y : ℤ) - z| = cyc w ((y : ℤ) - y') →
      Real.exp (-(c * cyc w ((y : ℤ) - y'))) = peak c z y := by
    intro z hz
    rw [peak, hz, Int.cast_natCast]
  have h0 := abs_cases ((y : ℤ) - y')
  rcases cyc_cases (w := w) (z := (y : ℤ) - y') (by omega) (by omega) with e | e
  · rw [key y' e.symm]
    linarith
  · rcases le_or_gt y' y with hle | hlt
    · have h1 := abs_cases ((y : ℤ) - ((y' : ℤ) + w))
      rw [key ((y' : ℤ) + w) (by omega)]
      linarith
    · have h1 := abs_cases ((y : ℤ) - ((y' : ℤ) - w))
      rw [key ((y' : ℤ) - w) (by omega)]
      linarith

/-- A double sum over the coordinates of two sites whose term factorises. -/
private theorem double_sum {N h : ℕ} {e : ℕ → ℝ} {Q Y : ℕ → ℕ → ℝ} {P : ℕ → ℝ} {a b d : ℝ}
    (he : ∀ y, 0 ≤ e y) (hQ0 : ∀ y v, 0 ≤ Q y v) (hP0 : ∀ v, 0 ≤ P v)
    (hY0 : ∀ y y', 0 ≤ Y y y') (hP : ∑ v ∈ Finset.range N, P v ≤ a)
    (hY : ∀ y', ∑ y ∈ Finset.range h, Y y y' ≤ b)
    (hQ : ∀ y' < h, ∑ v ∈ Finset.range N, Q y' v ≤ d) :
    (∑ z ∈ Finset.range N ×ˢ Finset.range h, ∑ z' ∈ Finset.range N ×ˢ Finset.range h,
      e z'.2 * Q z'.2 z'.1 * (P z.1 * Y z.2 z'.2)) ≤ a * b * d * ∑ y ∈ Finset.range h, e y := by
  have ha : 0 ≤ a := (Finset.sum_nonneg fun v _ => hP0 v).trans hP
  have hb : 0 ≤ b := (Finset.sum_nonneg fun y _ => hY0 y 0).trans (hY 0)
  have h2 : ∀ v' y', (∑ z ∈ Finset.range N ×ˢ Finset.range h,
      e y' * Q y' v' * (P z.1 * Y z.2 y')) ≤ e y' * Q y' v' * (a * b) := by
    intro v' y'
    rw [← Finset.mul_sum, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hP (hY y') (Finset.sum_nonneg fun _ _ => hY0 _ _) ha)
      (mul_nonneg (he _) (hQ0 _ _))
  rw [Finset.sum_comm, Finset.sum_product_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun y' hy' => ?_
  refine (Finset.sum_le_sum fun v' _ => h2 v' y').trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hQ y' (Finset.mem_range.1 hy')) (he _)) (mul_nonneg ha hb)).trans_eq ?_
  ring

/-- The axial exponential across a gap of length `μ`. -/
private theorem axial {w v v' μ : ℕ} {c : ℝ} (hc : 0 < c) (za : Fin 3 → ℤ) (zb : Fin 4 → ℤ)
    (F : ∃ i j, (μ : ℤ) + |(v : ℤ) - za i| + |(v' : ℤ) - zb j| ≤ cyc w ((v : ℤ) - v')) :
    Real.exp (-(c * cyc w ((v : ℤ) - v'))) ≤
      Real.exp (-c * μ) * (∑ i, peak c (za i) v) * ∑ j, peak c (zb j) v' := by
  obtain ⟨i, j, hij⟩ := F
  have hle : (μ : ℝ) + ((|(v : ℤ) - za i| : ℤ) : ℝ) + ((|(v' : ℤ) - zb j| : ℤ) : ℝ) ≤
      (cyc w ((v : ℤ) - v') : ℝ) := by
    exact_mod_cast hij
  have h3 : Real.exp (-(c * cyc w ((v : ℤ) - v'))) ≤
      Real.exp (-c * μ) * peak c (za i) v * peak c (zb j) v' := by
    unfold peak
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hle hc.le]
  refine h3.trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ?_
    (peak_nonneg _ _ _)
    (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => peak_nonneg _ _ _))
  · exact Finset.single_le_sum (f := fun i => peak c (za i) v)
      (fun _ _ => peak_nonneg _ _ _) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun j => peak c (zb j) v')
      (fun _ _ => peak_nonneg _ _ _) (Finset.mem_univ j)

/-- The interaction between the sites ahead of the strip and the sites behind it. -/
theorem Chart.near [NeZero w] {c C S : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hS : ∀ (n : ℕ) (z : ℤ), ∑ v ∈ Finset.range n, peak c z v ≤ S)
    (δ : ℕ → ℤ) (u : ℕ → ℕ) (B : ℕ) (hu : ∀ y < h, u y ≤ B)
    (za : Fin 3 → ℤ) (zb : ℕ → Fin 4 → ℤ)
    (F : ∀ μ ≤ B, ∀ v < N, ∀ v' < N, 0 < δ v → δ v' < -(μ : ℤ) →
      ∃ i j, (μ : ℤ) + |(v : ℤ) - za i| + |(v' : ℤ) - zb μ j| ≤ cyc w ((v : ℤ) - v')) :
    interaction C c (G.region fun v y => (u y : ℤ) < δ v)
        (G.region fun v y => δ v < -(u y : ℤ)) ≤
      C * (36 * S ^ 3) * ∑ y ∈ Finset.range h, Real.exp (-c * u y) := by
  classical
  have hw := G.height
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun y => Real.exp (-c * u y) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → ℕ → ℝ, Y = fun y y' : ℕ =>
    peak c y' y + peak c ((y' : ℤ) - w) y + peak c ((y' : ℤ) + w) y := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : ℕ → ℝ, P = fun v => ∑ i, peak c (za i) v := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℕ → ℕ → ℝ, Q = fun y v => ∑ j, peak c (zb (u y) j) v := ⟨_, rfl⟩
  have he0 : ∀ y, 0 ≤ e y := fun y => by
    rw [he]
    exact (Real.exp_pos _).le
  have hY0 : ∀ y y', 0 ≤ Y y y' := fun y y' => by
    rw [hYd]
    exact add_nonneg (add_nonneg (peak_nonneg _ _ _) (peak_nonneg _ _ _)) (peak_nonneg _ _ _)
  have hP0 : ∀ v, 0 ≤ P v := fun v => by
    rw [hPd]
    exact Finset.sum_nonneg fun _ _ => peak_nonneg _ _ _
  have hQ0 : ∀ y v, 0 ≤ Q y v := fun y v => by
    rw [hQd]
    exact Finset.sum_nonneg fun _ _ => peak_nonneg _ _ _
  have hg : ∀ z z' : ℕ × ℕ, 0 ≤ e z'.2 * Q z'.2 z'.1 * (P z.1 * Y z.2 z'.2) :=
    fun z z' => mul_nonneg (mul_nonneg (he0 _) (hQ0 _ _)) (mul_nonneg (hP0 _) (hY0 _ _))
  have term : ∀ v < N, ∀ y < h, ∀ v' < N, ∀ y' < h, (u y : ℤ) < δ v → δ v' < -(u y' : ℤ) →
      Real.exp (-c * siteDist (G.pt v y) (G.pt v' y')) ≤
        e y' * Q y' v' * (P v * Y y y') := by
    intro v hv y hy v' hv' y' hy' h1 h2
    have hx : Real.exp (-(c * cyc w ((v : ℤ) - v'))) ≤ e y' * P v * Q y' v' := by
      rw [he, hPd, hQd]
      exact axial hc za (zb (u y'))
        (F (u y') (hu y' hy') v hv v' hv' (by omega) h2)
    have hz : Real.exp (-(c * cyc w ((y : ℤ) - y'))) ≤ Y y y' := by
      rw [hYd]
      exact transverse (w := w) (c := c) (y := y) (y' := y') (by omega) (by omega)
    rw [G.dist v hv y hy v' hv' y' hy', Nat.cast_add, neg_mul, mul_add, neg_add, Real.exp_add]
    refine (mul_le_mul hx hz (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (he0 _) (hP0 _)) (hQ0 _ _))).trans_eq ?_
    ring
  have h1 : (∑ x ∈ G.region fun v y => (u y : ℤ) < δ v,
      ∑ x' ∈ G.region fun v y => δ v < -(u y : ℤ), Real.exp (-c * siteDist x x')) ≤
      ∑ z ∈ Finset.range N ×ˢ Finset.range h, ∑ z' ∈ Finset.range N ×ˢ Finset.range h,
        e z'.2 * Q z'.2 z'.1 * (P z.1 * Y z.2 z'.2) := by
    rw [G.sum_region]
    refine le_trans (Finset.sum_le_sum fun z hz => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun z : ℕ × ℕ => (u z.2 : ℤ) < δ z.1) _)
        fun z _ _ => Finset.sum_nonneg fun z' _ => hg z z')
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hz
    rw [G.sum_region]
    refine le_trans (Finset.sum_le_sum fun z' hz' => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun z : ℕ × ℕ => δ z.1 < -(u z.2 : ℤ)) _) fun z' _ _ => hg z z')
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hz'
    exact term _ hz.1.1 _ hz.1.2 _ hz'.1.1 _ hz'.1.2 hz.2 hz'.2
  have hP : ∑ v ∈ Finset.range N, P v ≤ 3 * S := by
    rw [hPd, Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => hS N (za i)).trans_eq ?_
    simp
  have hQ : ∀ y' < h, ∑ v ∈ Finset.range N, Q y' v ≤ 4 * S := by
    intro y' _
    rw [hQd, Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hS N (zb (u y') j)).trans_eq ?_
    simp
  have hY : ∀ y', ∑ y ∈ Finset.range h, Y y y' ≤ 3 * S := by
    intro y'
    simp only [hYd, Finset.sum_add_distrib]
    linarith [hS h y', hS h ((y' : ℤ) - w), hS h ((y' : ℤ) + w)]
  have h3 := double_sum he0 hQ0 hP0 hY0 hP hY hQ
  have h4 : 3 * S * (3 * S) * (4 * S) = 36 * S ^ 3 := by ring
  rw [h4, he] at h3
  unfold interaction
  rw [mul_assoc]
  rw [he] at h1
  exact mul_le_mul_of_nonneg_left (h1.trans h3) hC.le

/-- The interaction between the sites beyond the extension and the sites behind the strip. -/
theorem Chart.far {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (δ : ℕ → ℤ) (u : ℕ → ℕ) (B : ℕ)
    (F : ∀ v < N, ∀ v' < N, (B : ℤ) < δ v → δ v' < 0 → B ≤ cyc w ((v : ℤ) - v')) :
    interaction C c (G.region fun v _ => (B : ℤ) < δ v)
        (G.region fun v y => δ v < -(u y : ℤ)) ≤
      C * ((N * h : ℕ) : ℝ) ^ 2 * Real.exp (-(c * B)) := by
  have term : ∀ x ∈ G.region (fun v _ => (B : ℤ) < δ v),
      ∀ x' ∈ G.region (fun v y => δ v < -(u y : ℤ)),
      Real.exp (-c * siteDist x x') ≤ Real.exp (-(c * B)) := by
    intro x hx x' hx'
    obtain ⟨v, hv, y, hy, h1, rfl⟩ := (G.mem_region _ _).1 hx
    obtain ⟨v', hv', y', hy', h2, rfl⟩ := (G.mem_region _ _).1 hx'
    have h3 := F v hv v' hv' h1 (by omega)
    have h4 : B ≤ siteDist (G.pt v y) (G.pt v' y') := by
      rw [G.dist v hv y hy v' hv' y' hy']
      omega
    have h5 : (B : ℝ) ≤ siteDist (G.pt v y) (G.pt v' y') := by exact_mod_cast h4
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left h5 hc.le]
  unfold interaction
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' => term x hx x' hx').trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [sq, mul_assoc]
  refine mul_le_mul (by exact_mod_cast G.card_region _)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast G.card_region _) (Real.exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Nat.cast_nonneg _)

/-- The sets of one trial and their geometry, in depth coordinates. -/
theorem Chart.sets [NeZero w] (δ : ℕ → ℤ) (u : ℕ → ℕ) (B : ℕ) (hu : ∀ y < h, u y ≤ B) :
    let S := Finset.univ \ G.region fun v _ => -(B : ℤ) ≤ δ v
    let S' := Finset.univ \ G.region fun v _ => (B : ℤ) < δ v
    let E := Finset.univ \ G.region fun _ _ => True
    let T₁ := G.region fun v y => -(u y : ℤ) ≤ δ v ∧ δ v ≤ u y
    let T₂ := G.region fun v y => (u y : ℤ) < δ v ∧ δ v ≤ B
    let A₁ := G.region fun v y => (u y : ℤ) < δ v
    let B₁ := G.region fun v y => δ v < -(u y : ℤ)
    (Disjoint S T₁ ∧ Disjoint S T₂ ∧ Disjoint T₁ T₂ ∧ T₁ ⊆ S' ∧ T₂ ⊆ S') ∧
      (Disjoint A₁ B₁ ∧ Disjoint A₁ (S ∪ T₁) ∧ A₁ ∪ B₁ ∪ (S ∪ T₁) = Finset.univ ∧
        T₂ ⊆ A₁ ∧ (∀ x ∈ S ∪ T₁, x ∉ B₁ → x ∈ E ∨ x ∈ T₁)) ∧
      Disjoint (G.region fun v _ => (B : ℤ) < δ v) B₁ ∧
      (∀ x ∈ S', x ∉ B₁ → x ∈ E ∨ x ∈ T₁ ∨ x ∈ T₂) := by
  intro S S' E T₁ T₂ A₁ B₁
  have compl : ∀ P Q : ℕ → ℕ → Prop, (∀ v < N, ∀ y < h, Q v y → ¬ P v y) →
      G.region Q ⊆ Finset.univ \ G.region P := by
    intro P Q hPQ x hx
    exact Finset.mem_sdiff.2
      ⟨Finset.mem_univ _, Finset.disjoint_left.1 (G.region_disjoint hPQ) hx⟩
  have away : ∀ P Q : ℕ → ℕ → Prop, (∀ v < N, ∀ y < h, Q v y → P v y) →
      Disjoint (Finset.univ \ G.region P) (G.region Q) := fun P Q hPQ =>
    Finset.sdiff_disjoint.mono_right (G.region_mono hPQ)
  have h1 : Disjoint S T₁ := away _ _ fun v _ y hy h => by
    have := hu y hy
    omega
  have h2 : Disjoint S T₂ := away _ _ fun v _ y _ h => by omega
  refine ⟨⟨h1, h2, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact G.region_disjoint fun v _ y _ h h' => by omega
  · exact compl _ _ fun v _ y hy h => by
      have := hu y hy
      omega
  · exact compl _ _ fun v _ y _ h => by omega
  · exact G.region_disjoint fun v _ y _ h h' => by omega
  · refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (away _ _ fun v _ y _ h => by omega).symm
    · exact G.region_disjoint fun v _ y _ h h' => by omega
  · refine Finset.eq_univ_of_forall fun x => ?_
    simp only [Finset.mem_union]
    by_cases hx : x ∈ G.region fun _ _ => True
    · obtain ⟨v, hv, y, hy, -, rfl⟩ := (G.mem_region _ _).1 hx
      have key : ∀ P : ℕ → ℕ → Prop, P v y → G.pt v y ∈ G.region P := fun P hP =>
        (G.mem_region _ _).2 ⟨v, hv, y, hy, hP, rfl⟩
      rcases lt_or_ge (u y : ℤ) (δ v) with a | a
      · exact .inl (.inl (key _ a))
      rcases lt_or_ge (δ v) (-(u y : ℤ)) with b | b
      · exact .inl (.inr (key _ b))
      exact .inr (.inr (key _ ⟨b, a⟩))
    · refine .inr (.inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => hx ?_⟩))
      exact G.region_mono (fun _ _ _ _ _ => trivial) h
  · exact G.region_mono fun v _ y _ h => h.1
  · intro x hx hxB
    rcases Finset.mem_union.1 hx with hx | hx
    · by_cases hx' : x ∈ G.region fun _ _ => True
      · obtain ⟨v, hv, y, hy, -, rfl⟩ := (G.mem_region _ _).1 hx'
        refine absurd ((G.mem_region _ _).2 ⟨v, hv, y, hy, ?_, rfl⟩) hxB
        have := hu y hy
        have : ¬ -(B : ℤ) ≤ δ v := fun h =>
          (Finset.mem_sdiff.1 hx).2 ((G.mem_region _ _).2 ⟨v, hv, y, hy, h, rfl⟩)
        omega
      · exact .inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx'⟩)
    · exact .inr hx
  · exact G.region_disjoint fun v _ y _ h h' => by omega
  · intro x hx hxB
    by_cases hx' : x ∈ G.region fun _ _ => True
    · obtain ⟨v, hv, y, hy, -, rfl⟩ := (G.mem_region _ _).1 hx'
      have key : ∀ P : ℕ → ℕ → Prop, P v y → G.pt v y ∈ G.region P := fun P hP =>
        (G.mem_region _ _).2 ⟨v, hv, y, hy, hP, rfl⟩
      have a : ¬ (B : ℤ) < δ v := fun h => (Finset.mem_sdiff.1 hx).2 (key _ h)
      have b : ¬ δ v < -(u y : ℤ) := fun h => hxB (key _ h)
      rcases lt_or_ge (u y : ℤ) (δ v) with d | d
      · exact .inr (.inr (key _ ⟨d, by omega⟩))
      · exact .inr (.inl (key _ ⟨by omega, d⟩))
    · exact .inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx'⟩)

end SigmaModel.GapOverlapTails
