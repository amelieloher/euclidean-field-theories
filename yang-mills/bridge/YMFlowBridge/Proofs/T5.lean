/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7); nothing is copied from it.
-/
import YMFlowBridge.Statements.Average
import YMFlowBridge.Statements.Local
import YMFlowBridge.Statements.Group
import YM.PREC.Derivative

/-!
# Proof of T5

The derivative at the flat field.

* `q_i(1) = 1`: T4.0 on the torus of side `b` and OpenAI's `Push.settled`.
* The derivative: OpenAI's `Push.prices` on the torus of side `16 b`, where the cover field `exp(tA)` is the
  periodic image of `A` on the window; T4.0 and the locality of T4.1 pass from the torus to the cover, T0c
  identifies the exponentials. `Push.income_eq` writes the derivative as `Σ_k w(k) bill_k`, and the cover
  linear algebra (`lc`, `psiK`, `Fm`, `Tmap_eq`) identifies it with `Tbar b 4 8 ψ A (0, i)` for the kernel `ψ = psiK`.
* Gradients: `linkSum` of a gradient telescopes (`linkSum_grad`), which gives `Tbar_grad`.
-/

noncomputable section

namespace Bridge.T5

open YMFlow YM YM.Lattice YM.RG YM.Wilson YM.Push YM.Exterior

/-- OpenAI's step data of the proof: coarse side `c`, fine side `f = c b`, the patch `patchOf b`, the kernel `K`. -/
def sd (K : KernelChoices) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) (c f : ℕ+)
    (h : (f : ℕ) = c * b) : StepData c f :=
  ⟨patchOf b hb3 ho, K, h⟩

/-! ## Signed link counts of a walk -/

/-- The signed number of uses of each link by the walk from `x`. -/
def lc : Cover → Walk → (Edge Cover →₀ ℤ)
  | _, [] => 0
  | x, a :: l => Finsupp.single (a.used x) (if a.neg then -1 else 1) + lc (x + a.vec) l

theorem linkSum_eq {X : Type*} [AddCommGroup X] (u : Links ℤ X) (x : Cover) (W : Walk) :
    linkSum u x W = (lc x W).sum fun f n => n • u f := by
  induction W generalizing x with
  | nil => simp [linkSum, lc]
  | cons a l ih =>
    rw [linkSum, lc, Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]),
      Finsupp.sum_single_index (by simp), ih]
    split <;> simp

theorem lc_support (x : Cover) (W : Walk) (f : Edge Cover) (hf : f ∈ (lc x W).support) :
    f.1 ∈ visits x W := by
  induction W generalizing x with
  | nil => simp [lc] at hf
  | cons a l ih =>
    rw [lc] at hf
    have h := Finsupp.support_add hf
    rw [visits, List.mem_cons]
    rcases Finset.mem_union.mp h with h | h
    · have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      subst this
      by_cases ha : a.neg
      · right
        simp only [Step.used, ha, if_true, Step.vec]
        cases l <;> simp [visits, sub_eq_add_neg]
      · left; simp [Step.used, ha]
    · right; exact ih _ h

theorem mem_visits_append (z : Cover) (u v : Walk) (p : Cover) (h : p ∈ visits z (u ++ v)) :
    p ∈ visits z u ∨ p ∈ visits (Lattice.stop z u) v := by
  induction u generalizing z with
  | nil => right; simpa [Lattice.stop] using h
  | cons d u ih =>
    simp only [List.cons_append, visits, List.mem_cons] at h ⊢
    rcases h with h | h
    · left; left; exact h
    · rcases ih _ h with h | h
      · left; right; exact h
      · right; simpa [Lattice.stop] using h

theorem mem_visits_replicate (z : Cover) (n : ℕ) (s : Step) (p : Cover)
    (h : p ∈ visits z (List.replicate n s)) : ∃ m ≤ n, p = z + m • s.vec := by
  induction n generalizing z with
  | zero => simp [visits] at h; exact ⟨0, le_rfl, by simp [h]⟩
  | succ n ih =>
    rw [List.replicate_succ, visits, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨m, hm, rfl⟩ := ih _ h
      exact ⟨m + 1, by omega, by rw [succ_nsmul]; abel⟩

/-- The visited points of a straight leg between two points of an interval stay in it. -/
theorem straight_visits (z : Cover) (a : Axis) (x y : ℤ) (R : ℤ) (hz : z a = x)
    (hx : -R ≤ x ∧ x ≤ R) (hy : -R ≤ y ∧ y ≤ R) (p : Cover) (hp : p ∈ visits z (straight a (y - x))) :
    (∀ i, i ≠ a → p i = z i) ∧ (-R ≤ p a ∧ p a ≤ R) := by
  obtain ⟨m, hm, rfl⟩ := mem_visits_replicate _ _ _ _ hp
  have hm' : (m : ℤ) ≤ |y - x| := by
    have := Int.natCast_natAbs (y - x)
    exact_mod_cast (Int.ofNat_le.mpr hm).trans_eq this
  by_cases hd : y - x < 0
  · simp only [hd, decide_true]
    refine ⟨fun i hi => by simp [Step.vec, step_apply, hi], ?_⟩
    simp [Step.vec, hz]
    rw [abs_of_neg hd] at hm'
    omega
  · simp only [hd, decide_false]
    refine ⟨fun i hi => by simp [Step.vec, step_apply, hi], ?_⟩
    simp [Step.vec, hz]
    rw [abs_of_nonneg (not_lt.mp hd)] at hm'
    omega

theorem axisRoute_visits (R : ℤ) (x y : Cover) (hx : ∀ i, -R ≤ x i ∧ x i ≤ R)
    (hy : ∀ i, -R ≤ y i ∧ y i ≤ R) (l : List Axis) :
    ∀ z : Cover, l.Nodup → (∀ i ∈ l, z i = x i) → (∀ i, -R ≤ z i ∧ z i ≤ R) →
      ∀ p ∈ visits z (axisRoute x y l), ∀ i, -R ≤ p i ∧ p i ≤ R := by
  induction l with
  | nil =>
    intro z _ _ hz p hp
    simp [axisRoute, visits] at hp
    subst hp; exact hz
  | cons a l ih =>
    intro z hnd hzx hz p hp i
    have hnd' := List.nodup_cons.mp hnd
    have hr : axisRoute x y (a :: l) = straight a (y a - x a) ++ axisRoute x y l := by
      simp [axisRoute]
    rw [hr] at hp
    rcases mem_visits_append _ _ _ _ hp with hp | hp
    · obtain ⟨h1, h2⟩ := straight_visits z a (x a) (y a) R (hzx a (by simp)) (hx a) (hy a) p hp
      by_cases hi : i = a
      · subst hi; exact h2
      · rw [h1 i hi]; exact hz i
    · refine ih _ hnd'.2 ?_ ?_ p hp i
      · intro j hj
        have hja : j ≠ a := fun h => hnd'.1 (h ▸ hj)
        rw [straight_stop]
        simp [step_apply, hja, hzx j (by simp [hj])]
      · intro j
        rw [straight_stop]
        by_cases hj : j = a
        · subst hj; simp [step_apply, hzx j (by simp)]; exact hy j
        · simp [step_apply, hj]; exact hz j

theorem route_visits (R : ℤ) (x y : Cover) (hx : ∀ i, -R ≤ x i ∧ x i ≤ R)
    (hy : ∀ i, -R ≤ y i ∧ y i ≤ R) (o : Lattice.Order) :
    ∀ p ∈ visits x (route x y o), ∀ i, -R ≤ p i ∧ p i ≤ R := by
  refine axisRoute_visits R x y hx hy (allAxes o) x ?_ (fun _ _ => rfl) hx
  exact (List.nodup_finRange _).map o.injective

theorem mem_ballLinks (ρ : ℕ) (f : Link ℤ) : f ∈ ballLinks ρ ↔ ∀ i, -(ρ : ℤ) ≤ f.1 i ∧ f.1 i ≤ ρ := by
  simp [ballLinks, Fintype.mem_piFinset]

/-- The sum over the links of a ball of the signed counts is the link sum. -/
theorem ball_sum {N : ℕ} (B : Links ℤ (Lie N)) (x : Cover) (W : Walk) (R : ℤ) (ρ : ℕ) (hρ : R ≤ ρ)
    (hv : ∀ p ∈ visits x W, ∀ i, -R ≤ p i ∧ p i ≤ R) :
    ∑ f ∈ ballLinks ρ, ((lc x W f : ℤ) : ℝ) • B f = linkSum B x W := by
  rw [linkSum_eq, Finsupp.sum_of_support_subset (s := ballLinks ρ)]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
  · intro f hf
    rw [mem_ballLinks]
    intro i
    have := hv _ (lc_support x W f hf) i
    constructor <;> linarith [this.1, this.2]
  · intros; simp

/-- Translation of a field. -/
def shiftF {X : Type*} (s : Cover) (A : Links ℤ X) : Links ℤ X := fun f => A (f.1 + s, f.2)

theorem linkSum_shift {X : Type*} [AddCommGroup X] (s : Cover) (A : Links ℤ X) (x : Cover) (W : Walk) :
    linkSum A (x + s) W = linkSum (shiftF s A) x W := by
  induction W generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [linkSum, linkSum, show x + s + a.vec = x + a.vec + s by abel, ih]
    unfold Step.used shiftF
    split <;> simp [sub_add_eq_add_sub]

/-- The linkSum of a gradient. -/
theorem linkSum_grad {X : Type*} [AddCommGroup X] (φ : Cover → X) (x : Cover) (W : Walk) :
    linkSum (fun e : Edge Cover => φ (e.1 + step e.2) - φ e.1) x W = φ (Lattice.stop x W) - φ x := by
  induction W generalizing x with
  | nil => simp [linkSum, Lattice.stop]
  | cons a l ih =>
    rw [linkSum, Lattice.stop, ih]
    unfold Step.used Step.vec
    split
    · simp [sub_eq_add_neg]; abel
    · simp

variable {N : ℕ}

/-- The frame derivative `τ(u)` of the cover, for a field `A` of the Lie algebra: minus the average over the
points `z` and the orders `o` of the sums of `A` along the routes from `u` to `z`. -/
def tauC (P : Patch) (A : Links ℤ (Lie N)) (u : P.Points) : Lie N :=
  -((Fintype.card P.Points : ℝ)⁻¹ • ∑ z : P.Points, (Fintype.card Lattice.Order : ℝ)⁻¹ •
    ∑ o : Lattice.Order, linkSum A u.val (route u.val z.val o))

/-- `Σ_z w(z) (τ(z) - τ(center))`. -/
def Fm (P : Patch) (A : Links ℤ (Lie N)) : Lie N :=
  ∑ k : P.Points, P.weight k • (tauC P A k - tauC P A P.center)

/-- The coefficient of the link `f` in `τ(u)`. -/
def tauK (P : Patch) (u : P.Points) (f : Edge Cover) : ℝ :=
  -((Fintype.card P.Points : ℝ)⁻¹ * ∑ z : P.Points, (Fintype.card Lattice.Order : ℝ)⁻¹ *
    ∑ o : Lattice.Order, ((lc u.val (route u.val z.val o) f : ℤ) : ℝ))

/-- The kernel `ψ`. -/
def psiK (P : Patch) (f : Link ℤ) : ℝ :=
  -∑ k : P.Points, P.weight k * (tauK P k f - tauK P P.center f)

theorem box_coord (P : Patch) (u : P.Points) (i : Axis) :
    -(P.radius : ℤ) ≤ u.val i ∧ u.val i ≤ (P.radius : ℤ) := by
  have := u.property
  simp only [Patch.sites, box_test] at this
  exact ⟨this.1 i, this.2 i⟩

theorem tauC_eq (P : Patch) (B : Links ℤ (Lie N)) (u : P.Points) (ρ : ℕ) (hρ : P.radius ≤ ρ) :
    tauC P B u = ∑ f ∈ ballLinks ρ, tauK P u f • B f := by
  have h : ∀ (z : P.Points) (o : Lattice.Order), linkSum B u.val (route u.val z.val o) =
      ∑ f ∈ ballLinks ρ, ((lc u.val (route u.val z.val o) f : ℤ) : ℝ) • B f := fun z o =>
    (ball_sum B _ _ (P.radius : ℤ) ρ (by exact_mod_cast hρ)
      (route_visits _ _ _ (box_coord P u) (box_coord P z) o)).symm
  simp only [tauC, tauK, h, Finset.smul_sum, smul_smul, Finset.mul_sum]
  simp only [neg_smul, Finset.sum_smul, Finset.sum_neg_distrib]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]


theorem psiK_sum (P : Patch) (B : Links ℤ (Lie N)) (ρ : ℕ) (hρ : P.radius ≤ ρ) :
    ∑ f ∈ ballLinks ρ, psiK P f • B f = -Fm P B := by
  have h : ∀ k : P.Points, ∑ f ∈ ballLinks ρ, (tauK P k f - tauK P P.center f) • B f =
      tauC P B k - tauC P B P.center := fun k => by
    simp only [sub_smul, Finset.sum_sub_distrib, tauC_eq P B _ ρ hρ]
  simp only [psiK, Fm, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, mul_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum]
  simp only [← h k, Finset.smul_sum]

theorem weight_sum_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (P : Patch) (F : Cover → X) :
    ∑ k : P.Points, P.weight k • F k.val =
      ((box (P.L.val / 2)).card : ℝ)⁻¹ ^ P.J •
        ∑ c ∈ Fintype.piFinset (fun _ : Fin P.J => box (P.L.val / 2)), F (∑ j, c j) := by
  have hcard : (Fintype.card P.Rolls : ℝ) = ((box (P.L.val / 2)).card : ℝ) ^ P.J := by
    simp [Patch.Rolls, Patch.Small, Fintype.card_pi]
  unfold Patch.weight
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have himg : Fintype.piFinset (fun _ : Fin P.J => box (P.L.val / 2)) =
      Finset.univ.image (fun r : P.Rolls => fun k => (r k).val) := by
    ext c
    simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨fun k => ⟨c k, h k⟩, rfl⟩
    · rintro ⟨r, rfl⟩ k; exact (r k).property
  rw [himg, Finset.sum_image (fun r _ r' _ h => by funext k; exact Subtype.ext (congr_fun h k)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hcard, inv_pow]; rfl

theorem linkSum_straight {X : Type*} [AddCommGroup X] (A : Links ℤ X) (x : Cover) (a : Axis) (m : ℕ) :
    linkSum A x (List.replicate m (posDir a)) = ∑ j ∈ Finset.range m, A (x + (j : ℤ) • step a, a) := by
  induction m generalizing x with
  | zero => simp [linkSum]
  | succ m ih =>
    rw [List.replicate_succ, linkSum, ih, Finset.sum_range_succ']
    simp only [posDir, Step.used, Step.vec, Bool.false_eq_true, ↓reduceIte]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      push_cast
      rw [add_smul, one_smul]; abel
    · simp

theorem box_eq (b : ℕ) (ho : Odd b) : box (b / 2) = centredCube b := by
  obtain ⟨m, hm⟩ := ho
  ext c
  simp only [box_test, centredCube, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩ i; have := h1 i; have := h2 i; omega
  · intro h; exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩

theorem Tmap_eq (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) (A : Links ℤ (Lie N)) (y : Pt ℤ) (a : Dir) :
    Tmap b 4 A (y, a) = ∑ k : (patchOf b hb3 ho).Points, (patchOf b hb3 ho).weight k •
      ∑ j ∈ Finset.range b, A (coarseZ b y + k.val + (j : ℤ) • unit a, a) := by
  rw [weight_sum_eq (patchOf b hb3 ho) (fun z => ∑ j ∈ Finset.range b, A (coarseZ b y + z + (j : ℤ) • unit a, a))]
  have := box_eq b ho
  simp only [Tmap, patchOf, this]
  rfl

theorem tauC_grad (P : Patch) (φ : Cover → Lie N) (u : P.Points) :
    tauC P (fun e : Edge Cover => φ (e.1 + step e.2) - φ e.1) u =
      φ u.val - (Fintype.card P.Points : ℝ)⁻¹ • ∑ z : P.Points, φ z.val := by
  have hc : (Fintype.card Lattice.Order : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (Fintype.card P.Points : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [tauC, linkSum_grad, route_end, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hc, one_smul, Finset.sum_sub_distrib]
  rw [smul_sub, neg_sub, smul_smul, inv_mul_cancel₀ hp, one_smul]

theorem Fm_grad (P : Patch) (φ : Cover → Lie N) :
    Fm P (fun e : Edge Cover => φ (e.1 + step e.2) - φ e.1) = ∑ k : P.Points, P.weight k • φ k.val - φ 0 := by
  have h : ∀ k : P.Points, tauC P (fun e : Edge Cover => φ (e.1 + step e.2) - φ e.1) k -
      tauC P (fun e : Edge Cover => φ (e.1 + step e.2) - φ e.1) P.center = φ k.val - φ 0 := fun k => by
    rw [tauC_grad, tauC_grad]
    have : (P.center.val : Cover) = 0 := rfl
    rw [this]; abel
  simp only [Fm, h, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, P.weight_sum, one_smul]

theorem psiMap_eq (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) (A : Field ℤ (Lie N)) (y : Pt ℤ) :
    psiMap b 8 (psiK (patchOf b hb3 ho)) A y = -Fm (patchOf b hb3 ho) (shiftF (coarseZ b y) A) :=
  psiK_sum _ (shiftF (coarseZ b y) A) (8 * b) (by simp only [Patch.radius, patchOf]; omega)

theorem shiftF_grad (φ : Pt ℤ → Lie N) (s : Cover) :
    shiftF s (grad φ : Field ℤ (Lie N)) =
      fun e : Edge Cover => φ (e.1 + step e.2 + s) - φ (e.1 + s) := by
  funext e
  show φ (e.1 + s + step e.2) - φ (e.1 + s) = _
  rw [add_right_comm]

theorem coarseZ_add (b : ℕ) (y : Pt ℤ) (a : Dir) :
    coarseZ b (y + unit a) = coarseZ b y + (b : ℤ) • step a := by
  ext i
  simp only [coarseZ, Pi.add_apply, unit, step, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = a <;> simp [h, mul_add]

theorem Tbar_grad (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) (φ : Pt ℤ → Lie N) :
    Tbar b 4 8 (psiK (patchOf b hb3 ho)) (grad φ) = grad fun y => φ (coarseZ b y) := by
  funext ⟨y, a⟩
  have hT : Tmap b 4 (grad φ : Field ℤ (Lie N)) (y, a) =
      ∑ k : (patchOf b hb3 ho).Points, (patchOf b hb3 ho).weight k • φ (coarseZ b y + (b : ℤ) • step a + k.val) -
      ∑ k : (patchOf b hb3 ho).Points, (patchOf b hb3 ho).weight k • φ (coarseZ b y + k.val) := by
    rw [Tmap_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_sub]
    congr 1
    have := Finset.sum_range_sub (fun j : ℕ => φ (coarseZ b y + k.val + (j : ℤ) • step a)) b
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    rw [add_right_comm (coarseZ b y) _ k.val, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    show φ (_ + _ + step a) - φ _ = _
    push_cast
    rw [add_smul, one_smul, add_assoc]
    rfl
  have hF : ∀ s : Cover, Fm (patchOf b hb3 ho) (shiftF s (grad φ : Field ℤ (Lie N))) =
      ∑ k : (patchOf b hb3 ho).Points, (patchOf b hb3 ho).weight k • φ (k.val + s) - φ s := fun s => by
    rw [shiftF_grad, Fm_grad (patchOf b hb3 ho) (fun z => φ (z + s))]
    simp
  unfold Tbar
  have h1 : Link.tgt ((y, a) : Link ℤ) = y + unit a := rfl
  rw [h1, hT, psiMap_eq, psiMap_eq, hF, hF, coarseZ_add]
  have e1 : ∑ x : (patchOf b hb3 ho).Points, (patchOf b hb3 ho).weight x • φ (x.val + coarseZ b y) =
      ∑ k : (patchOf b hb3 ho).Points, (patchOf b hb3 ho).weight k • φ (coarseZ b y + k.val) :=
    Finset.sum_congr rfl fun k _ => by rw [add_comm]
  rw [e1]
  show _ = φ (coarseZ b (y + unit a)) - φ (coarseZ b y)
  rw [coarseZ_add]
  abel_nf

/-! ## The torus -/

theorem wrap_used {f : ℕ+} (d : Step) (z : Cover) :
    d.used (wrap f z) = (wrap f (d.used z).1, (d.used z).2) := by
  unfold Step.used
  split <;> simp [map_sub]

theorem wrap_vec' {f : ℕ+} (d : Step) (z : Cover) : wrap f z + d.vec = wrap f (z + d.vec) := by
  rw [map_add, wrap_vec]

/-- The link sum of a torus field which is a periodic image of a cover field. -/
theorem torus_linkSum {n : ℕ} (f : ℕ+) (E : (G n).Color ≃ₗ[ℝ] Lie (n + 2))
    (x : YM.Exterior.fieldDir (G n) f 1) (Ā : Links ℤ (Lie (n + 2)))
    (hx : ∀ (z : Cover) (a : Axis), collect (G n) x (wrap f z, a) = E.symm (Ā (z, a)))
    (z : Cover) (W : Walk) :
    linkSum (collect (G n) x) (wrap f z) W = E.symm (linkSum Ā z W) := by
  induction W generalizing z with
  | nil => simp [linkSum]
  | cons a l ih =>
    rw [linkSum, linkSum, wrap_vec', ih, wrap_used, map_add]
    congr 1
    split <;> simp [hx]

/-- The periodic extension of a cover field from the window of the torus of side `f`. -/
def perA (f : ℕ+) {X : Type*} (A : Links ℤ X) : Links ℤ X := fun e => A (lift (wrap f e.1), e.2)

theorem perA_eq (f : ℕ+) {X : Type*} (A : Links ℤ X) (e : Edge Cover)
    (h : ∀ i, -(f : ℤ) < 2 * e.1 i ∧ 2 * e.1 i ≤ f) : perA f A e = A e := by
  unfold perA
  rw [lift_eq_iff.mpr ⟨rfl, h⟩]

theorem linkSum_congr_route (P : Patch) (f : ℕ+) (hf : 2 * (P.radius + P.L.val) ≤ (f : ℕ))
    (A : Links ℤ (Lie N)) (u z : P.Points) (o : Lattice.Order) (s : Cover)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ P.L.val) :
    linkSum (shiftF s (perA f A)) u.val (route u.val z.val o) =
      linkSum (shiftF s A) u.val (route u.val z.val o) := by
  rw [linkSum_eq, linkSum_eq]
  refine Finsupp.sum_congr fun e he => ?_
  have hv := route_visits (P.radius : ℤ) _ _ (box_coord P u) (box_coord P z) o _ (lc_support _ _ _ he)
  show _ • perA f A (e.1 + s, e.2) = _ • A (e.1 + s, e.2)
  rw [perA_eq]
  intro i
  have h1 := hv i
  have h2 := hs i
  have h3 : (2 * (P.radius + P.L.val) : ℤ) ≤ f := by exact_mod_cast hf
  have h4 : (3 : ℤ) ≤ P.L.val := by exact_mod_cast P.coarse
  simp only [Pi.add_apply]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem embed_zero {c f : ℕ+} (S : StepData c f) : S.ratio.embed 0 = 0 := by
  have : lift (0 : Lattice.Site c) = 0 := lift_eq_iff.mpr ⟨(map_zero _).symm, fun i => by simp⟩
  simp [Ratio.embed, this]

theorem tap_E {n : ℕ} {c f : ℕ+} (S : StepData c f) (E : (G n).Color ≃ₗ[ℝ] Lie (n + 2))
    (A : Links ℤ (Lie (n + 2))) (hf : 2 * (S.patch.radius + S.patch.L.val) ≤ (f : ℕ)) (y : Lattice.Site c)
    (s : Cover) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ S.patch.L.val) (hy : S.ratio.embed y = wrap f s)
    (x : YM.Exterior.fieldDir (G n) f 1)
    (hx : ∀ (z : Cover) (a : Axis), collect (G n) x (wrap f z, a) = E.symm (perA f A (z, a)))
    (u : S.patch.Points) :
    E (tap S y u x) = tauC S.patch (shiftF s A) u := by
  have hat : Precision.atPoint S y u = wrap f (u.val + s) := by rw [Precision.atPoint, hy, map_add]
  simp only [tap, Branch.avg, fee, tauC, hat, map_neg, map_smul, map_sum, torus_linkSum f E x (perA f A) hx,
    LinearEquiv.apply_symm_apply, linkSum_shift, linkSum_congr_route S.patch f hf A _ _ _ s hs]

theorem straight_E {n : ℕ} {c f : ℕ+} (S : StepData c f) (E : (G n).Color ≃ₗ[ℝ] Lie (n + 2))
    (A : Links ℤ (Lie (n + 2))) (hf : 2 * (S.patch.radius + S.patch.L.val) ≤ (f : ℕ))
    (x : YM.Exterior.fieldDir (G n) f 1)
    (hx : ∀ (z : Cover) (a : Axis), collect (G n) x (wrap f z, a) = E.symm (perA f A (z, a)))
    (k : S.patch.Points) (a : Axis) :
    E (linkSum (collect (G n) x) (Precision.atPoint S 0 k) (S.repath a)) =
      ∑ j ∈ Finset.range S.patch.L.val, A (k.val + (j : ℤ) • step a, a) := by
  have hat : Precision.atPoint S 0 k = wrap f (k.val) := by rw [Precision.atPoint, embed_zero, add_zero]
  rw [hat, StepData.repath, torus_linkSum f E x (perA f A) hx, LinearEquiv.apply_symm_apply,
    linkSum_straight]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  apply perA_eq
  intro i
  have h1 := box_coord S.patch k i
  have h3 : (2 * (S.patch.radius + S.patch.L.val) : ℤ) ≤ f := by exact_mod_cast hf
  have h4 : (3 : ℤ) ≤ S.patch.L.val := by exact_mod_cast S.patch.coarse
  have h5 : (j : ℤ) + 1 ≤ S.patch.L.val := by exact_mod_cast hj
  simp only [Pi.add_apply, Pi.smul_apply, step_apply, smul_eq_mul]
  by_cases hia : i = a
  · subst hia
    simp only [if_true, mul_one]
    constructor <;> linarith [h1.1, h1.2, (Int.natCast_nonneg j)]
  · simp only [hia, if_false, mul_zero, add_zero]
    constructor <;> linarith [h1.1, h1.2]

theorem exp_agree {n : ℕ} {c f : ℕ+} (S : StepData c f) (E : (G n).Color ≃ₗ[ℝ] Lie (n + 2))
    (hE : ∀ w : (G n).Color, fromEl ((G n).lieExp w) = expSU (E w))
    (A : Links ℤ (Lie (n + 2))) (hf : 2 * (S.patch.radius + S.patch.L.val) ≤ (f : ℕ))
    (x : YM.Exterior.fieldDir (G n) f 1)
    (hx : ∀ (z : Cover) (a : Axis), collect (G n) x (wrap f z, a) = E.symm (perA f A (z, a)))
    (i : Axis) (t : ℝ) :
    Agrees (↑(boxSites S.patch i) : Set Cover) (expandAt (S.ratio.embed 0) (Precision.represent (t • x)))
      (read (expField (t • A) : Field ℤ (SU (n + 2)))) := by
  intro e he _
  have hz := Finset.mem_coe.mp he
  simp only [boxSites, Finset.mem_Icc, Pi.le_def] at hz
  have h3 : (2 * (S.patch.radius + S.patch.L.val) : ℤ) ≤ f := by exact_mod_cast hf
  have h4 : (3 : ℤ) ≤ S.patch.L.val := by exact_mod_cast S.patch.coarse
  have hw : ∀ j, -(f : ℤ) < 2 * e.1 j ∧ 2 * e.1 j ≤ f := by
    intro j
    have h1 := hz.1 j
    have h2 := hz.2 j
    rcases eq_or_ne j i with rfl | hj
    · simp only [if_true] at h2
      constructor <;> linarith
    · simp only [hj, if_false, add_zero] at h2
      constructor <;> linarith
  have h1 : (expandAt (S.ratio.embed 0) (Precision.represent (t • x))) e =
      (G n).lieExp (E.symm (t • A e)) := by
    rw [embed_zero]
    show (G n).lieExp ((t • collect (G n) x) (wrap f e.1 + 0, e.2)) * 1 = _
    rw [add_zero, mul_one]
    show (G n).lieExp (t • collect (G n) x (wrap f e.1, e.2)) = _
    rw [hx, ← perA_eq f A e hw, map_smul]
  rw [h1]
  show _ = toEl (expSU (t • A e))
  have h := congrArg toEl (hE (E.symm (t • A e)))
  rw [toEl_fromEl, LinearEquiv.apply_symm_apply] at h
  exact h

open scoped Matrix.Norms.Frobenius in
theorem hasDerivAt_entries {m : ℕ} (F : ℝ → Matrix (Fin m) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (h : HasDerivAt F D 0) :
    HasDerivAt (fun t : ℝ => fun s u : Fin m => F t s u) (fun s u => D s u) 0 := by
  let L : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] (Fin m → Fin m → ℂ) := LinearMap.id
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt 0 h

theorem pred_eq {n : ℕ} (K : KernelChoices) {c f : ℕ+} (S : StepData c f) (hSK : S.kernel = K)
    (hBr : ∀ P : Patch, P.Branches K (G n)) (h41 : T4_1.Stmt) (h40 : T4_0.Stmt)
    (E : (G n).Color ≃ₗ[ℝ] Lie (n + 2))
    (hE : ∀ w : (G n).Color, fromEl ((G n).lieExp w) = expSU (E w))
    (A : Links ℤ (Lie (n + 2))) (hf : 2 * (S.patch.radius + S.patch.L.val) ≤ (f : ℕ))
    (x : YM.Exterior.fieldDir (G n) f 1)
    (hx : ∀ (z : Cover) (a : Axis), collect (G n) x (wrap f z, a) = E.symm (perA f A (z, a)))
    (i : Axis) (t : ℝ) :
    S.prediction (Precision.represent (t • x)) (fun _ => defaultTag S.patch, fun _ => S.patch.center) (0, i) =
      coverPred₀ K S.patch i (read (expField (t • A) : Field ℤ (SU (n + 2)))) := by
  subst hSK
  rw [(h40 S (Precision.represent (t • x)) _ 0 i).2]
  exact ((h41 S.kernel S.patch (hBr _) i).2 _ _ _).1 _ _ (exp_agree S E hE A hf x hx i t)

theorem shiftF_zero {X : Type*} (A : Links ℤ X) : shiftF (0 : Cover) A = A := by
  funext e
  simp [shiftF]

theorem bill_E {n : ℕ} {c f : ℕ+} (S : StepData c f) (E : (G n).Color ≃ₗ[ℝ] Lie (n + 2))
    (A : Links ℤ (Lie (n + 2))) (hf : 2 * (S.patch.radius + S.patch.L.val) ≤ (f : ℕ))
    (x : YM.Exterior.fieldDir (G n) f 1)
    (hx : ∀ (z : Cover) (a : Axis), collect (G n) x (wrap f z, a) = E.symm (perA f A (z, a)))
    (a : Axis) :
    E (∑ k, S.patch.weight k • bill S ((0 : Lattice.Site c), a) x k) =
      Fm S.patch A + ∑ k, S.patch.weight k • ∑ j ∈ Finset.range S.patch.L.val, A (k.val + (j : ℤ) • step a, a) -
        Fm S.patch (shiftF (S.patch.L.val • step a) A) := by
  have hs : ∀ i, 0 ≤ (S.patch.L.val • (step a : Cover)) i ∧ (S.patch.L.val • (step a : Cover)) i ≤ S.patch.L.val := by
    intro i
    simp only [Pi.smul_apply, step_apply]
    split <;> simp
  have hy : S.ratio.embed (0 + step a) = wrap f (S.patch.L.val • (step a : Cover)) := by
    rw [StepData.leap, embed_zero, map_nsmul, wrap_step, zero_add]
  have h0 : ∀ k, E (tap S 0 k x) = tauC S.patch A k := by
    intro k
    have := tap_E S E A hf 0 0 (fun i => ⟨le_rfl, Int.natCast_nonneg _⟩)
      (by rw [embed_zero, map_zero]) x hx k
    rwa [shiftF_zero] at this
  have h1 : ∀ k, E (tap S (0 + step a) k x) = tauC S.patch (shiftF (S.patch.L.val • step a) A) k :=
    fun k => tap_E S E A hf _ _ hs hy x hx k
  simp only [bill, map_sum, map_smul, map_add, map_sub, h0, h1, straight_E S E A hf x hx]
  simp only [Fm, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem unit_eq_step (a : Dir) : (unit a : Pt ℤ) = (step a : Cover) := rfl

theorem Tbar_flat (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) (A : Field ℤ (Lie N)) (a : Dir) :
    Tbar b 4 8 (psiK (patchOf b hb3 ho)) A (0, a) = Fm (patchOf b hb3 ho) A +
      ∑ k : (patchOf b hb3 ho).Points, (patchOf b hb3 ho).weight k •
        ∑ j ∈ Finset.range b, A (k.val + (j : ℤ) • step a, a) -
      Fm (patchOf b hb3 ho) (shiftF ((b : ℕ) • step a) A) := by
  have e0 : coarseZ b (0 : Pt ℤ) = 0 := by funext i; simp [coarseZ]
  have e1 : coarseZ b ((0 : Pt ℤ) + unit a) = (b : ℕ) • (step a : Cover) := by
    rw [coarseZ_add, e0, zero_add, ← Nat.cast_smul_eq_nsmul ℤ]
  have h1 : Link.tgt ((0, a) : Link ℤ) = 0 + unit a := rfl
  unfold Tbar
  rw [h1, Tmap_eq b hb3 ho, psiMap_eq, psiMap_eq, e1, e0, shiftF_zero]
  simp only [zero_add, unit_eq_step]
  show _ + (-_ - -_) = _
  abel

theorem deriv_flat (n : ℕ) (K : KernelChoices) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ))
    (hBr : ∀ P : Patch, P.Branches K (G n)) (h0c : T0c.Stmt) (h40 : T4_0.Stmt) (h41 : T4_1.Stmt)
    (i : Dir) (A : Field ℤ (Lie (n + 2))) :
    HasDerivAt (fun t : ℝ => fun s u : Fin (n + 2) =>
        ((q (n := n) K b hb3 ho i (expField (t • A)) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) s u))
      (fun s u => (Tbar b 4 8 (psiK (patchOf b hb3 ho)) A ((0 : Pt ℤ), i)).mat s u) 0 := by
  obtain ⟨E0, hE1', hE2'⟩ := h0c n
  let E : (G n).Color ≃ₗ[ℝ] Lie (n + 2) := E0.toLinearEquiv
  have hE1 : ∀ c, (E c).mat = (G n).colorMat c := hE1'
  have hE2 : ∀ c, fromEl ((G n).lieExp c) = expSU (E c) := hE2'
  let f : ℕ+ := 16 * b
  let S : StepData 16 f := sd K b hb3 ho 16 f (by simp [f])
  have hf : 2 * (S.patch.radius + S.patch.L.val) ≤ (f : ℕ) := by
    simp only [S, sd, patchOf, Patch.radius, f, PNat.mul_coe, PNat.val_ofNat]; omega
  let x : YM.Exterior.fieldDir (G n) f 1 := fun u => E.symm (A (lift u.1, axisEquiv.symm u.2))
  have hx : ∀ (z : Cover) (a : Axis), collect (G n) x (wrap f z, a) = E.symm (perA f A (z, a)) := by
    intro z a
    have h : axisEquiv.symm (coord a) = a := axisEquiv.symm_apply_apply a
    simp [collect, x, perA, h]
  let k : S.Choices := (fun _ => defaultTag S.patch, fun _ => S.patch.center)
  have hder := YM.Push.prices S (hBr _) ((0 : Lattice.Site 16), i) k x
  have hfun : (fun v : ℝ => (G n).mat (S.prediction (Precision.represent (v • x)) k (0, i))) =
      fun t : ℝ => (G n).mat (coverPred₀ K S.patch i (read (expField (t • A) : Field ℤ (SU (n + 2))))) :=
    funext fun t => by rw [pred_eq K S rfl hBr h41 h40 E hE2 A hf x hx i t]
  rw [hfun] at hder
  have hrep : (WithLp.toLp 2 fun j : (G n).ColorIndex =>
      (Matrix.mulVec (Precision.probe S) (parts (G n) 1 x j)) ((0 : Lattice.Site 16), coord i)) =
      ∑ k, S.patch.weight k • bill S ((0 : Lattice.Site 16), i) x k := by
    ext j
    simpa using (income_eq S ((0 : Lattice.Site 16), i) x j).symm
  rw [hrep] at hder
  have hE : E (∑ k, S.patch.weight k • bill S ((0 : Lattice.Site 16), i) x k) =
      Tbar b 4 8 (psiK (patchOf b hb3 ho)) A ((0 : Pt ℤ), i) := by
    rw [bill_E S E A hf x hx i, Tbar_flat b hb3 ho A i]
    rfl
  rw [← hE, ← hE1] at *
  exact hasDerivAt_entries _ _ hder

theorem pred_one (n : ℕ) (K : KernelChoices) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ))
    (hBr : ∀ P : Patch, P.Branches K (G n)) (h40 : T4_0.Stmt) (i : Dir) :
    coverPred₀ (G := G n) K (patchOf b hb3 ho) i (1 : CoverConfig (G n)) = 1 := by
  let S := sd K b hb3 ho 1 b (by simp)
  let k : S.Choices := (fun _ => defaultTag (patchOf b hb3 ho), fun _ => (patchOf b hb3 ho).center)
  have h1 := (h40 S (1 : Config (G n) b) k 0 i).2
  have h2 := YM.Push.settled S (hBr _) (0, i) k
  have h3 : expandAt (S.ratio.embed 0) (1 : Config (G n) b) = 1 := rfl
  rw [h3] at h1
  exact h1.symm.trans h2

/-- **T5**, from T0c, T4.0 and T4.1 (T4.3 is not needed). -/
theorem proof (n : ℕ) (h0c : T0c.Stmt) (h40 : T4_0.Stmt) (h41 : T4_1.Stmt) (_h43 : T4_3.Stmt) :
    T5.Stmt n := by
  intro p b hb3 ho
  refine ⟨fun i => ?_, psiK (patchOf b hb3 ho), fun i A => ?_, fun φ => ?_⟩
  · have h1 : (read (1 : Field ℤ (SU (n + 2))) : CoverConfig (G n)) = 1 := rfl
    show fromEl (coverPred₀ p.kernel (patchOf b hb3 ho) i (read (1 : Field ℤ (SU (n + 2))))) = 1
    rw [h1, pred_one n p.kernel b hb3 ho p.has h40 i]
    rfl
  · exact deriv_flat n p.kernel b hb3 ho p.has h0c h40 h41 i A
  · exact Tbar_grad b hb3 ho φ

end Bridge.T5
