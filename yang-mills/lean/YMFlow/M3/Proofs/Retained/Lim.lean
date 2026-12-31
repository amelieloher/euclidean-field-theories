module

public import YMFlow.Lib.Critical.RY1
public import YMFlow.M3.Proofs.Retained.Vtx

/-!
# x.retained, stage D8: limits of contractions along a sequence of tori

Families of `T3`-valued vectors, matrices and kernels on the labels of a sequence of tori (`Sys`), with exponential bounds at the origin and limits
at every label of `ℤ⁴`: vectors `VecL` and matrices `MatL` decay from the origin, the kernels `KerL`, `V3L`, `V4L` decay in the distances of
their labels and grow more slowly than every exponential. The contractions `cx`, `mv`, `mm`, `pr`, `tr` pass to the limit.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Critical VX

theorem n3_lim {f : ℕ → T3} {a : T3} {B : ℝ} (h : Tendsto f atTop (𝓝 a)) (hb : ∀ᶠ m in atTop, n3 (f m) ≤ B) : n3 a ≤ B := by
  have c : ∀ k : Fin 3, Continuous fun a : T3 => a k := fun k => continuous_apply (A := fun _ => ℝ) k
  have h1 : Tendsto (fun m => n3 (f m)) atTop (𝓝 (n3 a)) :=
    ((((c 0).abs.add (c 1).abs).add (c 2).abs).tendsto a).comp h
  exact le_of_tendsto h1 hb

/-- **The limit of a dominated sum of elements of `T3`.** -/
theorem tan3 {I : Type} {J : ℕ → Type} (S : Lft I J) {w : I → ℝ} (hw : Summable w) (h0 : ∀ i, 0 ≤ w i) {F : ∀ m, J m → T3} {F' : I → T3}
    (hF : ∀ᶠ m in atTop, ∀ j, n3 (F m j) ≤ w (S.lf m j)) (hl : ∀ i, Tendsto (fun m => F m (S.pr m i)) atTop (𝓝 (F' i))) :
    Tendsto (fun m => ∑' j, F m j) atTop (𝓝 (∑' i, F' i)) := by
  have c : ∀ k : Fin 3, Continuous fun a : T3 => a k := fun k => continuous_apply (A := fun _ => ℝ) k
  have hs' : Sm F' := Sm.of_le hw fun i => n3_lim (hl i) (by
    filter_upwards [hF, S.lf_ev i] with m hm he
    have := hm (S.pr m i); rwa [he] at this)
  refine (tendsto_pi_nhds (f := fun m => (∑' j, F m j : T3)) (g := (∑' i, F' i : T3))).2 fun n => ?_
  have h1 := S.tannery hw h0 (F := fun m j => F m j n) (F' := fun i => F' i n)
    (hF.mono fun m hm j => (abs_le_n3 _ _).trans (hm j)) fun i => ((c n).tendsto _).comp (hl i)
  rw [← T3.tsum_apply hs'.summable n] at h1
  refine h1.congr' (hF.mono fun m hm => ?_)
  exact (T3.tsum_apply (Sm.of_le (S.summable_lf hw m) hm).summable n).symm

theorem n3_mul_exp {a b : T3} {C D u v w : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : n3 a ≤ C * Real.exp u) (hb : n3 b ≤ D * Real.exp v) (h : u + v ≤ w) :
    n3 (a * b) ≤ C * D * Real.exp w :=
  calc n3 (a * b) ≤ n3 a * n3 b := n3_mul_le _ _
    _ ≤ (C * Real.exp u) * (D * Real.exp v) := mul_le_mul ha hb (n3_nonneg _) (by positivity)
    _ = C * D * Real.exp (u + v) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (mul_nonneg hC hD)

variable {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} (S : Sys L I J)

theorem dT_self_nonneg (m : ℕ) (i j : J m) : 0 ≤ dT S S m i j := dT_nonneg _ _ _ _ _

theorem nT_tri (m : ℕ) (i j : J m) : S.nT m j ≤ S.nT m i + dT S S m i j := nT_le_add S S m i j

theorem nT_tri' (m : ℕ) (i j : J m) : S.nT m i ≤ S.nT m j + dT S S m i j := by
  rw [dT_comm S S m i j]; exact nT_le_add S S m j i

/-! ## The sums -/

theorem sum_bd {ε D r : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) {m : ℕ} {F : J m → T3} (h : ∀ j, n3 (F j) ≤ D * Real.exp (-(ε * S.nT m j) - r)) :
    Sm F ∧ n3 (∑' j, F j) ≤ D * S.sE ε * Real.exp (-r) := by
  have hs : Summable fun i => D * Real.exp (-r) * Real.exp (-(ε * (pdist (S.pos i) 0 : ℝ))) := (S.sm ε hε).mul_left _
  have h1 : ∀ j, n3 (F j) ≤ D * Real.exp (-r) * Real.exp (-(ε * (pdist (S.pos (S.lf m j)) 0 : ℝ))) := fun j => by
    refine (h j).trans (le_of_eq ?_)
    rw [S.nT_lf, sub_eq_add_neg, Real.exp_add]; ring
  have hj := S.summable_lf hs m
  refine ⟨Sm.of_le hj h1, (n3_tsum_le (Sm.of_le hj h1)).trans ?_⟩
  refine ((Summable.tsum_le_tsum h1 (Sm.of_le hj h1) hj).trans
    (_root_.tsum_comp_le_tsum_of_inj hs (fun _ => by positivity) (S.lf_inj m))).trans (le_of_eq ?_)
  rw [tsum_mul_left]; unfold Sys.sE; ring

theorem sum_lim {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) {F : ∀ m, J m → T3} {F' : I → T3}
    (h : ∀ᶠ m in atTop, ∀ j, n3 (F m j) ≤ D * Real.exp (-(ε * S.nT m j)))
    (hl : ∀ i, Tendsto (fun m => F m (S.pr m i)) atTop (𝓝 (F' i))) : Tendsto (fun m => ∑' j, F m j) atTop (𝓝 (∑' i, F' i)) :=
  tan3 S.toLft ((S.sm ε hε).mul_left D) (fun _ => by positivity) (h.mono fun m hm j => by rw [S.nT_lf]; exact hm j) hl

theorem sum2_bd {ε D r : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) {m : ℕ} {F : J m × J m → T3}
    (h : ∀ p, n3 (F p) ≤ D * Real.exp (-(ε * S.nT m p.1) - ε * S.nT m p.2 - r)) :
    Sm F ∧ n3 (∑' j, F j) ≤ D * S.sE ε * S.sE ε * Real.exp (-r) := by
  have s0 : Summable fun i => Real.exp (-(ε * (pdist (S.pos i) 0 : ℝ))) := S.sm ε hε
  have hs := (s0.mul_of_nonneg s0 (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left (D * Real.exp (-r))
  have h1 : ∀ p : J m × J m, n3 (F p) ≤ D * Real.exp (-r) * (Real.exp (-(ε * (pdist (S.pos ((S.toLft.prod S.toLft).lf m p).1) 0 : ℝ))) *
      Real.exp (-(ε * (pdist (S.pos ((S.toLft.prod S.toLft).lf m p).2) 0 : ℝ)))) := fun p => by
    refine (h p).trans (le_of_eq ?_)
    show _ = D * Real.exp (-r) * (Real.exp (-(ε * (pdist (S.pos (S.lf m p.1)) 0 : ℝ))) * Real.exp (-(ε * (pdist (S.pos (S.lf m p.2)) 0 : ℝ))))
    rw [S.nT_lf, S.nT_lf, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hj := (S.toLft.prod S.toLft).summable_lf hs m
  refine ⟨Sm.of_le hj h1, (n3_tsum_le (Sm.of_le hj h1)).trans ?_⟩
  refine ((Summable.tsum_le_tsum h1 (Sm.of_le hj h1) hj).trans
    (_root_.tsum_comp_le_tsum_of_inj hs (fun _ => by positivity) ((S.toLft.prod S.toLft).lf_inj m))).trans (le_of_eq ?_)
  rw [tsum_mul_left, ← s0.tsum_mul_tsum s0
    (s0.mul_of_nonneg s0 (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le)]
  unfold Sys.sE; ring

theorem sum2_lim {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) {F : ∀ m, J m × J m → T3} {F' : I × I → T3}
    (h : ∀ᶠ m in atTop, ∀ p, n3 (F m p) ≤ D * Real.exp (-(ε * S.nT m p.1) - ε * S.nT m p.2))
    (hl : ∀ p : I × I, Tendsto (fun m => F m (S.pr m p.1, S.pr m p.2)) atTop (𝓝 (F' p))) :
    Tendsto (fun m => ∑' j, F m j) atTop (𝓝 (∑' i, F' i)) := by
  have s0 : Summable fun i => Real.exp (-(ε * (pdist (S.pos i) 0 : ℝ))) := S.sm ε hε
  refine tan3 (S.toLft.prod S.toLft)
    ((s0.mul_of_nonneg s0 (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left D) (fun _ => by positivity)
    (h.mono fun m hm p => (hm p).trans (le_of_eq ?_)) hl
  show _ = D * (Real.exp (-(ε * (pdist (S.pos (S.lf m p.1)) 0 : ℝ))) * Real.exp (-(ε * (pdist (S.pos (S.lf m p.2)) 0 : ℝ))))
  rw [S.nT_lf, S.nT_lf, ← Real.exp_add]; congr 2

/-! ## The classes -/

/-- Vectors which decay from the origin. -/
structure VecL (x : ∀ m, J m → T3) (x' : I → T3) : Prop where
  bd : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ j, n3 (x m j) ≤ C * Real.exp (-(ε * S.nT m j))
  lim : ∀ i, Tendsto (fun m => x m (S.pr m i)) atTop (𝓝 (x' i))

/-- Vectors which grow more slowly than every exponential. -/
structure GroL (x : ∀ m, J m → T3) (x' : I → T3) : Prop where
  bd : ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ j, n3 (x m j) ≤ C * Real.exp (θ * S.nT m j)
  lim : ∀ i, Tendsto (fun m => x m (S.pr m i)) atTop (𝓝 (x' i))

/-- Matrices which decay from the origin. -/
structure MatL (A : ∀ m, J m → J m → T3) (A' : I → I → T3) : Prop where
  bd : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ a b, n3 (A m a b) ≤ C * Real.exp (-(ε * S.nT m a) - ε * S.nT m b)
  lim : ∀ a b, Tendsto (fun m => A m (S.pr m a) (S.pr m b)) atTop (𝓝 (A' a b))

/-- Kernels of two labels. -/
structure KerL (A : ∀ m, J m → J m → T3) (A' : I → I → T3) : Prop where
  bd : ∃ κ : ℝ, 0 < κ ∧ ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ a b, n3 (A m a b) ≤ C * Real.exp (θ * S.nT m a - κ * dT S S m a b)
  lim : ∀ a b, Tendsto (fun m => A m (S.pr m a) (S.pr m b)) atTop (𝓝 (A' a b))

/-- Vertices with three labels. -/
structure V3L (V : ∀ m, J m → J m → J m → T3) (V' : I → I → I → T3) : Prop where
  bd : ∃ κ : ℝ, 0 < κ ∧ ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ k a b,
    n3 (V m k a b) ≤ C * Real.exp (θ * S.nT m k - κ * dT S S m k a - κ * dT S S m k b)
  lim : ∀ k a b, Tendsto (fun m => V m (S.pr m k) (S.pr m a) (S.pr m b)) atTop (𝓝 (V' k a b))

/-- Vertices with four labels. -/
structure V4L (V : ∀ m, J m → J m → J m → J m → T3) (V' : I → I → I → I → T3) : Prop where
  bd : ∃ κ : ℝ, 0 < κ ∧ ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ k l a b,
    n3 (V m k l a b) ≤ C * Real.exp (θ * S.nT m k - κ * dT S S m k l - κ * dT S S m k a - κ * dT S S m k b)
  lim : ∀ k l a b, Tendsto (fun m => V m (S.pr m k) (S.pr m l) (S.pr m a) (S.pr m b)) atTop (𝓝 (V' k l a b))

variable {S}

theorem exp_drop {D a b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) : D * Real.exp (a - b) ≤ D * Real.exp a :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hD

/-! ## The contractions -/

section Ops

variable {x y : ∀ m, J m → T3} {x' y' : I → T3} {A B : ∀ m, J m → J m → T3} {A' B' : I → I → T3}

/-- The sum over one label with two free labels. -/
theorem mat_of {F : ∀ m, J m → J m → J m → T3} {F' : I → I → I → T3} {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D)
    (h : ∀ᶠ m in atTop, ∀ k a b, n3 (F m k a b) ≤ D * Real.exp (-(ε * S.nT m k) - (ε * S.nT m a + ε * S.nT m b)))
    (hl : ∀ k a b, Tendsto (fun m => F m (S.pr m k) (S.pr m a) (S.pr m b)) atTop (𝓝 (F' k a b))) :
    MatL S (fun m a b => ∑' k, F m k a b) fun a b => ∑' k, F' k a b where
  bd := ⟨ε, hε, D * S.sE ε, mul_nonneg hD (S.sE_nonneg ε), h.mono fun m hm a b =>
    ((sum_bd S hε hD fun k => hm k a b).2).trans (le_of_eq (by congr 2; ring))⟩
  lim a b := sum_lim S hε hD (h.mono fun m hm k => (hm k _ _).trans (exp_drop hD
    (add_nonneg (mul_nonneg hε.le (S.nT_nonneg _ _)) (mul_nonneg hε.le (S.nT_nonneg _ _))))) fun k => hl k a b

/-- The sum over one label with one free label. -/
theorem vec_of {F : ∀ m, J m → J m → T3} {F' : I → I → T3} {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D)
    (h : ∀ᶠ m in atTop, ∀ k a, n3 (F m k a) ≤ D * Real.exp (-(ε * S.nT m k) - ε * S.nT m a))
    (hl : ∀ k a, Tendsto (fun m => F m (S.pr m k) (S.pr m a)) atTop (𝓝 (F' k a))) :
    VecL S (fun m a => ∑' k, F m k a) fun a => ∑' k, F' k a where
  bd := ⟨ε, hε, D * S.sE ε, mul_nonneg hD (S.sE_nonneg ε), h.mono fun _ hm a => (sum_bd S hε hD fun k => hm k a).2⟩
  lim a := sum_lim S hε hD (h.mono fun _ hm k => (hm k _).trans (exp_drop hD (mul_nonneg hε.le (S.nT_nonneg _ _)))) fun k => hl k a

/-- **A vertex with one vector.** -/
theorem V3L.cx {V : ∀ m, J m → J m → J m → T3} {V' : I → I → I → T3} (hx : VecL S x x') (hV : V3L S V V') :
    MatL S (fun m => cx (x m) (V m)) (Retained.cx x' V') := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hx.bd
  obtain ⟨κ, hκ, h2⟩ := hV.bd
  set ε := min (δ / 4) κ
  have hε : 0 < ε := lt_min (by positivity) hκ
  obtain ⟨D, hD, h2⟩ := h2 ε hε
  have e1 : ε ≤ δ / 4 := min_le_left _ _
  have e2 : ε ≤ κ := min_le_right _ _
  refine mat_of hε (mul_nonneg hC hD) ?_ fun k a b => (hx.lim k).mul (hV.lim k a b)
  filter_upwards [h1, h2] with m h1 h2 k a b
  refine n3_mul_exp hC hD (h1 k) (h2 k a b) ?_
  have t1 := mul_le_mul_of_nonneg_left (nT_tri S m k a) hε.le
  have t2 := mul_le_mul_of_nonneg_left (nT_tri S m k b) hε.le
  have t3 := mul_le_mul_of_nonneg_right e2 (dT_self_nonneg S m k a)
  have t4 := mul_le_mul_of_nonneg_right e2 (dT_self_nonneg S m k b)
  have t5 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m k)
  linarith

/-- **A vertex with two vectors.** -/
theorem V4L.cx {V : ∀ m, J m → J m → J m → J m → T3} {V' : I → I → I → I → T3} (hx : VecL S x x') (hy : VecL S y y') (hV : V4L S V V') :
    MatL S (fun m => cx (ox (x m) (y m)) fun p => V m p.1 p.2) (Retained.cx (ox x' y') fun p => V' p.1 p.2) := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hx.bd
  obtain ⟨δ', hδ', C', hC', h1'⟩ := hy.bd
  obtain ⟨κ, hκ, h2⟩ := hV.bd
  set ε := min (min (δ / 4) δ') κ
  have hε : 0 < ε := lt_min (lt_min (by positivity) hδ') hκ
  obtain ⟨D, hD, h2⟩ := h2 ε hε
  have e1 : ε ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have e1' : ε ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have e2 : ε ≤ κ := min_le_right _ _
  have hCD : 0 ≤ C * C' * D := by positivity
  have hb : ∀ᶠ m in atTop, ∀ a b (p : J m × J m), n3 (ox (x m) (y m) p * V m p.1 p.2 a b) ≤
      C * C' * D * Real.exp (-(ε * S.nT m p.1) - ε * S.nT m p.2 - (ε * S.nT m a + ε * S.nT m b)) := by
    filter_upwards [h1, h1', h2] with m h1 h1' h2 a b p
    refine n3_mul_exp (mul_nonneg hC hC') hD (n3_mul_exp hC hC' (h1 p.1) (h1' p.2) le_rfl) (h2 p.1 p.2 a b) ?_
    have t1 := mul_le_mul_of_nonneg_left (nT_tri S m p.1 a) hε.le
    have t2 := mul_le_mul_of_nonneg_left (nT_tri S m p.1 b) hε.le
    have t3 := mul_le_mul_of_nonneg_right e2 (dT_self_nonneg S m p.1 a)
    have t4 := mul_le_mul_of_nonneg_right e2 (dT_self_nonneg S m p.1 b)
    have t5 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m p.1)
    have t6 := mul_le_mul_of_nonneg_right e1' (S.nT_nonneg m p.2)
    have t7 := mul_nonneg hκ.le (dT_self_nonneg S m p.1 p.2)
    linarith
  have hE := S.sE_nonneg ε
  refine ⟨⟨ε, hε, C * C' * D * S.sE ε * S.sE ε, by positivity, hb.mono fun m hm a b => ?_⟩, fun a b => ?_⟩
  · exact ((sum2_bd S hε hCD fun p => hm a b p).2).trans (le_of_eq (by congr 2; ring))
  · refine sum2_lim S hε hCD (hb.mono fun m hm p => (hm (S.pr m a) (S.pr m b) p).trans (exp_drop hCD
      (add_nonneg (mul_nonneg hε.le (S.nT_nonneg _ _)) (mul_nonneg hε.le (S.nT_nonneg _ _))))) fun p => ?_
    exact ((hx.lim p.1).mul (hy.lim p.2)).mul (hV.lim p.1 p.2 a b)

/-- **A kernel applied to a vector.** -/
theorem KerL.mv (hA : KerL S A A') (hy : VecL S y y') : VecL S (fun m => mv (A m) (y m)) (Retained.mv A' y') := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hy.bd
  obtain ⟨κ, hκ, h2⟩ := hA.bd
  set ε := min (δ / 3) (κ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨D, hD, h2⟩ := h2 ε hε
  have e1 : ε ≤ δ / 3 := min_le_left _ _
  have e2 : ε ≤ κ / 2 := min_le_right _ _
  refine vec_of (F := fun m k a => A m a k * y m k) (F' := fun k a => A' a k * y' k) hε (mul_nonneg hD hC) ?_
    fun k a => (hA.lim a k).mul (hy.lim k)
  filter_upwards [h1, h2] with m h1 h2 k a
  refine n3_mul_exp hD hC (h2 a k) (h1 k) ?_
  have t1 := mul_le_mul_of_nonneg_left (nT_tri' S m a k) hε.le
  have t3 := mul_le_mul_of_nonneg_right e2 (dT_self_nonneg S m a k)
  have t5 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m k)
  linarith

/-- A matrix applied to a vector. -/
theorem MatL.mv (hA : MatL S A A') (hy : VecL S y y') : VecL S (fun m => mv (A m) (y m)) (Retained.mv A' y') := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hy.bd
  obtain ⟨κ, hκ, D, hD, h2⟩ := hA.bd
  refine vec_of (F := fun m k a => A m a k * y m k) (F' := fun k a => A' a k * y' k) hκ (mul_nonneg hD hC) ?_
    fun k a => (hA.lim a k).mul (hy.lim k)
  filter_upwards [h1, h2] with m h1 h2 k a
  refine n3_mul_exp hD hC (h2 a k) (h1 k) ?_
  have t5 := mul_nonneg hδ.le (S.nT_nonneg m k)
  linarith

/-- **A kernel times a matrix.** -/
theorem KerL.mm (hA : KerL S A A') (hB : MatL S B B') : MatL S (fun m => mm (A m) (B m)) (YMFlow.Lib.Ward.mm A' B') := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hB.bd
  obtain ⟨κ, hκ, h2⟩ := hA.bd
  set ε := min (δ / 3) (κ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨D, hD, h2⟩ := h2 ε hε
  have e1 : ε ≤ δ / 3 := min_le_left _ _
  have e2 : ε ≤ κ / 2 := min_le_right _ _
  refine mat_of (F := fun m k a b => A m a k * B m k b) (F' := fun k a b => A' a k * B' k b) hε (mul_nonneg hD hC) ?_
    fun k a b => (hA.lim a k).mul (hB.lim k b)
  filter_upwards [h1, h2] with m h1 h2 k a b
  refine n3_mul_exp hD hC (h2 a k) (h1 k b) ?_
  have t1 := mul_le_mul_of_nonneg_left (nT_tri' S m a k) hε.le
  have t3 := mul_le_mul_of_nonneg_right e2 (dT_self_nonneg S m a k)
  have t5 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m k)
  have t6 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m b)
  have t7 := mul_nonneg hδ.le (S.nT_nonneg m b)
  linarith

/-- A matrix times a kernel. -/
theorem MatL.mmK (hA : MatL S A A') (hB : KerL S B B') : MatL S (fun m => mm (A m) (B m)) (YMFlow.Lib.Ward.mm A' B') := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hA.bd
  obtain ⟨κ, hκ, h2⟩ := hB.bd
  set ε := min (δ / 3) κ
  have hε : 0 < ε := lt_min (by positivity) hκ
  obtain ⟨D, hD, h2⟩ := h2 ε hε
  have e1 : ε ≤ δ / 3 := min_le_left _ _
  have e2 : ε ≤ κ := min_le_right _ _
  refine mat_of (F := fun m k a b => A m a k * B m k b) (F' := fun k a b => A' a k * B' k b) hε (mul_nonneg hC hD) ?_
    fun k a b => (hA.lim a k).mul (hB.lim k b)
  filter_upwards [h1, h2] with m h1 h2 k a b
  refine n3_mul_exp hC hD (h1 a k) (h2 k b) ?_
  have t1 := mul_le_mul_of_nonneg_left (nT_tri S m k b) hε.le
  have t3 := mul_le_mul_of_nonneg_right e2 (dT_self_nonneg S m k b)
  have t5 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m k)
  have t6 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m a)
  have t7 := mul_nonneg hδ.le (S.nT_nonneg m a)
  linarith

/-- A product of two matrices. -/
theorem MatL.mm (hA : MatL S A A') (hB : MatL S B B') : MatL S (fun m => mm (A m) (B m)) (YMFlow.Lib.Ward.mm A' B') := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hA.bd
  obtain ⟨δ', hδ', D, hD, h2⟩ := hB.bd
  set ε := min δ δ'
  have hε : 0 < ε := lt_min hδ hδ'
  have e1 : ε ≤ δ := min_le_left _ _
  have e2 : ε ≤ δ' := min_le_right _ _
  refine mat_of (F := fun m k a b => A m a k * B m k b) (F' := fun k a b => A' a k * B' k b) hε (mul_nonneg hC hD) ?_
    fun k a b => (hA.lim a k).mul (hB.lim k b)
  filter_upwards [h1, h2] with m h1 h2 k a b
  refine n3_mul_exp hC hD (h1 a k) (h2 k b) ?_
  have t1 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m a)
  have t2 := mul_le_mul_of_nonneg_right e2 (S.nT_nonneg m b)
  have t3 := mul_le_mul_of_nonneg_right e1 (S.nT_nonneg m k)
  have t4 := mul_nonneg hδ'.le (S.nT_nonneg m k)
  linarith

/-- **The trace.** -/
theorem MatL.tr (hA : MatL S A A') : Tendsto (fun m => tr (A m)) atTop (𝓝 (YMFlow.Lib.Ward.tr A')) := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hA.bd
  refine sum_lim S hδ hC (h1.mono fun m hm j => (hm j j).trans (exp_drop hC (mul_nonneg hδ.le (S.nT_nonneg _ _)))) fun i => hA.lim i i

/-- **The pairing of two vectors.** -/
theorem VecL.pr (hx : VecL S x x') (hy : VecL S y y') : Tendsto (fun m => pr (x m) (y m)) atTop (𝓝 (Retained.pr x' y')) := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := hx.bd
  obtain ⟨δ', hδ', D, hD, h2⟩ := hy.bd
  refine sum_lim S hδ (mul_nonneg hC hD) ?_ fun i => (hx.lim i).mul (hy.lim i)
  filter_upwards [h1, h2] with m h1 h2 j
  refine n3_mul_exp hC hD (h1 j) (h2 j) ?_
  have := mul_nonneg hδ'.le (S.nT_nonneg m j)
  linarith

/-- The pairing with a vector of slow growth. -/
theorem GroL.pr (hx : GroL S x x') (hy : VecL S y y') : Tendsto (fun m => pr (x m) (y m)) atTop (𝓝 (Retained.pr x' y')) := by
  obtain ⟨δ, hδ, D, hD, h2⟩ := hy.bd
  obtain ⟨C, hC, h1⟩ := hx.bd (δ / 2) (by positivity)
  refine sum_lim S (half_pos hδ) (mul_nonneg hC hD) ?_ fun i => (hx.lim i).mul (hy.lim i)
  filter_upwards [h1, h2] with m h1 h2 j
  refine n3_mul_exp hC hD (h1 j) (h2 j) ?_
  linarith

theorem VecL.neg (hx : VecL S x x') : VecL S (fun m j => -x m j) fun i => -x' i where
  bd := by obtain ⟨δ, hδ, C, hC, h1⟩ := hx.bd; exact ⟨δ, hδ, C, hC, h1.mono fun m hm j => by rw [n3_neg]; exact hm j⟩
  lim i := (hx.lim i).neg

end Ops

end YMFlow.M3.Proofs.Retained
