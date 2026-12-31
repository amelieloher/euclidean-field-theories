module

public import YMFlow.M3.Proofs.Ends.WardJet

/-!
# l.ends, helper: the jets of a composition `f ∘ P` at a point where `Df` and `D³f` vanish (B:586-600)

For `P(0) = 0`, `Df(0) = 0`, `D³f(0) = 0` the derivatives of `f ∘ P` of the orders 2, 3, 4 at `0` contain only `D²f(0)`, `D⁴f(0)` and the
derivatives of `P` (`chain_two`, `chain_three`, `chain_four`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

section Generic

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` has at `x` a derivative with the values `v`. -/
private def Der (f : E → G) (x : E) (v : E → G) : Prop := ∃ L : E →L[ℝ] G, HasFDerivAt f L x ∧ ∀ d, L d = v d

private theorem Der.dd {f : E → G} {x : E} {v : E → G} (h : Der f x v) (d : E) : dd d f x = v d := by
  obtain ⟨L, h1, h2⟩ := h
  unfold Ends.dd; rw [h1.fderiv, h2]

private theorem Der.of {n : ℕ} {f : E → G} {x : E} (h : ContDiffAt ℝ n f x) (hn : 1 ≤ n) : Der f x fun d => Ends.dd d f x :=
  ⟨_, (h.differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasFDerivAt, fun _ => rfl⟩

private theorem Der.add {f g : E → G} {x : E} {v w : E → G} (h : Der f x v) (h' : Der g x w) :
    Der (fun p => f p + g p) x fun d => v d + w d := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨M, h3, h4⟩ := h'
  exact ⟨L + M, h1.add h3, fun d => by rw [add_apply, h2, h4]⟩

/-- The derivative of `p ↦ g(P(p))[W(p)]`. -/
private theorem Der.app {g : E' → E' →L[ℝ] G} {P W : E → E'} {x : E} {w : E → E'} {n : ℕ} (hg : ContDiffAt ℝ n g (P x)) (hn : 1 ≤ n)
    (hP : DifferentiableAt ℝ P x) (hW : Der W x w) :
    Der (fun p => g (P p) (W p)) x fun d => fderiv ℝ g (P x) (Ends.dd d P x) (W x) + g (P x) (w d) := by
  obtain ⟨M, h3, h4⟩ := hW
  have h1 := (hg.differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasFDerivAt.comp x hP.hasFDerivAt
  refine ⟨_, h1.clm_apply h3, fun d => ?_⟩
  beta_reduce
  rw [← h4]
  simp [Ends.dd, add_comm]

/-- The derivative of `p ↦ A(p)[W(p)]`. -/
private theorem Der.ap {A : E → E' →L[ℝ] G} {W : E → E'} {x : E} {a : E → E' →L[ℝ] G} {w : E → E'} (hA : Der A x a) (hW : Der W x w) :
    Der (fun p => A p (W p)) x fun d => a d (W x) + A x (w d) := by
  obtain ⟨L, h1, h2⟩ := hA
  obtain ⟨M, h3, h4⟩ := hW
  refine ⟨_, h1.clm_apply h3, fun d => ?_⟩
  beta_reduce
  rw [← h4, ← h2]
  simp [add_comm]

end Generic

/-- The normed structures of the third derivatives (instance search stops one level earlier). -/
local instance instNACG3 : NormedAddCommGroup (E' →L[ℝ] (E' →L[ℝ] E' →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E') (F := E' →L[ℝ] E' →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)

local instance instNS3 : NormedSpace ℝ (E' →L[ℝ] (E' →L[ℝ] E' →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace (E := E') (F := E' →L[ℝ] E' →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)

/-- The nested derivatives. -/
private def N1 (f : E' → ℝ) : E' → E' →L[ℝ] ℝ := fderiv ℝ f
private def N2 (f : E' → ℝ) : E' → E' →L[ℝ] E' →L[ℝ] ℝ := fderiv ℝ (N1 f)
private def N3 (f : E' → ℝ) : E' → E' →L[ℝ] E' →L[ℝ] E' →L[ℝ] ℝ := fderiv ℝ (N2 f)
private def N4 (f : E' → ℝ) : E' → E' →L[ℝ] E' →L[ℝ] E' →L[ℝ] E' →L[ℝ] ℝ := fderiv ℝ (N3 f)

variable {f : E' → ℝ} {P : E → E'} {x : E}

private theorem sm1 {y : E'} (hf : ContDiffAt ℝ 4 f y) : ContDiffAt ℝ (3 : ℕ) (N1 f) y := hf.fderiv_right (by norm_num)
private theorem sm2 {y : E'} (hf : ContDiffAt ℝ 4 f y) : ContDiffAt ℝ (2 : ℕ) (N2 f) y := (sm1 hf).fderiv_right (by norm_num)
private theorem sm3 {y : E'} (hf : ContDiffAt ℝ 4 f y) : ContDiffAt ℝ (1 : ℕ) (N3 f) y :=
  (sm2 hf).fderiv_right (m := (1 : ℕ)) (by norm_num)

section Steps

variable (hf : ContDiffAt ℝ 4 f (P x)) (hP : ContDiffAt ℝ 4 P x)
include hf hP

omit hf in
private theorem dP : DifferentiableAt ℝ P x := hP.differentiableAt (by norm_num)

private theorem c1 (a : E) : dd a (fun p => f (P p)) x = N1 f (P x) (dd a P x) := by
  have h : HasFDerivAt (fun p => f (P p)) _ x :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt.comp x (hP.differentiableAt (by norm_num)).hasFDerivAt
  unfold dd; rw [h.fderiv]; rfl

omit hf in
private theorem w1 (a : E) : Der (dd a P) x fun d => dd d (dd a P) x :=
  Der.of (contDiffAt_dd (m := 3) (n := 4) hP (by norm_num) a) (by norm_num)

omit hf in
private theorem w2 (a b : E) : Der (dd b (dd a P)) x fun d => dd d (dd b (dd a P)) x :=
  Der.of (contDiffAt_dd (m := 2) (n := 3) (contDiffAt_dd (m := 3) (n := 4) hP (by norm_num) a) (by norm_num) b) (by norm_num)

omit hf in
private theorem w3 (a b c : E) : Der (dd c (dd b (dd a P))) x fun d => dd d (dd c (dd b (dd a P))) x :=
  Der.of (contDiffAt_dd (m := 1) (n := 2) (contDiffAt_dd (m := 2) (n := 3)
    (contDiffAt_dd (m := 3) (n := 4) hP (by norm_num) a) (by norm_num) b) (by norm_num) c) le_rfl

private theorem c2 (a b : E) :
    dd b (fun p => N1 f (P p) (dd a P p)) x = N2 f (P x) (dd b P x) (dd a P x) + N1 f (P x) (dd b (dd a P) x) :=
  (Der.app (G := ℝ) (sm1 hf) (by norm_num) (dP hP) (w1 hP a)).dd b

private theorem c3 (a b c : E) :
    dd c (fun p => N2 f (P p) (dd b P p) (dd a P p) + N1 f (P p) (dd b (dd a P) p)) x =
      (N3 f (P x) (dd c P x) (dd b P x) + N2 f (P x) (dd c (dd b P) x)) (dd a P x) +
        N2 f (P x) (dd b P x) (dd c (dd a P) x) +
        (N2 f (P x) (dd c P x) (dd b (dd a P) x) + N1 f (P x) (dd c (dd b (dd a P)) x)) :=
  (((Der.app (G := E' →L[ℝ] ℝ) (sm2 hf) (by norm_num) (dP hP) (w1 hP b)).ap (w1 hP a)).add
    (Der.app (G := ℝ) (sm1 hf) (by norm_num) (dP hP) (w2 hP a b))).dd c

/-- The fourth derivative in terms of the nested derivatives. -/
private theorem c4 (h1 : N1 f (P x) = 0) (h3 : N3 f (P x) = 0) (a b c d : E) :
    dd d (fun p => (N3 f (P p) (dd c P p) (dd b P p) + N2 f (P p) (dd c (dd b P) p)) (dd a P p) +
        N2 f (P p) (dd b P p) (dd c (dd a P) p) +
        (N2 f (P p) (dd c P p) (dd b (dd a P) p) + N1 f (P p) (dd c (dd b (dd a P)) p))) x =
      N4 f (P x) (dd d P x) (dd c P x) (dd b P x) (dd a P x) +
        (N2 f (P x) (dd c (dd b P) x) (dd d (dd a P) x) + N2 f (P x) (dd d (dd b P) x) (dd c (dd a P) x) +
          N2 f (P x) (dd d (dd c P) x) (dd b (dd a P) x)) +
        (N2 f (P x) (dd d (dd c (dd b P)) x) (dd a P x) + N2 f (P x) (dd b P x) (dd d (dd c (dd a P)) x) +
          N2 f (P x) (dd c P x) (dd d (dd b (dd a P)) x) + N2 f (P x) (dd d P x) (dd c (dd b (dd a P)) x)) := by
  have hd := dP hP
  have t1 := (Der.app (G := E' →L[ℝ] E' →L[ℝ] ℝ) (sm3 hf) le_rfl hd (w1 hP c)).ap (w1 hP b)
  have t2 := Der.app (G := E' →L[ℝ] ℝ) (sm2 hf) (by norm_num) hd (w2 hP b c)
  have t3 := (Der.app (G := E' →L[ℝ] ℝ) (sm2 hf) (by norm_num) hd (w1 hP b)).ap (w2 hP a c)
  have t4 := (Der.app (G := E' →L[ℝ] ℝ) (sm2 hf) (by norm_num) hd (w1 hP c)).ap (w2 hP a b)
  have t5 := Der.app (G := ℝ) (sm1 hf) (by norm_num) hd (w3 hP a b c)
  refine ((((t1.add t2).ap (w1 hP a)).add t3).add (t4.add t5)).dd d |>.trans ?_
  change (N4 f (P x) (dd d P x) (dd c P x) (dd b P x) + N3 f (P x) (dd d (dd c P) x) (dd b P x) +
    N3 f (P x) (dd c P x) (dd d (dd b P) x) + (N3 f (P x) (dd d P x) (dd c (dd b P) x) + N2 f (P x) (dd d (dd c (dd b P)) x)))
      (dd a P x) + (N3 f (P x) (dd c P x) (dd b P x) + N2 f (P x) (dd c (dd b P) x)) (dd d (dd a P) x) +
    ((N3 f (P x) (dd d P x) (dd b P x) + N2 f (P x) (dd d (dd b P) x)) (dd c (dd a P) x) +
      N2 f (P x) (dd b P x) (dd d (dd c (dd a P)) x)) +
    ((N3 f (P x) (dd d P x) (dd c P x) + N2 f (P x) (dd d (dd c P) x)) (dd b (dd a P) x) +
      N2 f (P x) (dd c P x) (dd d (dd b (dd a P)) x) +
      (N2 f (P x) (dd d P x) (dd c (dd b (dd a P)) x) + N1 f (P x) _)) = _
  rw [h1, h3]
  simp only [zero_apply, add_apply, add_zero, zero_add]
  ring

end Steps

/-! ## The nested derivatives as iterated directional derivatives -/

private theorem Nid {y : E'} : ContDiffAt ℝ 4 (fun p : E' => p) y := contDiffAt_id

private theorem dd_id (a : E') : dd a (fun p : E' => p) = fun _ => a := by
  funext p; unfold dd; rw [fderiv_fun_id]; rfl

private theorem dd_cst {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : E') (v : G) : dd a (fun _ : E' => v) = fun _ => 0 := by
  funext p; simp [dd]

private theorem n2_eq {y : E'} (hf : ContDiffAt ℝ 4 f y) (a b : E') : dd b (dd a f) y = N2 f y b a := by
  have h := c2 (P := fun p => p) hf Nid a b
  simp only [dd_id, dd_cst, map_zero, add_zero] at h
  exact h

private theorem n3_eq {y : E'} (hf : ContDiffAt ℝ 4 f y) (a b c : E') : dd c (dd b (dd a f)) y = N3 f y c b a := by
  have e : dd b (dd a f) =ᶠ[𝓝 y] fun p => N2 f p b a := by
    filter_upwards [ev_smooth (n := 4) hf] with p hp using n2_eq hp a b
  rw [(dd_congr e c).self_of_nhds]
  have h := c3 (P := fun p => p) hf Nid a b c
  simp only [dd_id, dd_cst, map_zero, add_zero] at h
  exact h

private theorem n4_eq {y : E'} (hf : ContDiffAt ℝ 4 f y) (a b c d : E') : dd d (dd c (dd b (dd a f))) y = N4 f y d c b a := by
  have e : dd c (dd b (dd a f)) =ᶠ[𝓝 y] fun p => N3 f p c b a := by
    filter_upwards [ev_smooth (n := 4) hf] with p hp using n3_eq hp a b c
  rw [(dd_congr e d).self_of_nhds]
  have k (v : E') : Der (fun _ : E' => v) y fun _ => 0 := ⟨0, hasFDerivAt_const v y, fun _ => rfl⟩
  have h := (((Der.app (P := fun p => p) (G := E' →L[ℝ] E' →L[ℝ] ℝ) (sm3 hf) le_rfl differentiableAt_id (k c)).ap (k b)).ap (k a)).dd d
  refine h.trans ?_
  have z : (fderiv ℝ (N3 f) y d c + N3 f y 0) = N4 f y d c := by
    rw [map_zero]; exact add_zero (N4 f y d c)
  simp only [dd_id, map_zero, add_zero]
  exact congrArg (fun L : E' →L[ℝ] E' →L[ℝ] ℝ => L b a) ((congrArg (fun L => fderiv ℝ (N3 f) y d c + L) (map_zero (N3 f y))).symm.trans z)

/-! ## The jets of the composition at `0` -/

section Main

variable (hf : ContDiffAt ℝ 4 f 0) (hP : ContDiffAt ℝ 4 P 0) (h0 : P 0 = 0)
include hf hP h0

private theorem ev_f : ∀ᶠ p in 𝓝 (0 : E), ContDiffAt ℝ 4 f (P p) := by
  have h := ev_smooth (n := 4) hf
  have c := hP.continuousAt.tendsto
  rw [h0] at c
  exact c.eventually h

private theorem e1 (a : E) : dd a (fun p => f (P p)) =ᶠ[𝓝 0] fun p => N1 f (P p) (dd a P p) := by
  filter_upwards [ev_f hf hP h0, ev_smooth (n := 4) hP] with p h1 h2 using c1 h1 h2 a

private theorem e2 (a b : E) : dd b (dd a (fun p => f (P p))) =ᶠ[𝓝 0]
    fun p => N2 f (P p) (dd b P p) (dd a P p) + N1 f (P p) (dd b (dd a P) p) := by
  refine (dd_congr (e1 hf hP h0 a) b).trans ?_
  filter_upwards [ev_f hf hP h0, ev_smooth (n := 4) hP] with p h1 h2 using c2 h1 h2 a b

private theorem e3 (a b c : E) : dd c (dd b (dd a (fun p => f (P p)))) =ᶠ[𝓝 0] fun p =>
    (N3 f (P p) (dd c P p) (dd b P p) + N2 f (P p) (dd c (dd b P) p)) (dd a P p) +
      N2 f (P p) (dd b P p) (dd c (dd a P) p) +
      (N2 f (P p) (dd c P p) (dd b (dd a P) p) + N1 f (P p) (dd c (dd b (dd a P)) p)) := by
  refine (dd_congr (e2 hf hP h0 a b) c).trans ?_
  filter_upwards [ev_f hf hP h0, ev_smooth (n := 4) hP] with p h1 h2 using c3 h1 h2 a b c

variable (h1 : ∀ a, dd a f 0 = 0)
include h1

variable (h3 : ∀ a b c, dd a (dd b (dd c f)) 0 = 0)
include h3

/-- **The third derivative of `f ∘ P`.** -/
theorem chain_three (a b c : E) : dd c (dd b (dd a (fun p => f (P p)))) 0 =
    dd (dd c (dd b P) 0) (dd (dd a P 0) f) 0 + dd (dd b P 0) (dd (dd c (dd a P) 0) f) 0 +
      dd (dd c P 0) (dd (dd b (dd a P) 0) f) 0 := by
  have z1 : N1 f 0 = 0 := by ext a; exact h1 a
  have z3 : N3 f 0 = 0 := by ext a b c; rw [← n3_eq hf]; exact h3 a b c
  rw [(e3 hf hP h0 a b c).self_of_nhds, n2_eq hf, n2_eq hf, n2_eq hf]
  simp only [h0, z1, z3, zero_apply, zero_add, add_zero]

/-- **The fourth derivative of `f ∘ P`.** -/
theorem chain_four (a b c d : E) : dd d (dd c (dd b (dd a (fun p => f (P p))))) 0 =
    dd (dd d P 0) (dd (dd c P 0) (dd (dd b P 0) (dd (dd a P 0) f))) 0 +
      (dd (dd c (dd b P) 0) (dd (dd d (dd a P) 0) f) 0 + dd (dd d (dd b P) 0) (dd (dd c (dd a P) 0) f) 0 +
        dd (dd d (dd c P) 0) (dd (dd b (dd a P) 0) f) 0) +
      (dd (dd d (dd c (dd b P)) 0) (dd (dd a P 0) f) 0 + dd (dd b P 0) (dd (dd d (dd c (dd a P)) 0) f) 0 +
        dd (dd c P 0) (dd (dd d (dd b (dd a P)) 0) f) 0 + dd (dd d P 0) (dd (dd c (dd b (dd a P)) 0) f) 0) := by
  have z1 : N1 f (P 0) = 0 := by rw [h0]; ext a; exact h1 a
  have z3 : N3 f (P 0) = 0 := by rw [h0]; ext a b c; rw [← n3_eq hf]; exact h3 a b c
  rw [(dd_congr (e3 hf hP h0 a b c) d).self_of_nhds, c4 (by rw [h0]; exact hf) hP z1 z3]
  simp only [n2_eq hf, n4_eq hf, h0]

end Main

end YMFlow.M3.Proofs.Ends
