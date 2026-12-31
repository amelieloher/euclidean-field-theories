module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# l.ends, helper: the jets at a fixed point of an invariant function (B:586-600)

Let `F` be invariant under the flow of the vector field `V` near `0`: `DF(p)[V(p)] = 0`. With `∂_u F(p) = DF(p)[u]` and
`L_V F(p) = DF(p)[V(p)]` one has `∂_u L_V F = L_V ∂_u F + L_{∂_u V} F` (`dd_lie`). If the derivatives of `F` of the orders 1 and 3 vanish at
`0`, the third derivative of the invariance expresses `∂_{V(0)}∂_w∂_v∂_u F(0)` by the second derivatives of `F` and of `V` (`ward_third`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The directional derivative `∂_u F`. -/
@[expose] def dd (u : E) (F : E → G) : E → G := fun p => fderiv ℝ F p u

/-- `L_V F(p) = DF(p)[V(p)]`. -/
@[expose] def lieD (V : E → E) (F : E → G) : E → G := fun p => fderiv ℝ F p (V p)

theorem dd_congr {F F' : E → G} {x : E} (h : F =ᶠ[𝓝 x] F') (u : E) : dd u F =ᶠ[𝓝 x] dd u F' := by
  filter_upwards [h.eventuallyEq_nhds] with p hp
  unfold dd; rw [hp.fderiv_eq]

theorem contDiffAt_dd {F : E → G} {x : E} {m n : ℕ} (hF : ContDiffAt ℝ n F x) (h : m + 1 ≤ n) (u : E) :
    ContDiffAt ℝ m (dd u F) x :=
  (hF.fderiv_right (m := m) (by exact_mod_cast h)).clm_apply contDiffAt_const

theorem contDiffAt_lieD {F : E → G} {V : E → E} {x : E} {m n : ℕ} (hF : ContDiffAt ℝ n F x) (h : m + 1 ≤ n)
    (hV : ContDiffAt ℝ m V x) : ContDiffAt ℝ m (lieD V F) x :=
  (hF.fderiv_right (m := m) (by exact_mod_cast h)).clm_apply hV

theorem ev_smooth {F : E → G} {x : E} {n : ℕ} (hF : ContDiffAt ℝ n F x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n F y :=
  hF.eventually (by simp)

/-- The directional derivative is linear in the direction. -/
theorem dd_add_dir (u v : E) (F : E → G) (p : E) : dd (u + v) F p = dd u F p + dd v F p := map_add _ _ _

/-- The derivative of `∂_u F` in the direction `v` is `D²F[v,u]`. -/
theorem dd_dd {F : E → G} {x : E} (hF : ContDiffAt ℝ 2 F x) (u v : E) :
    dd v (dd u F) x = fderiv ℝ (fderiv ℝ F) x v u := by
  have a : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold dd
  rw [(a.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv]
  simp

/-- **The directional derivatives commute.** -/
theorem dd_comm {F : E → G} {x : E} (hF : ContDiffAt ℝ 2 F x) (u v : E) : dd v (dd u F) x = dd u (dd v F) x := by
  rw [dd_dd hF, dd_dd hF]
  exact hF.isSymmSndFDerivAt (by simp) v u

/-- **`∂_u L_V F = L_V ∂_u F + L_{∂_u V} F`.** -/
theorem dd_lie {F : E → G} {V : E → E} {x : E} (hF : ContDiffAt ℝ 2 F x) (hV : ContDiffAt ℝ 1 V x) (u : E) :
    dd u (lieD V F) x = lieD V (dd u F) x + lieD (dd u V) F x := by
  have a : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have b : DifferentiableAt ℝ V x := hV.differentiableAt (by norm_num)
  have e : lieD V (dd u F) x = fderiv ℝ (fderiv ℝ F) x u (V x) := by
    have := dd_comm hF u (V x)
    rw [dd_dd hF (V x) u] at this
    exact this
  rw [e]
  unfold dd lieD
  rw [(a.hasFDerivAt.clm_apply b.hasFDerivAt).fderiv]
  simp [add_comm]

theorem ev_dd_lie {F : E → G} {V : E → E} {x : E} (hF : ContDiffAt ℝ 2 F x) (hV : ContDiffAt ℝ 1 V x) (u : E) :
    dd u (lieD V F) =ᶠ[𝓝 x] fun p => lieD V (dd u F) p + lieD (dd u V) F p := by
  filter_upwards [ev_smooth (n := 2) hF, ev_smooth (n := 1) hV] with p h1 h2 using dd_lie h1 h2 u

theorem dd_add {F F' : E → G} {x : E} (hF : DifferentiableAt ℝ F x) (hF' : DifferentiableAt ℝ F' x) (u : E) :
    dd u (fun p => F p + F' p) x = dd u F x + dd u F' x := by
  have e : HasFDerivAt (fun p => F p + F' p) (fderiv ℝ F x + fderiv ℝ F' x) x := hF.hasFDerivAt.add hF'.hasFDerivAt
  unfold dd
  rw [e.fderiv]; rfl

/-- The first derivative of `0 = L_V F + G` near `x`. -/
private theorem ward_step {F K : E → ℝ} {V : E → E} {x : E} (hF : ContDiffAt ℝ 2 F x) (hV : ContDiffAt ℝ 1 V x)
    (hK : ContDiffAt ℝ 1 K x) (h : ∀ᶠ p in 𝓝 x, lieD V F p + K p = 0) (u : E) :
    ∀ᶠ p in 𝓝 x, lieD V (dd u F) p + (lieD (dd u V) F p + dd u K p) = 0 := by
  have h0 : (fun p => lieD V F p + K p) =ᶠ[𝓝 x] fun _ => 0 := h
  have h1 := dd_congr h0 u
  filter_upwards [h1, ev_smooth (n := 2) hF, ev_smooth (n := 1) hV, ev_smooth (n := 1) hK] with p hp h2 h3 h4
  have e := dd_add ((contDiffAt_lieD (m := 1) h2 (by norm_num) h3).differentiableAt (by norm_num))
    (h4.differentiableAt (by norm_num)) u
  rw [dd_lie h2 h3] at e
  rw [← add_assoc, ← e, hp]
  simp [dd]

variable {F : E → ℝ} {V : E → E}

/-- **The second derivative of the invariance.** -/
theorem ward_second (hF : ContDiffAt ℝ 4 F 0) (hV : ContDiffAt ℝ 3 V 0) (h : ∀ᶠ p in 𝓝 (0 : E), lieD V F p = 0) (u v : E) :
    ∀ᶠ p in 𝓝 (0 : E), lieD V (dd v (dd u F)) p + (lieD (dd v V) (dd u F) p + (lieD (dd u V) (dd v F) p +
      lieD (dd v (dd u V)) F p)) = 0 := by
  have s1 := ward_step (K := fun _ => 0) (hF.of_le (by norm_num)) (hV.of_le (by norm_num)) contDiffAt_const
    (by filter_upwards [h] with p hp; rw [hp, add_zero]) u
  have hu : ContDiffAt ℝ 3 (dd u F) 0 := contDiffAt_dd (n := 4) hF (by norm_num) u
  have hVu : ContDiffAt ℝ 2 (dd u V) 0 := contDiffAt_dd (n := 3) hV (by norm_num) u
  have hK : ContDiffAt ℝ 1 (fun p => lieD (dd u V) F p + dd u (fun _ : E => (0 : ℝ)) p) 0 :=
    (contDiffAt_lieD (n := 4) hF (by norm_num) (hVu.of_le (by norm_num))).add
      (contDiffAt_dd (n := 2) contDiffAt_const (by norm_num) u)
  have s2 := ward_step (hu.of_le (by norm_num)) (hV.of_le (by norm_num)) hK s1 v
  have e : (fun p => lieD (dd u V) F p + dd u (fun _ : E => (0 : ℝ)) p) = lieD (dd u V) F := by
    funext p; simp [dd]
  rw [e] at s2
  filter_upwards [s2, ev_dd_lie (hF.of_le (by norm_num)) (hVu.of_le (by norm_num)) v] with p h1 h2
  rw [h2] at h1
  exact h1

/-- **The third derivative of the invariance `DF(p)[V(p)] = 0` at a point where the derivatives of the orders 1 and 3 of `F`
vanish.** -/
theorem ward_third (hF : ContDiffAt ℝ 4 F 0) (hV : ContDiffAt ℝ 3 V 0) (h : ∀ᶠ p in 𝓝 (0 : E), lieD V F p = 0)
    (h1 : ∀ a, dd a F 0 = 0) (h3 : ∀ a b c, dd a (dd b (dd c F)) 0 = 0) (u v w : E) :
    dd (V 0) (dd w (dd v (dd u F))) 0 =
      -(dd (dd w (dd v V) 0) (dd u F) 0 + dd (dd w (dd u V) 0) (dd v F) 0 + dd (dd v (dd u V) 0) (dd w F) 0) := by
  have hFu (u : E) : ContDiffAt ℝ 3 (dd u F) 0 := contDiffAt_dd (n := 4) hF (by norm_num) u
  have hVu (u : E) : ContDiffAt ℝ 2 (dd u V) 0 := contDiffAt_dd (n := 3) hV (by norm_num) u
  have hFuv : ContDiffAt ℝ 2 (dd v (dd u F)) 0 := contDiffAt_dd (n := 3) (hFu u) (by norm_num) v
  have hVuv : ContDiffAt ℝ 1 (dd v (dd u V)) 0 := contDiffAt_dd (n := 2) (hVu u) (by norm_num) v
  have a (u v : E) : ContDiffAt ℝ 1 (lieD (dd v V) (dd u F)) 0 :=
    contDiffAt_lieD (n := 3) (hFu u) (by norm_num) ((hVu v).of_le (by norm_num))
  have b : ContDiffAt ℝ 1 (lieD (dd v (dd u V)) F) 0 := contDiffAt_lieD (n := 4) hF (by norm_num) hVuv
  have s := (ward_step hFuv (hV.of_le (by norm_num)) ((a u v).add ((a v u).add b)) (ward_second hF hV h u v) w).self_of_nhds
  have d (u v : E) := (a u v).differentiableAt (by norm_num)
  have db := b.differentiableAt (by norm_num)
  have e1 := dd_add (d u v) ((d v u).add db) w
  have e2 := dd_add (d v u) db w
  have c (u v : E) := dd_lie (u := w) ((hFu u).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) ((hVu v).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have c2 := dd_lie (u := w) (hF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) hVuv
  have z (A : E → E) (a b : E) : lieD A (dd a (dd b F)) 0 = 0 := h3 _ _ _
  have z1 (A : E → E) : lieD A F 0 = 0 := h1 _
  have e1' : dd w (fun p => lieD (dd v V) (dd u F) p + (lieD (dd u V) (dd v F) p + lieD (dd v (dd u V)) F p)) 0 = _ := e1
  rw [e1'] at s
  have e2' : dd w ((lieD (dd u V) (dd v F)) + lieD (dd v (dd u V)) F) 0 = _ := e2
  rw [e2', c, c, c2, z, z, z, z1] at s
  have q : lieD V (dd w (dd v (dd u F))) 0 = dd (V 0) (dd w (dd v (dd u F))) 0 := rfl
  rw [q] at s
  have q1 (A : E → E) (f : E → ℝ) : lieD A f 0 = dd (A 0) f 0 := rfl
  rw [q1, q1, q1] at s
  linarith

end YMFlow.M3.Proofs.Ends
