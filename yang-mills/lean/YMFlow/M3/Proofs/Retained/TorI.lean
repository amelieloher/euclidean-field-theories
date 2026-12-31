module

public import YMFlow.M3.Proofs.Retained.TorH

/-!
# x.retained, stage D12b: the vertices of `W₁ - log J` along a coarse line

`w1J`, `w2J`: the first and second derivatives of the density of the one-loop integral along `B₀ = sA`, as elements of `ℝ[s]/(s³)`; they are
smooth in `s` (`TorL.w1`, `TorL.w2`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+} {H : HaarChart N} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj}
  {θ : ContDiffBump (0 : Lie N)} {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℝ}

/-- The free labels among the joint labels. -/
def jF (K : Construction N ε) (Lc : ℕ+) (i : FreeT K.b (K.fineSide Lc) × LieIdx N) : JT K Lc := (.inl i.1.1, i.2)

theorem jF_inj : Function.Injective (jF K Lc) := fun i j h => by
  obtain ⟨⟨e, he⟩, α⟩ := i
  obtain ⟨⟨e', he'⟩, α'⟩ := j
  simp only [jF, Prod.mk.injEq, Sum.inl.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem eJ_jF (i : FreeT K.b (K.fineSide Lc) × LieIdx N) : eJ K Lc (jF K Lc i) = (EuclideanSpace.single i 1, 0) := by
  show (dite _ _ _, _) = _
  rw [dif_neg i.1.2]

/-- The free directions. -/
abbrev eF (K : Construction N ε) (Lc : ℕ+) (i : FreeT K.b (K.fineSide Lc) × LieIdx N) : XT K Lc := eJ K Lc (jF K Lc i)

/-! ## The vertices of `W₁ - log J` -/

/-- The first derivatives. -/
def w1J (H : HaarChart N) (K : Construction N ε) (W1 : LocalAction N c Cj)
    (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (A : Field (Torus Lc) (Lie N)) (i : JT K Lc) : T3 :=
  tT fun s => fderiv ℝ (fun x : XT K Lc => oneD H K W1 (cc (s • A)) x.1) 0 (eJ K Lc i)

/-- The second derivatives. -/
def w2J (H : HaarChart N) (K : Construction N ε) (W1 : LocalAction N c Cj)
    (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (A : Field (Torus Lc) (Lie N)) (b a : JT K Lc) : T3 :=
  tT fun s => D2 (fun x : XT K Lc => oneD H K W1 (cc (s • A)) x.1) 0 (eJ K Lc a) (eJ K Lc b)

theorem pr_x {A C D Z : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : A → C → Z} {a : A} {c : C} (d : D) {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n (fun q : A × C => g q.1 q.2) (a, c)) : ContDiffAt ℝ n (fun q : A × (C × D) => g q.1 q.2.1) (a, (c, d)) :=
  ContDiffAt.comp (g := fun q : A × C => g q.1 q.2) (f := fun q : A × (C × D) => (q.1, q.2.1)) (a, (c, d)) h
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)

section Dens

variable {b : ℕ} {L : ℕ+} {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)}

/-- `log J` of one link. -/
theorem logJ_sm (H : HaarChart N) (f : FreeT b L) : ContDiffAt ℝ (7 : ℕ) (fun a => Real.log (H.J (extL b L a f.1))) 0 := by
  have hr : (0 : Lie N) ∈ ball (0 : Lie N) H.r := mem_ball_self H.r_pos
  have s2 : ContDiffAt ℝ (7 : ℕ) H.J (extL b L 0 f.1) := by
    rw [map_zero]; exact contDiffAt_infty.1 (H.J_smooth.contDiffAt (isOpen_ball.mem_nhds hr)) 7
  refine (ContDiffAt.comp (g := H.J) (f := fun a => extL b L a f.1) 0 s2 (cd_ext _ f.1 _)).log ?_
  show H.J (extL b L 0 f.1) ≠ 0
  rw [map_zero]; exact (H.J_pos 0 hr).ne'

/-- The action in the chart at the base point. -/
theorem act_joint (H : HaarChart N) (O : LgOk N ρ) (hy : ∀ e, ‖extL b L y₀ e‖ < ρ) (W1 : LocalAction N c Cj) :
    ContDiffAt ℝ (7 : ℕ) (fun q : EuclideanSpace ℝ (FreeT b L × LieIdx N) × EuclideanSpace ℝ (FreeT b L × LieIdx N) =>
      W1.onTorus (expMul (extL b L q.2) (expField (extL b L q.1)))) (y₀, 0) := by
  have c0 : ContinuousAt (fun q : EuclideanSpace ℝ (FreeT b L × LieIdx N) × EuclideanSpace ℝ (FreeT b L × LieIdx N) => q) (y₀, 0) := continuousAt_id
  have z0 : ∀ e, ‖extL b L (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N)) e‖ < ρ := fun e => by
    rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos
  have h1 := c0.fst.eventually (near_lt hy)
  have h2 := c0.snd.eventually (near_lt z0)
  have s0 := gTc_joint O hy
  have hw : ContDiff ℝ (7 : ℕ) (fun a : EuclideanSpace ℝ (FreeT b L × LieIdx N) => W1.onTorus (expField (extL b L a))) :=
    (contDiff_infty.1 (contDiff_onTorus_exp H W1.toLocalTerms L) 7).comp (extL b L).contDiff
  have s1 := ContDiffAt.comp (g := fun a : EuclideanSpace ℝ (FreeT b L × LieIdx N) => W1.onTorus (expField (extL b L a))) (y₀, 0) hw.contDiffAt s0
  refine s1.congr_of_eventuallyEq ?_
  filter_upwards [h1, h2] with q h1 h2
  show _ = W1.onTorus (expField (extL b L (gTc b L q.1 q.2)))
  congr 1
  funext e
  show expSU _ * expSU _ = expSU _
  rw [ext_gTc, O.ex _ _ (h2 e) (h1 e)]

end Dens

/-- The density is smooth in the base point and in the field. -/
theorem oneD_joint (O : LgOk N ρ) {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) :
    ContDiffAt ℝ (7 : ℕ) (fun q : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) =>
      oneD H K (W 1) q.1 q.2) (y₀, 0) :=
  (act_joint H O hy (W 1)).sub (ContDiffAt.sum fun f _ =>
    ContDiffAt.comp (g := fun a => Real.log (H.J (extL K.b (K.fineSide Lc) a f.1))) (f := Prod.snd) (y₀, 0) (logJ_sm H f) contDiffAt_snd)

section Line

variable (T : TorL H K W θ cc R Kc r₀ r₁ ρ₀ lam ρ) (A : Field (Torus Lc) (Lie N))

include T

theorem TorL.oneL : ContDiffAt ℝ (7 : ℕ) (fun q : Field (Torus Lc) (Lie N) × XT K Lc => oneD H K (W 1) (cc q.1) q.2.1) (0, 0) :=
  co2 (g := fun y (x : XT K Lc) => oneD H K (W 1) y x.1) (f₁ := fun q : Field (Torus Lc) (Lie N) × XT K Lc => cc q.1) (f₂ := Prod.snd)
    (pr_x (0 : Field (Torus Lc) (Lie N)) (oneD_joint T.O T.hy)) (ContDiffAt.comp (g := cc) (0, 0) (contDiff_infty.1 T.S.hc 7).contDiffAt contDiffAt_fst) contDiffAt_snd

theorem TorL.w1 (u) : C2 fun s => fderiv ℝ (fun x : XT K Lc => oneD H K (W 1) (cc (s • A)) x.1) 0 u :=
  line_c2 (par_d1 (G := fun B₀ (x : XT K Lc) => oneD H K (W 1) (cc B₀) x.1) (n := 2) (T.oneL.of_le (by norm_num)) u) A

theorem TorL.w2 (u v) : C2 fun s => D2 (fun x : XT K Lc => oneD H K (W 1) (cc (s • A)) x.1) 0 u v :=
  line_c2 (par_d2 (G := fun B₀ (x : XT K Lc) => oneD H K (W 1) (cc B₀) x.1) (n := 2) (T.oneL.of_le (by norm_num)) u v) A

end Line

end YMFlow.M3.Proofs.Retained
