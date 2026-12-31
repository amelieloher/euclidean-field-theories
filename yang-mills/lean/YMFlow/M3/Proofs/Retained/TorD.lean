module

public import YMFlow.M3.Proofs.Retained.TorC

/-!
# x.retained, stage D5: the derivatives of `F₀` and `F₁` at a coarse field near the flat field

In the setting of `chg_tor`: with the critical family `u` in the charts at `exp(y₀)`, `exp(B₀)` and its vectors `y_b`, `z_{bc}` (`yv`, `zv`),
the third and fourth derivatives of `B ↦ F₀(exp(B)exp(B₀))` are the sums of the vertices of `Φ` over the trees (`jet3`, `jet4`), and the first
and second derivatives of `F₁` are those of `W₁ - log J + ½ log det Φ''` along `y`, `z` (`jet1`, `jet2`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Retained

open Cr

section Cst

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X → ℝ} {κ : ℝ}

theorem fd_addc : fderiv ℝ (fun x => G x + κ) = fderiv ℝ G := funext fun _ => fderiv_add_const κ

theorem D2_addc (x u v : X) : D2 (fun x => G x + κ) x u v = D2 G x u v := by unfold D2; rw [fd_addc]

theorem D3_addc (x u v w : X) : D3 (fun x => G x + κ) x u v w = D3 G x u v w := by unfold D3; rw [fd_addc]

theorem D4_addc (x u v w t : X) : D4 (fun x => G x + κ) x u v w t = D4 G x u v w t := by unfold D4; rw [fd_addc]

theorem D4_congr {G' : X → ℝ} {x : X} (h : G =ᶠ[𝓝 x] G') (u v w t : X) : D4 G x u v w t = D4 G' x u v w t := by
  unfold D4; rw [h.fderiv.fderiv.fderiv.fderiv_eq]

theorem sm_D2 {x : X} (h : ContDiffAt ℝ (5 : ℕ) G x) (u v : X) : ContDiffAt ℝ (2 : ℕ) (fun x => D2 G x u v) x :=
  sm_le (((sm_fd (n := 3) (sm_fd (n := 4) h)).clm_apply contDiffAt_const).clm_apply contDiffAt_const) (by norm_num)

theorem sm_det {ι : Type} [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℝ} {x : X} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun x => A x i j) x) : ContDiffAt ℝ n (fun x => (A x).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)

end Cst

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+} {H : HaarChart N} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj}
  {θ : ContDiffBump (0 : Lie N)} {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℝ}
  {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {B₀ : Field (Torus Lc) (Lie N)}

/-- The critical family at `B₀`. -/
def uT (K : Construction N ε) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B₀ : Field (Torus Lc) (Lie N)) :
    Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) :=
  chU cc (kTc K.b (K.fineSide Lc) y₀) (hTc B₀)

/-- The vector `y_b`. -/
def yT (K : Construction N ε) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B₀ b : Field (Torus Lc) (Lie N)) :=
  yv (uT K cc y₀ B₀) (ContinuousLinearMap.inl ℝ _ (Field (Torus Lc) (Lie N))) (ContinuousLinearMap.inr ℝ _ _) b

/-- The vector `z_{bc}`. -/
def zT (K : Construction N ε) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B₀ b b' : Field (Torus Lc) (Lie N)) :=
  zv (uT K cc y₀ B₀) (ContinuousLinearMap.inl ℝ _ (Field (Torus Lc) (Lie N))) b b'

/-- The one-loop function. -/
def MT (H : HaarChart N) (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (B₀ : Field (Torus Lc) (Lie N)) (x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) : ℝ :=
  oneD H K (W 1) y₀ x.1 + Real.log (frM (Phs K (W 0) y₀ B₀) x).det / 2

/-- The change of chart at `(y₀, B₀)`. -/
abbrev ChT (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (θ : ContDiffBump (0 : Lie N))
    (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B₀ : Field (Torus Lc) (Lie N)) : Prop :=
  Chg (phiT K (W 0) Lc θ) cc (Phs K (W 0) y₀ B₀) (gTc K.b (K.fineSide Lc) y₀) (kTc K.b (K.fineSide Lc) y₀) (hTc B₀)

theorem uT_base (C : ChT K W θ cc y₀ B₀) : ContinuousLinearMap.inl ℝ _ (Field (Torus Lc) (Lie N)) (uT K cc y₀ B₀ 0) +
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) _ 0 = 0 := by
  rw [show uT K cc y₀ B₀ 0 = 0 from C.u0, map_zero, map_zero, add_zero]

theorem uT_val (Ψ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N)) :
    Ψ (uT K cc y₀ B₀ B, B) = Ψ (ContinuousLinearMap.inl ℝ _ (Field (Torus Lc) (Lie N)) (uT K cc y₀ B₀ B) +
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) _ B) := by simp

/-- `y_b` is on shell. -/
theorem jet_s1 (C : ChT K W θ cc y₀ B₀) (b : Field (Torus Lc) (Lie N)) (e : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) :
    D2 (Phs K (W 0) y₀ B₀) 0 (yT K cc y₀ B₀ b) (e, 0) = 0 := by
  have h := C.fam.s1 b e
  have q := uT_base C
  unfold uT at q
  rw [q] at h
  exact h

/-- The equation of `z`. -/
theorem jet_s2 (C : ChT K W θ cc y₀ B₀) (b b' : Field (Torus Lc) (Lie N)) (e : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) :
    D3 (Phs K (W 0) y₀ B₀) 0 (yT K cc y₀ B₀ b) (yT K cc y₀ B₀ b') (e, 0) + D2 (Phs K (W 0) y₀ B₀) 0 (zT K cc y₀ B₀ b b') (e, 0) = 0 := by
  have h := C.fam.s2 b b' e
  have q := uT_base C
  unfold uT at q
  rw [q] at h
  exact h

section Zero

variable {F : Field (Torus Lc) (SU N) → ℝ} {r κ κ' : ℝ} (C : ChT K W θ cc y₀ B₀) (O : LgOk N ρ) (hB : ∀ f, ‖B₀ f‖ < ρ) (hr : ‖B₀‖ < r)
  (hF : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, F (expField B) - κ = phiT K (W 0) Lc θ (cc B, B) - κ')

include C O hB hr hF

/-- **The third derivative of `F₀`.** -/
theorem jet3 (a b d : Field (Torus Lc) (Lie N)) : D3 (fun B => F (expMul B (expField B₀))) 0 a b d =
    D3 (Phs K (W 0) y₀ B₀) 0 (yT K cc y₀ B₀ a) (yT K cc y₀ B₀ b) (yT K cc y₀ B₀ d) := by
  have h := C.fam.g3 a b d
  have q := uT_base C
  unfold uT at q
  rw [q] at h
  rw [D3_congr (torF0 C O hB hr hF), D3_addc]
  refine Eq.trans ?_ h
  exact D3_congr (Eventually.of_forall fun B => uT_val (cc := cc) (y₀ := y₀) (B₀ := B₀) (Phs K (W 0) y₀ B₀) B) a b d

/-- **The fourth derivative of `F₀`.** -/
theorem jet4 (a b d e : Field (Torus Lc) (Lie N)) : D4 (fun B => F (expMul B (expField B₀))) 0 a b d e =
    D4 (Phs K (W 0) y₀ B₀) 0 (yT K cc y₀ B₀ a) (yT K cc y₀ B₀ b) (yT K cc y₀ B₀ d) (yT K cc y₀ B₀ e) +
      D3 (Phs K (W 0) y₀ B₀) 0 (zT K cc y₀ B₀ a b) (yT K cc y₀ B₀ d) (yT K cc y₀ B₀ e) +
      D3 (Phs K (W 0) y₀ B₀) 0 (yT K cc y₀ B₀ b) (zT K cc y₀ B₀ a d) (yT K cc y₀ B₀ e) +
      D3 (Phs K (W 0) y₀ B₀) 0 (yT K cc y₀ B₀ a) (zT K cc y₀ B₀ b d) (yT K cc y₀ B₀ e) := by
  have h := C.fam.g4 a b d e
  have q := uT_base C
  unfold uT at q
  rw [q] at h
  rw [D4_congr (torF0 C O hB hr hF), D4_addc]
  refine Eq.trans ?_ h
  exact D4_congr (Eventually.of_forall fun B => uT_val (cc := cc) (y₀ := y₀) (B₀ := B₀) (Phs K (W 0) y₀ B₀) B) a b d e

end Zero

section One

variable (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) R Kc r₀ r₁ ρ₀ lam) (C : ChT K W θ cc y₀ B₀) (O : LgOk N ρ)
  (hB : ∀ f, ‖B₀ f‖ < ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hr1 : ‖B₀‖ < r₁)

include O hy

theorem oneD_sm : ContDiffAt ℝ (2 : ℕ) (oneD H K (W 1) y₀) 0 := by
  have h1 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), ∀ e, ‖extL K.b (K.fineSide Lc) a e‖ < ρ :=
    near_lt fun e => by rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos
  have e1 : (fun a => (W 1).onTorus (expMul (extL K.b (K.fineSide Lc) a) (expField (extL K.b (K.fineSide Lc) y₀)))) =ᶠ[𝓝 0]
      fun a => (W 1).onTorus (expField (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) y₀ a))) := by
    filter_upwards [h1] with a h1
    congr 1
    funext e
    show expSU _ * expSU _ = expSU _
    rw [ext_gTc, O.ex _ _ (h1 e) (hy e)]
  have s1 : ContDiffAt ℝ (2 : ℕ) (fun a => (W 1).onTorus (expField (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) y₀ a)))) 0 :=
    ContDiffAt.comp (g := fun A : Field (Torus (K.fineSide Lc)) (Lie N) => (W 1).onTorus (expField A))
      (f := fun a => extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) y₀ a)) 0
      (contDiff_infty.1 (contDiff_onTorus_exp H (W 1).toLocalTerms (K.fineSide Lc)) 2).contDiffAt
      ((extL K.b (K.fineSide Lc)).contDiff.contDiffAt.comp 0 (sm_le (gTc_sm O hy) (by norm_num)))
  refine (s1.congr_of_eventuallyEq e1).sub (ContDiffAt.sum fun f _ => ?_)
  have h0 : (0 : Lie N) ∈ ball (0 : Lie N) H.r := mem_ball_self H.r_pos
  have s2 : ContDiffAt ℝ (2 : ℕ) H.J (extL K.b (K.fineSide Lc) 0 f.1) := by
    rw [map_zero]; exact contDiffAt_infty.1 (H.J_smooth.contDiffAt (isOpen_ball.mem_nhds h0)) 2
  refine (ContDiffAt.comp (g := H.J) (f := fun a => extL K.b (K.fineSide Lc) a f.1) 0 s2 (cd_ext _ f.1 _)).log ?_
  show H.J (extL K.b (K.fineSide Lc) 0 f.1) ≠ 0
  rw [map_zero]; exact (H.J_pos 0 h0).ne'

include S C hB hr1

omit hy in
theorem frM_det_pos : 0 < (frM (Phs K (W 0) y₀ B₀) 0).det := by
  have h1 := C.det.self_of_nhds
  have h2 := C.dg.self_of_nhds
  rw [C.u0] at h1 h2
  rw [show (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) = (0, 0) from rfl, h1, hTc_zero O hB]
  exact mul_pos (by positivity) (hesM_pos S (mem_closedBall_zero_iff.2 hr1.le)).det_pos

theorem MT_sm : ContDiffAt ℝ (2 : ℕ) (MT H K W y₀ B₀) 0 := by
  have h1 : ContDiffAt ℝ (2 : ℕ) (fun x => (frM (Phs K (W 0) y₀ B₀) x).det) 0 := sm_det fun i j => sm_D2 C.smΨ _ _
  exact (ContDiffAt.comp (g := oneD H K (W 1) y₀) (f := Prod.fst)
    (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) (oneD_sm O hy) contDiffAt_fst).add
    ((h1.log (frM_det_pos S C O hB hr1).ne').div_const 2)

variable (hyθ : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < θ.rIn) {κ₁ : ℝ} (hκ : 0 < κ₁)
  (hJ : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)),
    (∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) y₀ a) f.1)) *
      |(fderiv ℝ (gTc K.b (K.fineSide Lc) y₀) a).det| = κ₁ * ∏ f : FreeT K.b (K.fineSide Lc), H.J (extL K.b (K.fineSide Lc) a f.1))
  {F : Field (Torus Lc) (SU N) → ℝ} {r κ κ' : ℝ} (hr : ‖B₀‖ < r)
  (hF : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, F (expField B) - κ = oneT H K W Lc θ cc B - κ')

include hyθ hκ hJ hr hF

theorem jetM : ∃ κ'' : ℝ, (fun B => F (expMul B (expField B₀))) =ᶠ[𝓝 0] fun B => MT H K W y₀ B₀
    (ContinuousLinearMap.inl ℝ _ (Field (Torus Lc) (Lie N)) (uT K cc y₀ B₀ B) +
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) _ B) + κ'' := by
  obtain ⟨κ'', h⟩ := torF1 S C O hB hy hyθ hκ hJ hr hr1 hF
  refine ⟨κ'', h.mono fun B hB' => ?_⟩
  exact hB'.trans (congrArg (· + κ'') (uT_val (cc := cc) (y₀ := y₀) (B₀ := B₀) (MT H K W y₀ B₀) B))

/-- **The first derivative of `F₁`.** -/
theorem jet1 (b : Field (Torus Lc) (Lie N)) : fderiv ℝ (fun B => F (expMul B (expField B₀))) 0 b =
    fderiv ℝ (MT H K W y₀ B₀) 0 (yT K cc y₀ B₀ b) := by
  obtain ⟨κ'', h⟩ := jetM S C O hB hy hr1 hyθ hκ hJ hr hF
  have hM := MT_sm S C O hB hy hr1
  rw [← uT_base C] at hM
  have q := C.fam.f1 hM b
  have q0 := uT_base C
  unfold uT at q0
  rw [q0] at q
  rw [h.fderiv_eq, fd_addc]
  exact q

/-- **The second derivative of `F₁`.** -/
theorem jet2 (b b' : Field (Torus Lc) (Lie N)) : D2 (fun B => F (expMul B (expField B₀))) 0 b b' =
    D2 (MT H K W y₀ B₀) 0 (yT K cc y₀ B₀ b) (yT K cc y₀ B₀ b') + fderiv ℝ (MT H K W y₀ B₀) 0 (zT K cc y₀ B₀ b b') := by
  obtain ⟨κ'', h⟩ := jetM S C O hB hy hr1 hyθ hκ hJ hr hF
  have hM := MT_sm S C O hB hy hr1
  rw [← uT_base C] at hM
  have q := C.fam.f2 hM b b'
  have q0 := uT_base C
  unfold uT at q0
  rw [q0] at q
  rw [D2_congr h, D2_addc]
  exact q

end One

end YMFlow.M3.Proofs.Retained
