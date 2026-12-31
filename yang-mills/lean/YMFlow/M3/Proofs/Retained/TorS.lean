module

public import YMFlow.M3.Proofs.Retained.TorD
public import YMFlow.M3.Proofs.Retained.TorE
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# x.retained, stage D10: the vertices on a torus depend smoothly on the base point

The derivatives of `Phs K W₀ y₀ B₀` at `0` are smooth functions of `(y₀, B₀)` near the flat field (`phs_d1`-`phs_d4`), and so are the vectors
`y_b`, `z_{bc}` as functions of `B₀` (`yT_sm`, `zT_sm`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3

namespace YMFlow.M3.Proofs.Retained

open Cr

section Par

variable {Q Y Z : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The derivative in the second variable is smooth in both. -/
theorem par1 {G : Q → Y → Z} {p : Q} {y : Y} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) (fun q : Q × Y => G q.1 q.2) (p, y)) :
    ContDiffAt ℝ n (fun q : Q × Y => fderiv ℝ (G q.1) q.2) (p, y) := by
  refine ContDiffAt.fderiv (f := fun q : Q × Y => G q.1) (g := Prod.snd) (x₀ := (p, y)) (n := (n + 1 : ℕ)) ?_ contDiffAt_snd (by norm_cast)
  exact ContDiffAt.comp (g := fun q : Q × Y => G q.1 q.2) (f := fun r : (Q × Y) × Y => (r.1.1, r.2)) ((p, y), y) h
    ((contDiffAt_fst.fst).prodMk contDiffAt_snd)

theorem par0 {G : Q → Y → Z} {p : Q} {y : Y} {n : ℕ} (h : ContDiffAt ℝ n (fun q : Q × Y => G q.1 q.2) (p, y)) :
    ContDiffAt ℝ n (fun q : Q => G q y) p :=
  ContDiffAt.comp (g := fun q : Q × Y => G q.1 q.2) (f := fun q : Q => (q, y)) p h (contDiffAt_id.prodMk contDiffAt_const)

variable {G : Q → Y → Z} {p : Q} {y : Y} {n : ℕ}

theorem par_d1 (h : ContDiffAt ℝ (n + 1 : ℕ) (fun q : Q × Y => G q.1 q.2) (p, y)) (u : Y) : ContDiffAt ℝ n (fun q => fderiv ℝ (G q) y u) p :=
  (par0 (G := fun q y => fderiv ℝ (G q) y) (par1 h)).clm_apply contDiffAt_const

theorem par_d2 (h : ContDiffAt ℝ (n + 1 + 1 : ℕ) (fun q : Q × Y => G q.1 q.2) (p, y)) (u v : Y) : ContDiffAt ℝ n (fun q => D2 (G q) y u v) p :=
  ((par0 (G := fun q y => fderiv ℝ (fderiv ℝ (G q)) y) (par1 (G := fun q y => fderiv ℝ (G q) y) (par1 h))).clm_apply contDiffAt_const).clm_apply
    contDiffAt_const

/-- The slices are smooth near the point. -/
theorem par_ev {k : ℕ} (h : ContDiffAt ℝ k (fun q : Q × Y => G q.1 q.2) (p, y)) : ∀ᶠ q in 𝓝 (p, y), ContDiffAt ℝ k (G q.1) q.2 := by
  filter_upwards [h.eventually (by simp)] with q hq
  exact ContDiffAt.comp (g := fun q : Q × Y => G q.1 q.2) (f := fun y : Y => (q.1, y)) q.2 hq (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivative in the second variable along a vector. -/
theorem parv {G : Q → Y → ℝ} (h : ContDiffAt ℝ (n + 1 : ℕ) (fun q : Q × Y => G q.1 q.2) (p, y)) (u : Y) :
    ContDiffAt ℝ n (fun q : Q × Y => fderiv ℝ (G q.1) q.2 u) (p, y) := (par1 h).clm_apply contDiffAt_const

section Real

variable {G : Q → Y → ℝ}

theorem parD2 (h : ContDiffAt ℝ (n + 1 + 1 : ℕ) (fun q : Q × Y => G q.1 q.2) (p, y)) (u v : Y) :
    ContDiffAt ℝ n (fun q : Q × Y => D2 (G q.1) q.2 u v) (p, y) := by
  refine (parv (G := fun q y => fderiv ℝ (G q) y v) (parv h v) u).congr_of_eventuallyEq ?_
  filter_upwards [par_ev h] with q hq
  exact (L1 (sm_le hq (by omega)) u).symm

theorem parD3 (h : ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ) (fun q : Q × Y => G q.1 q.2) (p, y)) (u v w : Y) :
    ContDiffAt ℝ n (fun q : Q × Y => D3 (G q.1) q.2 u v w) (p, y) := by
  refine (parv (G := fun q y => D2 (G q) y v w) (parD2 h v w) u).congr_of_eventuallyEq ?_
  filter_upwards [par_ev h] with q hq
  exact (L1' (sm_le hq (by omega)) u v).symm

theorem parD4 (h : ContDiffAt ℝ (n + 1 + 1 + 1 + 1 : ℕ) (fun q : Q × Y => G q.1 q.2) (p, y)) (u v w t : Y) :
    ContDiffAt ℝ n (fun q : Q × Y => D4 (G q.1) q.2 u v w t) (p, y) := by
  refine (parv (G := fun q y => D3 (G q) y v w t) (parD3 h v w t) u).congr_of_eventuallyEq ?_
  filter_upwards [par_ev h] with q hq
  exact (L1'' (sm_le hq (by omega)) u v w).symm

end Real

theorem co2 {A B X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : A → B → Z} {f₁ : X → A} {f₂ : X → B} {x : X} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n (fun q : A × B => g q.1 q.2) (f₁ x, f₂ x))
    (h1 : ContDiffAt ℝ n f₁ x) (h2 : ContDiffAt ℝ n f₂ x) : ContDiffAt ℝ n (fun x => g (f₁ x) (f₂ x)) x :=
  ContDiffAt.comp (g := fun q : A × B => g q.1 q.2) (f := fun x => (f₁ x, f₂ x)) x h (h1.prodMk h2)

theorem pr_11 {A B C D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [NormedAddCommGroup D] [NormedSpace ℝ D] {g : A → C → Z} {a : A} {c : C} (b : B) (d : D) {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n (fun q : A × C => g q.1 q.2) (a, c)) : ContDiffAt ℝ n (fun q : (A × B) × (C × D) => g q.1.1 q.2.1) ((a, b), (c, d)) :=
  ContDiffAt.comp (g := fun q : A × C => g q.1 q.2) (f := fun q : (A × B) × (C × D) => (q.1.1, q.2.1)) ((a, b), (c, d)) h
    (contDiffAt_fst.fst.prodMk contDiffAt_snd.fst)

theorem pr_22 {A B C D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [NormedAddCommGroup D] [NormedSpace ℝ D] {g : B → D → Z} {b : B} {d : D} (a : A) (c : C) {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n (fun q : B × D => g q.1 q.2) (b, d)) : ContDiffAt ℝ n (fun q : (A × B) × (C × D) => g q.1.2 q.2.2) ((a, b), (c, d)) :=
  ContDiffAt.comp (g := fun q : B × D => g q.1 q.2) (f := fun q : (A × B) × (C × D) => (q.1.2, q.2.2)) ((a, b), (c, d)) h
    (contDiffAt_fst.snd.prodMk contDiffAt_snd.snd)

end Par

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+} {H : HaarChart N} {K : Construction N ε} {W0 : LocalAction N c Cj}
  {θ : ContDiffBump (0 : Lie N)} {ρ : ℝ} (O : LgOk N ρ)

include O

/-- The chart of the free links is smooth in both fields. -/
theorem gTc_joint {b : ℕ} {L : ℕ+} {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (hy : ∀ e, ‖extL b L y₀ e‖ < ρ) :
    ContDiffAt ℝ (7 : ℕ) (fun q : EuclideanSpace ℝ (FreeT b L × LieIdx N) × EuclideanSpace ℝ (FreeT b L × LieIdx N) => gTc b L q.1 q.2) (y₀, 0) := by
  refine sm_toE fun e => ContDiffAt.comp (g := Lg) (f := fun q : EuclideanSpace ℝ (FreeT b L × LieIdx N) × EuclideanSpace ℝ (FreeT b L × LieIdx N) =>
    (extL b L q.2 e, extL b L q.1 e)) (y₀, 0) (O.sm _ _ ?_ (hy e)) ?_
  · show ‖extL b L 0 e‖ < ρ
    rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos
  · exact (ContDiffAt.comp (g := fun y => extL b L y e) (f := Prod.snd) (y₀, 0) (cd_ext _ e _) contDiffAt_snd).prodMk
      (ContDiffAt.comp (g := fun y => extL b L y e) (f := Prod.fst) (y₀, 0) (cd_ext _ e _) contDiffAt_fst)

theorem hTc_joint {L : ℕ+} {B₀ : Field (Torus L) (Lie N)} (h : ∀ e, ‖B₀ e‖ < ρ) :
    ContDiffAt ℝ (7 : ℕ) (fun q : Field (Torus L) (Lie N) × Field (Torus L) (Lie N) => hTc q.1 q.2) (B₀, 0) := by
  have hp : ∀ f : Link (Torus L), ContDiff ℝ (7 : ℕ) fun B : Field (Torus L) (Lie N) => B f := fun f =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) f).contDiff
  refine contDiffAt_pi.2 fun f => ContDiffAt.comp (g := Lg) (f := fun q : Field (Torus L) (Lie N) × Field (Torus L) (Lie N) => (q.2 f, q.1 f)) (B₀, 0)
    (O.sm _ _ ?_ (h f)) ((((hp f).comp contDiff_snd).prodMk ((hp f).comp contDiff_fst)).contDiffAt)
  show ‖(0 : Field (Torus L) (Lie N)) f‖ < ρ
  rw [Pi.zero_apply, norm_zero]; exact O.pos

theorem kTc_joint {b : ℕ} {L : ℕ+} {y₀ y : EuclideanSpace ℝ (FreeT b L × LieIdx N)} (hy : ∀ e, ‖extL b L y₀ e‖ < ρ) (hy' : ∀ e, ‖extL b L y e‖ < ρ) :
    ContDiffAt ℝ (7 : ℕ) (fun q : EuclideanSpace ℝ (FreeT b L × LieIdx N) × EuclideanSpace ℝ (FreeT b L × LieIdx N) => kTc b L q.1 q.2) (y₀, y) := by
  refine sm_toE fun e => ContDiffAt.comp (g := Lg) (f := fun q : EuclideanSpace ℝ (FreeT b L × LieIdx N) × EuclideanSpace ℝ (FreeT b L × LieIdx N) =>
    (extL b L q.2 e, -extL b L q.1 e)) (y₀, y) (O.sm _ _ (hy' e) ?_) ?_
  · show ‖-extL b L y₀ e‖ < ρ
    rw [norm_neg]; exact hy e
  · exact (ContDiffAt.comp (g := fun y => extL b L y e) (f := Prod.snd) (y₀, y) (cd_ext _ e _) contDiffAt_snd).prodMk
      (ContDiffAt.comp (g := fun y => extL b L y e) (f := Prod.fst) (y₀, y) (cd_ext _ e _) contDiffAt_fst).neg

/-- **The action is smooth in the base point and in the field.** -/
theorem phs_joint (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phiT K W0 Lc θ)) {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    {B₀ : Field (Torus Lc) (Lie N)} (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hyθ : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < θ.rIn)
    (hB : ∀ f, ‖B₀ f‖ < ρ) :
    ContDiffAt ℝ (7 : ℕ) (fun q : (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) ×
      (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) => Phs K W0 q.1.1 q.1.2 q.2) ((y₀, B₀), 0) := by
  have hg : ContDiffAt ℝ (7 : ℕ) (fun q : (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) ×
      (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) => gTc K.b (K.fineSide Lc) q.1.1 q.2.1) ((y₀, B₀), 0) :=
    pr_11 _ _ (gTc_joint O hy)
  have hh : ContDiffAt ℝ (7 : ℕ) (fun q : (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) ×
      (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) => hTc q.1.2 q.2.2) ((y₀, B₀), 0) :=
    pr_22 _ _ (hTc_joint O hB)
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp (g := phiT K W0 Lc θ) ((y₀, B₀), 0) (contDiff_infty.1 hθ 7).contDiffAt (hg.prodMk hh)) ?_
  have c0 : ContinuousAt (fun q : (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) ×
      (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) => q) ((y₀, B₀), 0) := continuousAt_id
  have z0 : ∀ e, ‖extL K.b (K.fineSide Lc) (0 : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) e‖ < ρ := fun e => by
    rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos
  have hp : ∀ {B : Field (Torus Lc) (Lie N)}, (∀ f, ‖B f‖ < ρ) → ∀ᶠ B' in 𝓝 B, ∀ f, ‖B' f‖ < ρ := fun {B} h => eventually_all.2 fun f =>
    ((continuous_apply f).norm.continuousAt (x := B)).eventually (gt_mem_nhds (h f))
  have h1 := c0.fst.fst.eventually (near_lt hy)
  have h2 := c0.snd.fst.eventually (near_lt z0)
  have h3 := c0.fst.snd.eventually (hp hB)
  have h4 := c0.snd.snd.eventually (hp (B := 0) fun f => by rw [Pi.zero_apply, norm_zero]; exact O.pos)
  have h5 : ∀ᶠ q in 𝓝 (((y₀, B₀), 0) : (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) ×
      (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N))), prodCut θ (gTc K.b (K.fineSide Lc) q.1.1 q.2.1) = 1 :=
    hg.continuousAt.eventually (by
      show ∀ᶠ y in 𝓝 (gTc K.b (K.fineSide Lc) y₀ 0), _
      rw [gTc_zero O hy]; exact prodCut_eventually_one θ fun f => hyθ f.1)
  filter_upwards [h1, h2, h3, h4, h5] with q h1 h2 h3 h4 h5
  have e1 : expField (extL K.b (K.fineSide Lc) (gTc K.b (K.fineSide Lc) q.1.1 q.2.1)) =
      expMul (extL K.b (K.fineSide Lc) q.2.1) (expField (extL K.b (K.fineSide Lc) q.1.1)) := funext fun e => by
    show expSU _ = expSU _ * expSU _
    rw [ext_gTc, O.ex _ _ (h2 e) (h1 e)]
  have e2 : expField (hTc q.1.2 q.2.2) = expMul q.2.2 (expField q.1.2) := funext fun f => O.ex _ _ (h4 f) (h3 f)
  show _ = prodCut θ _ * Fphi K W0 Lc (_, _)
  rw [h5, one_mul, ← torusPhi_eq_Fphi, e1, e2]
  rfl

section Line

variable {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  (hcc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cc) (hc0 : ∀ e, ‖extL K.b (K.fineSide Lc) (cc 0) e‖ < ρ)

include hcc hc0

/-- The critical family is smooth in the base point. -/
theorem uT_joint : ContDiffAt ℝ (7 : ℕ) (fun q : Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N) => uT K cc (cc q.1) q.1 q.2) (0, 0) := by
  have z0 : ∀ f, ‖(0 : Field (Torus Lc) (Lie N)) f‖ < ρ := fun f => by rw [Pi.zero_apply, norm_zero]; exact O.pos
  have hc7 := contDiff_infty.1 hcc 7
  have h1 : ContDiffAt ℝ (7 : ℕ) (fun q : Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N) => cc (hTc q.1 q.2)) (0, 0) :=
    ContDiffAt.comp (g := cc) (0, 0) hc7.contDiffAt (hTc_joint O z0)
  have h2 : ContDiffAt ℝ (7 : ℕ) (fun q : Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N) => cc q.1) (0, 0) :=
    ContDiffAt.comp (g := cc) (0, 0) hc7.contDiffAt contDiffAt_fst
  have hz : hTc (0 : Field (Torus Lc) (Lie N)) 0 = 0 := hTc_zero O z0
  have h3 := kTc_joint O hc0 hc0
  refine co2 (g := fun y₀ y => kTc K.b (K.fineSide Lc) y₀ y) (f₁ := fun q : Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N) => cc q.1)
    (f₂ := fun q => cc (hTc q.1 q.2)) ?_ h2 h1
  simp only [hz]
  exact h3

/-- `y_b` is smooth in the base point. -/
theorem yT_sm (b : Field (Torus Lc) (Lie N)) : ContDiffAt ℝ (2 : ℕ) (fun B₀ => yT K cc (cc B₀) B₀ b) 0 := by
  have h := par_d1 (G := fun B₀ B => uT K cc (cc B₀) B₀ B) (n := 2) ((uT_joint O hcc hc0).of_le (by norm_num)) b
  exact (ContDiffAt.comp (g := ContinuousLinearMap.inl ℝ _ (Field (Torus Lc) (Lie N))) 0 (ContinuousLinearMap.contDiff _).contDiffAt h).add
    contDiffAt_const

/-- `z_{bc}` is smooth in the base point. -/
theorem zT_sm (b b' : Field (Torus Lc) (Lie N)) : ContDiffAt ℝ (2 : ℕ) (fun B₀ => zT K cc (cc B₀) B₀ b b') 0 := by
  have h := par_d2 (G := fun B₀ B => uT K cc (cc B₀) B₀ B) (n := 2) ((uT_joint O hcc hc0).of_le (by norm_num)) b b'
  exact ContDiffAt.comp (g := ContinuousLinearMap.inl ℝ _ (Field (Torus Lc) (Lie N))) 0 (ContinuousLinearMap.contDiff _).contDiffAt h

variable (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phiT K W0 Lc θ)) (hcθ : ∀ e, ‖extL K.b (K.fineSide Lc) (cc 0) e‖ < θ.rIn)

include hθ hcθ

/-- The action along the critical points. -/
theorem phsL : ContDiffAt ℝ (7 : ℕ) (fun q : Field (Torus Lc) (Lie N) × (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) =>
    Phs K W0 (cc q.1) q.1 q.2) (0, 0) := by
  have z0 : ∀ f, ‖(0 : Field (Torus Lc) (Lie N)) f‖ < ρ := fun f => by rw [Pi.zero_apply, norm_zero]; exact O.pos
  have h := phs_joint O hθ hc0 hcθ z0
  exact co2 (g := fun (p : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) x => Phs K W0 p.1 p.2 x)
    (f₁ := fun q : Field (Torus Lc) (Lie N) × (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)) => (cc q.1, q.1))
    (f₂ := Prod.snd) h ((ContDiffAt.comp (g := cc) (0, 0) (contDiff_infty.1 hcc 7).contDiffAt contDiffAt_fst).prodMk contDiffAt_fst) contDiffAt_snd

theorem phs_d2 (u v) : ContDiffAt ℝ (2 : ℕ) (fun B₀ => D2 (Phs K W0 (cc B₀) B₀) 0 u v) 0 :=
  par0 (G := fun B₀ x => D2 (Phs K W0 (cc B₀) B₀) x u v) (parD2 (G := fun B₀ => Phs K W0 (cc B₀) B₀) (n := 2) ((phsL O hcc hc0 hθ hcθ).of_le (by norm_num)) u v)

theorem phs_d3 (u v w) : ContDiffAt ℝ (2 : ℕ) (fun B₀ => D3 (Phs K W0 (cc B₀) B₀) 0 u v w) 0 :=
  par0 (G := fun B₀ x => D3 (Phs K W0 (cc B₀) B₀) x u v w) (parD3 (G := fun B₀ => Phs K W0 (cc B₀) B₀) (n := 2) ((phsL O hcc hc0 hθ hcθ).of_le (by norm_num)) u v w)

theorem phs_d4 (u v w t) : ContDiffAt ℝ (2 : ℕ) (fun B₀ => D4 (Phs K W0 (cc B₀) B₀) 0 u v w t) 0 :=
  par0 (G := fun B₀ x => D4 (Phs K W0 (cc B₀) B₀) x u v w t) (parD4 (G := fun B₀ => Phs K W0 (cc B₀) B₀) (n := 2) ((phsL O hcc hc0 hθ hcθ).of_le (by norm_num)) u v w t)

end Line

omit O in
/-- A function of the coarse field along a line. -/
theorem line_c2 {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Field (Torus Lc) (Lie N) → Z} (h : ContDiffAt ℝ (2 : ℕ) F 0)
    (A : Field (Torus Lc) (Lie N)) : ContDiffAt ℝ 2 (fun s : ℝ => F (s • A)) 0 := by
  have h0 : ContDiffAt ℝ 2 (fun s : ℝ => s • A) 0 := contDiffAt_id.smul contDiffAt_const
  have h' : ContDiffAt ℝ 2 F ((fun s : ℝ => s • A) 0) := by
    show ContDiffAt ℝ 2 F ((0 : ℝ) • A)
    rw [zero_smul]; exact h
  exact ContDiffAt.comp (g := F) (0 : ℝ) h' h0

end YMFlow.M3.Proofs.Retained
