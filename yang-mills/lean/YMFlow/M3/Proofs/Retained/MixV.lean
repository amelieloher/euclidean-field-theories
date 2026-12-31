module

public import YMFlow.M3.Proofs.Retained.TorI
public import YMFlow.Lib.Critical.RY6

/-!
# x.retained, stage E3: the vertices of `Φ` with a coarse slot

In the charts at `exp(y₀)`, `exp(B₀)` the action is `W₀` of the fine field plus one term for every coarse link; the term of `g` is the fixed function
`RG` of the coarse field at `g` and of the fine fields on the ball around `g` (`Phs_near`). A derivative with a slot at the coarse link `f` sees the
term of `f` only (`phs_mix`), which is a smooth function `RVe` of the base point.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical (rhoG XL contDiffAt_rhoG rho_term_eq eval_jet)
open YMFlow.Lib.OneStep (piX)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Derivatives of a sum of functions of linear maps -/

section Gen

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}

theorem it_lin (Λ : E →L[ℝ] F) {t : F → ℝ} (h : ContDiffAt ℝ d t 0) (v : Fin d → E) :
    iteratedFDeriv ℝ d (fun x => t (Λ x)) 0 v = iteratedFDeriv ℝ d t 0 fun r => Λ (v r) := by
  have h0 : ContDiffAt ℝ d t (Λ 0) := by rw [map_zero]; exact h
  have e := YMFlow.Lib.Taylor.iteratedFDeriv_comp_right_at Λ h0 le_rfl
  have e' : iteratedFDeriv ℝ d (fun x => t (Λ x)) 0 = _ := e
  rw [e', ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]

theorem sm_lin (Λ : E →L[ℝ] F) {t : F → ℝ} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n t 0) : ContDiffAt ℝ n (fun x => t (Λ x)) 0 :=
  ContDiffAt.comp (g := t) (f := Λ) 0 (by rw [map_zero]; exact h) Λ.contDiff.contDiffAt

theorem sm_sum {ι G : Type} [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℝ G] {w : G → ℝ} (P : E →L[ℝ] G) (hw : ContDiffAt ℝ d w 0)
    {t : ι → F → ℝ} (Λ : ι → E →L[ℝ] F) (ht : ∀ g, ContDiffAt ℝ d (t g) 0) : ContDiffAt ℝ d (fun x => w (P x) + ∑ g, t g (Λ g x)) 0 :=
  (sm_lin P hw).add (ContDiffAt.sum fun g _ => sm_lin (Λ g) (ht g))

theorem it_congr {f g : E → ℝ} (h : f =ᶠ[𝓝 0] g) (v : Fin d → E) : iteratedFDeriv ℝ d f 0 v = iteratedFDeriv ℝ d g 0 v := by
  rw [(h.iteratedFDeriv ℝ d).eq_of_nhds]

/-- **A slot which only one term sees.** -/
theorem it_one {ι G : Type} [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℝ G] {w : G → ℝ} (P : E →L[ℝ] G) (hw : ContDiffAt ℝ d w 0)
    {t : ι → F → ℝ} (Λ : ι → E →L[ℝ] F) (ht : ∀ g, ContDiffAt ℝ d (t g) 0) (v : Fin d → E) (r₀ : Fin d) (f : ι) (h0 : P (v r₀) = 0)
    (h1 : ∀ g, g ≠ f → Λ g (v r₀) = 0) :
    iteratedFDeriv ℝ d (fun x => w (P x) + ∑ g, t g (Λ g x)) 0 v = iteratedFDeriv ℝ d (t f) 0 fun r => Λ f (v r) := by
  have s1 : ∀ g, ContDiffAt ℝ d (fun x => t g (Λ g x)) 0 := fun g => sm_lin (Λ g) (ht g)
  have e1 := fun_iteratedFDeriv_add_apply (sm_lin P hw) (ContDiffAt.sum (s := Finset.univ) fun g _ => s1 g)
  rw [e1, _root_.add_apply, iteratedFDeriv_fun_sum_apply fun g _ => s1 g, _root_.sum_apply, it_lin P hw,
    ContinuousMultilinearMap.map_coord_zero _ r₀ h0, zero_add, Finset.sum_eq_single f, it_lin _ (ht f)]
  · intro g _ hg
    rw [it_lin _ (ht g), ContinuousMultilinearMap.map_coord_zero _ r₀ (h1 g hg)]
  · exact fun h => absurd (Finset.mem_univ _) h

end Gen

/-! ## One coarse term -/

/-- The chart variables of one coarse term: the coarse field at the link and the fine field on the ball. -/
abbrev YL (K : Construction N ε) : Type := Lie N × XL K

/-- A coarse term in the charts at the base point `q.2`. -/
def RG (K : Construction N ε) (i : Dir) (q : YL K × YL K) : ℝ := rhoG K i (Lg (q.1.1, q.2.1), (q.1.2, q.2.2))

theorem RG_sm (H : HaarChart N) (K : Construction N ε) (i : Dir) (k : ℕ) : ContDiffAt ℝ k (RG K i) 0 := by
  have h1 : ContDiffAt ℝ k (fun q : YL K × YL K => Lg (q.1.1, q.2.1)) 0 :=
    ContDiffAt.comp (g := Lg (N := N)) (f := fun q : YL K × YL K => (q.1.1, q.2.1)) 0
      (YMFlow.Lib.Taylor.contDiffAt_Lg.of_le (by exact_mod_cast le_top)) (contDiffAt_fst.fst.prodMk contDiffAt_snd.fst)
  refine ContDiffAt.comp (g := rhoG K i) (f := fun q : YL K × YL K => (Lg (q.1.1, q.2.1), (q.1.2, q.2.2))) 0 ?_
    (h1.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd.snd))
  have e : ((Lg ((0 : YL K × YL K).1.1, (0 : YL K × YL K).2.1), ((0 : YL K × YL K).1.2, (0 : YL K × YL K).2.2)) : Lie N × (XL K × XL K)) = 0 :=
    Prod.ext Lg_zero' rfl
  rw [e]; exact contDiffAt_rhoG H K i k

/-- The derivative of order `d` of a coarse term, as a function of the base point. -/
def RVe (K : Construction N ε) (i : Dir) {d : ℕ} (β : Fin d → YL K) (y : YL K) : ℝ :=
  iteratedFDeriv ℝ d (RG K i) (0, y) fun r => (β r, 0)

theorem RVe_sm (H : HaarChart N) (K : Construction N ε) (i : Dir) {d : ℕ} (β : Fin d → YL K) : ContDiffAt ℝ 2 (RVe K i β) 0 := by
  have h1 : ContDiffAt ℝ (2 : ℕ) (iteratedFDeriv ℝ d (RG K i)) (ContinuousLinearMap.inr ℝ (YL K) (YL K) 0) := by
    rw [map_zero]
    exact (RG_sm H K i (2 + d)).iteratedFDeriv_right (by push_cast; exact le_rfl)
  exact (eval_jet (h1.comp 0 (ContinuousLinearMap.inr ℝ (YL K) (YL K)).contDiff.contDiffAt) fun r => (β r, 0)).1

theorem RG_near (H : HaarChart N) (K : Construction N ε) (k : ℕ) : ∃ δ > 0, ∀ (i : Dir) (y : YL K), ‖y‖ < δ → ContDiffAt ℝ k (RG K i) (0, y) := by
  have h1 : ∀ᶠ y in 𝓝 (0 : YL K), ∀ i, ContDiffAt ℝ k (RG K i) (ContinuousLinearMap.inr ℝ (YL K) (YL K) y) := eventually_all.2 fun i => by
    have h0 := (RG_sm H K i k).eventually (by simp)
    rw [← map_zero (ContinuousLinearMap.inr ℝ (YL K) (YL K))] at h0
    exact (ContinuousLinearMap.inr ℝ (YL K) (YL K)).continuous.continuousAt.eventually h0
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨δ, hδ, fun i y hy => h y (by simpa using hy) i⟩

theorem RVe_eq (K : Construction N ε) (i : Dir) {d : ℕ} {y : YL K} (h : ContDiffAt ℝ d (RG K i) (0, y)) (β : Fin d → YL K) :
    iteratedFDeriv ℝ d (fun z => RG K i (z, y)) 0 β = RVe K i β y := by
  have h' : ContDiffAt ℝ d (RG K i) ((0, y) + ContinuousLinearMap.inl ℝ (YL K) (YL K) 0) := by rw [map_zero, add_zero]; exact h
  have e := YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine (ContinuousLinearMap.inl ℝ (YL K) (YL K)) h'
  have e2 : (fun z => RG K i (z, y)) = fun z => RG K i ((0, y) + ContinuousLinearMap.inl ℝ (YL K) (YL K) z) := by
    funext z; simp
  rw [e2, e, map_zero, add_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

/-! ## The action on a torus -/

section Tor

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {Lc : ℕ+} {ρ : ℝ} {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {B₀ : Field (Torus Lc) (Lie N)}

/-- The side of the fine torus. -/
theorem fcp (K : Construction N ε) (Lc : ℕ+) : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl

/-- The fields which the term of `f` sees. -/
def Lam (K : Construction N ε) (Lc : ℕ+) (f : Link (Torus Lc)) : XT K Lc →L[ℝ] YL K :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus Lc) => Lie N) f).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((piX (coarsePt (fcp K Lc) f.1) (XB K)).comp ((extL K.b (K.fineSide Lc)).comp (ContinuousLinearMap.fst ℝ _ _)))

/-- The base point of the term of `f`. -/
def bas (K : Construction N ε) (Lc : ℕ+) (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B₀ : Field (Torus Lc) (Lie N))
    (f : Link (Torus Lc)) : YL K := Lam K Lc f (y₀, B₀)

/-- The action `W₀` in the chart. -/
def actC (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+) (y₀ a : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) : ℝ :=
  W0.onTorus (expMul (extL K.b (K.fineSide Lc) a) (expField (extL K.b (K.fineSide Lc) y₀)))

/-- The term of `g` in the chart. -/
def trmC (K : Construction N ε) (Lc : ℕ+) (y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (B₀ : Field (Torus Lc) (Lie N))
    (g : Link (Torus Lc)) (z : YL K) : ℝ := RG K g.2 (z, bas K Lc y₀ B₀ g)

/-- The fine field. -/
def fstC (K : Construction N ε) (Lc : ℕ+) : XT K Lc →L[ℝ] EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) := ContinuousLinearMap.fst ℝ _ _

theorem Phs_near (O : LgOk N ρ) (hB : ∀ f, ‖B₀ f‖ < ρ) : Phs K W0 y₀ B₀ =ᶠ[𝓝 0] fun x =>
    actC K W0 Lc y₀ (fstC K Lc x) + ∑ g, trmC K Lc y₀ B₀ g (Lam K Lc g x) := by
  have h2 : ∀ᶠ x in 𝓝 (0 : XT K Lc), ∀ f, ‖x.2 f‖ < ρ := eventually_all.2 fun f =>
    (((continuous_apply f).comp continuous_snd).norm.continuousAt (x := (0 : XT K Lc))).eventually (gt_mem_nhds (by simpa using O.pos))
  filter_upwards [h2] with x hx
  unfold Phs torusPhi
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  rw [show expMul x.2 (expField B₀) g = expSU (Lg (x.2 g, B₀ g)) from (O.ex _ _ (hx g) (hB g)).symm,
    rho_term_eq K (fcp K Lc)]
  rfl

theorem act_sm (H : HaarChart N) (O : LgOk N ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) :
    ContDiffAt ℝ (7 : ℕ) (actC K W0 Lc y₀) 0 :=
  ContDiffAt.comp (g := fun q : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) =>
    W0.onTorus (expMul (extL K.b (K.fineSide Lc) q.2) (expField (extL K.b (K.fineSide Lc) q.1)))) (f := fun a => (y₀, a)) 0 (act_joint H O hy W0)
    (contDiffAt_const.prodMk contDiffAt_id)

theorem RGz_sm {d : ℕ} {f : Link (Torus Lc)} (hR : ContDiffAt ℝ d (RG K f.2) (0, bas K Lc y₀ B₀ f)) :
    ContDiffAt ℝ d (trmC K Lc y₀ B₀ f) 0 :=
  ContDiffAt.comp (g := RG K f.2) (f := fun z => (z, bas K Lc y₀ B₀ f)) 0 hR (contDiffAt_id.prodMk contDiffAt_const)

variable {d : ℕ}

theorem act_smd (hd : d ≤ 7) (H : HaarChart N) (O : LgOk N ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) :
    ContDiffAt ℝ d (actC K W0 Lc y₀) 0 := (act_sm H O hy).of_le (by exact_mod_cast hd)

theorem Phs_sm (hd : d ≤ 7) (H : HaarChart N) (O : LgOk N ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hB : ∀ f, ‖B₀ f‖ < ρ)
    (hR : ∀ f : Link (Torus Lc), ContDiffAt ℝ d (RG K f.2) (0, bas K Lc y₀ B₀ f)) : ContDiffAt ℝ d (Phs K W0 y₀ B₀) 0 := by
  have h := sm_sum (fstC K Lc) (act_smd (W0 := W0) hd H O hy) (Lam K Lc) fun g => RGz_sm (hR g)
  exact h.congr_of_eventuallyEq (Phs_near O hB)

theorem Lam_off {f g : Link (Torus Lc)} (hg : g ≠ f) (Y : Lie N) : Lam K Lc g (0, atLink f Y) = 0 := by
  refine Prod.ext ?_ ?_
  · show atLink f Y g = 0
    exact Pi.single_eq_of_ne hg _
  · show piX _ _ (extL _ _ 0) = 0
    rw [map_zero, map_zero]

/-- **A vertex with a slot at the coarse link `f`.** -/
theorem phs_mix (hd : d ≤ 7) (H : HaarChart N) (O : LgOk N ρ) (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hB : ∀ f, ‖B₀ f‖ < ρ)
    (hR : ∀ f : Link (Torus Lc), ContDiffAt ℝ d (RG K f.2) (0, bas K Lc y₀ B₀ f))
    (v : Fin d → XT K Lc) (r₀ : Fin d) (f : Link (Torus Lc)) (Y : Lie N) (hv : v r₀ = (0, atLink f Y)) :
    iteratedFDeriv ℝ d (Phs K W0 y₀ B₀) 0 v = RVe K f.2 (fun r => Lam K Lc f (v r)) (bas K Lc y₀ B₀ f) := by
  have h := it_one (fstC K Lc) (act_smd (W0 := W0) hd H O hy) (Lam K Lc) (fun g => RGz_sm (hR g)) v r₀ f (by rw [hv]; rfl)
    fun g hg => by rw [hv]; exact Lam_off hg Y
  exact (it_congr (Phs_near O hB) v).trans (h.trans (RVe_eq K _ (hR f) _))

end Tor

end YMFlow.M3.Proofs.Retained
