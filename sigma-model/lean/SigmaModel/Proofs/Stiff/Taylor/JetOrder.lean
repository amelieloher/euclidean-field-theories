module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Jets with a scale order and a distance weight (tool for ConditionalTaylor, P2:L2532–2536)

A function has order `κ` at the scale `τ` when its `a`-th derivative along labelled directions is
at most `C τ^(κ-a)`, times a decay in the largest distance from an anchor to the labels of the
directions. The orders add in products and survive composition with a fixed smooth map. No
hypothesis of the target enters this file.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.ConditionalTaylor

/-- A base point, finitely many labelled directions, a scale and a decay rate. -/
structure JetData (E α : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  isOpen : IsOpen U
  p : E
  mem : p ∈ U
  m : ℕ
  dir : Fin m → E
  lab : Fin m → α
  δ : α → α → ℝ
  δ_nonneg : ∀ x y, 0 ≤ δ x y
  δ_triangle : ∀ x y z, δ x z ≤ δ x y + δ y z
  τ : ℝ
  τ_pos : 0 < τ
  τ_le : τ ≤ 1
  r : ℝ
  r_nonneg : 0 ≤ r

variable {E α F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace JetData

variable (Q : JetData E α)

/-- The jet of `f` at the base point along the directions listed by `J`. -/
noncomputable def jet (f : E → F) {a : ℕ} (J : Fin a → Fin Q.m) : F :=
  iteratedFDeriv ℝ a f Q.p (fun i => Q.dir (J i))

/-- The largest distance from the anchor to the labels read by `J`. -/
noncomputable def reach (z : α) {a : ℕ} (J : Fin a → Fin Q.m) : ℝ := ⨆ i, Q.δ z (Q.lab (J i))

noncomputable def wt (z : α) (ρ : ℝ) {a : ℕ} (J : Fin a → Fin Q.m) : ℝ :=
  Real.exp (-Q.r * max ρ (Q.reach z J))

noncomputable def env (z : α) (κ : ℤ) (C ρ : ℝ) {a : ℕ} (J : Fin a → Fin Q.m) : ℝ :=
  C * Q.τ ^ (κ - a) * Q.wt z ρ J

/-- Bounds on the derivatives of orders `1, …, N`. -/
def DJ (z : α) (N : ℕ) (f : E → F) (κ : ℤ) (C ρ : ℝ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ N → ∀ J : Fin a → Fin Q.m, ‖Q.jet f J‖ ≤ Q.env z κ C ρ J

/-- Smoothness near the base point and bounds on the derivatives of orders `0, …, N`. -/
structure Bd (z : α) (N : ℕ) (f : E → F) (κ : ℤ) (C ρ : ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U
  nonneg : 0 ≤ C
  bound : ∀ a ≤ N, ∀ J : Fin a → Fin Q.m, ‖Q.jet f J‖ ≤ Q.env z κ C ρ J

variable {Q} {z w : α} {N N' a b : ℕ} {κ κ' : ℤ} {C C' ρ σ : ℝ} {f g : E → F}

theorem reach_nonneg (J : Fin a → Fin Q.m) : 0 ≤ Q.reach z J :=
  Real.iSup_nonneg fun _ => Q.δ_nonneg _ _

theorem le_reach (J : Fin a → Fin Q.m) (i : Fin a) : Q.δ z (Q.lab (J i)) ≤ Q.reach z J :=
  le_ciSup (f := fun i => Q.δ z (Q.lab (J i))) (finite_range _).bddAbove i

theorem reach_le (J : Fin a → Fin Q.m) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, Q.δ z (Q.lab (J i)) ≤ B) : Q.reach z J ≤ B :=
  Real.iSup_le h hB

theorem reach_comp_le (J : Fin a → Fin Q.m) (e : Fin b → Fin a) :
    Q.reach z (J ∘ e) ≤ Q.reach z J :=
  reach_le _ (reach_nonneg J) fun i => le_reach J (e i)

theorem wt_pos (J : Fin a → Fin Q.m) : 0 < Q.wt z ρ J := Real.exp_pos _

theorem wt_le_one (J : Fin a → Fin Q.m) : Q.wt z ρ J ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Q.r_nonneg)
    (le_max_of_le_right (reach_nonneg J))

theorem tau_zpow_pos (k : ℤ) : 0 < Q.τ ^ k := zpow_pos Q.τ_pos k

theorem tau_zpow_anti (h : κ' ≤ κ) : Q.τ ^ κ ≤ Q.τ ^ κ' :=
  zpow_le_zpow_right_of_le_one₀ Q.τ_pos Q.τ_le h

theorem env_nonneg (hC : 0 ≤ C) (J : Fin a → Fin Q.m) : 0 ≤ Q.env z κ C ρ J :=
  mul_nonneg (mul_nonneg hC (tau_zpow_pos _).le) (wt_pos J).le

theorem env_mono (hκ : κ' ≤ κ) (hC : 0 ≤ C) (h : C ≤ C') (J : Fin a → Fin Q.m) :
    Q.env z κ C ρ J ≤ Q.env z κ' C' ρ J := by
  have h1 : Q.τ ^ (κ - a) ≤ Q.τ ^ (κ' - a) := tau_zpow_anti (by omega)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h h1 (tau_zpow_pos _).le (hC.trans h)) (wt_pos J).le

theorem DJ.mono (h : Q.DJ z N f κ C ρ) (hN : N' ≤ N) (hκ : κ' ≤ κ) (hC : 0 ≤ C) (hC' : C ≤ C') :
    Q.DJ z N' f κ' C' ρ := fun a ha ha' J =>
  (h a ha (ha'.trans hN) J).trans (env_mono hκ hC hC' J)

theorem Bd.mono (h : Q.Bd z N f κ C ρ) (hN : N' ≤ N) (hκ : κ' ≤ κ) (hC' : C ≤ C') :
    Q.Bd z N' f κ' C' ρ :=
  ⟨h.smooth, h.nonneg.trans hC', fun a ha J =>
    (h.bound a (ha.trans hN) J).trans (env_mono hκ h.nonneg hC' J)⟩

theorem Bd.toDJ (h : Q.Bd z N f κ C ρ) : Q.DJ z N f κ C ρ := fun a _ ha J => h.bound a ha J

theorem Bd.value (h : Q.Bd z N f κ C 0) : ‖f Q.p‖ ≤ C * Q.τ ^ κ := by
  have h0 := h.bound 0 (Nat.zero_le _) Fin.elim0
  have hr : Q.reach z (Fin.elim0 : Fin 0 → Fin Q.m) = 0 := by simp [reach]
  simpa [jet, env, wt, hr] using h0

/-- Derivative bounds and a bound for the value give all bounds. -/
theorem bd_of_DJ (hs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) (hC : 0 ≤ C) (h : Q.DJ z N f κ C 0)
    (hv : ‖f Q.p‖ ≤ C * Q.τ ^ κ) : Q.Bd z N f κ C 0 := by
  refine ⟨hs, hC, fun a ha J => ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · have hr : Q.reach z J = 0 := by simp [reach]
    simpa [jet, env, wt, hr] using hv
  · exact h a hpos ha J

theorem contDiffAt_of (hs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) (k : ℕ) : ContDiffAt ℝ k f Q.p :=
  (hs.contDiffAt (Q.isOpen.mem_nhds Q.mem)).of_le (by exact_mod_cast le_top (a := (k : ℕ∞)))

/-- Changing the anchor costs the exponential of the distance between the anchors. -/
theorem Bd.anchor (h : Q.Bd w N f κ C 0) (z : α) :
    Q.Bd z N f κ (C * Real.exp (Q.r * Q.δ z w)) 0 := by
  refine ⟨h.smooth, mul_nonneg h.nonneg (Real.exp_nonneg _), fun a ha J => ?_⟩
  refine (h.bound a ha J).trans ?_
  have hr : Q.reach z J ≤ Q.δ z w + Q.reach w J :=
    reach_le _ (add_nonneg (Q.δ_nonneg _ _) (reach_nonneg J)) fun i =>
      (Q.δ_triangle z w _).trans (add_le_add le_rfl (le_reach J i))
  have hw : Q.wt w 0 J ≤ Real.exp (Q.r * Q.δ z w) * Q.wt z 0 J := by
    unfold wt
    rw [← Real.exp_add, Real.exp_le_exp, max_eq_right (reach_nonneg J),
      max_eq_right (reach_nonneg J)]
    nlinarith [mul_le_mul_of_nonneg_left hr Q.r_nonneg]
  unfold env
  refine (mul_le_mul_of_nonneg_left hw
    (mul_nonneg h.nonneg (tau_zpow_pos _).le)).trans_eq ?_
  ring

theorem jet_snoc (hs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) (J : Fin a → Fin Q.m) (j : Fin Q.m) :
    Q.jet f (Fin.snoc J j : Fin (a+1) → Fin Q.m) =
      Q.jet (fun p => fderiv ℝ f p (Q.dir j)) J := by
  unfold jet
  have h1 : (fun i : Fin a => Q.dir ((Fin.snoc J j : Fin (a+1) → Fin Q.m) i.castSucc)) =
      fun i => Q.dir (J i) := by simp
  rw [iteratedFDeriv_succ_apply_right]
  change (iteratedFDeriv ℝ a (fderiv ℝ f) Q.p
    (fun i : Fin a => Q.dir ((Fin.snoc J j : Fin (a+1) → Fin Q.m) i.castSucc)))
    (Q.dir ((Fin.snoc J j : Fin (a+1) → Fin Q.m) (Fin.last a))) = _
  rw [h1, Fin.snoc_last]
  have hd : ContDiffAt ℝ a (fderiv ℝ f) Q.p :=
    ((hs.fderiv_of_isOpen Q.isOpen (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
      (Q.isOpen.mem_nhds Q.mem)).of_le (by exact_mod_cast le_top (a := (a : ℕ∞)))
  have h := (ContinuousLinearMap.apply ℝ F (Q.dir j)).iteratedFDeriv_comp_left hd
    (le_refl (a : WithTop ℕ∞))
  have he : (fun p => fderiv ℝ f p (Q.dir j)) =
      ⇑(ContinuousLinearMap.apply ℝ F (Q.dir j)) ∘ fderiv ℝ f := rfl
  rw [he, h]
  rfl

theorem smooth_dir (hs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) (v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f p v) Q.U :=
  (hs.fderiv_of_isOpen Q.isOpen (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

/-- A directional derivative lowers the order by one and keeps the decay of its label. -/
theorem Bd.deriv (h : Q.Bd z (N+1) f κ C ρ) (j : Fin Q.m) :
    Q.Bd z N (fun p => fderiv ℝ f p (Q.dir j)) (κ - 1) C (max ρ (Q.δ z (Q.lab j))) := by
  refine ⟨smooth_dir h.smooth _, h.nonneg, fun a ha J => ?_⟩
  rw [← jet_snoc h.smooth J j]
  refine (h.bound (a+1) (by omega) _).trans ?_
  unfold env wt
  have hk : κ - ((a+1 : ℕ) : ℤ) = κ - 1 - (a : ℤ) := by push_cast; ring
  rw [hk]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg h.nonneg (tau_zpow_pos _).le)
  have h1 : Q.δ z (Q.lab j) ≤ Q.reach z (Fin.snoc J j : Fin (a+1) → Fin Q.m) := by
    simpa using le_reach (z := z) (Fin.snoc J j : Fin (a+1) → Fin Q.m) (Fin.last a)
  have h2 : Q.reach z J ≤ Q.reach z (Fin.snoc J j : Fin (a+1) → Fin Q.m) := by
    have := reach_comp_le (z := z) (Fin.snoc J j : Fin (a+1) → Fin Q.m) Fin.castSucc
    have he : (Fin.snoc J j : Fin (a+1) → Fin Q.m) ∘ Fin.castSucc = J := by
      funext i; simp
    rwa [he] at this
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr Q.r_nonneg)
  exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
    (le_max_of_le_right h2)

theorem env_mul (hC : 0 ≤ C) (hC' : 0 ≤ C') (J : Fin a → Fin Q.m) :
    Q.env z κ C ρ J * Q.env z κ' C' σ J ≤
      C * C' * (Q.τ ^ (κ - a) * Q.τ ^ (κ' - a)) * Q.wt z (max ρ σ) J := by
  have hw : Q.wt z ρ J * Q.wt z σ J ≤ Q.wt z (max ρ σ) J := by
    unfold wt
    rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
    refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr Q.r_nonneg)
    have hR := reach_nonneg (z := z) J
    have h1 : 0 ≤ max ρ (Q.reach z J) := le_max_of_le_right hR
    have h2 : 0 ≤ max σ (Q.reach z J) := le_max_of_le_right hR
    refine max_le (max_le ?_ ?_) ?_
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right h2)
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left h1)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right h2)
  unfold env
  refine le_of_eq_of_le (b := C * C' * (Q.τ ^ (κ - a) * Q.τ ^ (κ' - a)) *
    (Q.wt z ρ J * Q.wt z σ J)) (by ring) ?_
  exact mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg hC hC')
    (mul_nonneg (tau_zpow_pos _).le (tau_zpow_pos _).le))

private theorem bilin_value (β : F →L[ℝ] G →L[ℝ] H) {g : E → G}
    (hf : Q.Bd z N f κ C ρ) (hg : Q.Bd z N g κ' C' σ) (J : Fin 0 → Fin Q.m) :
    ‖Q.jet (fun p => β (f p) (g p)) J‖ ≤
      Q.env z (κ + κ') (‖β‖ * C * C') (max ρ σ) J := by
  have h1 := hf.bound 0 (Nat.zero_le _) J
  have h2 := hg.bound 0 (Nat.zero_le _) J
  unfold jet at h1 h2 ⊢
  rw [iteratedFDeriv_zero_apply] at h1 h2 ⊢
  refine (β.le_opNorm₂ _ _).trans ?_
  have h3 := mul_le_mul h1 h2 (norm_nonneg _) (env_nonneg hf.nonneg J)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h3.trans (env_mul hf.nonneg hg.nonneg J))
    (norm_nonneg β)).trans_eq ?_
  unfold env
  have hk : Q.τ ^ (κ - (0 : ℕ)) * Q.τ ^ (κ' - (0 : ℕ)) = Q.τ ^ (κ + κ' - (0 : ℕ)) := by
    rw [← zpow_add₀ Q.τ_pos.ne']
    congr 1
    push_cast
    ring
  rw [hk]
  ring

/-- Leibniz estimate: the orders add. -/
theorem Bd.bilin (β : F →L[ℝ] G →L[ℝ] H) {g : E → G}
    (hf : Q.Bd z N f κ C ρ) (hg : Q.Bd z N g κ' C' σ) :
    Q.Bd z N (fun p => β (f p) (g p)) (κ + κ') (‖β‖ * 2 ^ N * C * C') (max ρ σ) := by
  induction N generalizing F G H f g κ κ' C C' ρ σ with
  | zero =>
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => β (f p) (g p)) Q.U :=
      (β.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.smooth
    refine ⟨hs, by have := hf.nonneg; have := hg.nonneg; positivity, fun a ha J => ?_⟩
    obtain rfl : a = 0 := by omega
    simpa using bilin_value β hf hg J
  | succ N ih =>
    have hC := hf.nonneg
    have hC' := hg.nonneg
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => β (f p) (g p)) Q.U :=
      (β.contDiff.comp_contDiffOn hf.smooth).clm_apply hg.smooth
    refine ⟨hs, by positivity, fun a ha J => ?_⟩
    have hmono : ‖β‖ * 2 ^ N * C * C' ≤ ‖β‖ * 2 ^ (N+1) * C * C' := by
      have : (2 : ℝ) ^ N ≤ 2 ^ (N+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    rcases Nat.lt_or_ge a (N+1) with h | h
    · have hl := ih β (hf.mono (Nat.le_succ N) le_rfl le_rfl)
        (hg.mono (Nat.le_succ N) le_rfl le_rfl)
      exact (hl.bound a (by omega) J).trans (env_mono le_rfl hl.nonneg hmono J)
    obtain rfl : a = N+1 := by omega
    obtain ⟨J', j, rfl⟩ : ∃ (J' : Fin N → Fin Q.m) (j : Fin Q.m),
        J = (Fin.snoc J' j : Fin (N+1) → Fin Q.m) :=
      ⟨Fin.init J, J (Fin.last N), (Fin.snoc_init_self J).symm⟩
    have h1 := ih β (hf.deriv j) (hg.mono (Nat.le_succ N) le_rfl le_rfl)
    have h2 := ih β (hf.mono (Nat.le_succ N) le_rfl le_rfl) (hg.deriv j)
    rw [jet_snoc hs J' j]
    have he : (fun p => fderiv ℝ (fun p => β (f p) (g p)) p (Q.dir j)) =ᶠ[𝓝 Q.p]
        (fun p => β (fderiv ℝ f p (Q.dir j)) (g p)) +
          (fun p => β (f p) (fderiv ℝ g p (Q.dir j))) := by
      filter_upwards [Q.isOpen.mem_nhds Q.mem] with p hp
      have hdf : DifferentiableAt ℝ f p :=
        (hf.smooth.contDiffAt (Q.isOpen.mem_nhds hp)).differentiableAt (by simp)
      have hdg : DifferentiableAt ℝ g p :=
        (hg.smooth.contDiffAt (Q.isOpen.mem_nhds hp)).differentiableAt (by simp)
      have hb : HasFDerivAt (fun p => β (f p) (g p))
          ((β (f p)).comp (fderiv ℝ g p) + (β.comp (fderiv ℝ f p)).flip (g p)) p :=
        (β.hasFDerivAt.comp p hdf.hasFDerivAt).clm_apply hdg.hasFDerivAt
      rw [hb.fderiv]
      simp [add_comm]
    have hjet : Q.jet (fun p => fderiv ℝ (fun p => β (f p) (g p)) p (Q.dir j)) J' =
        Q.jet (fun p => β (fderiv ℝ f p (Q.dir j)) (g p)) J' +
          Q.jet (fun p => β (f p) (fderiv ℝ g p (Q.dir j))) J' := by
      unfold jet
      rw [(he.iteratedFDeriv ℝ N).self_of_nhds,
        iteratedFDeriv_add_apply (contDiffAt_of h1.smooth N) (contDiffAt_of h2.smooth N)]
      rfl
    rw [hjet]
    refine (norm_add_le _ _).trans ?_
    have hk₁ : κ - 1 + κ' - (N : ℤ) = κ + κ' - ((N+1 : ℕ) : ℤ) := by push_cast; ring
    have hk₂ : κ + (κ' - 1) - (N : ℤ) = κ + κ' - ((N+1 : ℕ) : ℤ) := by push_cast; ring
    have hRj : Q.δ z (Q.lab j) ≤ Q.reach z (Fin.snoc J' j : Fin (N+1) → Fin Q.m) := by
      simpa using le_reach (z := z) (Fin.snoc J' j : Fin (N+1) → Fin Q.m) (Fin.last N)
    have hRJ : Q.reach z (Fin.snoc J' j : Fin (N+1) → Fin Q.m) ≤
        max (Q.reach z J') (Q.δ z (Q.lab j)) := by
      refine reach_le _ (le_max_of_le_left (reach_nonneg J')) fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simpa using le_max_of_le_left (le_reach (z := z) J' i)
    have hb : 0 ≤ ‖β‖ * 2 ^ N * C * C' := by positivity
    have key : ∀ t : ℝ, max (max ρ σ) (Q.reach z (Fin.snoc J' j : Fin (N+1) → Fin Q.m)) ≤
        max t (Q.reach z J') → Q.wt z t J' ≤
          Q.wt z (max ρ σ) (Fin.snoc J' j : Fin (N+1) → Fin Q.m) := by
      intro t ht
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr Q.r_nonneg))
    have e1 : Q.env z (κ - 1 + κ') (‖β‖ * 2 ^ N * C * C') (max (max ρ (Q.δ z (Q.lab j))) σ) J'
        ≤ Q.env z (κ + κ') (‖β‖ * 2 ^ N * C * C') (max ρ σ)
          (Fin.snoc J' j : Fin (N+1) → Fin Q.m) := by
      unfold env
      rw [hk₁]
      refine mul_le_mul_of_nonneg_left (key _ ?_) (mul_nonneg hb (tau_zpow_pos _).le)
      refine max_le (max_le ?_ ?_) (hRJ.trans (max_le (le_max_right _ _) ?_))
      · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    have e2 : Q.env z (κ + (κ' - 1)) (‖β‖ * 2 ^ N * C * C') (max ρ (max σ (Q.δ z (Q.lab j)))) J'
        ≤ Q.env z (κ + κ') (‖β‖ * 2 ^ N * C * C') (max ρ σ)
          (Fin.snoc J' j : Fin (N+1) → Fin Q.m) := by
      unfold env
      rw [hk₂]
      refine mul_le_mul_of_nonneg_left (key _ ?_) (mul_nonneg hb (tau_zpow_pos _).le)
      refine max_le (max_le ?_ ?_) (hRJ.trans (max_le (le_max_right _ _) ?_))
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    refine (add_le_add ((h1.bound N le_rfl J').trans e1)
      ((h2.bound N le_rfl J').trans e2)).trans_eq ?_
    unfold env
    rw [pow_succ]
    ring

theorem Bd.smul_fun {f : E → ℝ} {g : E → G} (hf : Q.Bd z N f κ C 0) (hg : Q.Bd z N g κ' C' 0) :
    Q.Bd z N (fun p => f p • g p) (κ + κ') (2 ^ N * C * C') 0 := by
  have h := hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hg
  rw [max_self] at h
  refine h.mono le_rfl le_rfl ?_
  have hb : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have := hf.nonneg
  have := hg.nonneg
  calc _ ≤ 1 * 2 ^ N * C * C' := by gcongr
    _ = _ := by ring

theorem Bd.mul {f g : E → ℝ} (hf : Q.Bd z N f κ C 0) (hg : Q.Bd z N g κ' C' 0) :
    Q.Bd z N (fun p => f p * g p) (κ + κ') (2 ^ N * C * C') 0 :=
  hf.smul_fun hg

theorem Bd.inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f g : E → V}
    (hf : Q.Bd z N f κ C 0) (hg : Q.Bd z N g κ' C' 0) :
    Q.Bd z N (fun p => Inner.inner ℝ (f p) (g p)) (κ + κ') (2 ^ N * C * C') 0 := by
  have h := hf.bilin (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) hg
  rw [max_self] at h
  refine h.mono le_rfl le_rfl ?_
  have hb : ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [innerSL_apply_norm, one_mul]
  have := hf.nonneg
  have := hg.nonneg
  calc _ ≤ 1 * 2 ^ N * C * C' := by gcongr
    _ = _ := by ring

theorem Bd.add (hf : Q.Bd z N f κ C ρ) (hg : Q.Bd z N g κ C' ρ) :
    Q.Bd z N (fun p => f p + g p) κ (C + C') ρ := by
  refine ⟨hf.smooth.add hg.smooth, add_nonneg hf.nonneg hg.nonneg, fun a ha J => ?_⟩
  unfold jet
  change ‖iteratedFDeriv ℝ a (f + g) Q.p _‖ ≤ _
  rw [iteratedFDeriv_add_apply (contDiffAt_of hf.smooth a) (contDiffAt_of hg.smooth a)]
  refine (norm_add_le _ _).trans ((add_le_add (hf.bound a ha J)
    (hg.bound a ha J)).trans_eq ?_)
  unfold env
  ring

theorem jet_neg (f : E → F) (J : Fin a → Fin Q.m) :
    Q.jet (fun p => -f p) J = -Q.jet f J := by
  unfold jet
  change iteratedFDeriv ℝ a (-f) Q.p _ = _
  rw [iteratedFDeriv_neg_apply]
  rfl

theorem Bd.neg (hf : Q.Bd z N f κ C ρ) : Q.Bd z N (fun p => -f p) κ C ρ :=
  ⟨hf.smooth.neg, hf.nonneg, fun a ha J => by
    rw [jet_neg, norm_neg]
    exact hf.bound a ha J⟩

theorem Bd.sub (hf : Q.Bd z N f κ C ρ) (hg : Q.Bd z N g κ C' ρ) :
    Q.Bd z N (fun p => f p - g p) κ (C + C') ρ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem jet_sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) Q.U) (J : Fin a → Fin Q.m) :
    Q.jet (fun p => ∑ i ∈ s, f i p) J = ∑ i ∈ s, Q.jet (f i) J := by
  unfold jet
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => contDiffAt_of (hf i hi) a)]
  simp only [sum_apply]

theorem Bd.sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Q.Bd z N (f i) κ (c i) ρ) :
    Q.Bd z N (fun p => ∑ i ∈ s, f i p) κ (∑ i ∈ s, c i) ρ := by
  refine ⟨ContDiffOn.sum fun i hi => (hf i hi).smooth,
    Finset.sum_nonneg fun i hi => (hf i hi).nonneg, fun a ha J => ?_⟩
  rw [jet_sum s (fun i hi => (hf i hi).smooth)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
    (hf i hi).bound a ha J).trans_eq ?_)
  unfold env
  rw [Finset.sum_mul, Finset.sum_mul]

theorem jet_const (c : F) (ha : a ≠ 0) (J : Fin a → Fin Q.m) :
    Q.jet (fun _ => c) J = 0 := by
  unfold jet
  rw [iteratedFDeriv_const_of_ne ha]
  rfl

theorem Bd.const {c : F} (hC : 0 ≤ C) (h : ‖c‖ ≤ C * Q.τ ^ κ) :
    Q.Bd z N (fun _ => c) κ C 0 := by
  refine bd_of_DJ contDiffOn_const hC (fun a ha _ J => ?_) h
  rw [jet_const c (by omega), norm_zero]
  exact env_nonneg hC J

theorem Bd.congr (hf : Q.Bd z N f κ C ρ) {g : E → F} (h : EqOn g f Q.U) :
    Q.Bd z N g κ C ρ := by
  refine ⟨hf.smooth.congr h, hf.nonneg, fun a ha J => ?_⟩
  have he : g =ᶠ[𝓝 Q.p] f := by
    filter_upwards [Q.isOpen.mem_nhds Q.mem] with p hp
    exact h hp
  unfold jet
  rw [(he.iteratedFDeriv ℝ a).self_of_nhds]
  exact hf.bound a ha J

theorem Bd.clm_comp (hf : Q.Bd z N f κ C ρ) (L : F →L[ℝ] G) :
    Q.Bd z N (fun p => L (f p)) κ (‖L‖ * C) ρ := by
  refine ⟨L.contDiff.comp_contDiffOn hf.smooth, mul_nonneg (norm_nonneg _) hf.nonneg,
    fun a ha J => ?_⟩
  unfold jet
  have he : (fun p => L (f p)) = L ∘ f := rfl
  rw [he, L.iteratedFDeriv_comp_left (contDiffAt_of (Q := Q) hf.smooth a) le_rfl]
  change ‖L (Q.jet f J)‖ ≤ _
  refine (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hf.bound a ha J)
    (norm_nonneg _)).trans_eq ?_)
  unfold env
  ring

theorem Bd.value_le (h : Q.Bd z N f κ C 0) : ‖f Q.p‖ ≤ C * Q.τ ^ κ := h.value

/-- The increment from the base point has the order of the function. -/
theorem Bd.sub_value (h : Q.Bd z N f κ C 0) :
    Q.Bd z N (fun p => f p - f Q.p) κ (C + C) 0 :=
  h.sub (Bd.const h.nonneg h.value)

/-- Derivative bounds of a continuous linear map. -/
theorem DJ_clm (L : E →L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, ‖L (Q.dir j)‖ ≤ B * Q.τ ^ (κ - 1) * Real.exp (-Q.r * Q.δ z (Q.lab j))) :
    Q.DJ z N L κ B 0 := by
  intro a ha _ J
  rcases Nat.lt_or_ge a 2 with h2 | h2
  · obtain rfl : a = 1 := by omega
    have hr : Q.reach z J = Q.δ z (Q.lab (J 0)) :=
      le_antisymm (reach_le _ (Q.δ_nonneg _ _) fun i => by rw [Subsingleton.elim i 0])
        (le_reach J 0)
    unfold jet env wt
    rw [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv, hr,
      max_eq_right (Q.δ_nonneg _ _), Nat.cast_one]
    exact h (J 0)
  · have h0 : iteratedFDeriv ℝ a (⇑L) Q.p = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      have hd : _root_.fderiv ℝ (⇑L) = fun _ => L := by
        funext p; exact ContinuousLinearMap.fderiv L
      ext v
      rw [iteratedFDeriv_succ_apply_right, hd, iteratedFDeriv_const_of_ne (by omega)]
      rfl
    unfold jet
    rw [h0, zero_apply, norm_zero]
    exact env_nonneg hB J

/-- A bound for all jets of a fixed smooth map on a compact set. -/
theorem compact_jets {g : F → G} {W K : Set F} (hW : IsOpen W) (hK : IsCompact K)
    (hKW : K ⊆ W) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) (N : ℕ) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ y ∈ K, ∀ k ≤ N, ‖iteratedFDeriv ℝ k g y‖ ≤ Γ := by
  have h : ∀ k : ℕ, ∃ Γ : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ k g y‖ ≤ Γ := by
    intro k
    have hc : ContinuousOn (iteratedFDeriv ℝ k g) W :=
      (hg.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top (a := (k : ℕ∞)))
        hW.uniqueDiffOn).congr fun y hy => (iteratedFDerivWithin_of_isOpen k hW hy).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hKW)
  choose Γ hΓ using h
  refine ⟨1 + ∑ k ∈ Finset.range (N+1), |Γ k|, by positivity, fun y hy k hk => ?_⟩
  have h1 : |Γ k| ≤ ∑ k ∈ Finset.range (N+1), |Γ k| :=
    Finset.single_le_sum (f := fun k => |Γ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  linarith [hΓ k y hy, le_abs_self (Γ k)]

/-- The constant of the composition estimate. -/
noncomputable def compConst (N : ℕ) (Γ C : ℝ) : ℝ :=
  (∑ a ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition a) : ℝ)) * Γ * max 1 C ^ N

theorem compConst_nonneg {Γ : ℝ} (hΓ : 0 ≤ Γ) (C : ℝ) : 0 ≤ compConst N Γ C := by
  unfold compConst
  positivity

theorem prod_env_le {a : ℕ} (c : OrderedFinpartition a) (ha : 1 ≤ a) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C) (J : Fin a → Fin Q.m) :
    ∏ b, Q.env z κ C 0 (J ∘ c.emb b) ≤ C ^ c.length * Q.τ ^ (κ - a) * Q.wt z 0 J := by
  unfold env
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hsum : ∑ b, c.partSize b = a := by
    have h := Fintype.card_congr c.equivSigma
    simpa [Fintype.card_sigma] using h
  have hτ : ∏ b : Fin c.length, Q.τ ^ (κ - (c.partSize b : ℤ)) ≤ Q.τ ^ (κ - a) := by
    have he : ∀ s : Finset (Fin c.length), ∏ b ∈ s, Q.τ ^ (κ - (c.partSize b : ℤ)) =
        Q.τ ^ (∑ b ∈ s, (κ - (c.partSize b : ℤ))) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ Q.τ_pos.ne']
    rw [he]
    refine tau_zpow_anti ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Nat.cast_sum, hsum]
    have hl : (1 : ℤ) ≤ c.length := by exact_mod_cast c.length_pos (by omega)
    nlinarith
  have hw : ∏ b : Fin c.length, Q.wt z 0 (J ∘ c.emb b) ≤ Q.wt z 0 J := by
    unfold wt
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
    refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr Q.r_nonneg)
    simp only [max_eq_right (reach_nonneg _)]
    refine reach_le _ (Finset.sum_nonneg fun _ _ => reach_nonneg _) fun i => ?_
    obtain ⟨⟨b, k⟩, rfl⟩ := c.equivSigma.surjective i
    exact (le_reach (z := z) (J ∘ c.emb b) k).trans
      (Finset.single_le_sum (f := fun b => Q.reach z (J ∘ c.emb b))
        (fun _ _ => reach_nonneg _) (Finset.mem_univ b))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hτ (pow_nonneg hC _)) hw
    (Finset.prod_nonneg fun _ _ => (wt_pos _).le)
    (mul_nonneg (pow_nonneg hC _) (tau_zpow_pos _).le)

/-- Faa di Bruno estimate: composition with a smooth map keeps the order of the derivatives. -/
theorem DJ_comp {g : F → G} {W : Set F} (hW : IsOpen W) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) (hfp : f Q.p ∈ W) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hgb : ∀ k ≤ N, ‖iteratedFDeriv ℝ k g (f Q.p)‖ ≤ Γ)
    (hf : Q.DJ z N f κ C 0) (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    Q.DJ z N (fun p => g (f p)) κ (compConst N Γ C) 0 := by
  intro a ha haN J
  have hga : ContDiffAt ℝ a g (f Q.p) :=
    (hg.contDiffAt (hW.mem_nhds hfp)).of_le (by exact_mod_cast le_top (a := (a : ℕ∞)))
  have hcomp := iteratedFDeriv_comp hga (contDiffAt_of (Q := Q) hfs a)
    (le_refl (a : WithTop ℕ∞))
  have hterm (c : OrderedFinpartition a) :
      ‖iteratedFDeriv ℝ c.length g (f Q.p)
        (fun b => Q.jet f (J ∘ c.emb b))‖ ≤ Γ * max 1 C ^ N * Q.τ ^ (κ - a) * Q.wt z 0 J := by
    refine ((iteratedFDeriv ℝ c.length g (f Q.p)).le_opNorm _).trans ?_
    have hp : ∏ b, ‖Q.jet f (J ∘ c.emb b)‖ ≤ max 1 C ^ N * Q.τ ^ (κ - a) * Q.wt z 0 J := by
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ =>
        hf _ (c.partSize_pos b) ((c.partSize_le b).trans haN) _).trans ?_
      refine (prod_env_le c ha hκ hC J).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (tau_zpow_pos _).le)
        (wt_pos J).le
      exact (pow_le_pow_left₀ hC (le_max_right 1 C) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (c.length_le.trans haN))
    refine (mul_le_mul (hgb _ (c.length_le.trans haN)) hp
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hΓ).trans_eq ?_
    ring
  have he : Q.jet (fun p => g (f p)) J =
      ∑ c : OrderedFinpartition a, iteratedFDeriv ℝ c.length g (f Q.p)
        (fun b => Q.jet f (J ∘ c.emb b)) := by
    unfold jet
    change iteratedFDeriv ℝ a (g ∘ f) Q.p _ = _
    rw [hcomp]
    simp only [FormalMultilinearSeries.taylorComp, sum_apply,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
      OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (OrderedFinpartition a) : ℝ) ≤
      ∑ a ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition a) : ℝ) :=
    Finset.single_le_sum (f := fun a => (Fintype.card (OrderedFinpartition a) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  unfold env compConst
  have hnn : 0 ≤ Γ * max 1 C ^ N * Q.τ ^ (κ - a) * Q.wt z 0 J :=
    mul_nonneg (mul_nonneg (mul_nonneg hΓ (by positivity)) (tau_zpow_pos _).le) (wt_pos J).le
  refine (mul_le_mul_of_nonneg_right hcard hnn).trans_eq ?_
  ring

/-- Composition when the value of the composite has the same order. -/
theorem bd_comp {g : F → G} {W : Set F} (hW : IsOpen W) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) (hm : MapsTo f Q.U W) {Γ V : ℝ} (hΓ : 0 ≤ Γ)
    (hgb : ∀ k ≤ N, ‖iteratedFDeriv ℝ k g (f Q.p)‖ ≤ Γ)
    (hf : Q.DJ z N f κ C 0) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hv : ‖g (f Q.p)‖ ≤ V * Q.τ ^ κ) (hV : 0 ≤ V) :
    Q.Bd z N (fun p => g (f p)) κ (max V (compConst N Γ C)) 0 := by
  have h0 := compConst_nonneg (N := N) hΓ C
  refine bd_of_DJ (hg.comp hfs hm) (le_max_of_le_left hV) ?_ ?_
  · exact (DJ_comp hW hg hfs (hm Q.mem) hΓ hgb hf hC hκ).mono le_rfl le_rfl h0
      (le_max_right _ _)
  · exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (tau_zpow_pos _).le)

theorem Bd.const_smul (hf : Q.Bd z N f κ C ρ) (c : ℝ) :
    Q.Bd z N (fun p => c • f p) κ (|c| * C) ρ := by
  refine ⟨hf.smooth.const_smul c, mul_nonneg (abs_nonneg _) hf.nonneg, fun a ha J => ?_⟩
  unfold jet
  rw [iteratedFDeriv_const_smul_apply' (contDiffAt_of hf.smooth a), smul_apply,
    norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hf.bound a ha J) (abs_nonneg c)).trans_eq ?_
  unfold env
  ring

theorem jet_sub_const (hs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) (c : F) (ha : a ≠ 0)
    (J : Fin a → Fin Q.m) : Q.jet (fun p => f p - c) J = Q.jet f J := by
  unfold jet
  have he : (fun p => f p - c) = f + fun _ => -c := by
    funext p; exact sub_eq_add_neg _ _
  rw [he, iteratedFDeriv_add_apply (contDiffAt_of hs a) contDiffAt_const,
    iteratedFDeriv_const_of_ne ha]
  simp

/-- A bound for the increment from the base point and for the value bounds the function. -/
theorem bd_of_sub (h : Q.Bd z N (fun p => f p - f Q.p) κ C 0) (hκ : 0 ≤ κ) {V : ℝ}
    (hV : ‖f Q.p‖ ≤ V) : Q.Bd z N f 0 (C + V) 0 := by
  have hV0 : 0 ≤ V := (norm_nonneg _).trans hV
  have hc : Q.Bd z N (fun _ => f Q.p) 0 V 0 := Bd.const hV0 (by simpa using hV)
  have h' := (h.mono le_rfl hκ le_rfl).add hc
  simpa only [sub_add_cancel] using h'

/-- Composition for increments: the order of the increment is kept. -/
theorem bd_comp_sub {g : F → G} {W : Set F} (hW : IsOpen W)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) (hfs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U)
    (hm : MapsTo f Q.U W) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hgb : ∀ k ≤ N, ‖iteratedFDeriv ℝ k g (f Q.p)‖ ≤ Γ)
    (hf : Q.Bd z N (fun p => f p - f Q.p) κ C 0) (hκ : 0 ≤ κ) :
    Q.Bd z N (fun p => g (f p) - g (f Q.p)) κ (compConst N Γ C) 0 := by
  have hgf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g (f p)) Q.U := hg.comp hfs hm
  have hd : Q.DJ z N f κ C 0 := by
    intro a ha haN J
    rw [← jet_sub_const hfs (f Q.p) (by omega)]
    exact hf.bound a haN J
  have h := DJ_comp hW hg hfs (hm Q.mem) hΓ hgb hd hf.nonneg hκ
  refine bd_of_DJ (hgf.sub contDiffOn_const) (compConst_nonneg hΓ C) ?_ ?_
  · intro a ha haN J
    rw [jet_sub_const hgf _ (by omega)]
    exact h a ha haN J
  · rw [sub_self, norm_zero]
    exact mul_nonneg (compConst_nonneg hΓ C) (tau_zpow_pos _).le

/-- A direction along which `f` is locally constant contributes no jet. -/
theorem jet_eq_zero (hs : ContDiffOn ℝ (⊤ : ℕ∞) f Q.U) {v : E}
    (hv : ∀ p ∈ Q.U, fderiv ℝ f p v = 0) (J : Fin a → Fin Q.m) (i : Fin a)
    (hi : Q.dir (J i) = v) : Q.jet f J = 0 := by
  induction a generalizing f with
  | zero => exact i.elim0
  | succ a ih =>
    obtain ⟨J', j, rfl⟩ : ∃ (J' : Fin a → Fin Q.m) (j : Fin Q.m),
        J = (Fin.snoc J' j : Fin (a+1) → Fin Q.m) :=
      ⟨Fin.init J, J (Fin.last a), (Fin.snoc_init_self J).symm⟩
    rw [jet_snoc hs]
    revert hi
    refine Fin.lastCases (fun hi => ?_) (fun i hi => ?_) i
    · rw [Fin.snoc_last] at hi
      have he : (fun p => fderiv ℝ f p (Q.dir j)) =ᶠ[𝓝 Q.p] fun _ => (0 : F) := by
        filter_upwards [Q.isOpen.mem_nhds Q.mem] with p hp
        rw [hi]
        exact hv p hp
      unfold jet
      rw [(he.iteratedFDeriv ℝ a).self_of_nhds, iteratedFDeriv_fun_zero]
      rfl
    · rw [Fin.snoc_castSucc] at hi
      refine ih (smooth_dir hs _) (fun p hp => ?_) J' i hi
      have hc : ContDiffAt ℝ (⊤ : ℕ∞) f p := hs.contDiffAt (Q.isOpen.mem_nhds hp)
      have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
        ((hs.fderiv_of_isOpen Q.isOpen (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
          (Q.isOpen.mem_nhds hp)).differentiableAt (by simp)
      have hsym : IsSymmSndFDerivAt ℝ f p :=
        hc.isSymmSndFDerivAt (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.mpr le_top)
      have h1 : ∀ x y : E, fderiv ℝ (fun p => fderiv ℝ f p x) p y =
          fderiv ℝ (fderiv ℝ f) p y x := by
        intro x y
        have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const x p)).fderiv
        rw [h]
        simp
      have h2 : (fun p => fderiv ℝ f p v) =ᶠ[𝓝 p] fun _ => (0 : F) := by
        filter_upwards [Q.isOpen.mem_nhds hp] with q hq
        exact hv q hq
      rw [h1, hsym.eq, ← h1, h2.fderiv_eq]
      simp

end JetData

end SigmaModel.ConditionalTaylor
