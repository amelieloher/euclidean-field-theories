module

public import YMFlow.Lib.Ward.RV1
public import YMFlow.Lib.Ward.RV3

/-!
# YMFlow.Lib.Ward.RV4

Library subject `Ward`: the vertices of `Φ` on the joint space are vertices (`IsVertex`).

* `loc_expand`, `dD_lin`: derivatives at `0` of a function of finitely many coordinates along transformed directions.
* `FRG`: a family `T_p(t, A)` of functions of finitely many coordinates, smooth near `A = 0` for small `t`, zero at `A = 0`, covariant
  under the magnetic translations and invariant under `exp(x ad_X)`. `FRG.vok`: its derivatives of every order `≥ 1` are `VOk`.
* `frg_cp`: the coupling `ρ(V_f Q_f(U)⁻¹) - ρ(V₀_f Q_f(U₀)⁻¹)`; neither l.image nor stationarity is used.
* `vok_jointPhiVert`, `isVertex_jointPhiVert`: `Φ', 𝒦, Φ''', Φ'''', …` on the joint space.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (phT dD SmL sliceX fieldsL atI extK SliceNhd)
open YMFlow.Lib.SUChart (Ex matActLin)
open YMFlow.Lib.Misc (sliceL ev)
variable {N : ℕ}

/-! ## Functions of finitely many coordinates -/

section Loc

variable {Ix : Type} [DecidableEq Ix] {F : (Ix → Lie N) → ℝ} (K : Finset Ix)

/-- The function of the coordinates in `K`. -/
def locF (F : (Ix → Lie N) → ℝ) (a : K → Lie N) : ℝ := F (extK K a)

variable {K}

theorem loc_slice (dep : ∀ A A', (∀ i ∈ K, A i = A' i) → F A = F A') {m : ℕ} (V : Fin m → Ix → Lie N) :
    sliceX F 0 V = fun y => locF K F (0 + sliceL (fun i => rsK K (V i)) y) :=
  funext fun y => dep _ _ fun i hi => by simp [extK, rsK, hi, YMFlow.Lib.Misc.sliceL_apply]

theorem loc_slice_smooth (dep : ∀ A A', (∀ i ∈ K, A i = A' i) → F A = F A') (hs : ∀ n : ℕ, ContDiffAt ℝ n (locF K F) 0) {m : ℕ}
    (V : Fin m → Ix → Lie N) (n : ℕ) : ContDiffAt ℝ n (sliceX F 0 V) 0 := by
  rw [loc_slice dep]
  refine YMFlow.Lib.Taylor.contDiffAt_comp_affine (j := (n : ℕ∞)) (sliceL fun i => rsK K (V i)) ?_
  rw [map_zero, add_zero]; exact hs n

/-- The derivatives along coordinate directions as derivatives of the function on `K`. -/
theorem loc_dD (dep : ∀ A A', (∀ i ∈ K, A i = A' i) → F A = F A') (hs : ∀ n : ℕ, ContDiffAt ℝ n (locF K F) 0) {m : ℕ}
    (e : Fin m → Ix) (Y : Fin m → Lie N) : dD F 0 (List.ofFn fun i => (e i, Y i)) =
      iteratedFDeriv ℝ m (locF K F) 0 fun i => rsK K (atI (e i) (Y i)) := by
  rw [YMFlow.Lib.Taylor.dD_ofFn, loc_slice dep]
  have h0 : ContDiffAt ℝ m (locF K F) (0 + sliceL (fun i => rsK K (atI (e i) (Y i))) 0) := by
    rw [map_zero, add_zero]; exact hs m
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine _ h0, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  exact congrArg _ (funext fun i => YMFlow.Lib.Misc.sliceL_single _ i)

theorem loc_off (dep : ∀ A A', (∀ i ∈ K, A i = A' i) → F A = F A') (hs : ∀ n : ℕ, ContDiffAt ℝ n (locF K F) 0) {m : ℕ}
    (e : Fin m → Ix) (Y : Fin m → Lie N) {i : Fin m} (hi : e i ∉ K) : dD F 0 (List.ofFn fun i => (e i, Y i)) = 0 := by
  rw [loc_dD dep hs]
  refine ContinuousMultilinearMap.map_coord_zero _ i (funext fun k => ?_)
  have hk : k.1 ≠ e i := fun q => hi (by rw [← q]; exact k.2)
  exact Pi.single_eq_of_ne hk _

/-- The expansion along transformed basis vectors. -/
theorem loc_expand (dep : ∀ A A', (∀ i ∈ K, A i = A' i) → F A = F A') (hs : ∀ n : ℕ, ContDiffAt ℝ n (locF K F) 0) {m : ℕ}
    (e : Fin m → Ix) (M : Fin m → LieEnd N) (α : Fin m → LieIdx N) :
    dD F 0 (List.ofFn fun i => (e i, matActLin (M i) (lieBasis N (α i)))) =
      ∑ β : Fin m → LieIdx N, (∏ i, M i (β i) (α i)) * dD F 0 (List.ofFn fun i => (e i, lieBasis N (β i))) := by
  simp only [loc_dD dep hs]
  have e1 : (fun i => rsK K (atI (e i) (matActLin (M i) (lieBasis N (α i))))) =
      fun i => ∑ β, M i β (α i) • rsK K (atI (e i) (lieBasis N β)) := by
    funext i k
    by_cases q : k.1 = e i
    · simp [rsK, atI, q, matActL_basis, Finset.sum_apply]
    · simp [rsK, atI, q, Finset.sum_apply]
  rw [e1, ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

/-- The derivatives of a function composed with a relabelling of the coordinates and linear maps of the colours. -/
theorem dD_lin {F' : (Ix → Lie N) → ℝ} {M : Ix → LieEnd N} {σ : Ix → Ix} (hσ : Function.Injective σ) {S : Set (Ix → Lie N)}
    (hS : SliceNhd S 0) (h : ∀ A ∈ S, F' A = F fun i => matActLin (M i) (A (σ i))) {m : ℕ} (e : Fin m → Ix) (Y : Fin m → Lie N) :
    dD F' 0 (List.ofFn fun i => (σ (e i), Y i)) = dD F 0 (List.ofFn fun i => (e i, matActLin (M (e i)) (Y i))) := by
  rw [dD_congr hS h, YMFlow.Lib.Taylor.dD_ofFn, YMFlow.Lib.Taylor.dD_ofFn]
  refine congrArg (fun f : (Fin m → ℝ) → ℝ => iteratedFDeriv ℝ m f 0 (ev m)) (funext fun y => congrArg F (funext fun k => ?_))
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, atI, Pi.single_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  by_cases q : k = e i
  · rw [if_pos (congrArg σ q), if_pos q, q]
  · rw [if_neg fun q' => q (hσ q'), if_neg q, map_zero]

/-- Covariance in the basis. -/
theorem loc_cov (dep : ∀ A A', (∀ i ∈ K, A i = A' i) → F A = F A') (hs : ∀ n : ℕ, ContDiffAt ℝ n (locF K F) 0)
    {F' : (Ix → Lie N) → ℝ} {M : Ix → LieEnd N} {σ : Ix → Ix} (hσ : Function.Injective σ) {S : Set (Ix → Lie N)}
    (hS : SliceNhd S 0) (h : ∀ A ∈ S, F' A = F fun i => matActLin (M i) (A (σ i))) {m : ℕ} (e : Fin m → Ix) (α : Fin m → LieIdx N) :
    dD F' 0 (List.ofFn fun i => (σ (e i), lieBasis N (α i))) =
      ∑ β : Fin m → LieIdx N, (∏ i, M (e i) (β i) (α i)) * dD F 0 (List.ofFn fun i => (e i, lieBasis N (β i))) :=
  (dD_lin hσ hS h e _).trans (loc_expand dep hs e (fun i => M (e i)) α)

end Loc

/-! ## Covariant actions of finite range -/

variable {Ix P : Type} [DecidableEq Ix]

theorem map_dL_ofFn {S : Type} {m : ℕ} (s : Fin m → S) (α : Fin m → LieIdx N) :
    (List.ofFn fun r => (s r, α r)).map dL = List.ofFn fun r => (s r, lieBasis N (α r)) := by
  rw [List.map_ofFn]; rfl

/-- The data of a covariant action of finite range. -/
structure FRG (X : Lie N) (dF : SiteData Ix) (K : P → Finset Ix) (T : P → ℝ → (Ix → Lie N) → ℝ) (τ : ℝ) (sh : Pt ℤ → P → P) :
    Prop where
  pos : 0 < τ
  dep : ∀ p t A A', (∀ i ∈ K p, A i = A' i) → T p t A = T p t A'
  fin : ∀ i, {p | i ∈ K p}.Finite
  sm : ∀ p t, |t| < τ → ∀ n : ℕ, ContDiffAt ℝ n (fun q : ℝ × (K p → Lie N) => T p q.1 (extK (K p) q.2)) (t, 0)
  zero : ∀ p t, |t| < τ → T p t 0 = 0
  neg : ∀ u p, sh (-u) (sh u p) = p
  cv : ∀ u p t, |t| < τ → ∃ S : Set (Ix → Lie N), SliceNhd S 0 ∧ ∀ A ∈ S,
    T (sh u p) t A = T p t fun i => matActLin (phT X t u (dF.pos i)) (A (dF.shift u i))
  rot : ∀ (x : ℝ) p t, |t| < τ → ∃ S : Set (Ix → Lie N), SliceNhd S 0 ∧ ∀ A ∈ S,
    T p t A = T p t fun i => matActLin (Ex X x) (A i)

/-- The derivatives at `A = 0` of the sum over the terms. -/
def PhG (T : P → ℝ → (Ix → Lie N) → ℝ) (l : List (Ix × LieIdx N)) (t : ℝ) : ℝ := ∑' p, dD (T p t) 0 (l.map dL)

namespace FRG

variable {X : Lie N} {dF : SiteData Ix} {K : P → Finset Ix} {T : P → ℝ → (Ix → Lie N) → ℝ} {τ : ℝ} {sh : Pt ℤ → P → P}
variable (h : FRG X dF K T τ sh)

include h

theorem ev_lt : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < τ := by
  have := continuous_abs.tendsto (0 : ℝ)
  rw [abs_zero] at this
  exact this.eventually (gt_mem_nhds h.pos)

theorem loc_sm (p : P) {t : ℝ} (ht : |t| < τ) (n : ℕ) : ContDiffAt ℝ n (locF (K p) (T p t)) 0 :=
  ContDiffAt.comp (g := fun q : ℝ × (K p → Lie N) => T p q.1 (extK (K p) q.2)) (f := fun a => (t, a)) (0 : K p → Lie N)
    (h.sm p t ht n) (contDiffAt_const.prodMk contDiffAt_id)

theorem smL_term (p : P) {t : ℝ} (ht : |t| < τ) (n : ℕ) (l : List (Ix × Lie N)) : SmL n (T p t) 0 l :=
  loc_slice_smooth (h.dep p t) (h.loc_sm p ht) (fieldsL l) n

theorem dD_off_term (p : P) {t : ℝ} (ht : |t| < τ) (l : List (Ix × LieIdx N)) {i : Ix × LieIdx N} (hi : i ∈ l) (hp : i.1 ∉ K p) :
    dD (T p t) 0 (l.map dL) = 0 := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hi
  have e : l.map dL = List.ofFn fun r : Fin l.length => ((l.get r).1, lieBasis N (l.get r).2) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [e]
  exact loc_off (h.dep p t) (h.loc_sm p ht) _ _ (i := j) hp

/-- The sum over the finitely many terms which contain the first label. -/
theorem PhG_cons (i : Ix × LieIdx N) (l : List (Ix × LieIdx N)) {t : ℝ} (ht : |t| < τ) : PhG T (i :: l) t =
    ∑ p ∈ (h.fin i.1).toFinset, dD (T p t) 0 ((i :: l).map dL) :=
  tsum_eq_sum fun p hp => h.dD_off_term p ht _ List.mem_cons_self fun q => hp ((h.fin i.1).mem_toFinset.2 q)

theorem cd (i : Ix × LieIdx N) (l : List (Ix × LieIdx N)) : ContDiffAt ℝ 2 (PhG T (i :: l)) 0 := by
  have h0 : |(0 : ℝ)| < τ := by rw [abs_zero]; exact h.pos
  have e : (i :: l).map dL = List.ofFn fun r : Fin (i :: l).length => (((i :: l).get r).1, lieBasis N ((i :: l).get r).2) := by
    conv_lhs => rw [← List.ofFn_get (i :: l), List.map_ofFn]
    rfl
  have e1 : PhG T (i :: l) =ᶠ[𝓝 0] fun t => ∑ p ∈ (h.fin i.1).toFinset, iteratedFDeriv ℝ (i :: l).length
      (fun a : K p → Lie N => T p t (extK (K p) a)) 0 fun r => rsK (K p) (atI ((i :: l).get r).1 (lieBasis N ((i :: l).get r).2)) :=
    h.ev_lt.mono fun t ht => (h.PhG_cons i l ht).trans (Finset.sum_congr rfl fun p _ => by
      rw [e]; exact loc_dD (h.dep p t) (h.loc_sm p ht) _ _)
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun p _ => ?_) e1
  exact contDiffAt_iter_partial (G := fun q : ℝ × (K p → Lie N) => T p q.1 (extK (K p) q.2)) (fun n => h.sm p 0 h0 n) _ 2 _

theorem summable_term {m : ℕ} (cfg : Fin (m + 1) → Ix × LieIdx N) {t : ℝ} (ht : |t| < τ) :
    Summable fun p => dD (T p t) 0 ((List.ofFn cfg).map dL) :=
  summable_of_hasFiniteSupport ((h.fin (cfg 0).1).subset fun p hp => by
    by_contra q
    exact hp (h.dD_off_term p ht _ (List.mem_ofFn.2 ⟨0, rfl⟩) q))

/-- **The derivatives of a covariant action of finite range**, every order `≥ 1`. -/
theorem vok (hF : SOk dF) (m : ℕ) :
    VOk X dF fun (_ : Unit) (cfg : Fin (m + 1) → Ix × LieIdx N) => tT (PhG T (List.ofFn cfg)) := by
  classical
  refine VOk.of_fun (fun cfg => by rw [List.ofFn_succ]; exact h.cd _ _) (fun u s α => h.ev_lt.mono fun t ht => ?_)
    (fun x s α => h.ev_lt.mono fun t ht => ?_) ⟨1, one_pos, dec_of_list (Φ := fun l => tT (PhG T l)) (fun l l' hp => ?_) fun i => ?_⟩
  · let shE : P ≃ P := ⟨sh u, sh (-u), h.neg u, fun p => by have := h.neg (-u) p; rwa [neg_neg] at this⟩
    unfold PhG
    rw [← shE.tsum_eq]
    have e1 : ∀ p, dD (T (shE p) t) 0 ((List.ofFn fun r => (dF.shift u (s r), α r)).map dL) =
        ∑ β : Fin (m + 1) → LieIdx N, (∏ r, phT X t u (dF.pos (s r)) (β r) (α r)) *
          dD (T p t) 0 ((List.ofFn fun r => (s r, β r)).map dL) := fun p => by
      obtain ⟨S, hS, hA⟩ := h.cv u p t ht
      simp only [map_dL_ofFn]
      exact loc_cov (h.dep p t) (h.loc_sm p ht) (M := fun i => phT X t u (dF.pos i)) (hF.bij u).1 hS hA s α
    rw [tsum_congr e1, Summable.tsum_finsetSum fun β _ => (h.summable_term _ ht).mul_left _]
    exact Finset.sum_congr rfl fun β _ => tsum_mul_left
  · unfold PhG
    have e1 : ∀ p, dD (T p t) 0 ((List.ofFn fun r => (s r, α r)).map dL) =
        ∑ β : Fin (m + 1) → LieIdx N, (∏ r, Ex X x (β r) (α r)) * dD (T p t) 0 ((List.ofFn fun r => (s r, β r)).map dL) := fun p => by
      obtain ⟨S, hS, hA⟩ := h.rot x p t ht
      simp only [map_dL_ofFn]
      exact loc_cov (h.dep p t) (h.loc_sm p ht) (M := fun _ => Ex X x) (σ := id) Function.injective_id hS hA s α
    rw [tsum_congr e1, Summable.tsum_finsetSum fun β _ => (h.summable_term _ ht).mul_left _]
    exact (Finset.sum_congr rfl fun β _ => tsum_mul_left).symm
  · exact tT_congr (h.ev_lt.mono fun t ht => tsum_congr fun p => YMFlow.Lib.Taylor.dD_perm _ (hp.map dL) 0 (h.smL_term p ht _ _))
  · set E : Finset (Ix × LieIdx N) := ((h.fin i.1).toFinset.biUnion K) ×ˢ Finset.univ with hE
    have hz : ∀ l : List (Ix × LieIdx N), (∃ x ∈ i :: l, x ∉ E) → tT (PhG T (i :: l)) = 0 := fun l ⟨x, hx, hxE⟩ => by
      refine (tT_congr (g := fun _ => 0) (h.ev_lt.mono fun t ht => ?_)).trans tT_zero
      show PhG T (i :: l) t = 0
      rw [h.PhG_cons i l ht]
      refine Finset.sum_eq_zero fun p hp => h.dD_off_term p ht _ hx fun q => hxE ?_
      exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨p, hp, q⟩, Finset.mem_univ _⟩
    have hf : {l : List (Ix × LieIdx N) | l.length = m ∧ ∀ x ∈ l, x ∈ E}.Finite := by
      refine ((Set.finite_univ (α := Fin m → E)).image fun f => List.ofFn fun r => (f r).1).subset fun l hl => ?_
      obtain ⟨hl1, hl2⟩ := hl
      subst hl1
      exact ⟨fun j => ⟨l.get j, hl2 _ (List.get_mem _ _)⟩, trivial, List.ofFn_get l⟩
    obtain ⟨B, hB⟩ := YMFlow.Lib.Taylor.bdd_of_fin (fun q : List (Ix × LieIdx N) × (Ix × LieIdx N) =>
      if q.1.length = m ∧ q.2 ∈ i :: q.1 then
        n3 (tT (PhG T (i :: q.1))) * Real.exp (1 * enorm4 (dF.pos q.2.1 - dF.pos i.1)) else 0)
      (hf.prod (E.finite_toSet)) fun q hq => by
        split_ifs with hm
        · rw [hz q.1 ?_, n3_zero, zero_mul]
          by_contra q'
          push Not at q'
          exact hq ⟨⟨hm.1, fun x hx => q' x (List.mem_cons_of_mem _ hx)⟩, q' _ hm.2⟩
        · rfl
    refine ⟨B, fun l hl j hj => ?_⟩
    have := hB (l, j)
    rw [if_pos ⟨hl, hj⟩] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact this

/-- The derivatives of the sum of the action. -/
theorem dD_total {t : ℝ} (ht : |t| < τ) (l : List (Ix × LieIdx N)) :
    SmL (l.map dL).length (fun A => ∑' p, T p t A) 0 (l.map dL) ∧
      (l ≠ [] → dD (fun A => ∑' p, T p t A) 0 (l.map dL) = PhG T l t) := by
  classical
  set Fs : Finset P := (l.map Prod.fst).toFinset.biUnion fun i => (h.fin i).toFinset with hFs
  have hn : ∀ p ∉ Fs, ∀ i ∈ l, i.1 ∉ K p := fun p hp i hi q =>
    hp (Finset.mem_biUnion.2 ⟨i.1, List.mem_toFinset.2 (List.mem_map_of_mem hi), (h.fin i.1).mem_toFinset.2 q⟩)
  have hA : ∀ A : Ix → Lie N, (∀ e, e ∉ (l.map dL).map Prod.fst → A e = 0) → ∑' p, T p t A = ∑ p ∈ Fs, T p t A := fun A hA =>
    tsum_eq_sum fun p hp => (h.dep p t A 0 fun i hi => hA i fun q => by
      rw [List.map_map] at q
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 q
      exact hn p hp a ha hi).trans (h.zero p t ht)
  constructor
  · unfold SmL
    rw [slice_congr_supp _ hA]
    exact YMFlow.Lib.Taylor.SmL_sum Fs fun p _ => h.smL_term p ht _ _
  · intro hl
    rw [dD_congr_supp _ hA, YMFlow.Lib.Taylor.dD_sum Fs (fun p => T p t) _ _ fun p _ => h.smL_term p ht _ _]
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    exact (tsum_eq_sum fun p hp => h.dD_off_term p ht _ List.mem_cons_self (hn p hp a List.mem_cons_self)).symm

end FRG

/-! ## The coupling -/

section Coupling

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The coupling at the coarse link `f`, minus its value at `A = 0`. -/
def cpT0 (f : Link ℤ) (t : ℝ) (A : JLink → Lie N) : ℝ := cpT K X f t A - cpT K X f t 0

/-- A neighbourhood of `0` in every slice contains `0`. -/
theorem zero_mem_of_sliceNhd {Ix : Type} {S : Set (Ix → Lie N)} (hS : SliceNhd S 0) : (0 : Ix → Lie N) ∈ S := by
  have h := (hS 0 fun i => i.elim0).self_of_nhds
  simpa using h

/-- The coupling is invariant under `exp(x ad_X)`. -/
theorem cpT_rot (f : Link ℤ) {t : ℝ} (hfl : absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) (x : ℝ) {A : JLink → Lie N}
    (hA : FlB K (fineX K.b X) t f (jFine A)) : cpT K X f t (fun i => matActLin (Ex X x) (A i)) = cpT K X f t A := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hb' : (K.b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : jFine (fun i => matActLin (Ex X x) (A i)) = rotA (fineX K.b X) ((K.b : ℝ) ^ 2 * x) (jFine A) := by
    funext e
    show matAct _ _ = matAct _ _
    rw [Ex_fineX hb]; rfl
  have e2 : jCoarse (fun i => matActLin (Ex X x) (A i)) = rotA X x (jCoarse A) := rfl
  have hg : (fun y => YMFlow.Lib.SUChart.gaugeG (fineX K.b X) 0 ((K.b : ℝ) ^ 2 * x) (coarseZ K.b y)) =
      YMFlow.Lib.SUChart.gaugeG X 0 x := by
    funext y
    unfold YMFlow.Lib.SUChart.gaugeG fineX
    rw [zero_mul, zero_mul, zero_add, zero_add, smul_smul]
    congr 2
    field_simp
  unfold cpT
  rw [e1, e2, transField_rotA, transField_rotA, coarseQ_gauge K hfl hA, hg]
  exact rho_gauge _ _ _ _

/-- **The coupling is a covariant action of finite range**, in the range of `t` of `CpTau.fl`. -/
theorem frg_cp {τ : ℝ} (hτ : 0 < τ) (hfl : ∀ t, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) :
    FRG X (jointLinkSites K.b) (cpK K) (cpT0 K X) τ YMFlow.Lib.Misc.tl where
  pos := hτ
  dep f t A A' h := congrArg (· - cpT K X f t 0) (cpT_dep K X f t A A' h)
  fin := cpK_fin K
  sm f t ht n := by
    have h1 := cpT_sm_fl K X f (hfl t ht) n
    have h2 : ContDiffAt ℝ n (fun q : ℝ × (cpK K f → Lie N) => cpT K X f q.1 0) (t, 0) := by
      have h3 := ContDiffAt.comp (g := fun q : ℝ × (cpK K f → Lie N) => cpT K X f q.1 (extK (cpK K f) q.2))
        (f := fun q : ℝ × (cpK K f → Lie N) => (q.1, (0 : cpK K f → Lie N))) (t, 0) h1 (contDiffAt_fst.prodMk contDiffAt_const)
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      show _ = cpT K X f q.1 (extK (cpK K f) 0)
      rw [YMFlow.Lib.Taylor.extK_zero]
    exact h1.sub h2
  zero f t _ := sub_self _
  neg u f := by unfold YMFlow.Lib.Misc.tl; simp
  cv u f t ht := by
    obtain ⟨S, hS, h⟩ := cpT_cv_fl K X u f (hfl t ht)
    refine ⟨S, hS, fun A hA => ?_⟩
    have h0 := h 0 (zero_mem_of_sliceNhd hS)
    unfold cpT0
    rw [h A hA, h0]
    simp only [Pi.zero_apply, map_zero]
    rfl
  rot x f t ht := ⟨_, sliceNhd_flB K X t f, fun A hA => by
    unfold cpT0
    rw [cpT_rot K X f (hfl t ht) x hA]⟩

end Coupling

/-! ## The vertices of `Φ` on the joint space -/

section Phi

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)

/-- The derivatives of the fine action as an extension by zero. -/
theorem tT_emb {Φ : List (FLab N) → ℝ → ℝ} {m : ℕ} (cfg : Fin m → JLab N) :
    tT (emb Φ (List.ofFn cfg)) = extS Sum.inl (fun c : Fin m → FLab N => tT (Φ (List.ofFn c))) cfg := by
  obtain ⟨cs, α, rfl⟩ : ∃ (cs : Fin m → JLink) (α : Fin m → LieIdx N), cfg = fun r => (cs r, α r) := ⟨_, _, rfl⟩
  by_cases q : ∃ s : Fin m → Link ℤ, ∀ r, Sum.inl (s r) = cs r
  · obtain ⟨s, hs⟩ := q
    obtain rfl : cs = fun r => .inl (s r) := funext fun r => (hs r).symm
    rw [extS_apply Sum.inl_injective]
    have h : AllL (List.ofFn fun r => ((.inl (s r) : JLink), α r)) := fun i hi => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hi; rfl
    refine congrArg tT (funext fun t => ?_)
    rw [emb, if_pos h, List.map_ofFn]; rfl
  · rw [extS_off _ q]
    have h : ¬AllL (List.ofFn fun r => (cs r, α r)) := fun h => q ⟨fun r => Sum.elim id id (cs r), fun r => by
      have h1 : (cs r).isLeft = true := h _ (List.mem_ofFn.2 ⟨r, rfl⟩)
      show Sum.inl (Sum.elim id id (cs r)) = cs r
      cases e : cs r with
      | inl e' => rfl
      | inr e' => rw [e] at h1; simp at h1⟩
    rw [show emb Φ (List.ofFn fun r => (cs r, α r)) = fun _ => 0 from funext fun t => emb_not h t, tT_zero]

/-- The derivatives of a local action of the fine field on the joint space. -/
theorem vok_emb {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {b : ℕ} (hb : 0 < b) (m : ℕ) : VOk X (jointLinkSites b)
    fun (_ : Unit) (cfg : Fin (m + 1) → JLab N) => tT (emb (PhL W (fineX b X)) (List.ofFn cfg)) := by
  simp only [tT_emb]
  exact (VOk.fine hb (vok_PhL W (fineX b X) m)).ext (sok_jointLink hb) Sum.inl_injective (fun _ => rfl) fun _ _ => rfl

theorem emb_cd {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (Y : Lie N) {m : ℕ} (cfg : Fin (m + 1) → JLab N) :
    ContDiffAt ℝ 2 (emb (PhL W Y) (List.ofFn cfg)) 0 := by
  by_cases h : AllL (List.ofFn cfg)
  · rw [show emb (PhL W Y) (List.ofFn cfg) = PhL W Y (List.ofFn fun r => toF (cfg r)) from funext fun t => by
      rw [emb, if_pos h, List.map_ofFn]; rfl]
    exact (contDiff_PhL W Y m _ 2).contDiffAt
  · rw [show emb (PhL W Y) (List.ofFn cfg) = fun _ => 0 from funext fun t => emb_not h t]
    exact contDiffAt_const

/-- The derivatives of `Φ` on the joint space, of order `≥ 1`, with the range of `t` of `CpTau.fl` only. -/
theorem phi_joint_fl {τ : ℝ} (hτ : 0 < τ) (hfl : ∀ t, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) {t : ℝ} (ht : |t| < τ)
    {m : ℕ} (is : Fin (m + 1) → JLab N) : labDeriv (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) is =
        emb (PhL W0.toLocalTerms (fineX K.b X)) (List.ofFn is) t + PhG (cpT0 K X) (List.ofFn is) t := by
  have hl : List.ofFn is ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; omega
  have e : (fun A : JLink → Lie N => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) = fun A =>
      W0.toLocalTerms.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) + ∑' f, cpT0 K X f t A := by
    funext A
    unfold jointPhiDiff cpT0 cpT
    refine congrArg _ (tsum_congr fun f => ?_)
    rw [show jFine (0 : JLink → Lie N) = 0 from rfl, show jCoarse (0 : JLink → Lie N) = 0 from rfl, transField_zero, transField_zero]
  obtain ⟨h1, h2⟩ := (frg_cp K X hτ hfl).dD_total ht (List.ofFn is)
  rw [labDeriv_eq, e, dD_add (SmL_fineDiff _ _ t _ _) h1, dD_fineDiff _ _ t hl, h2 hl]

/-- **The vertices of `Φ` on the joint space** (`jointPhiVert`), every order `≥ 1`: covariant, invariant under `exp(x ad_X)`, and
exponentially decaying. -/
theorem vok_jointPhiVert (m : ℕ) : VOk X (jointLinkSites K.b)
    fun (_ : Unit) (cfg : Fin (m + 1) → JLab N) => T3.mk (jointPhiVert K W0 X cfg) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨τ, hτ, hfl⟩ := exists_fl K X
  have hF := frg_cp K X hτ hfl
  have e : (fun (_ : Unit) (cfg : Fin (m + 1) → JLab N) => T3.mk (jointPhiVert K W0 X cfg)) = fun _ cfg =>
      tT (emb (PhL W0.toLocalTerms (fineX K.b X)) (List.ofFn cfg)) + tT (PhG (cpT0 K X) (List.ofFn cfg)) := by
    funext _ cfg
    have c2 : ContDiffAt ℝ 2 (PhG (cpT0 K X) (List.ofFn cfg)) 0 := by rw [List.ofFn_succ]; exact hF.cd _ _
    rw [← tT_add (emb_cd _ _ cfg) c2]
    exact tT_congr (hF.ev_lt.mono fun t ht => phi_joint_fl K X W0 hτ hfl ht cfg)
  rw [e]
  exact (vok_emb X W0.toLocalTerms hb m).add (hF.vok (sok_jointLink hb) m)

/-- A function of the configurations of joint links as a function of the configurations of joint sites. -/
theorem VOk.ofLinks {ι : Type*} {b : ℕ} (hb : 0 < b) {m : ℕ} {V : ι → (Fin m → JLab N) → Fin 3 → ℝ}
    (h : VOk X (jointLinkSites b) fun i cfg => T3.mk (V i cfg)) :
    VOk X (jointSiteSites b) fun i cfg => T3.mk (extS (T := JSite) Sum.inl (V i) cfg) := by
  have e : (fun i (cfg : Fin m → JSlot N) => T3.mk (extS (T := JSite) Sum.inl (V i) cfg)) =
      fun i cfg => extS Sum.inl (fun c => T3.mk (V i c)) cfg := by
    funext i cfg
    unfold extS
    split_ifs <;> rfl
  rw [e]
  exact h.ext (sok_jointSite hb) Sum.inl_injective (fun _ => rfl) fun _ _ => rfl

end Phi

end YMFlow.Lib.Ward
