module

public import YMFlow.Lib.Ward.RV8
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc33

/-!
# YMFlow.Lib.Ward.RV9

Library subject `Ward`: the vertices under the inversion of the lattice.

* `InvOk dS V`: at the images of the sites under the inversion, `V` is the product of the signs of the sites times `V`.
  It passes to sums, permutations, extensions by zero and to the sum over a common label (`InvOk.add`, `.perm`, `.ext`, `.contract`).
* `coarseQ_inv`, `cpT_linkInv`: the coarse field and the coupling under the inversion, with the range of `t` of `CpTau.fl` only.
* `inv_PhL`, `FRG.inv`: the derivatives of a local action and of an action of finite range, every order.
* `inv_jointPhiVert`, `inv_jointWVert`, `inv_jointDVert`: the vertices of the joint space, every order.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (dD sliceX atI SliceNhd ww GoodA EL rhoZ trA)
open YMFlow.Lib.SUChart (Ex matActLin)
open YMFlow.Lib.Torus (flipLink)
open YMFlow.Lib.Misc (invA)
variable {N : ℕ}

/-! ## Covariance under the inversion -/

section Def

variable {S T : Type} {dS : SiteData S} {dT : SiteData T} {m n : ℕ}

/-- The inversion of the sites is an involution and its signs are `±1`. -/
structure SInv (dS : SiteData S) : Prop where
  inv : ∀ s, dS.inv (dS.inv s) = s
  sq : ∀ s, dS.invSign s * dS.invSign s = 1

/-- `V` at the images of the sites under the inversion is `V` times the signs of the sites. -/
def InvOk (dS : SiteData S) (V : (Fin m → S × LieIdx N) → T3) : Prop :=
  ∀ (s : Fin m → S) (α : Fin m → LieIdx N), V (fun r => (dS.inv (s r), α r)) = (∏ r, dS.invSign (s r)) • V fun r => (s r, α r)

theorem SInv.bij (h : SInv dS) : Function.Involutive dS.inv := h.inv

theorem sInv_link : SInv linkSites := ⟨YMFlow.Lib.Resolvent.linkInv_linkInv, fun _ => by norm_num [linkSites]⟩

theorem sInv_jointLink (b : ℕ) : SInv (jointLinkSites b) where
  inv s := by cases s <;> exact congrArg _ (sInv_link.inv _)
  sq _ := by norm_num [jointLinkSites]

theorem sInv_jointSite (b : ℕ) : SInv (jointSiteSites b) where
  inv s := by
    cases s with
    | inl e => exact congrArg Sum.inl ((sInv_jointLink b).inv e)
    | inr x => exact congrArg Sum.inr (neg_neg x)
  sq s := by cases s <;> norm_num [jointSiteSites, jointLinkSites, finePtSites, ptSites]

theorem smul_mul_smul_T3 (a b : ℝ) (x y : T3) : (a • x) * (b • y) = (a * b) • (x * y) :=
  T3.ext3 (by simp; ring) (by simp; ring) (by simp; ring)

namespace InvOk

variable {V V' : (Fin m → S × LieIdx N) → T3}

theorem add (h : InvOk dS V) (h' : InvOk dS V') : InvOk dS fun cfg => V cfg + V' cfg := fun s α => by
  simp only [h s α, h' s α, smul_add]

theorem smul (h : InvOk dS V) (c : ℝ) : InvOk dS fun cfg => c • V cfg := fun s α => by
  simp only [h s α, smul_comm c]

theorem perm (h : InvOk dS V) (σ : Equiv.Perm (Fin m)) : InvOk dS fun cfg => V fun r => cfg (σ r) := fun s α => by
  refine (h (fun r => s (σ r)) fun r => α (σ r)).trans ?_
  rw [Equiv.prod_comp σ fun r => dS.invSign (s r)]

/-- The restriction to a part of the sites. -/
theorem restr {V : (Fin m → T × LieIdx N) → T3} (h : InvOk dT V) {j : S → T} (ij : ∀ s, dT.inv (j s) = j (dS.inv s))
    (gj : ∀ s, dT.invSign (j s) = dS.invSign s) : InvOk dS fun cfg => V fun r => (j (cfg r).1, (cfg r).2) := fun s α => by
  have := h (fun r => j (s r)) α
  simpa only [ij, gj] using this

/-- The extension by zero. -/
theorem ext (h : InvOk dS V) (hT : SInv dT) {j : S → T} (hj : Function.Injective j) (ij : ∀ s, dT.inv (j s) = j (dS.inv s))
    (gj : ∀ s, dT.invSign (j s) = dS.invSign s) : InvOk dT (extS j V) := fun s α => by
  by_cases q : ∃ s' : Fin m → S, ∀ r, j (s' r) = s r
  · obtain ⟨s', hs⟩ := q
    obtain rfl : s = fun r => j (s' r) := funext fun r => (hs r).symm
    simp only [ij, gj]
    rw [extS_apply hj V fun r => dS.inv (s' r), h, extS_apply hj]
  · have q' : ¬∃ s' : Fin m → S, ∀ r, j (s' r) = dT.inv (s r) := fun ⟨s', hs⟩ =>
      q ⟨fun r => dS.inv (s' r), fun r => by rw [← ij, hs, hT.inv]⟩
    rw [extS_off _ q', extS_off _ q, smul_zero]

/-- **The sum over a common label.** -/
theorem contract {V : (Fin (m + 1) → S × LieIdx N) → T3} {W : (Fin (n + 1) → S × LieIdx N) → T3} (h : InvOk dS V) (h' : InvOk dS W)
    (hS : SInv dS) : InvOk dS (ctr V W) := fun s α => by
  unfold ctr
  rw [← hS.bij.toPerm.tsum_eq, ← tsum_const_smul'']
  refine tsum_congr fun x => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e : ∀ {k : ℕ} (s : Fin k → S) (α : Fin k → LieIdx N), (Fin.cons (dS.inv x, γ) fun r => (dS.inv (s r), α r) : Fin (k + 1) → S × LieIdx N) =
      fun r => (dS.inv ((Fin.cons x s : Fin (k + 1) → S) r), (Fin.cons γ α : Fin (k + 1) → LieIdx N) r) := fun s α =>
    funext fun r => Fin.cases rfl (fun _ => rfl) r
  show V (Fin.cons (dS.inv x, γ) _) * W (Fin.cons (dS.inv x, γ) _) = _
  rw [e (fun r => s (Fin.castAdd n r)) fun r => α (Fin.castAdd n r), e (fun r => s (Fin.natAdd m r)) fun r => α (Fin.natAdd m r), h, h',
    cons_pair, cons_pair, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_add, smul_mul_smul_T3]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  linear_combination (∏ i, dS.invSign (s (Fin.castAdd n i))) * (∏ i, dS.invSign (s (Fin.natAdd m i))) * hS.sq x

end InvOk

end Def

/-! ## The derivatives -/

section Der

variable {Ix : Type} [DecidableEq Ix]

/-- The derivatives of a function composed with a relabelling of the coordinates and the sign `-1`; no smoothness is needed. -/
theorem dD_neg_comp {F F' : (Ix → Lie N) → ℝ} {σ : Ix → Ix} (hσ : Function.Injective σ) {S : Set (Ix → Lie N)} (hS : SliceNhd S 0)
    (h : ∀ A ∈ S, F' A = F fun i => -A (σ i)) {m : ℕ} (e : Fin m → Ix) (Y : Fin m → Lie N) :
    dD F' 0 (List.ofFn fun i => (σ (e i), Y i)) = (-1) ^ m * dD F 0 (List.ofFn fun i => (e i, Y i)) := by
  rw [dD_congr hS h, YMFlow.Lib.Taylor.dD_ofFn, YMFlow.Lib.Taylor.dD_ofFn]
  have e1 : sliceX (fun A : Ix → Lie N => F fun i => -A (σ i)) 0 (fun i => atI (σ (e i)) (Y i)) =
      fun y => sliceX F 0 (fun i => atI (e i) (Y i)) (-y) := by
    funext y
    refine congrArg F (funext fun k => ?_)
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    by_cases q : k = e i
    · rw [q, atI, atI, Pi.single_eq_same, Pi.single_eq_same]
    · rw [atI, atI, Pi.single_eq_of_ne q, Pi.single_eq_of_ne fun q' => q (hσ q')]
  rw [e1]
  have e2 : (fun y => sliceX F 0 (fun i => atI (e i) (Y i)) (-y)) =
      sliceX F 0 (fun i => atI (e i) (Y i)) ∘ (ContinuousLinearEquiv.neg ℝ : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) := rfl
  have e4 := (ContinuousLinearEquiv.neg ℝ : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)).iteratedFDerivWithin_comp_right
    (sliceX F 0 fun i => atI (e i) (Y i)) uniqueDiffOn_univ (x := 0) (Set.mem_univ _) m
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e4
  rw [e2, e4, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  have e3 : (fun i => ((ContinuousLinearEquiv.neg ℝ : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (YMFlow.Lib.Misc.ev m i)) =
      fun i => (-1 : ℝ) • YMFlow.Lib.Misc.ev m i := funext fun i => (neg_one_smul ℝ _).symm
  rw [e3, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem dD_neg_fun (F : (Ix → Lie N) → ℝ) {m : ℕ} (e : Fin m → Ix) (Y : Fin m → Lie N) :
    dD (fun A => -F A) 0 (List.ofFn fun i => (e i, Y i)) = -dD F 0 (List.ofFn fun i => (e i, Y i)) := by
  rw [YMFlow.Lib.Taylor.dD_ofFn, YMFlow.Lib.Taylor.dD_ofFn]
  have e1 : sliceX (fun A => -F A) 0 (fun i => atI (e i) (Y i)) = -sliceX F 0 fun i => atI (e i) (Y i) := rfl
  rw [e1, iteratedFDeriv_neg_apply]
  rfl

theorem tT_const_mul (a : ℝ) (f : ℝ → ℝ) : (tT fun t => a * f t) = a • tT f := T3.ext fun n => by
  rw [tT_apply, YMFlow.Lib.Taylor.taylorCoeff_const_mul]; rfl

omit [DecidableEq Ix] in
theorem sliceNhd_univ : SliceNhd (Set.univ : Set (Ix → Lie N)) 0 := fun _ _ => Eventually.of_forall fun _ => trivial

variable {P : Type}

/-- **The derivatives of an action of finite range under the inversion**, for a space of links. -/
theorem FRG.inv {X : Lie N} {dF : SiteData Ix} {K : P → Finset Ix} {T : P → ℝ → (Ix → Lie N) → ℝ} {τ : ℝ} {sh : Pt ℤ → P → P}
    (h : FRG X dF K T τ sh) (hF : SInv dF) (hs : ∀ i, dF.invSign i = -1) {ι : P → P} (hι : Function.Involutive ι)
    (hT : ∀ p t, |t| < τ → ∃ S : Set (Ix → Lie N), SliceNhd S 0 ∧ ∀ A ∈ S, T (ι p) t A = T p t fun i => -A (dF.inv i)) (m : ℕ) :
    InvOk dF fun cfg : Fin m → Ix × LieIdx N => tT (PhG T (List.ofFn cfg)) := fun s α => by
  have hm : ∏ r, dF.invSign (s r) = (-1) ^ m := by simp [hs]
  rw [hm, ← tT_const_mul]
  refine tT_congr (h.ev_lt.mono fun t ht => ?_)
  unfold PhG
  simp only [map_dL_ofFn]
  rw [← hι.toPerm.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  obtain ⟨S, hS, hA⟩ := hT p t ht
  exact dD_neg_comp hF.bij.injective hS hA s _

end Der

/-! ## Local actions -/

section Local

variable {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj)

/-- **The derivatives of a local action under the inversion**, every order `≥ 1`. -/
theorem inv_PhL (X : Lie N) (m : ℕ) : InvOk linkSites fun cfg : Fin (m + 1) → FLab N => tT (PhL W.toLocalTerms X (List.ofFn cfg)) :=
    fun s α => by
  classical
  have hm : ∏ r, linkSites.invSign (s r) = (-1) ^ (m + 1) := by simp [linkSites]
  rw [hm, ← tT_const_mul]
  refine congrArg tT (funext fun t => ?_)
  have e : ∀ (s : Fin (m + 1) → Link ℤ), PhL W.toLocalTerms X (List.ofFn fun r => (s r, α r)) t =
      dD (fun A => W.toLocalTerms.diff (magField X t) (transField X t A)) 0 (List.ofFn fun r => (s r, lieBasis N (α r))) := fun s => by
    rw [← map_dL_ofFn]
    refine ((exchange W.toLocalTerms X t _ 0).2 ?_).symm
    rw [ne_eq, List.map_eq_nil_iff, List.ofFn_eq_nil_iff]; omega
  rw [e, e]
  refine (dD_congr_supp (G := fun A => W.toLocalTerms.diff (magField X t) (transField X t fun i => -A (linkSites.inv i))) _ fun A hA => ?_).trans
    (dD_neg_comp (F := fun A => W.toLocalTerms.diff (magField X t) (transField X t A)) sInv_link.bij.injective sliceNhd_univ
      (fun A _ => rfl) s _)
  exact (YMFlow.Lib.Misc.diff_invA W X t (S := (List.map Prod.fst (List.ofFn fun r => (linkSites.inv (s r), lieBasis N (α r)))).toFinset)
    fun e he => hA e fun q => he (List.mem_toFinset.2 q)).symm

/-- The derivatives of a local action of the fine field on the joint space under the inversion. -/
theorem inv_emb (X : Lie N) (b m : ℕ) : InvOk (jointLinkSites b)
    fun cfg : Fin (m + 1) → JLab N => tT (emb (PhL W.toLocalTerms (fineX b X)) (List.ofFn cfg)) := by
  simp only [tT_emb]
  exact (inv_PhL W (fineX b X) m).ext (sInv_jointLink b) Sum.inl_injective (fun _ => rfl) fun _ => rfl

end Local

/-! ## The coupling -/

section Coupling

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem magField_flip (Y : Lie N) (t : ℝ) (e : Link ℤ) : magField Y t (flipLink e) = (magField Y t e)⁻¹ := by
  have := congrFun (YMFlow.Lib.Resolvent.pull_magField Y t) e
  rw [YMFlow.Lib.Resolvent.invSym_pull] at this
  rw [← this, inv_inv]

/-- The transported field of `A^ι`. -/
theorem transField_invA (Y : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    transField Y t (invA A) e = (transField Y t A (flipLink e))⁻¹ := by
  rw [← YMFlow.Lib.Misc.pull_transField, YMFlow.Lib.Resolvent.invSym_pull]

/-- The size of the coordinates of `A^ι`. -/
theorem absSU_trA_invA (Y : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    absSU (expSU (trA Y t (invA A) e)) = absSU (expSU (trA Y t A (flipLink e))) := by
  have h : ∀ (B : Field ℤ (Lie N)) (f : Link ℤ), expSU (trA Y t B f) = transField Y t B f * (magField Y t f)⁻¹ := fun B f => by
    rw [YMFlow.Lib.Taylor.transField_eq]; simp only [expMul, mul_inv_cancel_right]
  have e1 : expSU (trA Y t (invA A) e) =
      (magField Y t (flipLink e))⁻¹ * (expSU (trA Y t A (flipLink e)))⁻¹ * (magField Y t (flipLink e))⁻¹⁻¹ := by
    rw [h, h, transField_invA, magField_flip]
    group
  rw [e1, YMFlow.Lib.Resolvent.absSU_conj, YMFlow.Lib.Resolvent.absSU_inv]

/-- The plaquettes of a transported field with small coordinates. -/
theorem absSU_hol_transField {Y : Lie N} {t : ℝ} (ht : absSU (expSU (t • Y)) ≤ K.δ₀ / 2) {B : Field ℤ (Lie N)}
    (hB : ∀ e, absSU (expSU (trA Y t B e)) ≤ K.δ₀ / 8) (p : Plaq ℤ) : absSU (hol (transField Y t B) p) ≤ K.δ₀ := by
  have hN := YMFlow.Lib.Misc.K_N_pos K
  have hd := K.δ₀_pos
  refine (absSU_hol_pert hN _ (magField Y t) (a := K.δ₀ / 8) (fun e => ?_) p).trans ?_
  · rw [YMFlow.Lib.Taylor.transField_eq]
    simp only [expMul, mul_inv_cancel_right]
    exact hB e
  · have := YMFlow.Lib.Misc.hol_magA_le hN Y t 0 (K.δ₀ / 2) (by positivity) ht p
    rw [← YMFlow.Lib.Misc.magField_eq] at this
    linarith

/-- **The coarse field under the inversion**, near `U^{(t)}`. -/
theorem coarseQ_inv {Y : Lie N} {t : ℝ} (ht : absSU (expSU (t • Y)) ≤ K.δ₀ / 2) {f : Link ℤ} {B : Field ℤ (Lie N)}
    (hB : FlB K Y t (flipLink f) B) (hB' : FlB K Y t f (invA B)) :
    coarseQ K (transField Y t (invA B)) f = (coarseQ K (transField Y t B) (flipLink f))⁻¹ := by
  classical
  have hN := YMFlow.Lib.Misc.K_N_pos K
  have hd := K.δ₀_pos
  have ff := YMFlow.Lib.Resolvent.linkInv_linkInv
  let B' : Field ℤ (Lie N) := fun e => if e ∈ ballF K (flipLink f) ∨ flipLink e ∈ ballF K f then B e else 0
  have e1 : ∀ e ∈ ballF K (flipLink f), transField Y t B e = transField Y t B' e := fun e he => by
    have : B' e = B e := if_pos (.inl he)
    simp only [transField, this]
  have e2 : ∀ e ∈ ballF K f, transField Y t (invA B) e = transField Y t (invA B') e := fun e he => by
    have : B' (flipLink e) = B (flipLink e) := if_pos (.inr (by rwa [ff]))
    rw [transField_invA, transField_invA]
    simp only [transField, this]
  have hs : ∀ e, absSU (expSU (trA Y t B' e)) ≤ K.δ₀ / 8 := fun e => by
    by_cases he : e ∈ ballF K (flipLink f) ∨ flipLink e ∈ ballF K f
    · have : trA Y t B' e = trA Y t B e := by simp only [trA, B', if_pos he]
      rw [this]
      rcases he with he | he
      · exact hB e he
      · have := hB' _ he
        rwa [absSU_trA_invA, ff] at this
    · have : trA Y t B' e = 0 := by simp only [trA, B', if_neg he, YMFlow.Lib.Misc.matAct_zero]
      rw [this, YMFlow.Lib.SUChart.expSU_zero', YMFlow.Lib.SUChart.absSU_one' hN]; positivity
  have hs' : ∀ e, absSU (expSU (trA Y t (invA B') e)) ≤ K.δ₀ / 8 := fun e => by rw [absSU_trA_invA]; exact hs _
  have e3 : YMFlow.Lib.Torus.invB K.b f.2 (translate (coarseZ K.b (flipLink f).1) (transField Y t B')) =
      translate (coarseZ K.b f.1) (transField Y t (invA B')) := by
    funext e
    rw [YMFlow.Lib.Torus.invB, YMFlow.Lib.Torus.invSym_pull]
    show (transField Y t B' (_, e.2))⁻¹ = transField Y t (invA B') (e.1 + coarseZ K.b f.1, e.2)
    rw [transField_invA]
    congr 3
    funext k
    simp only [flipLink, coarseZ, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [coarseQ_congr K e1, coarseQ_congr K e2]
  show K.q f.2 _ = (K.q f.2 _)⁻¹
  rw [← e3, YMFlow.Lib.Torus.q_inv K _ f.2 (fun p => ?_) fun p => ?_]
  · rw [YMFlow.Lib.OneStep.hol_translate]; exact absSU_hol_transField K ht hs _
  · rw [e3, YMFlow.Lib.OneStep.hol_translate]; exact absSU_hol_transField K ht hs' _

/-- **The coupling under the inversion**, with `CpTau.fl` at `t` only. -/
theorem cpT_linkInv (f : Link ℤ) {t : ℝ} (hfl : absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) :
    ∃ S : Set (JLink → Lie N), SliceNhd S 0 ∧ ∀ A ∈ S, cpT K X (flipLink f) t A =
      cpT K X f t fun i => -A ((jointLinkSites K.b).inv i) := by
  let L : (JLink → Lie N) → JLink → Lie N := fun A i => -A ((jointLinkSites K.b).inv i)
  have hL : ∀ {m : ℕ} (F : Fin m → JLink → Lie N) (y : Fin m → ℝ), L (0 + ∑ i, y i • F i) = 0 + ∑ i, y i • L (F i) := by
    intro m F y
    funext i
    simp only [L, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, smul_neg, Finset.sum_neg_distrib]
  refine ⟨{A | FlB K (fineX K.b X) t (flipLink f) (jFine A) ∧ FlB K (fineX K.b X) t f (jFine (L A))}, fun m F => ?_, fun A hA => ?_⟩
  · filter_upwards [sliceNhd_flB K X t (flipLink f) m F, sliceNhd_flB K X t f m fun i => L (F i)] with y h1 h2
    refine ⟨h1, ?_⟩
    show FlB K _ t f (jFine (L _))
    rw [hL]; exact h2
  · have j1 : jFine (L A) = invA (jFine A) := rfl
    have j2 : jCoarse (L A) = invA (jCoarse A) := rfl
    have hA2 : FlB K (fineX K.b X) t f (invA (jFine A)) := j1 ▸ hA.2
    have h1 : transField X t (jCoarse (L A)) f = (transField X t (jCoarse A) (flipLink f))⁻¹ := by rw [j2, transField_invA]
    have h2 : coarseQ K (transField (fineX K.b X) t (jFine (L A))) f =
        (coarseQ K (transField (fineX K.b X) t (jFine A)) (flipLink f))⁻¹ := by rw [j1]; exact coarseQ_inv K hfl hA.1 hA2
    show cpT K X (flipLink f) t A = cpT K X f t (L A)
    unfold cpT
    rw [h1, h2]
    set V := transField X t (jCoarse A) (flipLink f)
    set W := coarseQ K (transField (fineX K.b X) t (jFine A)) (flipLink f)
    have e : V⁻¹ * W⁻¹⁻¹ = V⁻¹ * (V * W⁻¹)⁻¹ * V⁻¹⁻¹ := by group
    rw [e, YMFlow.Lib.Haar.rho_conj_inv]

end Coupling

/-! ## The vertices of `Φ` on the joint space -/

section Phi

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)

/-- The vertices of `Φ` on the joint space as the sum of those of the fine action and of the coupling. -/
theorem jointPhiVert_split {τ : ℝ} (hτ : 0 < τ) (hfl : ∀ t, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) {m : ℕ}
    (cfg : Fin (m + 1) → JLab N) : T3.mk (jointPhiVert K W0 X cfg) =
      tT (emb (PhL W0.toLocalTerms (fineX K.b X)) (List.ofFn cfg)) + tT (PhG (cpT0 K X) (List.ofFn cfg)) := by
  have hF := frg_cp K X hτ hfl
  have c2 : ContDiffAt ℝ 2 (PhG (cpT0 K X) (List.ofFn cfg)) 0 := by rw [List.ofFn_succ]; exact hF.cd _ _
  rw [← tT_add (emb_cd _ _ cfg) c2]
  exact tT_congr (hF.ev_lt.mono fun t ht => phi_joint_fl K X W0 hτ hfl ht cfg)

/-- **The vertices of `Φ` on the joint space under the inversion**, every order `≥ 1`. -/
theorem inv_jointPhiVert (m : ℕ) : InvOk (jointLinkSites K.b) fun cfg : Fin (m + 1) → JLab N => T3.mk (jointPhiVert K W0 X cfg) := by
  obtain ⟨τ, hτ, hfl⟩ := exists_fl K X
  simp only [jointPhiVert_split K X W0 hτ hfl]
  refine (inv_emb W0 X K.b m).add ((frg_cp K X hτ hfl).inv (sInv_jointLink K.b) (fun _ => rfl) (ι := flipLink)
    YMFlow.Lib.Resolvent.linkInv_linkInv (fun f t ht => ?_) (m + 1))
  obtain ⟨S, hS, h⟩ := cpT_linkInv K X f (hfl t ht)
  refine ⟨S, hS, fun A hA => ?_⟩
  have h0 := h 0 (zero_mem_of_sliceNhd hS)
  unfold cpT0
  rw [h A hA, h0]
  simp only [Pi.zero_apply, neg_zero]
  rfl

end Phi

/-! ## The Haar densities and the vertices of `𝒲` -/

section Haar

variable (H : HaarChart N) (X : Lie N)

/-- The frame of the inverted link. -/
theorem Upsilon_flip (t : ℝ) (k : Link ℤ) (Y : Lie N) : matActLin (Upsilon X t (ptR (flipLink k).1) (midpt (flipLink k))) Y =
    adSU (magField X t k)⁻¹ (matActLin (Upsilon X t (ptR k.1) (midpt k)) Y) := by
  show matAct _ Y = adSU _ (matAct _ Y)
  rw [← YMFlow.Lib.Misc.Ex_psiL_Upsilon X t k, YMFlow.Lib.SUChart.matAct_mul, ← YMFlow.Lib.SUChart.adSU_expSU_eq,
    ← YMFlow.Lib.Misc.magField_th1, ← YMFlow.Lib.SUChart.adSU_mul, inv_mul_cancel, YMFlow.Lib.SUChart.adSU_one]

/-- The Haar density at the inverted link. -/
theorem hL_flip (k : Link ℤ) (t : ℝ) : ∀ᶠ Y in 𝓝 (0 : Lie N), hL H X (flipLink k) t Y = hL H X k t (-Y) := by
  filter_upwards [(tendsto_matActL (Upsilon X t (ptR k.1) (midpt k))).eventually (Metric.ball_mem_nhds 0 H.r_pos)] with Y hY
  unfold hL
  rw [Upsilon_flip, logUps_ad H _ hY, map_neg, logUpsilonNeg_neg H hY]

variable {c₁ : ℝ} {Cj₁ : ℕ → ℝ}

/-- The vertices of `𝒲` on the joint space as the sum of those of the fine action and of the Haar densities. -/
theorem jointWVert_split {ε : ℝ} (K : Construction N ε) (W1 : LocalAction N c₁ Cj₁) {m : ℕ} (cfg : Fin (m + 1) → JLab N) :
    T3.mk (jointWVert K W1 H X cfg) = tT (emb (PhL W1.toLocalTerms (fineX K.b X)) (List.ofFn cfg)) +
        tT (PhG (fun e t (A : JLink → Lie N) => hL H (fineX K.b X) e t (A (.inl e))) (List.ofFn cfg)) +
          tT (PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) (List.ofFn cfg)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hF := frg_haar_fine H X hb
  have hC := frg_haar_coarse H X hb
  have hl : List.ofFn cfg ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; omega
  have c1 := emb_cd W1.toLocalTerms (fineX K.b X) cfg
  have c2 : ContDiffAt ℝ 2 (PhG (fun e t (A : JLink → Lie N) => hL H (fineX K.b X) e t (A (.inl e))) (List.ofFn cfg)) 0 := by
    rw [List.ofFn_succ]; exact hF.cd _ _
  have c3 : ContDiffAt ℝ 2 (PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) (List.ofFn cfg)) 0 := by
    rw [List.ofFn_succ]; exact hC.cd _ _
  rw [← tT_add c1 c2, ← tT_add (c1.add c2) c3]
  refine tT_congr (hF.ev_lt.mono fun t ht => ?_)
  obtain ⟨f1, f2⟩ := hF.dD_total ht (List.ofFn cfg)
  obtain ⟨g1, g2⟩ := hC.dD_total ht (List.ofFn cfg)
  have e1 := labDeriv_eq (fun A : JLink → Lie N => W1.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) +
    (∑' e, hL H (fineX K.b X) e t (A (.inl e))) + ∑' e, hL H X e t (A (.inr e))) cfg
  refine e1.trans ?_
  rw [dD_add (SmL_add (SmL_fineDiff _ _ t _ _) f1) g1, dD_add (SmL_fineDiff _ _ t _ _) f1, dD_fineDiff _ _ t hl, f2 hl, g2 hl]

/-- Two functions of one coordinate which agree near `0` up to the sign of the argument. -/
theorem slice_flip {Ix : Type} [DecidableEq Ix] (k : Ix) {h h' : Lie N → ℝ} (e : ∀ᶠ Y in 𝓝 (0 : Lie N), h' Y = h (-Y)) :
    ∃ S : Set (Ix → Lie N), SliceNhd S 0 ∧ ∀ A ∈ S, h' (A k) = h (-A k) :=
  ⟨{A | h' (A k) = h (-A k)}, sliceNhd_coord (p := fun Y => h' Y = h (-Y)) k e, fun _ hA => hA⟩

/-- The Haar density at the inverted link, as a function of one coordinate `k` of the joint space. -/
theorem hL_slice (Z : Lie N) (e : Link ℤ) (t : ℝ) (k : JLink) : ∃ S : Set (JLink → Lie N), SliceNhd S 0 ∧ ∀ A ∈ S,
    hL H Z (flipLink e) t (A k) = hL H Z e t (-A k) := by
  have h := slice_flip (Ix := JLink) k (h := hL H Z e t) (h' := hL H Z (flipLink e) t) (hL_flip H Z e t)
  exact h

/-- The derivatives of the Haar densities of the fine links under the inversion. -/
theorem inv_haar_fine {b : ℕ} (hb : 0 < b) (m : ℕ) : InvOk (jointLinkSites b) fun cfg : Fin m → JLab N =>
    tT (PhG (fun e t (A : JLink → Lie N) => hL H (fineX b X) e t (A (.inl e))) (List.ofFn cfg)) :=
  (frg_haar_fine H X hb).inv (sInv_jointLink b) (fun _ => rfl) (ι := flipLink) YMFlow.Lib.Resolvent.linkInv_linkInv
    (fun e t _ => hL_slice H (fineX b X) e t (.inl (flipLink e))) m

/-- The derivatives of the Haar densities of the coarse links under the inversion. -/
theorem inv_haar_coarse {b : ℕ} (hb : 0 < b) (m : ℕ) : InvOk (jointLinkSites b) fun cfg : Fin m → JLab N =>
    tT (PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) (List.ofFn cfg)) :=
  (frg_haar_coarse H X hb).inv (sInv_jointLink b) (fun _ => rfl) (ι := flipLink) YMFlow.Lib.Resolvent.linkInv_linkInv
    (fun e t _ => hL_slice H X e t (.inr (flipLink e))) m

/-- **The vertices of `𝒲` on the joint space under the inversion**, every order `≥ 1`. -/
theorem inv_jointWVert {ε : ℝ} (K : Construction N ε) (W1 : LocalAction N c₁ Cj₁) (m : ℕ) :
    InvOk (jointLinkSites K.b) fun cfg : Fin (m + 1) → JLab N => T3.mk (jointWVert K W1 H X cfg) := by
  simp only [jointWVert_split H X K W1]
  exact ((inv_emb W1 X K.b m).add (inv_haar_fine H X (YMFlow.Lib.Misc.K_b_pos K) (m + 1))).add
    (inv_haar_coarse H X (YMFlow.Lib.Misc.K_b_pos K) (m + 1))

end Haar

/-! ## The gauge vector fields -/

section Gauge

open scoped Matrix.Norms.Frobenius

theorem EL_neg (A : Lie N) : EL (-A) * EL A = 1 ∧ EL A * EL (-A) = 1 := by
  rw [YMFlow.Lib.Taylor.EL_eq, YMFlow.Lib.Taylor.EL_eq, YMFlow.Lib.SUChart.expSU_neg, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
    inv_mul_cancel, mul_inv_cancel]
  exact ⟨rfl, rfl⟩

/-- The vector fields at the inverse group element: the curve `e^{-sZ₂}e^{-A}e^{sZ₁}` is the inverse of `e^{-sZ₁}e^Ae^{sZ₂}`. -/
theorem ww_neg (Z : Lie N × Lie N) : ∀ᶠ A in 𝓝 (0 : Lie N), ww (Z.2, Z.1) (-A) = -ww Z A := by
  have hn : Tendsto (fun A : Lie N => -A) (𝓝 0) (𝓝 0) := by have := (continuous_neg (G := Lie N)).tendsto 0; rwa [neg_zero] at this
  filter_upwards [YMFlow.Lib.Taylor.eventually_good, hn.eventually YMFlow.Lib.Taylor.eventually_good] with A h1 h2
  have hE : ∀ B : Lie N, HasFDerivAt EL (fderiv ℝ EL B) B := fun B =>
    ((YMFlow.Lib.Taylor.contDiff_EL (n := 1)).differentiable one_ne_zero B).hasFDerivAt
  obtain ⟨m1, m2⟩ := EL_neg A
  have d1 : HasFDerivAt (fun B : Lie N => EL (-B)) ((fderiv ℝ EL (-A)).comp (-ContinuousLinearMap.id ℝ (Lie N))) A :=
    (hE (-A)).comp A (hasFDerivAt_id A).neg
  have d2 := (d1.mul' (hE A)).unique ((hasFDerivAt_const (1 : YMFlow.Lib.SUChart.Mat N) A).congr_of_eventuallyEq
    (Eventually.of_forall fun B => (EL_neg B).1))
  have d3 := congrArg (fun L : Lie N →L[ℝ] YMFlow.Lib.SUChart.Mat N => L (ww Z A)) d2
  have d4 : EL (-A) * fderiv ℝ EL A (ww Z A) + fderiv ℝ EL (-A) (-ww Z A) * EL A = 0 := d3
  rw [h1.dE_ww, YMFlow.Lib.Taylor.rhoZ_apply] at d4
  have e : fderiv ℝ EL (-A) (-ww Z A) = rhoZ (Z.2, Z.1) (EL (-A)) := by
    rw [YMFlow.Lib.Taylor.rhoZ_apply]
    calc fderiv ℝ EL (-A) (-ww Z A) = fderiv ℝ EL (-A) (-ww Z A) * EL A * EL (-A) := by rw [mul_assoc, m2, mul_one]
      _ = -(EL (-A) * (-Z.1.mat * EL A + EL A * Z.2.mat)) * EL (-A) := by rw [eq_neg_of_add_eq_zero_right d4]
      _ = EL (-A) * Z.1.mat * (EL A * EL (-A)) - EL (-A) * EL A * Z.2.mat * EL (-A) := by noncomm_ring
      _ = _ := by rw [m1, m2]; noncomm_ring
  rw [← h2.dE_ww] at e
  rw [← h2.inj (ww (Z.2, Z.1) (-A)), ← e, h2.inj]

theorem single_neg_neg (x y : Pt ℤ) (Z : Lie N) : (Pi.single (-x) Z : Pt ℤ → Lie N) (-y) = (Pi.single x Z : Pt ℤ → Lie N) y := by
  simp only [Pi.single_apply, neg_inj]

/-- **`𝒟` at the inverted link.** -/
theorem vL_flip (X : Lie N) (k : Link ℤ) (x : Pt ℤ) (β : LieIdx N) (t : ℝ) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), vL X (flipLink k) (-x, β) t Y = -vL X k (x, β) t (-Y) := by
  set Z := gZ X t k x (lieBasis N β) with hZ
  have T := tendsto_matActL (Upsilon X t (ptR k.1) (midpt k))
  filter_upwards [T.eventually (ww_ad (magField X t k)⁻¹ (Z.2, Z.1)), T.eventually (ww_neg (Z.2, Z.1))] with Y h1 h2
  have e1 : gZ X t (flipLink k) (-x) (lieBasis N β) = (adSU (magField X t k)⁻¹ Z.2, adSU (magField X t k)⁻¹ Z.1) := by
    have f1 : (flipLink k).1 = -k.tgt := by simp only [flipLink, Link.tgt]; abel
    have f2 : (flipLink k).tgt = -k.1 := by simp only [flipLink, Link.tgt]; abel
    rw [hZ]
    unfold gZ
    rw [f1, f2, single_neg_neg, single_neg_neg, magField_flip, ← YMFlow.Lib.SUChart.adSU_mul, inv_mul_cancel, YMFlow.Lib.SUChart.adSU_one]
  have e2 : ∀ B : Lie N, matActLin (Upsilon X t (midpt (flipLink k)) (ptR (flipLink k).1)) (adSU (magField X t k)⁻¹ B) =
      matActLin (Upsilon X t (midpt k) (ptR k.1)) B := fun B => by
    have u : ∀ (x y : Dir → ℝ) (C : Lie N), matActLin (Upsilon X t x y) (matActLin (Upsilon X t y x) C) = C := fun x y C => by
      show matAct _ (matAct _ C) = C
      rw [← YMFlow.Lib.SUChart.matAct_mul, YMFlow.Lib.SUChart.Upsilon_eq_Ex, YMFlow.Lib.SUChart.Upsilon_eq_Ex, ← YMFlow.Lib.SUChart.Ex_add]
      have : (1 / 2 : ℝ) * (x 0 + y 0) * (y 1 - x 1) * t + 1 / 2 * (y 0 + x 0) * (x 1 - y 1) * t = 0 := by ring
      rw [this, YMFlow.Lib.SUChart.Ex_zero, YMFlow.Lib.SUChart.matAct_one]
    conv_lhs => rw [← u (ptR k.1) (midpt k) B]
    rw [← Upsilon_flip, u]
  show matActLin _ (ww (gZ X t (flipLink k) (-x) (lieBasis N β)) (matActLin _ Y)) = -matActLin _ (ww Z (matActLin _ (-Y)))
  rw [e1, Upsilon_flip, h1, e2, map_neg, ← map_neg]
  congr 1
  rw [h2, neg_neg]

variable {b : ℕ} (hb : 0 < b) (X : Lie N)

include hb

theorem coP_neg {x : Pt ℤ} (h : CoP b x) : CoP b (-x) ∧ YMFlow.Lib.Misc.cellOf b (-x) = -YMFlow.Lib.Misc.cellOf b x := by
  have e : -x = coarseZ b (-YMFlow.Lib.Misc.cellOf b x) := by
    conv_lhs => rw [← (h : coarseZ b (YMFlow.Lib.Misc.cellOf b x) = x)]
    funext k; simp only [coarseZ, Pi.neg_apply, mul_neg]
  rw [e]
  exact ⟨coP_coarse hb _, dvZ_coarse hb _⟩

/-- **`𝒟` on the joint space at the inverted link.** -/
theorem vJ_flip (k : JLink) (x : Pt ℤ) (β : LieIdx N) (t : ℝ) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), vJ b X ((jointLinkSites b).inv k) (-x, β) t Y = -vJ b X k (x, β) t (-Y) := by
  cases k with
  | inl k => exact vL_flip (fineX b X) k x β t
  | inr k =>
    show ∀ᶠ Y in 𝓝 (0 : Lie N), (if CoP b (-x) then vL X (flipLink k) (YMFlow.Lib.Misc.cellOf b (-x), β) t else fun _ => 0) Y =
      -(if CoP b x then vL X k (YMFlow.Lib.Misc.cellOf b x, β) t else fun _ => 0) (-Y)
    by_cases h : CoP b x
    · obtain ⟨h1, h2⟩ := coP_neg hb h
      simp only [if_pos h, if_pos h1, h2]
      exact vL_flip X k _ β t
    · have h1 : ¬CoP b (-x) := fun q => h (by have := (coP_neg hb q).1; rwa [neg_neg] at this)
      simp only [if_neg h, if_neg h1, neg_zero]
      exact Eventually.of_forall fun _ => trivial

/-- The derivatives of `𝒟` on the joint space under the inversion. -/
theorem inv_vDl {l : ℕ} (s : Fin l → JLink) (α : Fin l → LieIdx N) (k : JLink) (a : LieIdx N) (x : Pt ℤ) (β : LieIdx N) (t : ℝ) :
    vDl (vJ b X) (List.ofFn fun r => ((jointLinkSites b).inv (s r), α r)) ((jointLinkSites b).inv k, a) (-x, β) t =
      (-1) ^ (l + 1) * vDl (vJ b X) (List.ofFn fun r => (s r, α r)) (k, a) (x, β) t := by
  unfold vDl
  simp only [map_dL_ofFn]
  rw [dD_neg_comp (F := fun A : JLink → Lie N => -inner ℝ (lieBasis N a) (vJ b X k (x, β) t (A k))) (sInv_jointLink b).bij.injective
    (sliceNhd_coord ((jointLinkSites b).inv k) (vJ_flip hb X k x β t)) (fun A hA => ?_) s _, dD_neg_fun, pow_succ]
  · ring
  · have hA' : vJ b X ((jointLinkSites b).inv k) (-x, β) t (A ((jointLinkSites b).inv k)) = _ := hA
    rw [hA', inner_neg_right]

/-- **The derivatives of `𝒟` on the joint space under the inversion**, every order. -/
theorem inv_jointDVert (l : ℕ) : InvOk (jointSiteSites b) fun cfg : Fin (l + 2) → JSlot N => T3.mk (jointDVert b X cfg) := by
  intro s α
  have hv : ∀ (k : JLink) (x : Pt ℤ) (s' : Fin l → JLink) (α : Fin (l + 2) → LieIdx N),
      T3.mk (jointDVert b X fun r => (mkS k x s' r, α r)) =
        tT (vDl (vJ b X) (List.ofFn fun r => (s' r, α r.succ.succ)) (k, α 0) (x, α 1)) := fun k x s' α => by
    rw [← tT_jointDker hb X]
    exact congrArg T3.mk (dSlots_mk (fun k φ (is : Fin l → JLab N) n => jointDker b X is n k.1 φ.1 k.2 φ.2) k x s' α)
  have hi : ∀ (k : JLink) (x : Pt ℤ) (s' : Fin l → JLink), (fun r => (jointSiteSites b).inv (mkS k x s' r)) =
      mkS ((jointLinkSites b).inv k) (-x) fun r => (jointLinkSites b).inv (s' r) := fun k x s' =>
    funext fun r => Fin.cases rfl (fun r => Fin.cases rfl (fun _ => rfl) r) r
  have off : ∀ (s : Fin (l + 2) → JSite), (∀ {R : Type} [Zero R] (D : JLab N → GLab N → (Fin l → JLab N) → R)
      (α : Fin (l + 2) → LieIdx N), dSlots D (fun r => (s r, α r)) = 0) → T3.mk (jointDVert b X fun r => (s r, α r)) = 0 :=
    fun s q => q (R := Fin 3 → ℝ) (fun k φ (is : Fin l → JLab N) n => jointDker b X is n k.1 φ.1 k.2 φ.2) α
  obtain ⟨k, x, s', rfl⟩ | q := dSlots_cases (N := N) (l := l) s
  · have e1 : (fun r => ((jointSiteSites b).inv (mkS k x s' r), α r)) =
        fun r => (mkS ((jointLinkSites b).inv k) (-x) (fun r => (jointLinkSites b).inv (s' r)) r, α r) := by rw [← hi]
    have e2 : ∏ r, (jointSiteSites b).invSign (mkS k x s' r) = (-1) ^ (l + 1) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp [mkS, jointSiteSites, jointLinkSites, finePtSites, ptSites, pow_succ]
    show T3.mk (jointDVert b X fun r => ((jointSiteSites b).inv (mkS k x s' r), α r)) = _ • T3.mk (jointDVert b X fun r => (mkS k x s' r, α r))
    rw [e1, hv, hv, e2, ← tT_const_mul]
    exact congrArg tT (funext fun t => inv_vDl hb X s' _ k _ x _ t)
  · show T3.mk (jointDVert b X fun r => ((jointSiteSites b).inv (s r), α r)) = _ • T3.mk (jointDVert b X fun r => (s r, α r))
    rw [off s q, smul_zero]
    obtain ⟨k, x, s', hs⟩ | q' := dSlots_cases (N := N) (l := l) fun r => (jointSiteSites b).inv (s r)
    · have e1 : s = mkS ((jointLinkSites b).inv k) (-x) fun r => (jointLinkSites b).inv (s' r) := by
        rw [← hi, ← hs]; exact funext fun r => ((sInv_jointSite b).inv _).symm
      have e2 := q (fun _ _ _ => (1 : ℝ)) α
      rw [e1, dSlots_mk] at e2
      exact absurd e2 one_ne_zero
    · exact off _ q'

end Gauge

end YMFlow.Lib.Ward
