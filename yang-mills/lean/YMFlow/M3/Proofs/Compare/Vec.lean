module

public import YMFlow.M3.Proofs.Compare.Cs
public import YMFlow.M3.Proofs.Compare.Cov

/-!
# l.compare: vectors over the slots

Covariant vectors of polynomial growth (from one-slot vertices, `vv`), kernels as covariant matrices (`cv2_emb`), and the
action of a covariant matrix with exponential decay on such a vector (`vg_av`, `cv1_av`, `av_mm`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- The vector of a one-slot function. -/
abbrev vv (V : (Fin 1 → JSlot N) → T3) : Vx N := fun x => V fun _ => x

theorem vv_eq (V : (Fin 1 → JSlot N) → T3) : (fun s : Fin 1 → JSlot N => vv V (s 0)) = V :=
  funext fun s => congrArg V (funext fun r => by rw [Subsingleton.elim r 0])

theorem cv1_vv {V : (Fin 1 → JSlot N) → T3} (h : VOk X (jointSiteSites b) fun _ : Unit => V) : Cv1 X b (vv V) := by
  unfold Cv1; rw [vv_eq]; exact cv_of_vok h ()

theorem vg_vv (hb : 0 < b) {V : (Fin 1 → JSlot N) → T3} (h : VOk X (jointSiteSites b) fun _ : Unit => V) :
    Vg (wJ b) (vv V) := by
  obtain ⟨C, hC, K, hV⟩ := h.growth (sok_jointSite hb) (finCell_jointSite hb)
  exact ⟨K, C, hC, fun x => hV () (fun _ => x) 0⟩

theorem cv2_emb (hb : 0 < b) {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {j : S → JSite} {j' : S' → JSite}
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (pj : ∀ s, (jointSiteSites b).pos (j s) = dS.pos s) (pj' : ∀ s, (jointSiteSites b).pos (j' s) = dS'.pos s)
    (sj : ∀ u s, (jointSiteSites b).shift u (j s) = j (dS.shift u s))
    (sj' : ∀ u s, (jointSiteSites b).shift u (j' s) = j' (dS'.shift u s)) {F : TKer N S S'}
    (hM : F.CommMagnetic X dS dS') : Cv2 X b (emb j j' F) := by
  have e : (fun s : Fin 2 → JSlot N => emb j j' F (s 0) (s 1)) = kSlots j j' (tl F.lab) :=
    funext fun s => emb_eq_kslots F s
  unfold Cv2; rw [e]
  exact cv_kslots hb hj hj' pj pj' sj sj' hM

/-- A matrix with exponential decay maps the vectors of polynomial growth to vectors of polynomial growth. -/
theorem vg_av (hb : 0 < b) {A : Mx N} {v : Vx N} (hA : ED b A) (hv : Vg (wJ b) v) : Vg (wJ b) (av A v) := by
  have hw := isWt_J (N := N) hb
  obtain ⟨K, C, hC, h⟩ := hv
  have hB : GG (wJ b) (fun _ : Unit => (1 : ℝ)) fun y _ => v y :=
    ⟨K, C, hC, fun y _ => by rw [one_pow, mul_one]; exact h y⟩
  obtain ⟨K', C', hC', h'⟩ := hA.ll.mm_gg hw hw Lib.Resolvent.isWt_unit hB
  exact ⟨K', C', hC', fun x => by have := h' x (); rwa [one_pow, mul_one] at this⟩

theorem sm_row (hb : 0 < b) {A : Mx N} {v : Vx N} (hA : ED b A) (hv : Vg (wJ b) v) (x : JSlot N) :
    Sm fun y => A x y * v y :=
  sm_vd_vg (isWt_J hb) (hA.ll.row (isWt_J hb) x) hv

/-- **Associativity** of the action. -/
theorem av_mm (hb : 0 < b) {A B : Mx N} {v : Vx N} (hA : ED b A) (hB : ED b B) (hv : Vg (wJ b) v) :
    av (mm A B) v = av A (av B v) := by
  funext x
  exact (trip_dlg (isWt_J hb) (isWt_J hb) (hA.ll.row (isWt_J hb) x) hB.ll.1 hv).assoc

/-- The action as a contraction of two vertices. -/
theorem ctr_av (hb : 0 < b) {A : Mx N} {v : Vx N} (hA : ED b A) (hv : Vg (wJ b) v) (cfg : Fin 1 → JSlot N) :
    ctr (m := 1) (n := 0) (fun s : Fin 2 → JSlot N => A (s 1) (s 0)) (fun s : Fin 1 → JSlot N => v (s 0)) cfg =
      av A v (cfg 0) := by
  unfold ctr av
  rw [← (Sm.colours (sm_row hb hA hv (cfg 0))).2]
  rfl

theorem sum_fin2 {I R : Type} [Fintype I] [AddCommMonoid R] (f : (Fin 2 → I) → R) :
    ∑ β, f β = ∑ a, ∑ c, f ![a, c] := by
  rw [← (finTwoArrowEquiv I).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem cv_swap {A : Mx N} (hA : Cv2 X b A) (u : Pt ℤ) (s : Fin 2 → JSite) (α : Fin 2 → LieIdx N) :
    A ((jointSiteSites b).shift u (s 1), α 1) ((jointSiteSites b).shift u (s 0), α 0) =
      ∑ β : Fin 2 → LieIdx N, (∏ r, eM X u ((jointSiteSites b).pos (s r)) (β r) (α r)) * A (s 1, β 1) (s 0, β 0) := by
  have h := hA u ![s 1, s 0] ![α 1, α 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, sum_fin2, sum_fin2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **A covariant matrix maps covariant vectors to covariant vectors.** -/
theorem cv1_av (hb : 0 < b) {A : Mx N} {v : Vx N} (hA : Cv2 X b A) (hAe : ED b A) (hv : Cv1 X b v)
    (hvg : Vg (wJ b) v) : Cv1 X b (av A v) := by
  intro u s α
  have hM : ∀ s a c, ∑ γ, eM X u ((jointSiteSites b).pos s) a γ * eM X u ((jointSiteSites b).pos s) c γ =
      if a = c then 1 else 0 := fun s a c => by
    have := congrFun (congrFun (eM_mul_transpose X u ((jointSiteSites b).pos s)) a) c
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have h := ctr_tr (m := 1) (n := 0) (Equiv.ofBijective _ ((sok_jointSite hb).bij u))
    (M := fun s a c => eM X u ((jointSiteSites b).pos s) a c) hM
    (V := fun s : Fin 2 → JSlot N => A (s 1) (s 0)) (W := fun s : Fin 1 → JSlot N => v (s 0))
    (fun s α => cv_swap hA u s α) (fun s α => hv u s α) s α fun β => (Sm.colours (sm_row hb hAe hvg (s 0, β 0))).1
  simp only [ctr_av hb hAe hvg] at h
  exact h

end YMFlow.M3.Proofs.Compare
