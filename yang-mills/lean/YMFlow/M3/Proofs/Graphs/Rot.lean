module

public import YMFlow.Lib.Ward.RV4

/-!
# x.graphs, stage 6d: the derivatives of a function in rotated coordinates

A function of the fields with smooth slices has multilinear derivatives along finitely many links, although it depends on all of them
(`dD_expand`). If `F' = F ∘ M` for a rotation `M_e` of the colours at every link, near `0`, then the derivatives of `F'` in the basis are
those of `F` multiplied by `M` at each slot (`dD_rot`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow YMFlow.Lib.Ward Filter
open YMFlow.Lib.Taylor (dD SmL sliceX fieldsL atI extK)
open YMFlow.Lib.SUChart (matActLin)
open scoped Topology

variable {N : ℕ} {Ix : Type} [DecidableEq Ix] {F : (Ix → Lie N) → ℝ}

/-- All the slices at `0` along basis vectors are smooth. -/
def SmA (F : (Ix → Lie N) → ℝ) : Prop := ∀ (n m : ℕ) (e : Fin m → Ix) (α : Fin m → LieIdx N),
  ContDiffAt ℝ n (sliceX F 0 fun i => atI (e i) (lieBasis N (α i))) 0

/-- Smooth slices of the order of their length are enough. -/
theorem SmA.of_length (h : ∀ l : List (Ix × LieIdx N), SmL (l.map dL).length F 0 (l.map dL)) : SmA F := fun n m e α => by
  set l : List (Ix × LieIdx N) := List.ofFn fun i => (e i, α i) with hl
  have el : l.map dL = List.ofFn fun i => (e i, lieBasis N (α i)) := by rw [hl, map_dL_ofFn]
  refine (YMFlow.Lib.Taylor.SmL_ofFn F 0 e fun i => lieBasis N (α i)).1 ?_
  rw [← el]
  by_cases h0 : l = []
  · have e1 : sliceX F 0 (fieldsL (l.map dL)) = fun _ => sliceX F 0 (fieldsL (l.map dL)) 0 := funext fun y => by
      have : Subsingleton (Fin (l.map dL).length → ℝ) := by rw [h0]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
      rw [Subsingleton.elim y 0]
    unfold SmL
    rw [e1]
    exact contDiffAt_const
  · have h1 := h (l ++ (List.replicate n l).flatten)
    refine YMFlow.Lib.Taylor.SmL_sub (h1.of_le ?_) fun x hx => by rw [List.map_append]; exact List.mem_append_left _ hx
    have h2 : 1 ≤ l.length := List.length_pos_iff.2 h0
    rw [List.length_map, List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    nlinarith

theorem atI_apply (i : Ix) (Y : Lie N) (k : Ix) : atI i Y k = if k = i then Y else 0 := Pi.single_apply i Y k

theorem locF_smooth (hs : SmA F) (K : Finset Ix) (n : ℕ) : ContDiffAt ℝ n (locF K F) 0 := by
  let E : Fin (Fintype.card (K × LieIdx N)) ≃ K × LieIdx N := (Fintype.equivFin _).symm
  let V : Fin (Fintype.card (K × LieIdx N)) → Ix → Lie N := fun i => atI ((E i).1 : Ix) (lieBasis N (E i).2)
  let L : (K → Lie N) → Fin (Fintype.card (K × LieIdx N)) → ℝ := fun a i => inner ℝ (lieBasis N (E i).2) (a (E i).1)
  have hL : ContDiff ℝ n L := contDiff_pi.2 fun i => contDiff_const.inner ℝ (contDiff_apply ℝ (Lie N) (E i).1)
  have h0 : L 0 = 0 := funext fun i => inner_zero_right _
  have e : locF K F = fun a => sliceX F 0 V (L a) := by
    funext a
    refine congrArg F (funext fun k => ?_)
    rw [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply]
    have e1 : ∑ i, (L a i • V i) k = ∑ p : K × LieIdx N, (inner ℝ (lieBasis N p.2) (a p.1) • atI (p.1 : Ix) (lieBasis N p.2) : Ix → Lie N) k :=
      E.sum_comp fun p : K × LieIdx N => (inner ℝ (lieBasis N p.2) (a p.1) • atI (p.1 : Ix) (lieBasis N p.2) : Ix → Lie N) k
    rw [e1, Fintype.sum_prod_type]
    by_cases hk : k ∈ K
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [extK, dif_pos hk, Pi.smul_apply, atI, Pi.single_eq_same]
        exact ((lieBasis N).sum_repr (a ⟨k, hk⟩)).symm.trans (Finset.sum_congr rfl fun γ _ => by rw [(lieBasis N).repr_apply_apply])
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun γ _ => ?_
        rw [Pi.smul_apply, atI, Pi.single_eq_of_ne fun q => hk' (Subtype.ext q.symm), smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · simp only [extK, dif_neg hk]
      refine (Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun γ _ => ?_).symm
      rw [Pi.smul_apply, atI, Pi.single_eq_of_ne fun q => hk (by rw [q]; exact k'.2), smul_zero]
  have h1 : ContDiffAt ℝ n (sliceX F 0 V) (L 0) := by
    rw [h0]; exact hs n _ (fun i => ((E i).1 : Ix)) fun i => (E i).2
  rw [e]
  exact h1.comp 0 hL.contDiffAt

/-- The restriction of a field to `K`. -/
def resK (K : Finset Ix) (A : Ix → Lie N) : Ix → Lie N := extK K (rsK K A)

theorem resK_of_supp {K : Finset Ix} {A : Ix → Lie N} (h : ∀ i, i ∉ K → A i = 0) : resK K A = A := funext fun i => by
  by_cases q : i ∈ K
  · simp [resK, extK, rsK, q]
  · simp [resK, extK, q, h i q]

/-- **Multilinearity in the basis.** -/
theorem dD_expand (hs : SmA F) {m : ℕ} (e : Fin m → Ix) (M : Fin m → LieEnd N) (α : Fin m → LieIdx N) :
    dD F 0 (List.ofFn fun i => (e i, matActLin (M i) (lieBasis N (α i)))) =
      ∑ β : Fin m → LieIdx N, (∏ i, M i (β i) (α i)) * dD F 0 (List.ofFn fun i => (e i, lieBasis N (β i))) := by
  set K : Finset Ix := Finset.univ.image e with hK
  have h1 : ∀ Y : Fin m → Lie N, dD F 0 (List.ofFn fun i => (e i, Y i)) = dD (fun A => F (resK K A)) 0 (List.ofFn fun i => (e i, Y i)) :=
    fun Y => dD_congr_supp _ fun A hA => by
      rw [resK_of_supp fun i hi => hA i fun q => hi ?_]
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 q
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 ha
      exact Finset.mem_image_of_mem e (Finset.mem_univ r)
  have dep : ∀ A A' : Ix → Lie N, (∀ i ∈ K, A i = A' i) → F (resK K A) = F (resK K A') := fun A A' h =>
    congrArg F (congrArg (extK K) (funext fun k => h k.1 k.2))
  have hl : locF K (fun A => F (resK K A)) = locF K F := funext fun a => by
    refine congrArg F (resK_of_supp fun i hi => ?_)
    simp [extK, hi]
  have hs' : ∀ n : ℕ, ContDiffAt ℝ n (locF K fun A => F (resK K A)) 0 := fun n => by rw [hl]; exact locF_smooth hs K n
  rw [h1, loc_expand dep hs' e M α]
  exact Finset.sum_congr rfl fun β _ => by rw [h1 fun i => lieBasis N (β i)]

/-- **The derivatives in rotated coordinates.** -/
theorem dD_rot {F' : (Ix → Lie N) → ℝ} (hs : SmA F) {M : Ix → LieEnd N} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ A : Ix → Lie N, (∀ i, ‖A i‖ < δ) → F' A = F fun i => matActLin (M i) (A i)) {m : ℕ} (e : Fin m → Ix) (α : Fin m → LieIdx N) :
    dD F' 0 (List.ofFn fun i => (e i, lieBasis N (α i))) =
      ∑ β : Fin m → LieIdx N, (∏ i, M (e i) (β i) (α i)) * dD F 0 (List.ofFn fun i => (e i, lieBasis N (β i))) := by
  rw [← dD_expand hs e (fun i => M (e i)) α, YMFlow.Lib.Taylor.dD_ofFn, YMFlow.Lib.Taylor.dD_ofFn]
  have hev : sliceX F' 0 (fun i => atI (e i) (lieBasis N (α i))) =ᶠ[𝓝 0]
      sliceX F 0 fun i => atI (e i) (matActLin (M (e i)) (lieBasis N (α i))) := by
    have hc : Tendsto (fun y : Fin m → ℝ => ∑ i, |y i| * ‖lieBasis N (α i)‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun y : Fin m → ℝ => ∑ i, |y i| * ‖lieBasis N (α i)‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually (gt_mem_nhds hδ)] with y hy
    refine (h _ fun k => lt_of_le_of_lt ?_ hy).trans (congrArg F (funext fun k => ?_))
    · rw [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      show ‖atI (e i) (lieBasis N (α i)) k‖ ≤ _
      by_cases q : k = e i
      · rw [atI_apply, if_pos q]
      · rw [atI_apply, if_neg q, norm_zero]; exact norm_nonneg _
    · simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      by_cases q : k = e i
      · rw [atI_apply, atI_apply, if_pos q, if_pos q, q]
      · rw [atI_apply, atI_apply, if_neg q, if_neg q, map_zero]
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]

end YMFlow.M3.Proofs.Graphs
