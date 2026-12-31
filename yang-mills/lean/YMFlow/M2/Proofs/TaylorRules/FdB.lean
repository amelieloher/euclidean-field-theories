module

public import YMFlow.M2.Proofs.TaylorRules.Sums
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# x.taylorrules: Faà di Bruno at a point, and multilinear maps of absolutely summable families

* `fdb_at`: `D^n(Ψ ∘ φ)(x)[v] = Σ_c D^{|c|}Ψ(φ x)[(D^{|c_j|}φ(x)[v ∘ c.emb j])_j]` (Mathlib's
  `HasFTaylorSeriesUpToOn.comp` on open sets), for `φ`, `Ψ` of class `C^n` at the points.
* `hasSum_multilinear`: `Σ_{x ∈ Π_j β_j} M(g_j(x_j))_j = M(Σ g_j)_j` for absolutely summable `g_j`.
* `ofpEquiv c`: `(Fin n → α) ≃ Π_j (Fin |c_j| → α)`, `fs ↦ (fs ∘ c.emb j)_j`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow Set

/-- **Faà di Bruno at a point.** -/
theorem fdb_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {φ : E → (Fin m → ℝ)} {Ψ : (Fin m → ℝ) → ℝ} {x : E} (hφ : ContDiffAt ℝ n φ x)
    (hΨ : ContDiffAt ℝ n Ψ (φ x)) (v : Fin n → E) :
    iteratedFDeriv ℝ n (Ψ ∘ φ) x v = ∑ c : OrderedFinpartition n,
      iteratedFDeriv ℝ c.length Ψ (φ x)
        (fun j => iteratedFDeriv ℝ (c.partSize j) φ x (v ∘ c.emb j)) := by
  obtain ⟨t, ht, hxt, hΨt⟩ : ∃ t, IsOpen t ∧ φ x ∈ t ∧ ContDiffOn ℝ n Ψ t := by
    obtain ⟨U, hU, hUc⟩ := hΨ.contDiffOn (m := n) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hVo, hpV, hUc.mono hVU⟩
  obtain ⟨s0, hs0, hxs0, hφs0⟩ : ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n φ s := by
    obtain ⟨U, hU, hUc⟩ := hφ.contDiffOn (m := n) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hVo, hpV, hUc.mono hVU⟩
  set s := s0 ∩ φ ⁻¹' t
  have hs : IsOpen s := hφs0.continuousOn.isOpen_inter_preimage hs0 ht
  have hxs : x ∈ s := ⟨hxs0, hxt⟩
  have hg := hΨt.ftaylorSeriesWithin ht.uniqueDiffOn
  have hf := (hφs0.mono inter_subset_left).ftaylorSeriesWithin hs.uniqueDiffOn
  have hc := hg.comp hf (fun y hy => hy.2)
  have e := hc.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hs.uniqueDiffOn hxs
  rw [iteratedFDerivWithin_of_isOpen _ hs hxs] at e
  rw [← e]
  have hsum : ∀ T : OrderedFinpartition n → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ,
      (∑ c, T c) v = ∑ c, T c v := fun T =>
    map_sum (ContinuousMultilinearMap.applyAddHom (R := ℝ) v) T Finset.univ
  rw [FormalMultilinearSeries.taylorComp, hsum]
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeriesWithin]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [iteratedFDerivWithin_of_isOpen _ ht hxt]
  congr 1
  funext j
  rw [iteratedFDerivWithin_of_isOpen _ hs hxs]

/-- A component of an iterated derivative of a function into `Fin m → ℝ`. -/
theorem iteratedFDeriv_pi_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k : ℕ}
    {φ : E → (Fin m → ℝ)} {x : E} (hφ : ContDiffAt ℝ k φ x) (w : Fin k → E) (i : Fin m) :
    iteratedFDeriv ℝ k φ x w i = iteratedFDeriv ℝ k (fun y => φ y i) x w := by
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).iteratedFDeriv_comp_left
    hφ (i := k) le_rfl
  rw [show (fun y => φ y i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) ∘ φ
    from rfl, this]
  rfl

/-- **Multilinear maps of absolutely summable families.** -/
theorem hasSum_multilinear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    ∀ (L : ℕ) (β : Fin L → Type) (M : ContinuousMultilinearMap ℝ (fun _ : Fin L => V) ℝ)
      (g : ∀ j, β j → V), (∀ j, Summable fun b => ‖g j b‖) →
      HasSum (fun x : (∀ j, β j) => M fun j => g j (x j)) (M fun j => ∑' b, g j b)
  | 0, β, M, g, _ => by
    have : (fun x : (∀ j, β j) => M fun j => g j (x j)) = fun _ => M fun j => ∑' b, g j b := by
      funext x
      congr 1
      funext j
      exact j.elim0
    rw [this]
    have hu : Unique (∀ j : Fin 0, β j) := Pi.uniqueOfIsEmpty _
    simp
  | L + 1, β, M, g, hg => by
    set S' : ∀ i : Fin L, V := fun i => ∑' b, g i.succ b
    have hsum : Summable fun x : (∀ j, β j) => M fun j => g j (x j) := by
      refine Summable.of_norm_bounded ((summable_pi_prod_dep (L + 1) β (fun j b => ‖g j b‖) hg
        (fun _ _ => norm_nonneg _)).mul_left ‖M‖) fun x => ?_
      exact M.le_opNorm _
    have hfib : ∀ b : β 0, HasSum (fun y : (∀ i : Fin L, β i.succ) =>
        M fun j => g j (Fin.consEquiv β (b, y) j)) (M (Fin.cons (g 0 b) S')) := by
      intro b
      have := hasSum_multilinear L (fun i => β i.succ) (M.curryLeft (g 0 b)) (fun i => g i.succ)
        (fun i => hg i.succ)
      convert this using 1
      · funext y
        rw [ContinuousMultilinearMap.curryLeft_apply]
        congr 1
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      · rw [ContinuousMultilinearMap.curryLeft_apply]
    have htot := (Fin.consEquiv β).hasSum_iff.2 hsum.hasSum
    have h1 := htot.prod_fiberwise hfib
    set Λ := M.toContinuousLinearMap (Fin.cons 0 S') 0
    have hΛ : ∀ w, Λ w = M (Fin.cons w S') := by
      intro w
      simp [Λ, ContinuousMultilinearMap.toContinuousLinearMap_apply]
    have h2 : HasSum (fun b => M (Fin.cons (g 0 b) S')) (M (Fin.cons (∑' b, g 0 b) S')) := by
      have := (hg 0).of_norm.hasSum.mapL Λ
      simpa [hΛ] using this
    have e := h1.unique h2
    have e2 : (M fun j => ∑' b, g j b) = M (Fin.cons (∑' b, g 0 b) S') := by
      congr 1
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    rw [e2, ← e]
    exact hsum.hasSum

/-- The blocks of a tuple along an ordered finpartition. -/
def ofpEquiv {n : ℕ} (c : OrderedFinpartition n) (α : Type) :
    (Fin n → α) ≃ ∀ j : Fin c.length, Fin (c.partSize j) → α :=
  (Equiv.arrowCongr c.equivSigma.symm (Equiv.refl α)).trans (Equiv.piCurry fun _ _ => α)

theorem ofpEquiv_apply {n : ℕ} (c : OrderedFinpartition n) (α : Type) (fs : Fin n → α)
    (j : Fin c.length) : ofpEquiv c α fs j = fs ∘ c.emb j := by
  funext l
  rfl

end YMFlow.M2.Proofs.TaylorRules
