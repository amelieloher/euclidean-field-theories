module

public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.RS1
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.M3.Proofs.Compare.Cut

/-!
# l.compare: `𝔟(χ_Rℳ) = 𝔟(ℳ)` (B:722, "`𝔟(ℳ₁)` uses only bounded displacements"; B:732)

The derivative `𝒟_k` of `A ↦ 𝒟(A)` on the joint space has the entry `(e,x)` zero unless `k` is the link `e` and `x` an
end point of `e` (`jointDker_one_local`): `𝒟(A)φ` at `e` depends only on `A_e` and on `φ` at the end points of `e`.
So `𝔟(ℳ)_j = Σ(𝒟_kℳ)_{jk}` reads `ℳ` only at displacements of length at most `1/2`, where `χ_R = 1`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow Filter Topology

variable {N : ℕ}

/-- The end points of a joint link among the fine points (a coarse point `y` is the fine point `by`). -/
@[expose] def JEnd (b : ℕ) : JLink → Pt ℤ → Prop
  | .inl f, x => f.1 = x ∨ f.tgt = x
  | .inr f, x => coarseZ b f.1 = x ∨ coarseZ b f.tgt = x

private theorem labDeriv_const {ι : Type} [DecidableEq ι] {l : ℕ} (hl : l ≠ 0) (F : (ι → Lie N) → ℝ)
    (is : Fin l → ι × LieIdx N) (c : ℝ)
    (h : ∀ s : Fin l → ℝ, F (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2)) = c) : labDeriv F is = 0 := by
  unfold labDeriv
  rw [show (fun s : Fin l → ℝ => F (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2))) = fun _ => c from
    funext h, iteratedFDeriv_const_of_ne hl]
  simp

private theorem transDA_dep (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) (f : Link ℤ) (y : Pt ℤ) (β : LieIdx N)
    (hA : A f = 0) :
    transDA X t A (Pi.single y (lieBasis N β)) f = transDA X t 0 (Pi.single y (lieBasis N β)) f := by
  have h := (YMFlow.Lib.Ward.eventually_transDA X t f (y, β)).self_of_nhds
  rw [h A hA, h 0 rfl]

private theorem single_coarse_eq {b : ℕ} (hb : b ≠ 0) (y₀ : Pt ℤ) (Z : Lie N) :
    (fun y => (Pi.single (coarseZ b y₀) Z : Pt ℤ → Lie N) (coarseZ b y)) = Pi.single y₀ Z := by
  funext y
  by_cases h : y = y₀
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun q => h (YMFlow.Lib.Misc.coarseZ_injective hb q)]

private theorem single_coarse_zero {b : ℕ} {x : Pt ℤ} (hx : ¬∃ y₀, coarseZ b y₀ = x) (Z : Lie N) :
    (fun y => (Pi.single x Z : Pt ℤ → Lie N) (coarseZ b y)) = 0 := by
  funext y
  exact Pi.single_eq_of_ne (fun q => hx ⟨y, q⟩) _

private theorem jointDA_off {b : ℕ} (hb : b ≠ 0) (X : Lie N) (t : ℝ) (A : JLink → Lie N) {e : JLink} {x : Pt ℤ}
    (hx : ¬JEnd b e x) (Z : Lie N) : jointDA b X t A (Pi.single x Z) e = 0 := by
  cases e with
  | inl f =>
    show transDA (fineX b X) t (jFine A) (Pi.single x Z) f = 0
    refine YMFlow.Lib.Taylor.transDA_off _ _ _ _ ?_
    rw [YMFlow.Lib.Misc.mem_Sx_iff]
    exact hx
  | inr f =>
    show transDA X t (jCoarse A) (fun y => (Pi.single x Z : Pt ℤ → Lie N) (coarseZ b y)) f = 0
    by_cases hc : ∃ y₀, coarseZ b y₀ = x
    · obtain ⟨y₀, rfl⟩ := hc
      rw [single_coarse_eq hb]
      refine YMFlow.Lib.Taylor.transDA_off _ _ _ _ ?_
      rw [YMFlow.Lib.Misc.mem_Sx_iff]
      rintro (h | h)
      · exact hx (Or.inl (congrArg (coarseZ b) h))
      · exact hx (Or.inr (congrArg (coarseZ b) h))
    · rw [single_coarse_zero hc]
      exact YMFlow.Lib.Ward.transDA_zero X t _ f

private theorem jointDA_dep {b : ℕ} (hb : b ≠ 0) (X : Lie N) (t : ℝ) (A : JLink → Lie N) (e : JLink) (x : Pt ℤ)
    (β : LieIdx N) (hA : A e = 0) :
    jointDA b X t A (Pi.single x (lieBasis N β)) e = jointDA b X t 0 (Pi.single x (lieBasis N β)) e := by
  cases e with
  | inl f =>
    show transDA (fineX b X) t (jFine A) (Pi.single x (lieBasis N β)) f =
      transDA (fineX b X) t (jFine 0) (Pi.single x (lieBasis N β)) f
    exact transDA_dep _ t _ f x β hA
  | inr f =>
    show transDA X t (jCoarse A) (fun y => (Pi.single x (lieBasis N β) : Pt ℤ → Lie N) (coarseZ b y)) f =
      transDA X t (jCoarse 0) (fun y => (Pi.single x (lieBasis N β) : Pt ℤ → Lie N) (coarseZ b y)) f
    by_cases hc : ∃ y₀, coarseZ b y₀ = x
    · obtain ⟨y₀, rfl⟩ := hc
      rw [single_coarse_eq hb]
      exact transDA_dep X t _ f y₀ β hA
    · rw [single_coarse_zero hc, YMFlow.Lib.Ward.transDA_zero, YMFlow.Lib.Ward.transDA_zero]

/-- **`𝒟_k` on the joint space is local**: its entry `(e,x)` vanishes unless `k` is at the link `e` and `x` is an end
point of `e`. -/
theorem jointDker_one_local {b : ℕ} (hb : b ≠ 0) (X : Lie N) (k : JLab N) (n : Fin 3) (e : JLink) (x : Pt ℤ)
    (α β : LieIdx N) (h : jointDker b X ![k] n e x α β ≠ 0) : k.1 = e ∧ JEnd b e x := by
  by_contra hne
  apply h
  unfold jointDker
  have hz : ∀ t, labDeriv (fun A => inner ℝ (lieBasis N α) (jointDA b X t A (Pi.single x (lieBasis N β)) e)) ![k]
      = 0 := by
    intro t
    refine labDeriv_const one_ne_zero _ _
      (inner ℝ (lieBasis N α) (jointDA b X t 0 (Pi.single x (lieBasis N β)) e)) fun s => ?_
    refine congrArg (inner ℝ (lieBasis N α)) ?_
    by_cases hk : k.1 = e
    · have hx : ¬JEnd b e x := fun hx => hne ⟨hk, hx⟩
      rw [jointDA_off hb X t _ hx, jointDA_off hb X t _ hx]
    · refine jointDA_dep hb X t _ e x β ?_
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_one, Matrix.cons_val_fin_one]
      rw [Pi.single_eq_of_ne (Ne.symm hk), smul_zero]
  simp only [hz]
  simp [taylorCoeff]

end YMFlow.M3.Proofs.Compare
