module

public import SigmaModel.Proofs.Lift.OffsetFar.Trace
public import SigmaModel.Proofs.Lift.Growth.Support

/-! LiftOffsetFar. Distances and local ambient extensions for L4106–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Bg Classical Tools LiftGrowth SpinSmoothing

noncomputable section

variable (X : TorusChain) (g : StepGrid) (i : ℕ)

@[expose] def jointPlace : X.Grp i ⊕ X.Grp (i + 1) → Lattice :=
  Sum.elim (X.per i).sitePlace (fun Y => g.blockPlace ((X.per (i + 1)).lift Y))

@[expose] def radialPos (Y : X.Grp (i + 1)) (x : X.Grp i ⊕ X.Grp (i + 1)) : ℝ :=
  (X.per i).placeDist (jointPlace X g i (.inr Y)) (jointPlace X g i x)

theorem radial_lipschitz (Y : X.Grp (i + 1)) (x z : X.Grp i ⊕ X.Grp (i + 1)) :
    |radialPos X g i Y x - radialPos X g i Y z| ≤
      (X.per i).placeDist (jointPlace X g i x) (jointPlace X g i z) := by
  rw [abs_le]
  unfold radialPos
  constructor
  · linarith [placeDist_triangle (X.per i) (jointPlace X g i (.inr Y))
      (jointPlace X g i x) (jointPlace X g i z)]
  · have h := placeDist_triangle (X.per i) (jointPlace X g i (.inr Y))
      (jointPlace X g i z) (jointPlace X g i x)
    rw [placeDist_symm (X.per i) (jointPlace X g i z) (jointPlace X g i x)] at h
    linarith

theorem radial_inr (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (Y Z : X.Grp (i + 1)) :
    radialPos X g i Y (.inr Z) = g.side * (X.per (i + 1)).dist Y Z :=
  block_place_dist hg (X.per i) (X.per (i + 1)) hc Y Z

theorem radial_self (Y : X.Grp (i + 1)) : radialPos X g i Y (.inr Y) = 0 :=
  placeDist_self _ _

theorem radial_parent (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (Y Z : X.Grp (i + 1)) (x : X.Grp i) :
    |radialPos X g i Y (.inl x) - radialPos X g i Y (.inr Z)| ≤
      X.liftParentDist g i x Z := by
  rw [LiftChordProof.parentDist_eq_place X g i hc]
  exact radial_lipschitz X g i Y (.inl x) (.inr Z)

theorem radial_fine (Y : X.Grp (i + 1)) (x z : X.Grp i) :
    |radialPos X g i Y (.inl x) - radialPos X g i Y (.inl z)| ≤
      (X.per i).dist x z := by
  rw [← site_place_dist]
  exact radial_lipschitz X g i Y (.inl x) (.inl z)

private theorem word_restrict_zero {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {n : ℕ} (e : J ↪ I) (w : LocWord I n) {F : (J → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F)
    (hm : ∃ l ∈ w, l.1 ∉ Set.range e) :
    rotWord w (F ∘ patchRestriction e) = 0 := by
  have key : rotWord w (F ∘ patchRestriction e) = 0 ∨
      ∃ u : LocWord J n, (∀ a ∈ w, a.1 ∈ Set.range e) ∧
        rotWord w (F ∘ patchRestriction e) = rotWord u F ∘ patchRestriction e := by
    clear hm
    induction w with
    | nil => exact Or.inr ⟨[], by simp, rfl⟩
    | cons a w ih =>
      have h := ih
      rcases h with hz | ⟨u, hr, he⟩
      · left
        rw [rotWord, hz]
        funext v
        simp [rotDeriv, show (0 : (I → Amb n) → ℝ) = fun _ => 0 from rfl]
      · by_cases ha : a.1 ∈ Set.range e
        · obtain ⟨j, hj⟩ := ha
          right
          refine ⟨(j, a.2) :: u, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨j, hj⟩
            · exact hr c hc
          · funext v
            simp only [rotWord, he, ← hj, Function.comp_apply]
            exact rotDeriv_restrict_hit e j a.2 _ _
              ((word_smooth u hF).differentiable (by simp)).differentiableAt
        · left
          funext v
          simp only [rotWord, he, Pi.zero_apply]
          exact rotDeriv_restrict_miss e a.1 a.2 _ _
            ((word_smooth u hF).differentiable (by simp)).differentiableAt ha
  rcases key with hz | ⟨_, h, _⟩
  · exact hz
  · obtain ⟨l, hl, hn⟩ := hm
    exact (hn (h l hl)).elim

/-- Extend a coefficient which is local on the spin product by a smooth function depending
only on the allowed ambient coordinates. -/
theorem local_extension {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (q₀ : Sph n)
    (S : Set I) (f : Config I n → ℝ) (F : (I → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) (he : ∀ q, F (ambientConfig q) = f q)
    (hlocal : ∀ q q', Set.EqOn q q' S → f q = f q') :
    ∃ G : (I → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      (∀ q, G (ambientConfig q) = f q) ∧
      ∀ w : LocWord I n, (∃ l ∈ w, l.1 ∉ S) → rotWord w G = 0 := by
  let e : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let fill : (S → Amb n) → I → Amb n := fun v x =>
    if hx : x ∈ S then v ⟨x, hx⟩ else q₀
  have hf : ContDiff ℝ (⊤ : ENat) fill := by
    apply contDiff_pi.mpr
    intro x
    by_cases hx : x ∈ S
    · simpa [fill, hx] using
        (show ContDiff ℝ (⊤ : ENat) (fun v : S → Amb n => v ⟨x, hx⟩) by fun_prop)
    · simpa [fill, hx] using (contDiff_const (c := (q₀ : Amb n)))
  let G := F ∘ fill ∘ patchRestriction e
  refine ⟨G, hF.comp (hf.comp (ContinuousLinearMap.contDiff _)), ?_, ?_⟩
  · intro q
    let q' : Config I n := fun x => if x ∈ S then q x else q₀
    have hq : fill (patchRestriction e (ambientConfig q)) = ambientConfig q' := by
      funext x
      by_cases hx : x ∈ S <;> simp [fill, e, patchRestriction, ambientConfig, q', hx]
    change F (fill (patchRestriction e (ambientConfig q))) = _
    rw [hq, he]
    exact hlocal q' q (by intro x hx; simp [q', hx])
  · intro w hw
    apply word_restrict_zero e w (hF.comp hf)
    obtain ⟨l, hl, hn⟩ := hw
    refine ⟨l, hl, ?_⟩
    rintro ⟨x, hx⟩
    exact hn (hx ▸ x.property)

/-- A locally supported smooth kernel has ambient columns whose rotation derivatives
vanish beyond the union of its two support radii. -/
theorem local_columns {n : ℕ} (hn : 0 < n) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (Y₀ : X.Grp (i + 1)) (s : ℝ)
    (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (hU : LiftSmoothKernel U)
    (hzero : ∀ x a, s ^ 18 < X.liftParentDist g i x.1 a.1 → ∀ q V, U q V x a = 0)
    (hlocal : ∀ x a q q' V V',
      Set.EqOn q q' {y | (X.per i).dist x.1 y ≤ s ^ 18} →
      Set.EqOn V V' {Z | X.liftParentDist g i x.1 Z ≤ s ^ 18} →
      U q V x a = U q' V' x a) :
    ∃ M : ColumnData (X.Grp i) (X.Grp (i + 1)) n,
      (M.support = columnSupport X g i s) ∧
      (∀ x a q V, M.coeff x a (ambientConfig (Sum.elim q V)) = U q V x a) ∧
      ∀ a x (w : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n),
        (∃ l ∈ w, 2 * s ^ 18 < |radialPos X g i Y₀ l.1 -
          radialPos X g i Y₀ (.inr a.1)|) → rotWord w (M.coeff x a) = 0 := by
  obtain ⟨G, hG, hGe⟩ := hU
  let q₀ : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let pos := radialPos X g i Y₀
  let S := columnSupport (n := n) X g i s
  have hex (x : LiftLabel (X.Grp i) n) (a : LiftLabel (X.Grp (i + 1)) n) :
      ∃ H : Joint (X.Grp i) (X.Grp (i + 1)) n → ℝ, ContDiff ℝ (⊤ : ENat) H ∧
        (∀ q : Config (X.Grp i ⊕ X.Grp (i + 1)) n,
          H (ambientConfig q) = U (q ∘ Sum.inl) (q ∘ Sum.inr) x a) ∧
        ∀ w : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n,
          (∃ l ∈ w, 2 * s ^ 18 < |pos l.1 - pos (.inr a.1)|) → rotWord w H = 0 := by
    by_cases hx : x ∈ S a
    · let F : Joint (X.Grp i) (X.Grp (i + 1)) n → ℝ :=
        fun v => G (v ∘ Sum.inl, v ∘ Sum.inr) x a
      have hF : ContDiff ℝ (⊤ : ENat) F :=
        (contDiff_pi.mp (contDiff_pi.mp hG x) a).comp
          ((contDiff_pi.mpr fun _ => by fun_prop).prodMk (contDiff_pi.mpr fun _ => by fun_prop))
      let patch : Set (X.Grp i ⊕ X.Grp (i + 1)) :=
        {l | |pos l - pos (.inr a.1)| ≤ 2 * s ^ 18}
      suffices h : ∃ H : Joint (X.Grp i) (X.Grp (i + 1)) n → ℝ,
          ContDiff ℝ (⊤ : ENat) H ∧
          (∀ q : Config (X.Grp i ⊕ X.Grp (i + 1)) n,
            H (ambientConfig q) = U (q ∘ Sum.inl) (q ∘ Sum.inr) x a) ∧
          ∀ w : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n,
            (∃ l ∈ w, l.1 ∉ patch) → rotWord w H = 0 by
        obtain ⟨H, hH, hHe, hHv⟩ := h
        exact ⟨H, hH, hHe, fun w ⟨l, hl, hd⟩ => hHv w ⟨l, hl, not_le.mpr hd⟩⟩
      apply local_extension q₀ patch _ F hF
      · intro q
        exact congrFun (congrFun (hGe (q ∘ Sum.inl) (q ∘ Sum.inr)) x) a
      · intro q q' hq
        have hn' : |pos (.inl x.1) - pos (.inr a.1)| ≤ s ^ 18 :=
          (radial_parent X g i hc Y₀ a.1 x.1).trans
            (Finset.mem_filter.mp hx).2
        apply hlocal
        · intro y hy
          apply hq
          change |pos (.inl y) - pos (.inr a.1)| ≤ _
          have h := abs_add_le (pos (.inl y) - pos (.inl x.1))
            (pos (.inl x.1) - pos (.inr a.1))
          rw [sub_add_sub_cancel] at h
          have h' := radial_fine X g i Y₀ y x.1
          rw [dist_symm] at h'
          exact h.trans (by dsimp [pos] at *; linarith)
        · intro z hz
          apply hq
          change |pos (.inr z) - pos (.inr a.1)| ≤ _
          have h := abs_add_le (pos (.inr z) - pos (.inl x.1))
            (pos (.inl x.1) - pos (.inr a.1))
          rw [sub_add_sub_cancel] at h
          have h' := radial_parent X g i hc Y₀ z x.1
          rw [abs_sub_comm] at h'
          exact h.trans (by dsimp [pos] at *; linarith)
    · have hz := hzero x a (lt_of_not_ge fun h => hx
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      refine ⟨fun _ => 0, contDiff_const, fun q => (hz _ _).symm, ?_⟩
      intro w hw
      clear hw
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [rotWord, ih]
        funext v
        simp [rotDeriv, show (0 : Joint (X.Grp i) (X.Grp (i + 1)) n → ℝ) =
          fun _ => 0 from rfl]
  choose H hHs hHe hHv using hex
  let M : ColumnData (X.Grp i) (X.Grp (i + 1)) n :=
    { coeff := H
      support := S
      smooth := hHs
      trace := fun x a hx q => (hHe x a q).trans
        (hzero x a (lt_of_not_ge fun h => hx
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) _ _) }
  refine ⟨M, rfl, ?_, fun a x => hHv x a⟩
  intro x a q V
  simpa [M, Function.comp_def] using hHe x a (Sum.elim q V)

end
end SigmaModel.LiftOffsetFar
